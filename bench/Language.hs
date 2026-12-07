{-# LANGUAGE GHC2021 #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE GADTs #-}

module Main (main) where

import Control.Arrow (Arrow (..), ArrowApply, ArrowChoice, Kleisli (..), app, arr, (***), (>>>), (|||))
import Control.Monad (unless)
import Control.Monad.Codensity (Codensity (..), lowerCodensity)
import Control.Monad.Free.Church qualified as Church
import Control.Monad.Najm (ins, najmK)
import Data.Char (chr, ord)
import Data.Foldable (for_)
import Data.Functor.Coyoneda (Coyoneda (..), liftCoyoneda)
import Data.IORef (newIORef, readIORef)
import Data.List (inits, tails)
import Data.Profunctor (Profunctor (lmap), type (:->))
import Data.Word (Word64)
import GHC.Clock (getMonotonicTimeNSec)
import GHC.Stats (allocated_bytes, getRTSStats, getRTSStatsEnabled)
import System.Environment (getArgs)
import System.Exit (die)
import System.Mem (performGC)
import Text.Printf (printf)
import Text.Read (readMaybe)

data Category'
  = Sentence
  | Subject
  | Object
  | NounPhrase
  | Noun
  | Adjective
  | Verb
  | Subordinator
  deriving (Eq, Ord, Enum, Bounded, Show)

data Symbol = Terminal Category' | Nonterminal Category'
  deriving (Eq, Show)

alphabet :: String
alphabet = "aeiouklmnt"

-- Main clauses front either argument and keep the verb in second position.
-- Subordinate clauses are introduced by a complementizer and use SOV order.
rules :: Category' -> [[Symbol]]
rules Sentence =
  [ [Nonterminal Subject, Terminal Verb, Nonterminal Object],
    [Nonterminal Object, Terminal Verb, Nonterminal Subject],
    [Terminal Subordinator, Nonterminal Subject, Nonterminal Object, Terminal Verb]
  ]
rules Subject = [[Nonterminal NounPhrase]]
rules Object = [[Nonterminal NounPhrase]]
rules NounPhrase =
  [ [Terminal Noun],
    [Terminal Adjective, Nonterminal NounPhrase]
  ]
rules _ = []

-- Each row is a distinct lexical entry: category, spelling, sound.
-- The two surface alphabets have no word separator. In particular, aa can
-- be one adjective or two, while mi and ne are ambiguous on opposite sides.
lexicon :: [(Category', String, String)]
lexicon =
  entries Noun [("ka", "kat"), ("ka", "kan"), ("ta", "kat"), ("lu", "lum"), ("mi", "min"), ("mi", "mik"), ("ako", "ako"), ("ne", "ne"), ("ni", "ne"), ("la", "la"), ("nali", "nali"), ("koma", "koma"), ("lameko", "lamekon"), ("tekun", "tekun")]
    <> entries Adjective [("a", "a"), ("aa", "aa"), ("u", "u"), ("e", "e"), ("io", "ion"), ("lo", "lo"), ("li", "lin"), ("moo", "mok"), ("moa", "mok"), ("ato", "ato"), ("emi", "emi"), ("luneta", "luneta")]
    <> entries Verb [("tume", "tumen"), ("a", "ak"), ("a", "an"), ("ako", "akon"), ("kane", "kane"), ("kani", "kane"), ("elu", "elu"), ("loma", "loma"), ("ina", "ina"), ("moku", "mokun"), ("takle", "takle"), ("maneki", "maneki")]
    <> entries Subordinator [("i", "i"), ("ete", "ete")]
  where
    entries category = fmap $ uncurry (category,,)

newtype Writing = Writing String deriving (Eq, Show)

newtype Speech = Speech String deriving (Eq, Show)

-- The two surface DSLs are Tree Writing and Tree Speech.
data Tree a = Word Category' a | Phrase Category' [Tree a]
  deriving (Eq, Show, Functor, Foldable)

data Input
  = Written Writing
  | Spoken Speech
  | Both Writing Speech

type Forms = (Writing, Speech)

data Opr a b where
  Productions :: Opr Category' [Symbol]
  BoundedProductions :: Int -> Opr Category' [Symbol]
  Enumerate :: Opr Category' Forms
  Split :: Opr Input (Input, Input)
  Recognize :: Input -> Opr Category' Forms
  Pronounce :: Writing -> Opr Category' Speech
  Spell :: Speech -> Opr Category' Writing

forms :: Category' -> [Forms]
forms c = [(Writing w, Speech s) | (c', w, s) <- lexicon, c' == c]

interpret :: Opr a b -> a -> [b]
interpret Productions = rules
interpret (BoundedProductions d)
  | d > 0 = rules
  | otherwise = const []
interpret Enumerate = forms
interpret Split = split
interpret (Recognize a) = flip recognize a
interpret (Pronounce w) = \c -> [s | (w', s) <- forms c, w' == w]
interpret (Spell s) = \c -> [w | (w, s') <- forms c, s' == s]

recognize :: Category' -> Input -> [Forms]
recognize c x = filter matches (forms c)
  where
    matches (w, s) = case x of
      Written w' -> w == w'
      Spoken s' -> s == s'
      Both w' s' -> w == w' && s == s'

split :: Input -> [(Input, Input)]
split (Written (Writing w)) = [(Written (Writing l), Written (Writing r)) | (l, r) <- splits w]
split (Spoken (Speech s)) = [(Spoken (Speech l), Spoken (Speech r)) | (l, r) <- splits s]
split (Both (Writing w) (Speech s)) = [(Both (Writing wl) (Speech sl), Both (Writing wr) (Speech sr)) | (wl, wr) <- splits w, (sl, sr) <- splits s]

splits :: String -> [(String, String)]
splits = filter (\(l, r) -> not (null l || null r)) . liftA2 zip inits tails

defer :: (ArrowApply k) => k a b -> k a b
defer x = arr (x,) >>> app

withOperand :: (ArrowApply k) => (x -> k a b) -> k (a, x) b
withOperand f = arr (\(a, x) -> (f x, a)) >>> app

parse :: (ArrowChoice k, ArrowApply k) => Opr :-> k -> k Input (Tree Forms)
parse f = derive (withOperand $ f . Recognize) (first $ f Productions) (f Split)

generate :: (ArrowChoice k, ArrowApply k) => Opr :-> k -> k Int (Tree Forms)
generate f = derive (arr fst >>> f Enumerate) (arr (\(c, d) -> ((c, d), d - 1)) >>> first (withOperand $ f . BoundedProductions)) (arr (\d -> (d, d)))

derive ::
  (ArrowChoice k, ArrowApply k) =>
  k (Category', a) Forms ->
  k (Category', a) ([Symbol], a) ->
  k a (a, a) ->
  k a (Tree Forms)
derive terminal expand partition = arr (Nonterminal Sentence,) >>> node
  where
    node = arr select >>> (word ||| phrase)
    select (Terminal c, x) = Left ((c, x), c)
    select (Nonterminal c, x) = Right ((c, x), c)
    word = first terminal >>> arr (uncurry $ flip Word)
    phrase = first expand >>> first (defer forest) >>> arr (uncurry $ flip Phrase)
    forest = arr unconsRule >>> singleton ||| siblings
    singleton = defer node >>> arr (: [])
    siblings =
      second partition
        >>> arr (\((s, ss), (l, r)) -> ((s, l), (ss, r)))
        >>> defer node *** defer forest
        >>> arr (uncurry (:))
    unconsRule ([s], x) = Left (s, x)
    unconsRule (s : ss, x) = Right ((s, ss), x)
    unconsRule ([], _) = error "The benchmark grammar requires nonempty productions"

translate :: (ArrowChoice k, ArrowApply k) => (a -> k Category' b) -> k (Tree a) (Tree b)
translate token = node
  where
    node = arr unpack >>> (word ||| phrase)
    word = first (withOperand token) >>> arr (uncurry $ flip Word)
    phrase = second (defer forest) >>> arr (uncurry Phrase)
    forest = arr unconsForest >>> arr (const []) ||| (defer node *** defer forest >>> arr (uncurry (:)))
    unpack (Word c a) = Left ((c, a), c)
    unpack (Phrase c z) = Right (c, z)
    unconsForest [] = Left ()
    unconsForest (x : xs) = Right (x, xs)

treeCode :: (a -> String) -> Tree a -> String
treeCode f t = go t ""
  where
    go (Word c a) = tag c . showChar '[' . showString (f a) . showChar ']'
    go (Phrase c z) = tag c . showChar '(' . foldr ((.) . go) id z . showChar ')'
    tag = showChar . chr . (+ ord 'A') . fromEnum

writing :: Writing -> String
writing (Writing w) = w

speech :: Speech -> String
speech (Speech s) = s

type Programmed a b = forall k. (ArrowChoice k, ArrowApply k) => Opr :-> k -> k a b

data Backend = Backend String (forall a r. Programmed a r -> a -> [r])

data Instruction b where
  Apply :: Opr a b -> a -> Instruction b

churchRequest :: Opr a b -> a -> Codensity (Church.F (Coyoneda Instruction)) b
churchRequest f x = Codensity (Church.liftF (liftCoyoneda (Apply f x)) >>=)

runChurch :: Church.F (Coyoneda Instruction) b -> [b]
runChurch = Church.foldF $ \(Coyoneda x (Apply f a)) -> x <$> interpret f a

direct, najm, church :: Backend
direct = Backend "Kleisli []" $ \f -> runKleisli (f (Kleisli . interpret))
najm = Backend "Najm" $ \f -> najmK interpret (f ins)
church = Backend "Codensity Church" $ \f -> runChurch . lowerCodensity . runKleisli (f (Kleisli . churchRequest))

score :: (a -> String) -> [a] -> (Int, Word64)
score enc = foldl' step (0, 0)
  where
    step (!n, !hash) result =
      let !next = foldl' (\h c -> h * 16777619 + fromIntegral (ord c)) (succ hash) (enc result)
       in (n + 1, next)

benchmark :: (Eq b) => Int -> String -> Programmed a b -> (b -> String) -> [(String, a)] -> IO ()
benchmark = benchmarkResults id

benchmarkResults :: (Eq b) => ([b] -> [b]) -> Int -> String -> Programmed a b -> (b -> String) -> [(String, a)] -> IO ()
benchmarkResults consume i lbl p enc tests = do
  let Backend bn bl = direct
      ref = consume . bl p
  for_ tests $ \(n, a) -> do
    let x = ref a
    let (!c, !d) = score enc x
    printf "%s / %s (%d results, %016x)\n" lbl n c d
    let dieAt n' cause = die $ lbl <> " / " <> n <> " / " <> n' <> ": " <> cause <> " disagreement"
    let check n' run = do
          unless (run a == x) $ dieAt n' "backend"
          measured <- measure i n' enc a run
          unless (measured == fromIntegral i * (d + fromIntegral c)) $ dieAt n' "checksum"
    check bn ref
    for_ [najm, church] $ \(Backend n' b') -> check n' (consume . b' p)

measure :: Int -> String -> (b -> String) -> a -> (a -> [b]) -> IO Word64
measure rep nm enc x f = do
  -- Read the input each time so GHC cannot float a pure run out of the loop.
  src <- newIORef x
  let loop 0 !acc = pure acc
      loop n !acc = do
        a <- readIORef src
        let (!c, !d) = score enc (f a)
        loop (n - 1) (acc + d + fromIntegral c)
  stats <- getRTSStatsEnabled
  performGC
  t0 <- if stats then allocated_bytes <$> getRTSStats else pure 0
  s <- getMonotonicTimeNSec
  !t <- loop rep 0
  e <- getMonotonicTimeNSec
  performGC
  t1 <- if stats then allocated_bytes <$> getRTSStats else pure 0
  let average n = fromIntegral n / fromIntegral rep :: Double
  printf "  %-16s %12.1f ns/run" nm (average (e - s))
  if stats then printf " %12.1f B/run\n" (average (t1 - t0)) else putStrLn ""
  pure t

main :: IO ()
main = do
  args <- getArgs
  (depth, repetitions) <- case args of
    [] -> pure (4, 100)
    [d, r]
      | Just depth <- readMaybe d,
        depth >= 3,
        Just repetitions <- readMaybe r,
        repetitions > 0 ->
          pure (depth, repetitions)
    _ -> die "Usage: najm-language-bench [DEPTH REPETITIONS] [+RTS -T] (DEPTH >= 3)"
  unless (all (\(_, spelling, _) -> all (`elem` alphabet) spelling) lexicon) $
    die "Lexicon contains a letter outside the alphabet"
  tree <- case runKleisli (generate (Kleisli . interpret)) depth of
    t : _ -> pure t
    [] -> die "Generator produced no sample"
  let written = fmap fst tree
      spoken = fmap snd tree
      w = Writing (foldMap writing written)
      s = Speech (foldMap speech spoken)
      formsCode = treeCode (\(w', s') -> writing w' <> "/" <> speech s')
      both = Both w s
      parseDirect = runKleisli (parse (Kleisli . interpret))
      sample x = [("generated", x)]
  unless (tree `elem` parseDirect both) $ die "Could not parse generated sample"
  printf "generation-depth=%d repetitions=%d\n" depth repetitions
  benchmark repetitions "writing -> speech" (\f -> parse f >>> arr (fmap snd)) (treeCode speech) (sample (Written w))
  benchmark repetitions "speech -> writing" (\f -> parse f >>> arr (fmap fst)) (treeCode writing) (sample (Spoken s))
  benchmark repetitions "writing + speech -> derivations" parse formsCode (sample both)
  benchmark repetitions "writing tree -> speech" (\f -> translate $ lmap Pronounce f) (treeCode speech) (sample written)
  benchmark repetitions "speech tree -> writing" (\f -> translate $ lmap Spell f) (treeCode writing) (sample spoken)
  benchmark repetitions "generate all" generate formsCode [("depth-3", 3)]
  benchmarkResults (take 1024) repetitions "generate first 1024" generate formsCode [("depth-" <> show depth, depth)]
