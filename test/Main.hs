{-# LANGUAGE GADTs #-}

module Main (main) where

import Control.Applicative (liftA2)
import Control.Arrow (Kleisli (..), arr, first, left, second, (&&&), (***))
import Control.Category (Category (id, (.)), (>>>))
import Control.Exception (ErrorCall, evaluate, try)
import Control.Monad (unless)
import Control.Monad.Najm (Najm, asarK, asarNajm, hoistKerja, hoistN, ins, insKj, kerjaK, kesanK, kesanNajm, najmAsar, najmF, najmK, najmKerja, najmKesan, najmP)
import Control.Monad.Reader (local)
import Control.Monad.Writer.Strict (Writer, censor, runWriter, tell)
import Data.Profunctor.Traversing (traverse')
import Prelude hiding (id, liftA2, (.))

data Step a b where
  Add :: Int -> Step Int Int

interpret :: Step a b -> a -> Writer [(Int, Int)] b
interpret (Add n) input = (input + n) <$ tell [(n, input)]

program :: Najm Step Int Int
program = add 2 >>> (add 3 >>= combine)
  where
    add = ins . Add
    combine x = add 0 *> ((\y z -> x + y - z) <$> add 5 <*> add 7) <* add 11

check :: (Eq a, Show a) => String -> a -> a -> IO ()
check name expected actual =
  unless (actual == expected) $
    fail (name ++ ": expected " ++ show expected ++ ", got " ++ show actual)

checkProduct :: (Eq b, Show b) => String -> Najm Step a b -> a -> (b, [(Int, Int)]) -> IO ()
checkProduct name p input expected = do
  check (name ++ " / najmK") expected $ runWriter (najmK interpret p input)
  check (name ++ " / najmP") expected $ runWriter (runKleisli (najmP (Kleisli . interpret) p) input)
  check (name ++ " / najmF") expected $ runWriter (najmK interpret (najmF ins p) input)
  check (name ++ " / hoistN") expected $ runWriter (najmK interpret (hoistN id p) input)

checkProducts :: IO ()
checkProducts = do
  let p = ins (Add 2)
      q = ins (Add 3)
      splitInput = (10, 20)
      sharedInput = 10 :: Int
      splitTrace = [(2, 10), (3, 20)]
      sharedTrace = [(2, 10), (3, 10)]
      seven = 7 :: Int
      eight = 8 :: Int
      unused = error "discarded product result forced" :: Int
  checkProduct "first" (first p) splitInput ((12, 20), [(2, 10)])
  checkProduct "second" (second q) splitInput ((10, 23), [(3, 20)])
  checkProduct "first constant" (first (seven <$ p)) splitInput ((7, 20), [(2, 10)])
  checkProduct "second constant" (second (eight <$ q)) splitInput ((10, 8), [(3, 20)])
  checkProduct "first mapped" (first ((+ 1) <$> p)) splitInput ((13, 20), [(2, 10)])
  checkProduct "second mapped" (second ((+ 1) <$> q)) splitInput ((10, 24), [(3, 20)])
  checkProduct "split inputs" (p *** q) splitInput ((12, 23), splitTrace)
  checkProduct "split pure inputs" (arr (+ 2) *** arr (+ 3)) splitInput ((12, 23), [])
  checkProduct "split pure left" (arr (+ 2) *** q) splitInput ((12, 23), [(3, 20)])
  checkProduct "split pure right" (p *** arr (+ 3)) splitInput ((12, 23), [(2, 10)])
  checkProduct "split pure constant left" (pure seven *** q) splitInput ((7, 23), [(3, 20)])
  checkProduct "split pure constant right" (p *** pure eight) splitInput ((12, 8), [(2, 10)])
  checkProduct "split constant left" ((seven <$ p) *** q) splitInput ((7, 23), splitTrace)
  checkProduct "split constant right" (p *** (eight <$ q)) splitInput ((12, 8), splitTrace)
  checkProduct "split constant both" ((seven <$ p) *** (eight <$ q)) splitInput ((7, 8), splitTrace)
  checkProduct "split discard pair" (() <$ (p *** q)) splitInput ((), splitTrace)
  checkProduct "split discarded output" (() <$ ((unused <$ p) *** (unused <$ q))) splitInput ((), splitTrace)
  checkProduct "shared input" (p &&& q) sharedInput ((12, 13), sharedTrace)
  checkProduct "shared pure inputs" (arr (+ 2) &&& arr (+ 3)) sharedInput ((12, 13), [])
  checkProduct "shared pure left" (arr (+ 2) &&& q) sharedInput ((12, 13), [(3, 10)])
  checkProduct "shared pure right" (p &&& arr (+ 3)) sharedInput ((12, 13), [(2, 10)])
  checkProduct "shared pure constant left" (pure seven &&& q) sharedInput ((7, 13), [(3, 10)])
  checkProduct "shared pure constant right" (p &&& pure eight) sharedInput ((12, 8), [(2, 10)])
  checkProduct "shared constant left" ((seven <$ p) &&& q) sharedInput ((7, 13), sharedTrace)
  checkProduct "shared constant right" (p &&& (eight <$ q)) sharedInput ((12, 8), sharedTrace)
  checkProduct "shared constant both" ((seven <$ p) &&& (eight <$ q)) sharedInput ((7, 8), sharedTrace)
  checkProduct "liftA2 pure left / effectful Done" (liftA2 (+) (arr (+ 2)) (eight <$ q)) sharedInput (20, [(3, 10)])
  checkProduct "liftA2 effectful Done / pure right" (liftA2 (+) (seven <$ p) (arr (+ 3))) sharedInput (20, [(2, 10)])
  checkProduct "ap pure left / effectful Done" (arr (+) <*> (eight <$ q)) sharedInput (18, [(3, 10)])
  checkProduct "ap effectful Done / pure right" (((+ seven) <$ p) <*> arr (+ 3)) sharedInput (20, [(2, 10)])
  checkProduct "discard contextual output" (() <$ liftA2 (+) (arr (const unused)) (unused <$ q)) sharedInput ((), [(3, 10)])
  checkProduct "shared discard pair" (() <$ (p &&& q)) sharedInput ((), sharedTrace)
  checkProduct "shared discarded output" (() <$ ((unused <$ p) &&& (unused <$ q))) sharedInput ((), sharedTrace)

main :: IO ()
main = do
  checkProducts
  let input = 10
      trace = [(2, 10), (3, 12), (0, 12), (5, 12), (7, 12), (11, 12)]
      shiftedTrace = [(2, 11), (3, 13), (0, 13), (5, 13), (7, 13), (11, 13)]
      close = arr (const input) >>> program
      kesan = najmKesan program
      asar = najmAsar close
  check "composition, bind and Applicative" (13, trace) $
    runWriter (najmK interpret program input)
  check "najmP into Kleisli preserves the result and effect order" (13, trace) $
    runWriter (runKleisli (najmP (Kleisli . interpret) program) input)
  check "najmP into Najm preserves choice and the original bind input" (Left 13 :: Either Int (), trace) $
    runWriter (najmK interpret (najmP ins (left program)) (Left input))
  check "najmP discards results without forcing them" ((), trace) $
    runWriter (runKleisli (najmP (Kleisli . interpret) (() <$ fmap (const (error "discarded result forced" :: Int)) program)) input)
  let readerProgram :: Najm Step (Either (Int, Bool) ()) (Either (Int, Bool) ())
      readerProgram = left (first program)
      runReaderProgram = najmK interpret (najmF ins readerProgram)
  check "najmF preserves context, bind input and effect order" (Left (13, True), trace) $
    runWriter (runReaderProgram (Left (input, True)))
  check "najmF leaves the other branch untouched" (Right (), []) $
    runWriter (runReaderProgram (Right ()))
  check "local" (14, shiftedTrace) $
    runWriter (najmK interpret (local (+ 1) program) input)
  check "left / Left" (Left 13 :: Either Int (), trace) $
    runWriter (najmK interpret (left program) (Left input))
  check "left / Right" (Right (), []) $
    runWriter (najmK interpret (left program) (Right ()))
  let identity = id :: Najm Step Int Int
      pairIdentity = id :: Najm Step (Int, Int) (Int, Int)
      runPair op = fst . runWriter . najmK interpret op
      checkIdentity name op = do
        check name (runPair pairIdentity (10, 20)) (runPair op (10, 20))
        result <- try @ErrorCall $ evaluate (runPair op (error "input pair forced"))
        check (name ++ " preserves bottom") True $ either (const True) (const False) result
  checkIdentity "first id" (first identity)
  checkIdentity "second id" (second identity)
  checkIdentity "id *** id" (identity *** identity)
  check "traverse'" ([13, 14], trace ++ shiftedTrace) $
    runWriter (najmK interpret (traverse' program) [input, input + 1])
  check "najmKerja" (13, trace) $
    runWriter (kerjaK (najmKerja interpret close))
  check "hoistKerja transforms a closed Najm handler" (13, map (\(n, x) -> (-n, x)) trace) $
    runWriter (kerjaK (hoistKerja (censor (map (\(n, x) -> (-n, x)))) (najmKerja interpret close)))
  check "Kerja can discard the result of a closed Najm" ((), trace) $
    runWriter (kerjaK (() <$ najmKerja interpret ((error "discarded Najm result forced" :: Int) <$ close)))
  let leftStep = insKj (interpret (Add 2) input)
      rightStep = insKj (interpret (Add 3) (input + 1))
      bothSteps = [(2, input), (3, input + 1)]
      unused = error "discarded Kerja result forced" :: Int
  check "Kerja <* keeps the left result through hoist" (12, bothSteps) $
    runWriter (kerjaK (hoistKerja id (leftStep <* (unused <$ rightStep))))
  check "Kerja *> keeps the right result" (14, bothSteps) $
    runWriter (kerjaK ((unused <$ leftStep) *> rightStep))
  check "Kerja discards a Gqes result" ((), bothSteps) $
    runWriter (kerjaK (() <$ (leftStep <* rightStep)))
  check "najmKesan / kesanK" ((), trace) $
    runWriter (kesanK interpret kesan input)
  check "kesanNajm" ((), trace) $
    runWriter (najmK interpret (kesanNajm kesan) input)
  check "najmAsar / asarK" ((), trace) $
    runWriter (asarK interpret asar)
  check "asarNajm" ((), trace) $
    runWriter (najmK interpret (asarNajm asar) ())

