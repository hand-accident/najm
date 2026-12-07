{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE QuantifiedConstraints #-}

module Control.Monad.Najm.Internal.Najm
  ( Tara (..),
    Najm (..),
    ins,
    bind,
    Slot (..),
    fromSlot,
    unlocalT,
    taraK_,
    taraK,
    najmK,
    taraP_,
    taraP,
    najmP,
    selectF,
    taraF_,
    taraF,
    najmF,
    mapT,
    mapN,
    hoistN,
    substN,
  )
where

import Control.Applicative (Applicative (..))
import Control.Arrow
import Control.Category
import Control.Monad
import Control.Monad.Najm.Internal.Await
import Control.Monad.Najm.Internal.Util
import Control.Monad.Reader
import Data.Either
import Data.Profunctor
import Data.Profunctor.Monad
import Data.Profunctor.Traversing
import Prelude hiding (Applicative (..), id, (.))

data Tara p e x where
  Tid :: Tara p e e
  Tlf :: p e x -> Tara p e x
  Tsel :: Najm p a x -> Najm p b x -> Tara p (Either a b) x
  Tqes :: Tara p e x -> Tara p e y -> Tara p e x
  Tzip :: Tara p e x -> Tara p e y -> Tara p e (x, y)
  Tseq :: Tara p e z -> Tara p e x -> Tara p e x
  Tfst :: Tara p a x -> Tara p b y -> Tara p (a, b) x
  Tprd :: Tara p a x -> Tara p b y -> Tara p (a, b) (x, y)
  Tsnd :: Tara p a x -> Tara p b y -> Tara p (a, b) y
  Tcmp :: Tara p e z -> Await z a -> Tara p a x -> Tara p e x
  Tbnd :: Tara p e z -> Await z (Najm p e x) -> Tara p e x

data Najm p e a where
  Najm :: Tara p e x -> Await x a -> Najm p e a

ins :: p :-> Najm p
ins x = Najm (Tlf x) id
{-# INLINE ins #-}

instance Functor (Najm p e) where
  fmap f (Najm p g) = Najm p (f <$> g)
  {-# INLINE fmap #-}
  a <$ Najm p _ = Najm p $ Done a
  {-# INLINE (<$) #-}

bind :: Tara p e a -> Await a (Najm p e b) -> Tara p e b
bind p (Done (Najm q f)) = Tcmp (Tseq p q) f Tid
bind p k = Tbnd p k
{-# INLINE bind #-}

data Slot p e a where
  Slot :: Tara p e s -> Tara p e b -> Await2 s b a -> Slot p e a

fromPair :: Tara p e x -> Tara p e y -> Tara p e (x, y) -> Await2 x y z -> Najm p e z
fromPair _ r _ (NoAwait f) = Najm r (Done f)
fromPair l _ _ ThruL = Najm l Thru
fromPair _ r _ ThruR = Najm r Thru
fromPair l _ _ (AwaitL f) = Najm l (Await f)
fromPair _ r _ (AwaitR f) = Najm r (Await f)
fromPair _ _ p (AwaitLR f) = Najm p (Await (uncurry f))
{-# INLINE fromPair #-}

fromSlot :: Slot p :-> Najm p
fromSlot (Slot x y k) = fromPair (Tqes x y) (Tseq x y) (Tzip x y) k
{-# INLINE fromSlot #-}

instance Applicative (Najm p e) where
  pure = Najm Tid . Done
  {-# INLINE pure #-}
  Najm Tid f <*> Najm Tid g = Najm Tid $ f <*> g
  Najm Tid (Done f) <*> s = f <$> s
  s <*> Najm Tid (Done g) = ($ g) <$> s
  a <*> b = liftA2 id a b
  {-# INLINE (<*>) #-}
  Najm Tid _ *> m = m
  m *> Najm Tid (Done a) = a <$ m
  Najm p f *> Najm q g = fromSlot $ Slot p q $ mkAwait2 ThruR f g
  {-# INLINE (*>) #-}
  m <* Najm Tid _ = m
  Najm Tid (Done a) <* s = a <$ s
  Najm p f <* Najm q g = fromSlot $ Slot p q $ mkAwait2 ThruL f g
  {-# INLINE (<*) #-}
  liftA2 f (Najm Tid (Done g)) (Najm Tid h) = Najm Tid $ f g <$> h
  liftA2 f (Najm Tid (Await g)) (Najm Tid h) = Najm Tid $ Await $ finish (join (f . g)) (flip (f . g)) (f . g <*>) h
  liftA2 f (Najm Tid (Done g)) b = f g <$> b
  liftA2 f a (Najm Tid (Done h)) = ($ h) . f <$> a
  liftA2 f (Najm Tid g) (Najm q (Done h)) = Najm (Tseq q Tid) (Await $ \e -> f (awaitAt g e) h)
  liftA2 f (Najm p (Done g)) (Najm Tid h) = Najm (Tseq p Tid) (Await $ \e -> f g (awaitAt h e))
  liftA2 f (Najm p ag) (Najm q ah) = fromSlot $ Slot p q $ mkAwait2 (AwaitLR f) ag ah
  {-# INLINE liftA2 #-}

instance Monad (Najm p e) where
  Najm Tid (Done a) >>= k = k a
  Najm p (Done f) >>= k =
    case k f of
      Najm Tid (Done g) -> Najm p (Done g)
      s -> Najm (bind p $ Done s) id
  Najm p Thru >>= k = Najm (bind p $ Await k) Thru
  Najm p (Await f) >>= k = Najm (bind p $ Await $ k . f) id
  {-# INLINE (>>=) #-}
  return = pure
  {-# INLINE return #-}
  (>>) = (*>)
  {-# INLINE (>>) #-}

instance Category (Najm p) where
  id = Najm Tid id
  {-# INLINE id #-}
  Najm Tid Thru . s = s
  s . Najm Tid Thru = s
  Najm Tid f . s = finish id (<$) (<$>) f s
  Najm p f . Najm q g = Najm (Tcmp q g p) f
  {-# INLINE (.) #-}

instance Arrow (Najm p) where
  arr f = Najm Tid (Await f)
  {-# INLINE arr #-}
  Najm Tid g *** Najm Tid h = Najm Tid $ g *** h
  Najm p g *** Najm q h = fromPair (Tfst p q) (Tsnd p q) (Tprd p q) $ mkAwait2 (AwaitLR (,)) g h
  {-# INLINE (***) #-}
  Najm Tid g &&& Najm Tid h = Najm Tid $ g &&& h
  a &&& b = liftA2 (,) a b
  {-# INLINE (&&&) #-}
  first (Najm Tid g) = Najm Tid $ first g
  first (Najm p (Done g)) = Najm (Tsnd p Tid) $ Await (g,)
  first (Najm p g) = Najm (Tprd p Tid) $ first g
  {-# INLINE first #-}
  second (Najm Tid g) = Najm Tid $ second g
  second (Najm p (Done g)) = Najm (Tfst Tid p) $ Await (,g)
  second (Najm p g) = Najm (Tprd Tid p) $ second g
  {-# INLINE second #-}

unlocalT :: e -> Tara p e ~> Tara p z
unlocalT c = Tcmp Tid (Done c)
{-# INLINE unlocalT #-}

instance ArrowChoice (Najm p) where
  Najm Tid af +++ Najm Tid ag = Najm Tid $ af +++ ag
  p +++ q = Najm (Tsel (Left <$> p) (Right <$> q)) id
  {-# INLINE (+++) #-}
  Najm Tid af ||| Najm Tid ag = Najm Tid $ af ||| ag
  p ||| q = Najm (Tsel p q) id
  {-# INLINE (|||) #-}
  left (Najm Tid af) = Najm Tid $ left af
  left p = Najm (Tsel (Left <$> p) (arr Right)) id
  {-# INLINE left #-}
  right (Najm Tid ag) = Najm Tid $ right ag
  right q = Najm (Tsel (arr Left) (Right <$> q)) id
  {-# INLINE right #-}

instance ArrowApply (Najm p) where
  app = id >>= uncurry ((. pure) . (.))
  {-# INLINE app #-}

instance Profunctor (Najm p) where
  lmap _ (Najm Tid (Done a)) = pure a
  lmap f (Najm Tid Thru) = arr f
  lmap f (Najm Tid (Await a)) = arr $ a . f
  lmap f (Najm p g) = Najm (Tcmp Tid (Await f) p) g
  {-# INLINE lmap #-}
  rmap = fmap
  {-# INLINE rmap #-}

deriving via (WrappedArrow (Najm p)) instance Strong (Najm p)

deriving via (WrappedArrow (Najm p)) instance Choice (Najm p)

instance Traversing (Najm p) where
  wander f m = id >>= f ((m .) . pure)
  {-# INLINE wander #-}
  traverse' m = id >>= traverse ((m .) . pure)
  {-# INLINE traverse' #-}

instance MonadReader e (Najm p e) where
  ask = id
  {-# INLINE ask #-}
  reader = arr
  {-# INLINE reader #-}
  local = lmap
  {-# INLINE local #-}

taraK_ :: (Monad m) => p :-$> m -> Tara p a b %1 -> a -> m ()
taraK_ _ Tid _ = pure ()
taraK_ f (Tlf p) a = void $ f p a
taraK_ _ (Tcmp Tid _ Tid) _ = pure ()
taraK_ _ (Tbnd Tid (Done (Najm Tid _))) _ = pure ()
taraK_ f (Tsel (Najm p _) _) (Left a) = taraK_ f p a
taraK_ f (Tsel _ (Najm q _)) (Right b) = taraK_ f q b
taraK_ f (Tcmp Tid (Done h) n) _ = taraK_ f n h
taraK_ f (Tcmp Tid Thru n) a = taraK_ f n a
taraK_ f (Tcmp Tid (Await h) n) a = taraK_ f n (h a)
taraK_ f (Tbnd Tid (Done (Najm n _))) a = taraK_ f n a
taraK_ f (Tbnd Tid (Await g)) a = case g a of Najm q _ -> taraK_ f q a
taraK_ f (Tcmp p _ Tid) a = taraK_ f p a
taraK_ f (Tbnd p (Done (Najm Tid _))) a = taraK_ f p a
taraK_ f (Tqes p q) a = taraK_ f p a *> taraK_ f q a
taraK_ f (Tzip p q) a = taraK_ f p a *> taraK_ f q a
taraK_ f (Tseq p q) a = taraK_ f p a *> taraK_ f q a
taraK_ f (Tfst p q) a = taraK_ f p (fst a) *> taraK_ f q (snd a)
taraK_ f (Tprd p q) a = taraK_ f p (fst a) *> taraK_ f q (snd a)
taraK_ f (Tsnd p q) a = taraK_ f p (fst a) *> taraK_ f q (snd a)
taraK_ f (Tcmp p (Done h) n) a = taraK_ f p a *> taraK_ f n h
taraK_ f (Tcmp p Thru n) a = taraK f p a >>= taraK_ f n
taraK_ f (Tcmp p (Await h) n) a = taraK f p a >>= taraK_ f n . h
taraK_ f (Tbnd p (Done (Najm n _))) a = taraK_ f p a *> taraK_ f n a
taraK_ f (Tbnd p Thru) a = taraK f p a >>= \z -> case z of Najm q _ -> taraK_ f q a
taraK_ f (Tbnd p (Await g)) a = taraK f p a >>= \z -> case g z of Najm q _ -> taraK_ f q a
{-# INLINEABLE taraK_ #-}

taraK :: (Monad m) => p :-$> m -> Tara p a b %1 -> a -> m b
taraK _ Tid a = pure a
taraK f (Tlf p) a = f p a
taraK f (Tsel p _) (Left a) = najmK f p a
taraK f (Tsel _ q) (Right b) = najmK f q b
taraK f (Tqes p q) a = taraK f p a <* taraK_ f q a
taraK f (Tzip p q) a = liftA2 (,) (taraK f p a) (taraK f q a)
taraK f (Tseq p q) a = taraK_ f p a *> taraK f q a
taraK f (Tfst p q) a = taraK f p (fst a) <* taraK_ f q (snd a)
taraK f (Tprd p q) a = liftA2 (,) (taraK f p (fst a)) (taraK f q (snd a))
taraK f (Tsnd p q) a = taraK_ f p (fst a) *> taraK f q (snd a)
taraK _ (Tcmp Tid (Done h) Tid) _ = pure h
taraK _ (Tcmp Tid (Await h) Tid) a = pure (h a)
taraK _ (Tbnd Tid (Done (Najm Tid (Done g)))) _ = pure g
taraK _ (Tbnd Tid (Done (Najm Tid (Await g)))) a = pure (g a)
taraK f (Tcmp Tid (Done h) n) _ = taraK f n h
taraK f (Tcmp Tid Thru n) a = taraK f n a
taraK f (Tcmp Tid (Await h) n) a = taraK f n (h a)
taraK f (Tbnd Tid (Done (Najm n (Done g)))) a = g <$ taraK_ f n a
taraK f (Tbnd Tid (Done (Najm n Thru))) a = taraK f n a
taraK f (Tbnd Tid (Done (Najm n (Await g)))) a = g <$> taraK f n a
taraK f (Tbnd Tid (Await n)) a = najmK f (n a) a
taraK f (Tcmp p (Done h) Tid) a = h <$ taraK_ f p a
taraK f (Tcmp p (Await h) Tid) a = h <$> taraK f p a
taraK f (Tbnd p (Done (Najm Tid (Done g)))) a = g <$ taraK_ f p a
taraK f (Tbnd p (Done (Najm Tid (Await g)))) a = g a <$ taraK_ f p a
taraK f (Tcmp p (Done h) n) a = taraK_ f p a *> taraK f n h
taraK f (Tcmp p Thru n) a = taraK f p a >>= taraK f n
taraK f (Tcmp p (Await h) n) a = taraK f p a >>= taraK f n . h
taraK f (Tbnd p (Done (Najm n (Done g)))) a = g <$ (taraK_ f p a *> taraK_ f n a)
taraK f (Tbnd p (Done (Najm n Thru))) a = taraK_ f p a *> taraK f n a
taraK f (Tbnd p (Done (Najm n (Await g)))) a = g <$> (taraK_ f p a *> taraK f n a)
taraK f (Tbnd p Thru) a = taraK f p a >>= \n -> najmK f n a
taraK f (Tbnd p (Await n)) a = taraK f p a >>= \z -> najmK f (n z) a
{-# INLINEABLE taraK #-}

-- | Supply the program input separately from any reader environment in the target monad.
najmK :: (Monad m) => p :-$> m -> Najm p a b %1 -> a -> m b
najmK f (Najm p Thru) a = taraK f p a
najmK f (Najm p (Done g)) a = g <$ taraK_ f p a
najmK f (Najm p (Await g)) a = g <$> taraK f p a
{-# INLINE najmK #-}

taraP_ :: (ArrowChoice q, ArrowApply q) => p :-> q -> Tara p a b -> q a ()
taraP_ _ Tid = arr (const ())
taraP_ f (Tlf p) = f p >>> arr (const ())
taraP_ f (Tsel (Najm p _) (Najm q _)) = taraP_ f p ||| taraP_ f q
taraP_ f (Tqes p q) = taraP_ f p &&& taraP_ f q >>> arr snd
taraP_ f (Tzip p q) = taraP_ f p &&& taraP_ f q >>> arr snd
taraP_ f (Tseq p q) = taraP_ f p &&& taraP_ f q >>> arr snd
taraP_ f (Tfst p q) = taraP_ f p *** taraP_ f q >>> arr snd
taraP_ f (Tprd p q) = taraP_ f p *** taraP_ f q >>> arr snd
taraP_ f (Tsnd p q) = taraP_ f p *** taraP_ f q >>> arr snd
taraP_ f (Tcmp p _ Tid) = taraP_ f p
taraP_ f (Tcmp p (Done a) q) = taraP_ f p &&& (arr (const a) >>> taraP_ f q) >>> arr snd
taraP_ f (Tcmp p Thru q) = taraP f p >>> taraP_ f q
taraP_ f (Tcmp p (Await g) q) = taraP f p >>> arr g >>> taraP_ f q
taraP_ f (Tbnd p (Done (Najm q _))) = taraP_ f p &&& taraP_ f q >>> arr snd
taraP_ f (Tbnd p k) = taraP f p &&& id >>> arr (\(z, a) -> case awaitAt k z of Najm q _ -> (taraP_ f q, a)) >>> app
{-# INLINEABLE taraP_ #-}

taraP :: (ArrowChoice q, ArrowApply q) => p :-> q -> Tara p :-> q
taraP _ Tid = id
taraP f (Tlf p) = f p
taraP f (Tsel p q) = najmP f p ||| najmP f q
taraP f (Tqes p q) = taraP f p &&& taraP_ f q >>> arr fst
taraP f (Tzip p q) = taraP f p &&& taraP f q
taraP f (Tseq p q) = taraP_ f p &&& taraP f q >>> arr snd
taraP f (Tfst p q) = taraP f p *** taraP_ f q >>> arr fst
taraP f (Tprd p q) = taraP f p *** taraP f q
taraP f (Tsnd p q) = taraP_ f p *** taraP f q >>> arr snd
taraP f (Tcmp p (Done a) q) = taraP_ f p &&& (arr (const a) >>> taraP f q) >>> arr snd
taraP f (Tcmp p Thru q) = taraP f p >>> taraP f q
taraP f (Tcmp p (Await g) q) = taraP f p >>> arr g >>> taraP f q
taraP f (Tbnd p (Done n)) = taraP_ f p &&& najmP f n >>> arr snd
taraP f (Tbnd p k) = taraP f p &&& id >>> arr (\(z, a) -> (najmP f (awaitAt k z), a)) >>> app
{-# INLINEABLE taraP #-}

-- | Use arrow application to run a continuation selected by an intermediate result.
najmP :: (ArrowChoice q, ArrowApply q) => p :-> q -> Najm p :-> q
najmP f (Najm p Thru) = taraP f p
najmP f (Najm p (Done a)) = taraP_ f p >>> arr (const a)
najmP f (Najm p (Await g)) = taraP f p >>> arr g
{-# INLINE najmP #-}

selectF :: (Choice q, Monad (q (Either a b))) => q a x -> q b x -> q (Either a b) x
selectF p q = left' p >>= either pure (\b -> lmap (const b) q)
{-# INLINE selectF #-}

taraF_ :: (Choice q, forall e. MonadReader e (q e)) => p :-> q -> Tara p a b -> q a ()
taraF_ _ Tid = pure ()
taraF_ f (Tlf p) = void (f p)
taraF_ f (Tsel (Najm p _) (Najm q _)) = selectF (taraF_ f p) (taraF_ f q)
taraF_ f (Tqes p q) = taraF_ f p *> taraF_ f q
taraF_ f (Tzip p q) = taraF_ f p *> taraF_ f q
taraF_ f (Tseq p q) = taraF_ f p *> taraF_ f q
taraF_ f (Tfst p q) = lmap fst (taraF_ f p) *> lmap snd (taraF_ f q)
taraF_ f (Tprd p q) = lmap fst (taraF_ f p) *> lmap snd (taraF_ f q)
taraF_ f (Tsnd p q) = lmap fst (taraF_ f p) *> lmap snd (taraF_ f q)
taraF_ f (Tcmp p _ Tid) = taraF_ f p
taraF_ f (Tcmp p (Done a) q) = taraF_ f p *> lmap (const a) (taraF_ f q)
taraF_ f (Tcmp p k q) = taraF f p >>= \z -> lmap (const (awaitAt k z)) (taraF_ f q)
taraF_ f (Tbnd p (Done (Najm q _))) = taraF_ f p *> taraF_ f q
taraF_ f (Tbnd p k) = taraF f p >>= \z -> case awaitAt k z of Najm q _ -> taraF_ f q
{-# INLINEABLE taraF_ #-}

taraF :: (Choice q, forall e. MonadReader e (q e)) => p :-> q -> Tara p :-> q
taraF _ Tid = ask
taraF f (Tlf p) = f p
taraF f (Tsel p q) = selectF (najmF f p) (najmF f q)
taraF f (Tqes p q) = taraF f p <* taraF_ f q
taraF f (Tzip p q) = liftA2 (,) (taraF f p) (taraF f q)
taraF f (Tseq p q) = taraF_ f p *> taraF f q
taraF f (Tfst p q) = lmap fst (taraF f p) <* lmap snd (taraF_ f q)
taraF f (Tprd p q) = liftA2 (,) (lmap fst (taraF f p)) (lmap snd (taraF f q))
taraF f (Tsnd p q) = lmap fst (taraF_ f p) *> lmap snd (taraF f q)
taraF f (Tcmp p (Done a) q) = taraF_ f p *> lmap (const a) (taraF f q)
taraF f (Tcmp p k q) = taraF f p >>= \z -> lmap (const (awaitAt k z)) (taraF f q)
taraF f (Tbnd p (Done q)) = taraF_ f p *> najmF f q
taraF f (Tbnd p k) = taraF f p >>= najmF f . awaitAt k
{-# INLINEABLE taraF #-}

-- | Use the target's reader bind to run a dependent continuation with the same environment.
najmF :: (Choice q, forall e. MonadReader e (q e)) => p :-> q -> Najm p :-> q
najmF f (Najm p Thru) = taraF f p
najmF f (Najm p (Done a)) = a <$ taraF_ f p
najmF f (Najm p (Await g)) = g <$> taraF f p
{-# INLINE najmF #-}

mapT :: (p :-> Tara q) -> Tara p :-> Tara q
mapT _ Tid = Tid
mapT f (Tlf p) = f p
mapT f (Tsel p q) = Tsel (mapN f p) (mapN f q)
mapT f (Tqes p q) = Tqes (mapT f p) (mapT f q)
mapT f (Tzip p q) = Tzip (mapT f p) (mapT f q)
mapT f (Tseq p q) = Tseq (mapT f p) (mapT f q)
mapT f (Tfst p q) = Tfst (mapT f p) (mapT f q)
mapT f (Tprd p q) = Tprd (mapT f p) (mapT f q)
mapT f (Tsnd p q) = Tsnd (mapT f p) (mapT f q)
mapT f (Tbnd p k) = Tbnd (mapT f p) (mapN f <$> k)
mapT f (Tcmp p k q) = Tcmp (mapT f p) k (mapT f q)
{-# INLINEABLE mapT #-}

mapN :: (p :-> Tara q) -> Najm p :-> Najm q
mapN f (Najm p k) = Najm (mapT f p) k
{-# INLINE mapN #-}

-- | Translate instructions while preserving the surrounding composition.
hoistN :: p :-> q -> Najm p :-> Najm q
hoistN f = mapN (Tlf . f)
{-# INLINE hoistN #-}

-- | Use this to expand derived instructions into programs built from primitives.
substN :: (p :-> Najm q) -> Najm p :-> Najm q
substN f = mapN $ bind Tid . Done . f
{-# INLINE substN #-}

instance ProfunctorFunctor Najm where
  promap = hoistN
  {-# INLINE promap #-}

instance ProfunctorMonad Najm where
  proreturn = ins
  {-# INLINE proreturn #-}
  projoin = substN id
  {-# INLINE projoin #-}
