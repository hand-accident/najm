{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE GADTs #-}

module Control.Monad.Najm.Internal.Await
  ( Await (..),
    awaitAt,
    finish,
    Await2 (..),
    mkAwait2,
    waited,
  )
where

import Control.Applicative (Applicative (..))
import Control.Arrow
import Control.Category
import Control.Monad
import Data.Coerce
import Data.Profunctor
import Data.Profunctor.Unsafe
import Data.Type.Equality
import Prelude hiding (Applicative (..), id, (.))

data Await x y where
  Thru :: Await x x
  Done :: y -> Await x y
  Await :: (x -> y) -> Await x y

deriving via (WrappedArrow Await) instance Strong Await

deriving via (WrappedArrow Await) instance Choice Await

deriving via (WrappedArrow Await) instance Costrong Await

instance Functor (Await x) where
  fmap f Thru = Await f
  fmap f (Done a) = Done (f a)
  fmap f (Await g) = Await (f . g)
  {-# INLINE fmap #-}
  a <$ _ = Done a
  {-# INLINE (<$) #-}

awaitAt :: Await a b -> a -> b
awaitAt Thru a = a
awaitAt (Done b) _ = b
awaitAt (Await g) a = g a
{-# INLINE awaitAt #-}

finish :: ((x ~ y) => r) -> (y -> r) -> ((x -> y) -> r) -> Await x y -> r
finish f _ _ Thru = gcastWith Refl f
finish _ g _ (Done y) = g y
finish _ _ h (Await k) = h k
{-# INLINE finish #-}

waited :: Await () r -> r
waited = finish () id ($ ())
{-# INLINE waited #-}

instance Applicative (Await x) where
  pure = Done
  {-# INLINE pure #-}
  Done f <*> a = f <$> a
  f <*> Done a = ($ a) <$> f
  f <*> a = Await (awaitAt f <*> awaitAt a)
  {-# INLINE (<*>) #-}
  _ *> m = m
  {-# INLINE (*>) #-}
  m <* _ = m
  {-# INLINE (<*) #-}

instance Monad (Await x) where
  Done a >>= k = k a
  Thru >>= k = Await $ join $ awaitAt . k
  Await a >>= k = Await $ join $ awaitAt . k . a
  {-# INLINE (>>=) #-}

instance Profunctor Await where
  dimap f g Thru = Await $ g . f
  dimap _ g (Done a) = Done $ g a
  dimap f g (Await a) = Await $ g . a . f
  {-# INLINE dimap #-}
  lmap f Thru = Await f
  lmap _ (Done a) = Done a
  lmap f (Await a) = Await $ a . f
  {-# INLINE lmap #-}
  rmap = fmap
  {-# INLINE rmap #-}
  _ #. Thru = Await coerce
  _ #. Done b = Done $ coerce b
  r #. Await b = Await $ r #. b
  {-# INLINE (#.) #-}
  Thru .# _ = Await coerce
  Done a .# _ = Done a
  Await a .# r = Await $ a .# r
  {-# INLINE (.#) #-}

instance Category Await where
  id = Thru
  {-# INLINE id #-}
  Thru . n = n
  Done m . _ = Done m
  m . Thru = m
  Await m . Done n = Done $ m n
  Await m . Await n = Await $ m . n
  {-# INLINE (.) #-}

instance Arrow Await where
  arr = Await
  {-# INLINE arr #-}
  Thru &&& Thru = Await $ join (,)
  Thru &&& Done b = Await (,b)
  Thru &&& Await b = Await $ (,) <*> b
  Done a &&& Thru = Await (a,)
  Done a &&& Done b = Done (a, b)
  Done a &&& Await b = Await $ (a,) . b
  Await a &&& Thru = Await $ join $ (,) . a
  Await a &&& Done b = Await $ (,b) . a
  Await a &&& Await b = Await $ a &&& b
  {-# INLINE (&&&) #-}
  Done a *** Done b = Done (a, b)
  Done a *** Await b = Await $ (a,) . b . snd
  Await a *** Done b = Await $ (,b) . a . fst
  Thru *** Thru = Thru
  Thru *** Done b = Await $ (,b) . fst
  Thru *** Await b = Await $ second b
  Done a *** Thru = Await $ (a,) . snd
  Await a *** Thru = Await $ first a
  Await a *** Await b = Await $ a *** b
  {-# INLINE (***) #-}
  first Thru = Thru
  first (Done a) = Await $ (a,) . snd
  first (Await a) = Await $ first a
  {-# INLINE first #-}
  second Thru = Thru
  second (Done b) = Await $ (,b) . fst
  second (Await b) = Await $ second b
  {-# INLINE second #-}

instance ArrowChoice Await where
  Thru +++ Thru = Thru
  Thru +++ Done b = Await $ right $ const b
  Thru +++ Await b = Await $ right b
  Done a +++ Thru = Await $ left $ const a
  Await a +++ Thru = Await $ left a
  a +++ b = Await $ awaitAt a +++ awaitAt b
  {-# INLINE (+++) #-}
  a ||| b = Await $ awaitAt a ||| awaitAt b
  {-# INLINE (|||) #-}
  left Thru = Thru
  left (Done a) = Await $ left $ const a
  left (Await a) = Await $ left a
  {-# INLINE left #-}
  right Thru = Thru
  right (Done a) = Await $ right $ const a
  right (Await a) = Await $ right a
  {-# INLINE right #-}

instance ArrowLoop Await where
  loop Thru = Thru
  loop (Done ~(c, _)) = Done c
  loop (Await f) = Await $ loop f
  {-# INLINE loop #-}

instance ArrowApply Await where
  app = Await $ uncurry awaitAt
  {-# INLINE app #-}

instance Closed Await where
  closed = finish Thru (Done . const) (Await . (.))
  {-# INLINE closed #-}

data Await2 a b c where
  NoAwait :: c -> Await2 a b c
  ThruL :: Await2 a b a
  ThruR :: Await2 a b b
  AwaitL :: (a -> c) -> Await2 a b c
  AwaitR :: (b -> c) -> Await2 a b c
  AwaitLR :: (a -> b -> c) -> Await2 a b c

mkAwait2 :: Await2 a b c -> Await s a -> Await t b -> Await2 s t c
mkAwait2 (NoAwait c) _ _ = NoAwait c
mkAwait2 ThruL g _ = finish ThruL NoAwait AwaitL g
mkAwait2 ThruR _ h = finish ThruR NoAwait AwaitR h
mkAwait2 (AwaitL f) g _ = finish (AwaitL f) (NoAwait . f) (AwaitL . (f .)) g
mkAwait2 (AwaitR f) _ h = finish (AwaitR f) (NoAwait . f) (AwaitR . (f .)) h
mkAwait2 (AwaitLR f) (Done g) (Done h) = NoAwait $ f g h
mkAwait2 (AwaitLR f) (Done g) h = AwaitR $ f g . awaitAt h
mkAwait2 (AwaitLR f) g (Done h) = AwaitL $ flip (f . awaitAt g) h
mkAwait2 (AwaitLR f) g h = AwaitLR $ (. awaitAt h) . f . awaitAt g
{-# INLINE mkAwait2 #-}
