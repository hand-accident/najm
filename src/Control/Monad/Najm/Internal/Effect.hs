{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE QuantifiedConstraints #-}

module Control.Monad.Najm.Internal.Effect
  ( Kesan (..),
    insX,
    najmKesan,
    kesanNajm,
    hoistKesan,
    kesanK,
    kesanP,
    kesanF,
    Asar (..),
    insA,
    najmAsar,
    asarNajm,
    kesanAsar,
    asarKesan,
    hoistAsar,
    asarK,
    asarP,
    asarF,
  )
where

import Control.Applicative (Applicative (..))
import Control.Arrow
import Control.Category
import Control.Monad
import Control.Monad.Najm.Internal.Await
import Control.Monad.Najm.Internal.Najm
import Control.Monad.Najm.Internal.Util
import Control.Monad.Reader
import Data.Functor.Contravariant
import Data.Profunctor
import Prelude hiding (Applicative (..), id, (.))

-- | Combining effects with @(<>)@ runs them from left to right with the same input.
data Kesan p a where Kesan :: Tara p a x %1 -> Kesan p a

instance Semigroup (Kesan p a) where
  Kesan Tid <> Kesan q = Kesan q
  Kesan p <> Kesan Tid = Kesan p
  Kesan p <> Kesan q = Kesan $ Tseq p q
  {-# INLINE (<>) #-}

instance Monoid (Kesan p a) where
  mempty = Kesan Tid
  {-# INLINE mempty #-}

instance Contravariant (Kesan p) where
  contramap f (Kesan p) = Kesan $ Tcmp Tid (Await f) p
  {-# INLINE contramap #-}
  a >$ Kesan p = Kesan $ unlocalT a p
  {-# INLINE (>$) #-}

insX :: p a x -> Kesan p a
insX p = Kesan (Tlf p)
{-# INLINE insX #-}

-- | Intermediate results can still determine which instructions run.
najmKesan :: Najm p a b %1 -> Kesan p a
najmKesan (Najm p _) = Kesan p
{-# INLINE najmKesan #-}

kesanNajm :: Kesan p a -> Najm p a ()
kesanNajm (Kesan p) = Najm p $ pure ()
{-# INLINE kesanNajm #-}

hoistKesan :: p :-> q -> Kesan p ~> Kesan q
hoistKesan f (Kesan p) = Kesan $ mapT (Tlf . f) p
{-# INLINE hoistKesan #-}

kesanK :: (Monad m) => p :-$> m -> Kesan p a %1 -> a -> m ()
kesanK f (Kesan p) a = taraK_ f p a
{-# INLINE kesanK #-}

kesanP :: (ArrowChoice q, ArrowApply q) => p :-> q -> Kesan p a -> q a ()
kesanP f (Kesan p) = taraP_ f p
{-# INLINE kesanP #-}

kesanF :: (Choice q, (forall e. MonadReader e (q e))) => p :-> q -> Kesan p a -> q a ()
kesanF f (Kesan p) = taraF_ f p
{-# INLINE kesanF #-}

-- | Inherits left-to-right sequencing under @(<>)@ from 'Kesan'.
newtype Asar p = Asar (Kesan p ())
  deriving (Semigroup, Monoid) via (Kesan p ())

insA :: p () x -> Asar p
insA p = Asar $ insX p
{-# INLINE insA #-}

najmAsar :: Najm p () a %1 -> Asar p
najmAsar p = Asar (najmKesan p)
{-# INLINE najmAsar #-}

asarNajm :: Asar p -> Najm p () ()
asarNajm (Asar p) = kesanNajm p
{-# INLINE asarNajm #-}

kesanAsar :: Kesan p () %1 -> Asar p
kesanAsar = Asar
{-# INLINE kesanAsar #-}

asarKesan :: Asar p %1 -> Kesan p ()
asarKesan (Asar p) = p
{-# INLINE asarKesan #-}

hoistAsar :: p :-> q -> Asar p -> Asar q
hoistAsar f (Asar p) = Asar $ hoistKesan f p
{-# INLINE hoistAsar #-}

asarK :: (Monad m) => p :-$> m -> Asar p %1 -> m ()
asarK f (Asar p) = kesanK f p ()
{-# INLINE asarK #-}

asarP :: (ArrowChoice q, ArrowApply q) => p :-> q -> Asar p -> q () ()
asarP f (Asar p) = kesanP f p
{-# INLINE asarP #-}

asarF :: (Choice q, (forall e. MonadReader e (q e))) => p :-> q -> Asar p -> q () ()
asarF f (Asar p) = kesanF f p
{-# INLINE asarF #-}
