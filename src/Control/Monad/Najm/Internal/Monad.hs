{-# LANGUAGE LinearTypes #-}

module Control.Monad.Najm.Internal.Monad
  ( Gawai (..),
    Kerja (..),
    joinGawai,
    insKj,
    hoistGawai,
    hoistKerja,
    najmKerja,
    gawaiK_,
    gawaiK,
    kerjaK_,
    kerjaK,
  )
where

import Control.Applicative (Applicative (..))
import Control.Category
import Control.Monad
import Control.Monad.Najm.Internal.Await
import Control.Monad.Najm.Internal.Najm
import Control.Monad.Najm.Internal.Util
import Prelude hiding (Applicative (..), id, (.))

data Gawai p a where
  GEmp :: Gawai p ()
  GIns :: p a %1 -> Gawai p a
  GNajm :: (p :-$> m) -> Najm p () a -> Gawai m a
  Gqes :: Gawai p x %1 -> Gawai p y %1 -> Gawai p x
  Gawai :: Gawai p x %1 -> Await x (Kerja p a) %1 -> Gawai p a

data Kerja p a where Kerja :: Gawai p x %1 -> Await x a %1 -> Kerja p a

joinGawai :: Gawai p s -> Gawai p t -> Await2 s t a -> Kerja p a
joinGawai p q (NoAwait f) = Kerja (Gawai p $ Done $ Kerja q $ Done ()) (Done f)
joinGawai p q ThruL = Kerja (Gqes p q) Thru
joinGawai p q ThruR = Kerja (Gawai p $ Done $ Kerja q Thru) Thru
joinGawai p q (AwaitL f) = Kerja (Gqes p q) (Await f)
joinGawai p q (AwaitR f) = Kerja (Gawai p $ Done $ Kerja q id) (Await f)
joinGawai p q (AwaitLR f) = Kerja (Gawai p $ Await $ Kerja q . Await . (,)) (Await $ uncurry f)
{-# INLINE joinGawai #-}

instance Functor (Kerja p) where
  fmap f (Kerja p g) = Kerja p (f <$> g)
  {-# INLINE fmap #-}
  a <$ Kerja p _ = Kerja p $ Done a
  {-# INLINE (<$) #-}

instance Applicative (Kerja p) where
  pure a = Kerja GEmp $ Done a
  {-# INLINE pure #-}
  (<*>) = liftA2 id
  {-# INLINE (<*>) #-}
  Kerja GEmp _ *> p = p
  Kerja p _ *> Kerja GEmp g = Kerja p $ Done $ waited g
  Kerja p f *> Kerja q g = joinGawai p q $ mkAwait2 ThruR f g
  {-# INLINE (*>) #-}
  p <* Kerja GEmp _ = p
  Kerja GEmp f <* Kerja q _ = Kerja q $ Done $ waited f
  Kerja p f <* Kerja q g = joinGawai p q $ mkAwait2 ThruL f g
  {-# INLINE (<*) #-}
  liftA2 f (Kerja GEmp g) (Kerja GEmp h) = pure $ f (waited g) (waited h)
  liftA2 f (Kerja GEmp g) (Kerja q h) = Kerja q $ f (waited g) <$> h
  liftA2 f (Kerja p g) (Kerja GEmp h) = Kerja p $ flip f (waited h) <$> g
  liftA2 f (Kerja p g) (Kerja q h) = joinGawai p q $ mkAwait2 (AwaitLR f) g h
  {-# INLINE liftA2 #-}

instance Monad (Kerja p) where
  Kerja GEmp f >>= k = k $ waited f
  Kerja p (Done f) >>= k = case k f of
    Kerja GEmp g -> Kerja p $ Done $ waited g
    Kerja q g -> Kerja (Gawai p $ Done $ Kerja q id) g
  Kerja p Thru >>= k = Kerja (Gawai p $ Await k) Thru
  Kerja p (Await f) >>= k = Kerja (Gawai p $ Await $ k . f) id
  {-# INLINE (>>=) #-}
  (>>) = (*>)
  {-# INLINE (>>) #-}

insKj :: p ~> Kerja p
insKj p = Kerja (GIns p) id
{-# INLINE insKj #-}

hoistGawai :: m ~> n -> Gawai m ~> Gawai n
hoistGawai _ GEmp = GEmp
hoistGawai f (GIns p) = GIns $ f p
hoistGawai f (GNajm h u) = GNajm (\p x -> f (h p x)) u
hoistGawai f (Gqes p q) = Gqes (hoistGawai f p) (hoistGawai f q)
hoistGawai f (Gawai g x) = Gawai (hoistGawai f g) $ hoistKerja f <$> x
{-# INLINEABLE hoistGawai #-}

hoistKerja :: m ~> n -> Kerja m ~> Kerja n
hoistKerja f (Kerja g x) = Kerja (hoistGawai f g) x
{-# INLINE hoistKerja #-}

-- | Compose the converted program with other 'Kerja' programs before running their effects with 'kerjaK'.
najmKerja :: p :-$> m -> Najm p () ~> Kerja m
najmKerja f u = Kerja (GNajm f u) Thru
{-# INLINE najmKerja #-}

gawaiK_ :: (Monad m) => Gawai m x -> m ()
gawaiK_ GEmp = pure ()
gawaiK_ (GIns p) = void p
gawaiK_ (GNajm h (Najm p _)) = taraK_ h p ()
gawaiK_ (Gqes p q) = gawaiK_ p *> gawaiK_ q
gawaiK_ (Gawai p (Done h)) = gawaiK_ p *> kerjaK_ h
gawaiK_ (Gawai p Thru) = gawaiK p >>= kerjaK_
gawaiK_ (Gawai p (Await h)) = gawaiK p >>= kerjaK_ . h
{-# INLINEABLE gawaiK_ #-}

gawaiK :: (Monad m) => Gawai m ~> m
gawaiK GEmp = pure ()
gawaiK (GIns p) = p
gawaiK (GNajm f u) = najmK f u ()
gawaiK (Gqes p q) = gawaiK p <* gawaiK_ q
gawaiK (Gawai p (Done h)) = gawaiK_ p *> kerjaK h
gawaiK (Gawai p Thru) = gawaiK p >>= kerjaK
gawaiK (Gawai p (Await h)) = gawaiK p >>= kerjaK . h
{-# INLINEABLE gawaiK #-}

kerjaK_ :: (Monad m) => Kerja m x -> m ()
kerjaK_ (Kerja g _) = gawaiK_ g
{-# INLINE kerjaK_ #-}

kerjaK :: (Monad m) => Kerja m ~> m
kerjaK (Kerja g (Done h)) = h <$ gawaiK_ g
kerjaK (Kerja g Thru) = gawaiK g
kerjaK (Kerja g (Await h)) = h <$> gawaiK g
{-# INLINE kerjaK #-}
