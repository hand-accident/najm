{-# LANGUAGE ExplicitNamespaces #-}

module Control.Monad.Najm.Internal.Util
  ( type (:-$>),
    type (~>),
  )
where

infixr 0 ~>, :-$>

type p :-$> m = forall x y. p x y -> x -> m y

type (~>) n m = forall x. n x -> m x
