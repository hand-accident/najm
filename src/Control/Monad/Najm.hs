{-# LANGUAGE ExplicitNamespaces #-}

-- | Build an operational program once and give its instructions meaning
-- when folding it.
module Control.Monad.Najm
  ( -- * Building programs
    -- $programs
    Najm,
    ins,

    -- * Interpreting programs
    najmK,
    najmP,
    najmF,

    -- * Rewriting instructions
    -- $rewriting
    hoistN,
    substN,

    -- * Programs without input
    Kerja,
    insKj,
    hoistKerja,
    najmKerja,
    kerjaK,

    -- * Programs whose results are discarded
    Kesan,
    insX,
    najmKesan,
    kesanNajm,
    hoistKesan,
    kesanK,
    kesanP,
    kesanF,

    -- * Programs with no input and discarded results
    Asar,
    insA,
    kesanAsar,
    asarKesan,
    najmAsar,
    asarNajm,
    hoistAsar,
    asarK,
    asarP,
    asarF,

    -- * Interpreter types
    type (:->),
    type (~>),
    type (:-$>),
  )
where

import Control.Monad.Najm.Internal.Effect
import Control.Monad.Najm.Internal.Monad
import Control.Monad.Najm.Internal.Najm
import Control.Monad.Najm.Internal.Util
import Data.Profunctor

-- $programs
-- Arrow composition passes one program's
-- output as the next program's input. At a fixed input type @e@, the
-- @MonadReader e@ instance shares an environment across a @do@ block.
-- Binding a result lets you use it to choose or construct the next program,
-- which still receives the shared environment.
--
-- @
-- pipeline :: p a b -> p b c -> Najm p a c
-- pipeline readValue consume = ins readValue >>> ins consume
--
-- shared :: p e b -> (b -> p e c) -> Najm p e c
-- shared readValue consume = do
--   value <- ins readValue
--   ins (consume value)
-- @

-- $rewriting
-- @
-- hoistN rename = substN (ins . rename)
-- @
