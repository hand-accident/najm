# Najm

`Najm p a b` is an operational counterpart to `Kleisli m a b` or `Star m a b`. It describes a program from `a` to `b` using instructions `p x y`, whose interpretation is supplied when the program is folded.

For any `p`, `Najm p e` is a `MonadReader e` (and a `Functor`, `Applicative`, and `Monad`). `Najm p` is a `Category`, `Arrow`, `ArrowChoice`, `ArrowApply`, `Profunctor`, `Strong`, `Choice`, and `Traversing`.

## Usage

Lift individual instructions with `ins` and compose them using the instances above.

Fold them with these combinators:

| Fold    | Instruction interpreter                          | Target constraint                         |
| ------- | ------------------------------------------------ | ----------------------------------------- |
| `najmK` | `p :-$> m`, i.e. `forall x y. p x y -> x -> m y` | `Monad m`                                 |
| `najmP` | `p :-> q`, i.e. `forall x y. p x y -> q x y`     | `ArrowChoice q, ArrowApply q`             |
| `najmF` | `p :-> q`                                        | `Choice q, forall e. MonadReader e (q e)` |

Use `hoistN` to translate instructions and `substN` to replace each instruction with a program.

### Example

In this example, `Order env a` uses its first index for the environment and its second for the result. Instruction constructors carry their operands. `DefaultPrice` requires a price in the environment through `Has`, while `Audit` requires a `Show` instance for its operand.

In `checkout`, the input map routes the shop environment or a validation error to the appropriate branch. The output map renders errors from either branch.

The successful branch receives the same shop environment as `checkout`. Intermediate values become operands of subsequent instructions, including the result passed to `Audit` after either branch. The `RWST` interpreter has its own reader environment for the log prefix.

```haskell
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE MultiParamTypeClasses #-}

import Control.Arrow (arr, (>>>), (|||), left)
import Control.Monad (when)
import Control.Monad.Najm
import Control.Monad.RWS.CPS
import Data.Foldable (for_)
import Data.Profunctor (dimap)

main :: IO ()
main = do
  let run q o = runRWST (najmK interpret (checkout q o) $ Shop $ UnitPrice 10) "checkout: " 100
  run 3 Nothing >>= print
  run 0 Nothing >>= print
  run 3 (Just 40) >>= print
-- (Right 70,70,["checkout: Right 70"])
-- (Left "quantity must be positive",100,["checkout: Left \"quantity must be positive\""])
-- (Left "insufficient balance",100,["checkout: Left \"insufficient balance\""])

class Has field env where
  obtain :: env -> field

newtype UnitPrice = UnitPrice { cents :: Integer }

data Shop = Shop UnitPrice

instance Has UnitPrice Shop where
  obtain (Shop price) = price

data OrderError = InvalidQuantity | NegativePrice | InsufficientBalance

orderErrorMessage :: OrderError -> String
orderErrorMessage InvalidQuantity = "quantity must be positive"
orderErrorMessage NegativePrice = "price must be nonnegative"
orderErrorMessage InsufficientBalance = "insufficient balance"

data Order env a where
  DefaultPrice :: Has UnitPrice env => Order env UnitPrice
  WithDefault :: a -> Maybe a -> Order env a
  Debit :: Integer -> Integer -> Order env (Either OrderError Integer)
  Audit :: Show a => a -> Order env ()

checkout :: Has UnitPrice env => Integer -> Maybe Integer -> Najm Order env (Either String Integer)
checkout quantity override = do
  result <- dimap (<$ validate) (left orderErrorMessage) (arr Left ||| charge)
  ins $ Audit result
  pure result
  where
    validate = do 
      when (quantity <= 0) $ Left InvalidQuantity
      for_ ((< 0) <$> override) $ flip when $ Left NegativePrice

    charge = do
      price <- ins DefaultPrice >>> arr cents
      unitPrice <- ins $ WithDefault price override
      ins $ Debit quantity unitPrice

interpret :: Order :-$> RWST String [String] Integer IO
interpret DefaultPrice env = pure $ obtain env
interpret (WithDefault fallback override) _ = pure $ maybe fallback id override
interpret (Audit value) _ = asks (<> show value) >>= tell . pure
interpret (Debit quantity price) _ = do
  balance <- get
  let cost = quantity * price
  if cost > balance
    then pure $ Left InsufficientBalance
    else do
      let remaining = balance - cost
      put remaining
      pure $ pure remaining
```

## Restricted forms

| Type        | Input and result       | Lift                         | Folds                        |
| ----------- | ---------------------- | ---------------------------- | ---------------------------- |
| `Kerja m b` | Unit input, result `b` | `insKj :: m b -> Kerja m b`  | `kerjaK`                     |
| `Kesan p a` | Input `a`, unit result | `insX :: p a x -> Kesan p a` | `kesanK`, `kesanP`, `kesanF` |
| `Asar p`    | Unit input and result  | `insA :: p () x -> Asar p`   | `asarK`, `asarP`, `asarF`    |

`Kerja m` is a freer(operational) monad over unary instructions `m`.
`najmKerja` translates a `Najm p () b` into a `Kerja m b` given a Kleisli interpreter for `p`.

`Kesan p` is contravariant in the input, and `Kesan p a` is a monoid under sequencing.

`Asar p` is the unit-input case.

`najmKesan` and `najmAsar` discard a program's result, while `kesanNajm` and `asarNajm` embed the restricted forms as programs returning unit.
