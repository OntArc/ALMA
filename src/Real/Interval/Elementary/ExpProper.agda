------------------------------------------------------------------------
-- The total exponential as a setoid endomorphism
--
-- 全域指数作为 setoid 自同态
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.ExpProper where

open import Relation.Binary.Morphism.Bundles using (SetoidHomomorphism)

open import Real.Interval.Equiv using (RealSetoid)
open import Real.Interval.Elementary.ExpTCong using (expT-cong)
open import Real.Interval.Elementary.ExpTotal using (expT)

------------------------------------------------------------------------
-- The exponential respects real equality
--
-- 指数尊重实数相等

-- The total exponential, packaged with its compatibility proof as a
-- standard setoid homomorphism. The function alone is not a morphism of
-- the real setoid.
--
-- 全域指数连同相容性证明打包为标准 setoid 同态。
-- 单独的函数不是实数 setoid 的态射。
expOp : SetoidHomomorphism RealSetoid RealSetoid
expOp = record
  { ⟦_⟧ = expT
  ; isRelHomomorphism = record { cong = λ {x} {y} → expT-cong x y }
  }
