------------------------------------------------------------------------
-- The interval absolute value as a setoid endomorphism
--
-- 区间绝对值作为 setoid 自同态
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.AbsProper where

open import Relation.Binary.Morphism.Bundles using (SetoidHomomorphism)

open import Real.Interval.Abs using (∣_∣ℝ)
open import Real.Interval.AbsCong using (abs-cong)
open import Real.Interval.Equiv using (RealSetoid)

------------------------------------------------------------------------
-- The absolute value respects real equality
--
-- 绝对值尊重实数相等

-- The interval absolute value, packaged with its compatibility proof as
-- a standard setoid homomorphism. The function alone is not a morphism
-- of the real setoid.
--
-- 区间绝对值连同相容性证明打包为标准 setoid 同态。
-- 单独的函数不是实数 setoid 的态射。
absOp : SetoidHomomorphism RealSetoid RealSetoid
absOp = record
  { ⟦_⟧ = ∣_∣ℝ
  ; isRelHomomorphism = record { cong = λ {x} {y} → abs-cong x y }
  }
