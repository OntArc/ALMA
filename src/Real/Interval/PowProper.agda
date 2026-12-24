------------------------------------------------------------------------
-- Natural powers as setoid endomorphisms
--
-- 自然数幂作为 setoid 自同态
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.PowProper where

open import Data.Nat using (ℕ)
open import Relation.Binary.Morphism.Bundles using (SetoidHomomorphism)

open import Real.Interval.Equiv using (RealSetoid)
open import Real.Interval.Pow using (_^ℝ_; ^ℝ-cong)

------------------------------------------------------------------------
-- Powers respect real equality
--
-- 幂尊重实数相等

-- For each exponent, the power map is packaged with its compatibility
-- proof as a standard setoid homomorphism. The bare power map is not a
-- morphism of the real setoid.
--
-- 每个指数上的幂映射连同相容性证明打包为标准 setoid 同态。
-- 裸幂映射不是实数 setoid 的态射。
powOp : ℕ → SetoidHomomorphism RealSetoid RealSetoid
powOp n = record
  { ⟦_⟧ = λ x → x ^ℝ n
  ; isRelHomomorphism = record
      { cong = λ {x} {y} x≈y → ^ℝ-cong {x} {y} x≈y n }
      }
