------------------------------------------------------------------------
-- Setoid operations on real intervals
--
-- 实数区间上的 setoid 运算
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Proper where

open import Relation.Binary.Morphism.Bundles using (SetoidHomomorphism)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (_+ℝ_; negℝ)
open import Real.Interval.Equiv using (RealSetoid; _≈ℝ_)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using (≈-neg; +ℝ-cong)

------------------------------------------------------------------------
-- Setoid operations
--
-- setoid 运算

-- A binary operation on the real setoid, with compatibility in both
-- arguments.
--
-- 实数 setoid 上的二元运算，在两个参数上都相容。
record SetoidBinOp : Set₁ where
  field
    map  : RealI → RealI → RealI
    cong : ∀ {x x' y y'} → x ≈ℝ x' → y ≈ℝ y' →
           map x y ≈ℝ map x' y'

-- A partial endomorphism of the real setoid: a domain predicate, a
-- function defined on that domain, and a proof that it respects _≈ℝ_.
--
-- 实数 setoid 的部分自同态：定义域谓词、定义域上的函数，以及它尊重
-- _≈ℝ_ 的证明。
record SetoidPartialEndo : Set₁ where
  field
    dom  : RealI → Set
    map  : (x : RealI) → dom x → RealI
    cong : ∀ {x y} (dx : dom x) (dy : dom y) →
           x ≈ℝ y → map x dx ≈ℝ map y dy

-- Negation is a setoid homomorphism.
--
-- 取负是 setoid 同态。
negOp : SetoidHomomorphism RealSetoid RealSetoid
negOp = record
  { ⟦_⟧ = negℝ
  ; isRelHomomorphism = record { cong = ≈-neg }
  }

-- Addition is a setoid binary operation.
--
-- 加法是 setoid 二元运算。
addOp : SetoidBinOp
addOp = record { map = _+ℝ_ ; cong = +ℝ-cong }

-- Multiplication is a setoid binary operation.
--
-- 乘法是 setoid 二元运算。
mulOp : SetoidBinOp
mulOp = record { map = _*ℝ_ ; cong = *ℝ-cong }
