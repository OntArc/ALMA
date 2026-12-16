------------------------------------------------------------------------
-- Invariance of the uniform bound under negation
--
-- 一致界在取负下的不变性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.BoundNeg where

open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; ∣_∣)
open import Data.Rational.Base using () renaming (-_ to negQ)
open import Data.Rational.Properties using (∣-p∣≡∣p∣; +-comm; +-identityˡ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)

open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (negℝ)
open import Real.Interval.Bounded using (bound)

------------------------------------------------------------------------
-- Root endpoints of the negated tree
--
-- 取负树的根端点

-- The lower endpoint of the negated tree is the negated upper endpoint, by
-- the definition of the negation on interval trees.
--
-- 取负树的下端点即原树上端点的取负，由区间树上取负的定义直接给出。
l-neg-root : (x : RealI) → RealI.l (negℝ x) ≡ negQ (RealI.u x)
l-neg-root x = refl

-- The upper endpoint of the negated tree is the negated lower endpoint.
--
-- 取负树的上端点即原树下端点的取负。
u-neg-root : (x : RealI) → RealI.u (negℝ x) ≡ negQ (RealI.l x)
u-neg-root x = refl

------------------------------------------------------------------------
-- The bound is even
--
-- 界是偶的

-- The uniform bound of the negated tree equals the bound of the original:
-- both endpoints change sign, the two absolute values are exchanged, and
-- the sum is reordered.
--
-- 取负树的一致界等于原树的界：两个端点各变号，两个绝对值互换，和再换序。
bound-neg : (x : RealI) → bound (negℝ x) ≡ bound x
bound-neg x =
  cong (λ p → p + 1ℚ)
    (trans (cong₂ _+_ (∣-p∣≡∣p∣ (RealI.u x)) (∣-p∣≡∣p∣ (RealI.l x)))
           (+-comm (∣ RealI.u x ∣) (∣ RealI.l x ∣)))
