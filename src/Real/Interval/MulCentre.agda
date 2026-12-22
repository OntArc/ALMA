------------------------------------------------------------------------
-- Centres do not respect multiplication
--
-- 中心不保乘法
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.MulCentre where

open import Data.Integer using (ℤ)
open import Data.Integer.Properties using (+-injective)
open import Data.Nat using (ℕ; z≤n; s≤s; _<_)
open import Data.Nat.Properties using (<⇒≢)
open import Data.Rational using (ℚ; 1ℚ; _*_)
open import Data.Rational.Base using (toℚᵘ)
open import Data.Rational.Unnormalised using (module ℚᵘ)
open import Data.Rational.Properties using (*-identityˡ)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; sym; trans)

open import Real.Interval using (RealI; dyadic)
open import Real.IntervalEquiv using (centre)
open import Real.Interval.Embed using (centre-embedℚ)
open import Real.Interval.Mul using (_*ℝ_)

------------------------------------------------------------------------
-- The numerator of a canonical rational
--
-- 规范有理数的分子

-- The integer numerator of a rational in canonical form.
--
-- 有理数在规范形式下的整数分子。
num : ℚ → ℤ
num q = ℚᵘ.numerator (toℚᵘ q)

-- One is strictly below five.
--
-- 一严格小于五。
one<five : 1 < 5
one<five = s≤s (s≤s z≤n)

-- The unit product at depth zero is not one.
--
-- 深度零处的单位乘积不是一。
unit-product-not-one : ¬ (centre (dyadic 1ℚ 0 *ℝ dyadic 1ℚ 0) 0 ≡ 1ℚ)
unit-product-not-one e = <⇒≢ one<five (sym (+-injective (cong num e)))

-- The two unit centres multiply to one.
--
-- 两个单位中心之积为一。
unit-centre-prod : centre (dyadic 1ℚ 0) 0 * centre (dyadic 1ℚ 0) 0 ≡ 1ℚ
unit-centre-prod =
  trans (cong₂ _*_ (centre-embedℚ 1ℚ 0) (centre-embedℚ 1ℚ 0))
        (*-identityˡ 1ℚ)

-- The centres are not a monoid homomorphism for interval multiplication.
--
-- 中心对区间乘法不是幺半群同态。
centre-not-mul : ¬ (∀ (x y : RealI) (n : ℕ)
  → centre (x *ℝ y) n ≡ centre x n * centre y n)
centre-not-mul h =
  unit-product-not-one (trans (h (dyadic 1ℚ 0) (dyadic 1ℚ 0) 0) unit-centre-prod)
