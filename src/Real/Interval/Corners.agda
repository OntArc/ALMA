------------------------------------------------------------------------
-- Corners of a product interval with four rational factors
--
-- 四角乘积区间的端点
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Corners where

open import Data.Rational using (ℚ; 0ℚ; _≤_; _⊓_; _⊔_; _*_)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; p≤q⇒p⊓q≡p; p≤q⇒p⊔q≡q)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong₂)

open import Real.Interval.Kit using (*-mono-≤-nonNeg)

------------------------------------------------------------------------
-- The lower corner
--
-- 下角

-- A non-negative factor keeps the lower corner of a product pair on the left.
--
-- 非负因子使乘积对的下角留在左侧。
low-factor : (c a b : ℚ) → 0ℚ ≤ c → 0ℚ ≤ a → a ≤ b →
  ((c * a) ⊓ (c * b)) ≡ c * a
low-factor c a b 0≤c 0≤a a≤b = p≤q⇒p⊓q≡p
  (*-mono-≤-nonNeg {a = c} {a' = c} {b = a} {b' = b} 0≤c (≤-refl {c}) 0≤a a≤b)

-- The two lower-left factors collapse to the lower-left corner.
--
-- 两个左下因子收缩到左下角。
low-pair : (e f a : ℚ) → 0ℚ ≤ e → e ≤ f → 0ℚ ≤ a →
  ((e * a) ⊓ (f * a)) ≡ e * a
low-pair e f a 0≤e e≤f 0≤a = p≤q⇒p⊓q≡p
  (*-mono-≤-nonNeg {a = e} {a' = f} {b = a} {b' = a} 0≤e e≤f 0≤a (≤-refl {a}))

-- The infimum of the four corners is the lower-left one.
--
-- 四角的下确界是左下角。
corners-low : (e f a b : ℚ) → 0ℚ ≤ e → e ≤ f → 0ℚ ≤ a → a ≤ b →
  (((e * a) ⊓ (e * b)) ⊓ ((f * a) ⊓ (f * b))) ≡ e * a
corners-low e f a b 0≤e e≤f 0≤a a≤b =
  trans (cong₂ _⊓_
    (low-factor e a b 0≤e 0≤a a≤b)
    (low-factor f a b (≤-trans 0≤e e≤f) 0≤a a≤b))
    (low-pair e f a 0≤e e≤f 0≤a)

------------------------------------------------------------------------
-- The upper corner
--
-- 上角

-- A non-negative factor keeps the upper corner of a product pair on the right.
--
-- 非负因子使乘积对的上角留在右侧。
high-factor : (c a b : ℚ) → 0ℚ ≤ c → 0ℚ ≤ a → a ≤ b →
  ((c * a) ⊔ (c * b)) ≡ c * b
high-factor c a b 0≤c 0≤a a≤b = p≤q⇒p⊔q≡q
  (*-mono-≤-nonNeg {a = c} {a' = c} {b = a} {b' = b} 0≤c (≤-refl {c}) 0≤a a≤b)

-- The two upper-right factors collapse to the upper-right corner.
--
-- 两个右上因子收缩到右上角。
high-pair : (e f a b : ℚ) → 0ℚ ≤ e → e ≤ f → 0ℚ ≤ a → a ≤ b →
  ((e * b) ⊔ (f * b)) ≡ f * b
high-pair e f a b 0≤e e≤f 0≤a a≤b = p≤q⇒p⊔q≡q
  (*-mono-≤-nonNeg {a = e} {a' = f} {b = b} {b' = b} 0≤e e≤f
    (≤-trans 0≤a a≤b) (≤-refl {b}))

-- The supremum of the four corners is the upper-right one.
--
-- 四角的上确界是右上角。
corners-high : (e f a b : ℚ) → 0ℚ ≤ e → e ≤ f → 0ℚ ≤ a → a ≤ b →
  (((e * a) ⊔ (e * b)) ⊔ ((f * a) ⊔ (f * b))) ≡ f * b
corners-high e f a b 0≤e e≤f 0≤a a≤b =
  trans (cong₂ _⊔_
    (high-factor e a b 0≤e 0≤a a≤b)
    (high-factor f a b (≤-trans 0≤e e≤f) 0≤a a≤b))
    (high-pair e f a b 0≤e e≤f 0≤a a≤b)
