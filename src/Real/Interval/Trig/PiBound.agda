------------------------------------------------------------------------
-- Level-zero endpoints of atan one
--
-- atan 1 在第零层的端点
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.PiBound where

open import Data.Nat using (z≤n; s≤s)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _≤_; 1ℚ) renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; +-mono-≤; neg-antimono-≤; +-comm)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂)

open import Base.RationalRing using (neg-0)
open import Real using (half; 2ℚ; embed; embed-mono-≤)
open import Real.CauchyToInterval using (M)
open import Real.IntervalEquiv using (l; u)
open import Real.Interval using (δ)
open import Real.Interval.ContinuityRecipBasic using (u-cauchy→realI)
open import Real.Interval.Embed using (δ0≡half)
open import Real.Interval.Kit using (0≤half; half≤1; 0≤diff)
open import Real.Interval.Pi.Core using (atanPartial; sample; atan1; l-atan)
open import Real.Interval.Reasoning

------------------------------------------------------------------------
-- The measured level-zero endpoints
--
-- 实测的第零层端点

-- The sampled partial sum index at zero is five.
--
-- 第零层的采样部分和下标是五。
M-sample-zero : M sample 0 ≡ 5
M-sample-zero = refl

-- The lower endpoint of atan one at zero.
--
-- atan 1 在第零层的下端点。
atan1-l-zero : l atan1 0 ≡ atanPartial 5 - half
atan1-l-zero =
  trans (l-atan 0)
    (cong₂ (λ p q → p - q) (cong atanPartial M-sample-zero) δ0≡half)

-- The upper endpoint of atan one at zero.
--
-- atan 1 在第零层的上端点。
atan1-u-zero : u atan1 0 ≡ atanPartial 5 + half
atan1-u-zero =
  trans (u-cauchy→realI sample 0)
    (cong₂ (λ p q → p + q) (cong atanPartial M-sample-zero) δ0≡half)

------------------------------------------------------------------------
-- The half-pi window corners
--
-- 半圆周窗口的四角

-- A half is at most two.
--
-- 二分之一不超过二。
half≤two : half ≤ 2ℚ
half≤two = ≤-trans half≤1 (embed-mono-≤ {1} {2} (s≤s z≤n))

-- Two minus a half is non-negative.
--
-- 二减去二分之一非负。
0≤neg-half+2 : 0ℚ ≤ neg half + 2ℚ
0≤neg-half+2 =
  begin≤
    0ℚ
      ≤⟨ 0≤diff half≤two ⟩
    2ℚ - half
      ≈⟨ +-comm 2ℚ (neg half) ⟩
    neg half + 2ℚ
  ≤∎

-- A non-negative rational is at least its own negation.
--
-- 非负的有理数不小于其相反数。
neg≤self : (a : ℚ) → 0ℚ ≤ a → neg a ≤ a
neg≤self a 0≤a =
  begin≤
    neg a
      ≤⟨ neg-antimono-≤ 0≤a ⟩
    neg 0ℚ
      ≈⟨ neg-0 ⟩
    0ℚ
      ≤⟨ 0≤a ⟩
    a
  ≤∎

-- The level-zero tolerance is non-negative.
--
-- 第零层的容差非负。
0≤δ0≡half : 0ℚ ≤ δ 0
0≤δ0≡half =
  begin≤
    0ℚ
      ≤⟨ 0≤half ⟩
    half
      ≈⟨ sym δ0≡half ⟩
    δ 0
  ≤∎

-- The left corner of the half-pi window is non-negative.
--
-- 半圆周窗口的左角非负。
window-low : 0ℚ ≤ neg (δ 0) + 2ℚ
window-low =
  begin≤
    0ℚ
      ≤⟨ 0≤neg-half+2 ⟩
    neg half + 2ℚ
      ≈⟨ cong (λ z → z + 2ℚ) (cong neg (sym δ0≡half)) ⟩
    neg (δ 0) + 2ℚ
  ≤∎

-- The left and right corners of the half-pi window are ordered.
--
-- 半圆周窗口的左右两角有序。
window-high : neg (δ 0) + 2ℚ ≤ δ 0 + 2ℚ
window-high =
  +-mono-≤ {neg (δ 0)} {δ 0} {2ℚ} {2ℚ}
    (neg≤self (δ 0) 0≤δ0≡half) (≤-refl {2ℚ})
