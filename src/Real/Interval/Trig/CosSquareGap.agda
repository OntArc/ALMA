------------------------------------------------------------------------
-- Small differences of squares
--
-- 平方差的小量估计
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosSquareGap where

open import Data.Rational using (ℚ; 1ℚ; _*_; _+_; _-_; -_; _≤_; ∣_∣)
open import Data.Rational.Properties using
  (0≤∣p∣; *-identityˡ; *-identityʳ; *-distribˡ-+; *-distribʳ-+; neg-distribˡ-*
  ; neg-distribʳ-*; ∣p*q∣≡∣p∣*∣q∣; ≤-refl; ≤-reflexive; ≤-trans; +-mono-≤)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Real.Interval.Kit using (*-mono-≤-nonNeg; tri-diff)

------------------------------------------------------------------------
-- Factoring the difference of squares through one factor
--
-- 平方差沿单一因子分解

-- The product of the difference with the left factor is the difference of
-- two products.
--
-- 差式与左因子之积是两个乘积之差。
sq-factorˡ : (c s : ℚ) → c * c - c * s ≡ c * (c - s)
sq-factorˡ c s = sym (begin
  c * (c - s)
    ≡⟨ *-distribˡ-+ c c (- s) ⟩
  c * c + c * (- s)
    ≡⟨ cong (c * c +_) (sym (neg-distribʳ-* c s)) ⟩
  c * c + - (c * s)
    ∎)

-- The product of the difference with the right factor is the difference of
-- two products.
--
-- 差式与右因子之积是两个乘积之差。
sq-factorʳ : (c s : ℚ) → c * s - s * s ≡ (c - s) * s
sq-factorʳ c s = sym (begin
  (c - s) * s
    ≡⟨ *-distribʳ-+ s c (- s) ⟩
  c * s + (- s) * s
    ≡⟨ cong (c * s +_) (sym (neg-distribˡ-* s s)) ⟩
  c * s + - (s * s)
    ∎)

------------------------------------------------------------------------
-- Absorbing a bounded factor
--
-- 吸收有界因子

-- A factor bounded by one on the left does not increase the product.
--
-- 左侧受一界定的因子不放大乘积。
mul-abs-left : (a d : ℚ) → ∣ a ∣ ≤ 1ℚ → ∣ a ∣ * ∣ d ∣ ≤ ∣ d ∣
mul-abs-left a d a≤1 =
  ≤-trans
    (*-mono-≤-nonNeg (0≤∣p∣ a) a≤1 (0≤∣p∣ d) (≤-refl {∣ d ∣}))
    (≤-reflexive (*-identityˡ ∣ d ∣))

-- A factor bounded by one on the right does not increase the product.
--
-- 右侧受一界定的因子不放大乘积。
mul-abs-right : (a d : ℚ) → ∣ a ∣ ≤ 1ℚ → ∣ d ∣ * ∣ a ∣ ≤ ∣ d ∣
mul-abs-right a d a≤1 =
  ≤-trans
    (*-mono-≤-nonNeg (0≤∣p∣ d) (≤-refl {∣ d ∣}) (0≤∣p∣ a) a≤1)
    (≤-reflexive (*-identityʳ ∣ d ∣))

-- A product with a bounded left factor is bounded by the other factor.
--
-- 左因子有界的乘积被另一因子控制。
prod-abs-left : (a d : ℚ) → ∣ a ∣ ≤ 1ℚ → ∣ a * d ∣ ≤ ∣ d ∣
prod-abs-left a d a≤1 =
  ≤-trans (≤-reflexive (∣p*q∣≡∣p∣*∣q∣ a d)) (mul-abs-left a d a≤1)

-- A product with a bounded right factor is bounded by the other factor.
--
-- 右因子有界的乘积被另一因子控制。
prod-abs-right : (a d : ℚ) → ∣ a ∣ ≤ 1ℚ → ∣ d * a ∣ ≤ ∣ d ∣
prod-abs-right a d a≤1 =
  ≤-trans (≤-reflexive (∣p*q∣≡∣p∣*∣q∣ d a)) (mul-abs-right a d a≤1)

------------------------------------------------------------------------
-- The difference of squares against the difference
--
-- 平方差对照差式

-- The difference of squares splits into two differences through the mixed
-- product.
--
-- 平方差经混合乘积分裂为两个差。
sq-split-le : (c s : ℚ)
  → ∣ c * c - s * s ∣ ≤ ∣ c * (c - s) ∣ + ∣ (c - s) * s ∣
sq-split-le c s =
  ≤-trans
    (tri-diff (c * c) (c * s) (s * s))
    (≤-reflexive
      (cong₂ _+_ (cong ∣_∣ (sq-factorˡ c s)) (cong ∣_∣ (sq-factorʳ c s))))

-- The difference of squares is at most twice the difference, as long as both
-- arguments stay within one in absolute value.
--
-- 两自变量绝对值均不超过一时，平方差至多约为差式的两倍。
sq-diff-abs : (c s : ℚ) → ∣ c ∣ ≤ 1ℚ → ∣ s ∣ ≤ 1ℚ
  → ∣ c * c - s * s ∣ ≤ ∣ c - s ∣ + ∣ c - s ∣
sq-diff-abs c s c≤1 s≤1 =
  ≤-trans
    (sq-split-le c s)
    (+-mono-≤ (prod-abs-left c (c - s) c≤1) (prod-abs-right s (c - s) s≤1))
