------------------------------------------------------------------------
-- An upper bound for the wide cosine
--
-- 宽域余弦的一个上界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.WideUpper where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _-_; _+_; ∣_∣)
  renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; +-mono-≤; neg-antimono-≤; +-identityʳ; <⇒≤; ∣p∣≡p∨∣p∣≡-p)
open import Data.Sum using (inj₁; inj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality using (cong; sym)

open import Base.RationalRing using (0<1; neg-0; neg-involutive)
open import Real using (2ℚ)
open import Real.Interval.Atan.Core using (altSum; altSum-bounds)
open import Real.Interval.Reasoning using (begin≤_; _≤∎; _≈⟨_⟩_; _≤⟨_⟩_)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Trig.Order using
  (cosAbs-zero≡1; altSum-shift-one; sinAbs-zero≡q)
open import Real.Interval.Trig.SinWide using
  (sinOdd; sinOdd-nonNeg; sinOdd≡sinAbs)
open import Real.Interval.Trig.SinWideBounds using (sinOdd-dec)
open import Real.Interval.Trig.Term using (cosAbs; sinAbs)
open import Real.Interval.Trig.WideLower using (tail-bounds; cosAbs-lower)

------------------------------------------------------------------------
-- The partial sums never exceed the leading coefficient
--
-- 部分和不超过首项系数

-- The cosine coefficients decay from the second index on, so the shifted
-- tail is non-negative and the whole partial sum stays below the leading
-- coefficient; the head is exempt, so this upper bound is the one bound
-- that survives the wide range.
--
-- 余弦系数自第二下标起递减，故平移后的尾部非负、整个部分和不超过首项
-- 系数；首项不受递减约束，因此这是宽域上存活的上界。
cosAbs-upper : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
             → altSum (cosAbs q) n ≤ 1ℚ
cosAbs-upper q 0≤q q≤2 zero = <⇒≤ 0<1
cosAbs-upper q 0≤q q≤2 (suc m) =
  begin≤ (altSum (cosAbs q) (suc m))
    ≈⟨ altSum-shift-one (cosAbs q) m ⟩
    cosAbs q 0 - altSum (λ j → cosAbs q (suc j)) m
    ≤⟨ +-mono-≤ {cosAbs q 0} {cosAbs q 0}
          {neg (altSum (λ j → cosAbs q (suc j)) m)} {neg 0ℚ}
          (≤-refl {cosAbs q 0})
          (neg-antimono-≤ (proj₁ (tail-bounds q 0≤q q≤2 m))) ⟩
    cosAbs q 0 - 0ℚ
    ≈⟨ cong (cosAbs q 0 +_) neg-0 ⟩
    cosAbs q 0 + 0ℚ
    ≈⟨ +-identityʳ (cosAbs q 0) ⟩
    cosAbs q 0
    ≈⟨ sym (cosAbs-zero≡1 q) ⟩
    1ℚ ≤∎

------------------------------------------------------------------------
-- The absolute value of the partial sums
--
-- 部分和的绝对值

-- Both signs of the partial sum stay inside the unit interval, so its
-- absolute value does: this is the bracket the square-gap lemma consumes
-- under the wide range.
--
-- 部分和的两个符号都落在单位区间内，故其绝对值亦如此；这正是平方差引理
-- 在宽域上所需的括号。
cosAbs-abs≤one-q2 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
               → ∣ altSum (cosAbs q) m ∣ ≤ 1ℚ
cosAbs-abs≤one-q2 q 0≤q q≤2 m =
  case_of_ {B = ∣ altSum (cosAbs q) m ∣ ≤ 1ℚ}
    (∣p∣≡p∨∣p∣≡-p (altSum (cosAbs q) m))
    λ { (inj₁ abs≡) →
          begin≤ ∣ altSum (cosAbs q) m ∣
            ≈⟨ abs≡ ⟩
            altSum (cosAbs q) m
            ≤⟨ cosAbs-upper q 0≤q q≤2 m ⟩
            1ℚ ≤∎
      ; (inj₂ abs≡) →
          begin≤ ∣ altSum (cosAbs q) m ∣
            ≈⟨ abs≡ ⟩
            neg (altSum (cosAbs q) m)
            ≤⟨ neg-antimono-≤ (cosAbs-lower q 0≤q q≤2 m) ⟩
            neg (neg 1ℚ)
            ≈⟨ neg-involutive 1ℚ ⟩
            1ℚ ≤∎
      }

------------------------------------------------------------------------
-- The same bracket for the sine coefficients
--
-- 正弦系数的同一括号

-- Sine coefficients decay from the very first index under the wide range,
-- so the plain partial-sum bracket applies and the leading coefficient,
-- which is the base itself, bounds them by two.
--
-- 宽域下正弦系数自首个下标起即递减，故可直接用部分和括号；其首项系数即
-- 底数本身，被二所界。
sinOdd-abs≤two-q2 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
                  → ∣ altSum (sinOdd q) m ∣ ≤ 2ℚ
sinOdd-abs≤two-q2 q 0≤q q≤2 m =
  case_of_ {B = ∣ altSum (sinOdd q) m ∣ ≤ 2ℚ}
    (∣p∣≡p∨∣p∣≡-p (altSum (sinOdd q) m))
    λ { (inj₁ abs≡) →
          begin≤ ∣ altSum (sinOdd q) m ∣
            ≈⟨ abs≡ ⟩
            altSum (sinOdd q) m
            ≤⟨ proj₂ (altSum-bounds (sinOdd q) (sinOdd-dec q 0≤q q≤2)
                        (sinOdd-nonNeg q 0≤q) m) ⟩
            sinOdd q 0
            ≈⟨ sinOdd≡sinAbs q 0 ⟩
            sinAbs q 0
            ≈⟨ sinAbs-zero≡q q ⟩
            q
            ≤⟨ q≤2 ⟩
            2ℚ ≤∎
      ; (inj₂ abs≡) →
          begin≤ ∣ altSum (sinOdd q) m ∣
            ≈⟨ abs≡ ⟩
            neg (altSum (sinOdd q) m)
            ≤⟨ neg-antimono-≤
                  (proj₁ (altSum-bounds (sinOdd q) (sinOdd-dec q 0≤q q≤2)
                           (sinOdd-nonNeg q 0≤q) m)) ⟩
            neg 0ℚ
            ≈⟨ neg-0 ⟩
            0ℚ
            ≤⟨ 0≤2ℚ ⟩
            2ℚ ≤∎
      }
