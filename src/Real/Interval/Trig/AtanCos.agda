------------------------------------------------------------------------
-- The cosine series at the arctangent of one
--
-- 一的反正切处的余弦级数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.AtanCos where

open import Data.Integer using (+_)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _-_; _+_; _*_; _/_; ∣_∣; _<_ ; _≤_)
open import Data.Rational.Base using () renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; +-identityˡ; 0≤∣p∣; nonNegative⁻¹
  ; <⇒≤; ≤-<-trans; neg-antimono-≤; module ≤-Reasoning)
open ≤-Reasoning
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Base.RationalRing using (0≤1)
open import Real using (half; embed)
open import Real.IntervalEquiv using (l; u)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using
  (atanTerm; atanTerm-dec; atanTerm-nonNeg)
open import Real.Interval.Bounded using
  (bound; abs-l≤bound; abs-u≤bound; l≤bound; u≤bound; m≤m+nℚ)
open import Real.Interval.Kit using (0≤half; 0≤diff; 1-half≡half)
open import Real.Interval.Pi.Core using (atan1; atanPartial)
open import Real.Interval.Series.Step using (altSum-step-up; altSum-two-step-up)
open import Real.Interval.Trig.PiBound using (atan1-l-zero)
open import Real.Interval.Trig.CosCauchy using (cosLimit)
open import Real.Interval.Trig.AtanDomain using
  (atan1-bound; endpoints-form; three-halves-form; atan1-l≤one
  ; atanPartial-five≤one)

-- The cosine series opens at the arctangent of one, since its bound
-- stays below three.
--
-- 余弦级数在一的反正切处开启，因为该点的界落在三之下。
cosAtan1 : RealI
cosAtan1 = cosLimit atan1 atan1-bound

-- The absolute value of a half is a half.
--
-- 二分之一的绝对值是二分之一。
abs-half : ∣ half ∣ ≡ half
abs-half = refl

-- The absolute value of a negated half is a half.
--
-- 负二分之一的绝对值是二分之一。
abs-neg-half : ∣ neg half ∣ ≡ half
abs-neg-half = refl

-- Negating zero returns zero.
--
-- 对零取相反数还原为零。
neg-zero : neg 0ℚ ≡ 0ℚ
neg-zero = refl

-- A negated half stays below zero.
--
-- 负二分之一落在零之下。
neg-half≤zero : neg half ≤ 0ℚ
neg-half≤zero =
  ≤-trans (neg-antimono-≤ 0≤half) (≤-reflexive neg-zero)

-- Both nested endpoints of atan one stay below three in absolute value.
--
-- atan 1 的两个嵌套端点的绝对值都落在三之下。
abs-l-atan1≤three : ∣ l atan1 0 ∣ ≤ embed 3
abs-l-atan1≤three = ≤-trans (abs-l≤bound atan1) atan1-bound

-- The same holds for the upper endpoint.
--
-- 上端点同理。
abs-u-atan1≤three : ∣ u atan1 0 ∣ ≤ embed 3
abs-u-atan1≤three = ≤-trans (abs-u≤bound atan1) atan1-bound

-- Both endpoints themselves stay below three.
--
-- 两个端点本身都落在三之下。
atan1-l≤three : l atan1 0 ≤ embed 3
atan1-l≤three = ≤-trans (l≤bound atan1) atan1-bound

-- The endpoint form follows for the upper side as well.
--
-- 上端点的非绝对值形式同样成立。
atan1-u≤three : u atan1 0 ≤ embed 3
atan1-u≤three = ≤-trans (u≤bound atan1) atan1-bound

-- Both endpoint absolute values are non-negative.
--
-- 两个端点的绝对值都非负。
zero≤abs-l-atan1 : 0ℚ ≤ ∣ l atan1 0 ∣
zero≤abs-l-atan1 = 0≤∣p∣ (l atan1 0)

-- The same holds for the upper endpoint.
--
-- 上端点同理。
zero≤abs-u-atan1 : 0ℚ ≤ ∣ u atan1 0 ∣
zero≤abs-u-atan1 = 0≤∣p∣ (u atan1 0)

-- Their sum is non-negative.
--
-- 两者之和非负。
zero≤abs-sum-atan1 : 0ℚ ≤ ∣ l atan1 0 ∣ + ∣ u atan1 0 ∣
zero≤abs-sum-atan1 = +-mono-≤ zero≤abs-l-atan1 zero≤abs-u-atan1

-- The bound of atan one stays above one.
--
-- atan 1 的界落在一之上。
one≤bound-atan1 : 1ℚ ≤ bound atan1
one≤bound-atan1 = begin
  1ℚ
    ≤⟨ ≤-reflexive (sym (+-identityˡ 1ℚ)) ⟩
  0ℚ + 1ℚ
    ≤⟨ +-mono-≤ zero≤abs-sum-atan1 (≤-refl { 1ℚ }) ⟩
  ∣ l atan1 0 ∣ + ∣ u atan1 0 ∣ + 1ℚ
    ≤⟨ ≤-reflexive (sym endpoints-form) ⟩
  bound atan1
  ∎

-- Hence the bound is non-negative.
--
-- 于是该界非负。
zero≤bound-atan1 : 0ℚ ≤ bound atan1
zero≤bound-atan1 = ≤-trans 0≤1 one≤bound-atan1


-- Two steps of the decreasing arctangent series do not lower its sum.
--
-- 递减的反正切级数走两步不压低其和。
atanPartial-two≤four : atanPartial 2 ≤ atanPartial 4
atanPartial-two≤four =
  altSum-two-step-up (atanTerm 1ℚ) 2 (atanTerm-dec 1ℚ 0≤1 (≤-refl {1ℚ}))
    (atanTerm-nonNeg 1ℚ 0≤1 2) refl

-- The fourth partial sum stays below the fifth.
--
-- 第四部分和落在第五之下。
atanPartial-four≤five : atanPartial 4 ≤ atanPartial 5
atanPartial-four≤five =
  altSum-step-up (atanTerm 1ℚ) 4 (atanTerm-nonNeg 1ℚ 0≤1 4) refl

-- The second partial sum is two thirds.
--
-- 第二项部分和为三分之二。
atanPartial-two-eq : atanPartial 2 ≡ (+ 2 / 3)
atanPartial-two-eq = refl

-- Sixth stays non-negative.
--
-- 六分之一非负。
zero≤sixth : 0ℚ ≤ (+ 1 / 6)
zero≤sixth = nonNegative⁻¹ (+ 1 / 6)

-- A half stays below the second partial sum.
--
-- 二分之一落在第二项部分和之下。
half≤atanPartial-two : half ≤ atanPartial 2
half≤atanPartial-two = begin
  half
    ≤⟨ m≤m+nℚ half (+ 1 / 6) zero≤sixth ⟩
  half + (+ 1 / 6)
    ≤⟨ ≤-refl ⟩
  (+ 2 / 3)
    ≤⟨ ≤-reflexive (sym atanPartial-two-eq) ⟩
  atanPartial 2
  ∎

-- A half stays below the fifth partial sum.
--
-- 二分之一落在第五部分和之下。
half≤atanPartial-five : half ≤ atanPartial 5
half≤atanPartial-five = begin
  half
    ≤⟨ half≤atanPartial-two ⟩
  atanPartial 2
    ≤⟨ atanPartial-two≤four ⟩
  atanPartial 4
    ≤⟨ atanPartial-four≤five ⟩
  atanPartial 5
  ∎

-- The lower endpoint of atan one is non-negative.
--
-- atan 1 的下端点非负。
atan1-l-nonNeg : 0ℚ ≤ l atan1 0
atan1-l-nonNeg =
  ≤-trans (0≤diff half≤atanPartial-five) (≤-reflexive (sym atan1-l-zero))

-- One stays below three halves.
--
-- 一落在二分之三之下。
one≤three-halves : 1ℚ ≤ embed 3 * half
one≤three-halves = begin
  1ℚ
    ≤⟨ m≤m+nℚ 1ℚ half 0≤half ⟩
  1ℚ + half
    ≤⟨ ≤-reflexive (sym three-halves-form) ⟩
  embed 3 * half
  ∎

-- The lower endpoint of atan one also stays below three halves.
--
-- atan 1 的下端点同样落在二分之三之下。
atan1-l≤three-halves : l atan1 0 ≤ embed 3 * half
atan1-l≤three-halves = ≤-trans atan1-l≤one one≤three-halves

-- The upper endpoint of atan one is non-negative.
--
-- atan 1 的上端点非负。
atan1-u-nonNeg : 0ℚ ≤ u atan1 0
atan1-u-nonNeg = ≤-trans atan1-l-nonNeg (<⇒≤ (RealI.lo atan1))

-- The lower endpoint of atan one is at most a half.
--
-- atan 1 的下端点至多为一半。
atan1-l≤half : l atan1 0 ≤ half
atan1-l≤half = begin
    l atan1 0
      ≤⟨ ≤-reflexive (sym atan1-l-zero) ⟩
    atanPartial 5 - half
      ≤⟨ +-mono-≤ atanPartial-five≤one (≤-refl {neg half}) ⟩
    1ℚ - half
      ≤⟨ ≤-reflexive 1-half≡half ⟩
    half
  ∎

-- The upper endpoint of atan one is strictly positive.
--
-- atan 1 的上端点严格为正。
atan1-u-pos : 0ℚ < u atan1 0
atan1-u-pos = ≤-<-trans atan1-l-nonNeg (RealI.lo atan1)
