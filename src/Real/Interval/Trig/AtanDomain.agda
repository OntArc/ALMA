------------------------------------------------------------------------
-- Bounds on the sampled arctangent partial sums
--
-- 采样反正切部分和的界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.AtanDomain where

open import Data.Product using (proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; ∣_∣; _≤_)
open import Data.Rational.Base using () renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; +-identityˡ; 0≤p⇒∣p∣≡p
  ; ∣p∣≡p∨∣p∣≡-p; neg-antimono-≤; module ≤-Reasoning)
open ≤-Reasoning
open import Data.Sum.Base using ([_,_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Base.RationalRing using (0≤1)
open import Real using (half; embed)
open import Real.IntervalEquiv using (l; u)
open import Real.Interval.Atan.Core using
  (atanTerm; atanTerm-zero; atanTerm-dec; atanTerm-nonNeg; altSum-bounds)
open import Real.Interval.Bounded using (m≤m+nℚ; bound)
open import Real.Interval.Kit using (0≤half)
open import Real.Interval.Pi.Core using (atanPartial; atan1)
open import Real.Interval.Trig.PiBound using (atan1-l-zero; atan1-u-zero)

------------------------------------------------------------------------
-- Pointwise bounds on the fifth partial sum
--
-- 第五部分和的逐点界

-- The alternating partial sum of the arctangent series at one stays
-- below its first term.
--
-- 反正切级数在一处的交错部分和落在其首项之下。
atanPartial-five≤one : atanPartial 5 ≤ 1ℚ
atanPartial-five≤one =
  ≤-trans
    (proj₂ (altSum-bounds (atanTerm 1ℚ)
      (atanTerm-dec 1ℚ 0≤1 (≤-refl {1ℚ}))
      (atanTerm-nonNeg 1ℚ 0≤1) 5))
    (≤-reflexive (atanTerm-zero 1ℚ))

-- The same partial sum is non-negative.
--
-- 同一部分和非负。
atanPartial-five-nonNeg : 0ℚ ≤ atanPartial 5
atanPartial-five-nonNeg =
  proj₁ (altSum-bounds (atanTerm 1ℚ)
    (atanTerm-dec 1ℚ 0≤1 (≤-refl {1ℚ}))
    (atanTerm-nonNeg 1ℚ 0≤1) 5)

-- Three halves written as one plus a half.
--
-- 二分之三写成一加二分之一。
three-halves-form : embed 3 * half ≡ 1ℚ + half
three-halves-form = refl

-- The partial sum stays below three halves.
--
-- 部分和落在二分之三之下。
atanPartial-five≤three-halves : atanPartial 5 ≤ embed 3 * half
atanPartial-five≤three-halves = begin
  atanPartial 5
    ≤⟨ atanPartial-five≤one ⟩
  1ℚ
    ≤⟨ m≤m+nℚ 1ℚ half 0≤half ⟩
  1ℚ + half
    ≤⟨ ≤-reflexive (sym three-halves-form) ⟩
  embed 3 * half
  ∎

------------------------------------------------------------------------
-- Endpoint bounds of atan one
--
-- atan 1 的端点界

-- Three halves minus a half is one.
--
-- 二分之三减二分之一得一。
three-halves-sub : embed 3 * half - half ≡ 1ℚ
three-halves-sub = refl

-- The lower endpoint of atan one stays below one, which is the first
-- consumer of the partial-sum bound.
--
-- atan 1 的下端点落在一之下，这是部分和界的首个消费点。
atan1-l≤one : l atan1 0 ≤ 1ℚ
atan1-l≤one = begin
  l atan1 0
    ≤⟨ ≤-reflexive (atan1-l-zero) ⟩
  atanPartial 5 + neg half
    ≤⟨ +-mono-≤ atanPartial-five≤three-halves (≤-refl { neg half }) ⟩
  embed 3 * half + neg half
    ≤⟨ ≤-reflexive (sym three-halves-sub) ⟩
  1ℚ
  ∎

-- The upper endpoint of atan one stays below three halves, since the
-- partial sum stays below one.
--
-- atan 1 的上端点落在二分之三之下，因为部分和落在一之下。
atan1-u≤three-halves : u atan1 0 ≤ embed 3 * half
atan1-u≤three-halves = begin
  u atan1 0
    ≤⟨ ≤-reflexive atan1-u-zero ⟩
  atanPartial 5 + half
    ≤⟨ +-mono-≤ atanPartial-five≤one (≤-refl { half }) ⟩
  1ℚ + half
    ≤⟨ ≤-reflexive (sym three-halves-form) ⟩
  embed 3 * half
  ∎

------------------------------------------------------------------------
-- The distance to a half on the unit interval
--
-- 单位区间内到二分之一的距离

-- Doubling the negation of a half returns the half.
--
-- 对二分之一取两次相反数还原为二分之一。
neg-neg-half : neg (neg half) ≡ half
neg-neg-half = refl

-- Subtracting a half keeps the lower bound by a half.
--
-- 减去二分之一保持二分之一的下界。
half≤p-neg-half : (p : ℚ) (0≤p : 0ℚ ≤ p) → neg half ≤ p + neg half
half≤p-neg-half p 0≤p =
  ≤-trans (≤-reflexive (sym (+-identityˡ (neg half))))
    (+-mono-≤ 0≤p (≤-refl { neg half }))

-- The distance from a point of the unit interval to a half stays within
-- a half.
--
-- 单位区间内的点到二分之一的距离不超过二分之一。
diff≤half : (p : ℚ) (0≤p : 0ℚ ≤ p) (p≤1 : p ≤ 1ℚ) → ∣ p + neg half ∣ ≤ half
diff≤half p 0≤p p≤1 =
  [_,_] {C = λ _ → ∣ p + neg half ∣ ≤ half}
    (λ |x|≡x → begin
      ∣ p + neg half ∣
        ≤⟨ ≤-reflexive |x|≡x ⟩
      p + neg half
        ≤⟨ +-mono-≤ p≤1 (≤-refl { neg half }) ⟩
      1ℚ + neg half
        ≤⟨ ≤-refl ⟩
      half
      ∎)
    (λ |x|≡-x → begin
      ∣ p + neg half ∣
        ≤⟨ ≤-reflexive |x|≡-x ⟩
      neg (p + neg half)
        ≤⟨ neg-antimono-≤ (half≤p-neg-half p 0≤p) ⟩
      neg (neg half)
        ≤⟨ ≤-reflexive neg-neg-half ⟩
      half
      ∎)
    (∣p∣≡p∨∣p∣≡-p (p + neg half))

------------------------------------------------------------------------
-- The bound of atan one
--
-- atan 1 的界

-- The upper translated point stays below three halves.
--
-- 上移后的点落在二分之三之下。
abs-u≤three-halves : (p : ℚ) (0≤p : 0ℚ ≤ p) (p≤1 : p ≤ 1ℚ)
                   → ∣ p + half ∣ ≤ embed 3 * half
abs-u≤three-halves p 0≤p p≤1 = begin
  ∣ p + half ∣
    ≤⟨ ≤-reflexive (0≤p⇒∣p∣≡p (≤-trans 0≤p (m≤m+nℚ p half 0≤half))) ⟩
  p + half
    ≤⟨ +-mono-≤ p≤1 (≤-refl { half }) ⟩
  1ℚ + half
    ≤⟨ ≤-reflexive (sym three-halves-form) ⟩
  embed 3 * half
  ∎

-- A half plus three halves plus one is three.
--
-- 二分之一加二分之三再加一得三。
half-three-one-form : half + embed 3 * half + 1ℚ ≡ embed 3
half-three-one-form = refl

-- The bound reads off the two nested endpoints.
--
-- 界由两个嵌套端点读出。
endpoints-form : bound atan1 ≡ ∣ l atan1 0 ∣ + ∣ u atan1 0 ∣ + 1ℚ
endpoints-form = refl

-- The bound of atan one stays below three, which opens the cosine
-- series domain at the arctangent of one.
--
-- atan 1 的界落在三之下，于是余弦级数在一的反正切处开启定义域。
atan1-bound : bound atan1 ≤ embed 3
atan1-bound = begin
  bound atan1
    ≤⟨ ≤-reflexive (sym endpoints-form) ⟩
  ∣ l atan1 0 ∣ + ∣ u atan1 0 ∣ + 1ℚ
    ≤⟨ +-mono-≤
        (+-mono-≤ (diff≤half (atanPartial 5) atanPartial-five-nonNeg atanPartial-five≤one)
          (abs-u≤three-halves (atanPartial 5) atanPartial-five-nonNeg atanPartial-five≤one))
        (≤-refl { 1ℚ }) ⟩
  half + embed 3 * half + 1ℚ
    ≤⟨ ≤-reflexive half-three-one-form ⟩
  embed 3
  ∎
