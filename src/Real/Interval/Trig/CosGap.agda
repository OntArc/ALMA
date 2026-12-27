------------------------------------------------------------------------
-- The cosine remainder against one
--
-- 余弦部分和相对一的余项
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosGap where

open import Data.Nat using (ℕ; suc)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _-_; _*_; ∣_∣)
open import Data.Rational.Properties using (≤-trans; ≤-refl; *-identityˡ)
open import Relation.Binary.PropositionalEquality using (sym)

open import Base.RationalRing using (0≤1)
open import Real using (2ℚ)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Exp.UpperBound using (term-two-square)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.Order using (altSum-rest)
open import Real.Interval.Trig.Term using
  (cosAbs; cosAbs-nonNeg; cosAbs-tail-dec)
open import Real.IntervalEquiv using (1≤embed-suc)

------------------------------------------------------------------------
-- The remainder against one
--
-- 相对一的余项

-- Every cosine partial sum with at least one term misses one by at most
-- the first tail coefficient.
--
-- 至少含一项的余弦部分和与一之差，不超过首个尾部系数。
cos-gap-q2 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
           → ∣ altSum (cosAbs q) (suc m) - 1ℚ ∣ ≤ cosAbs q 1
cos-gap-q2 q 0≤q q≤2 m =
  altSum-rest (cosAbs q) (cosAbs-tail-dec q 0≤q q≤2)
    (λ j → cosAbs-nonNeg q 0≤q (suc j)) m

------------------------------------------------------------------------
-- The first tail coefficient against the square
--
-- 首个尾部系数与平方

-- Twice the first tail coefficient is the square of the point, so the
-- coefficient itself stays below that square.
--
-- 首个尾部系数的两倍即该点的平方，故该系数本身不超过该平方。
cosAbs-one≤q2 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) → cosAbs q 1 ≤ q * q
cosAbs-one≤q2 q 0≤q q≤2 = begin≤
  cosAbs q 1
    ≈⟨ sym (*-identityˡ (cosAbs q 1)) ⟩
  1ℚ * cosAbs q 1
    ≤⟨ *-mono-≤-nonNeg 0≤1 (1≤embed-suc 1)
         (cosAbs-nonNeg q 0≤q 1) (≤-refl {cosAbs q 1}) ⟩
  2ℚ * cosAbs q 1
    ≈⟨ term-two-square q ⟩
  q * q
  ≤∎

------------------------------------------------------------------------
-- The remainder against one, in quadratic form
--
-- 相对一的余项的二次形

-- The remainder is dominated by the first tail coefficient, which is
-- itself below the square, so the remainder stays quadratic.
--
-- 余项被首个尾部系数控制，而该系数本身不超过平方，故余项保持二次。
cos-gap-sq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
           → ∣ altSum (cosAbs q) (suc m) - 1ℚ ∣ ≤ q * q
cos-gap-sq q 0≤q q≤2 m =
  ≤-trans (cos-gap-q2 q 0≤q q≤2 m) (cosAbs-one≤q2 q 0≤q q≤2)
