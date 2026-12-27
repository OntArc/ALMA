------------------------------------------------------------------------
-- The sine remainder against the point
--
-- 正弦部分和相对该点的余项
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinRemain where

open import Data.Nat using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _-_; _*_; ∣_∣)
open import Data.Rational.Base using (_÷_)
open import Data.Rational.Properties using
  (≤-trans; ≤-reflexive; ≤-refl; *-identityˡ; *-identityʳ)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong)

open import Base.RationalRing using (0≤1)
open import Real using (2ℚ; embed; embed-mono-≤)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Exp.Core using
  (term; term-suc; term-nonNeg; div-suc-nonNeg; sucNonZero)
open import Real.Interval.Exp.UpperBound using (term-two-square)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.Order using (altSum-rest; sinAbs-zero≡q)
open import Real.Interval.Trig.Term using
  (sinAbs; sinAbs-nonNeg; sinAbs-tail-dec; quot-le-suc)
open import Real.IntervalEquiv using (1≤embed-suc)

------------------------------------------------------------------------
-- The remainder against the point
--
-- 相对该点的余项

-- The sine head is the point itself, so the general remainder bound
-- transfers to a bound against that point.
--
-- 正弦首项即该点本身，故一般余项界平移为相对该点的界。
sin-gap-q3 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
           → ∣ altSum (sinAbs q) (suc m) - q ∣ ≤ sinAbs q 1
sin-gap-q3 q 0≤q q≤2 m =
  ≤-trans (≤-reflexive (cong ∣_∣ head-eq))
    (altSum-rest (sinAbs q) (sinAbs-tail-dec q 0≤q q≤2)
      (λ j → sinAbs-nonNeg q 0≤q (suc j)) m)
  where
  head-eq : altSum (sinAbs q) (suc m) - q
            ≡ altSum (sinAbs q) (suc m) - sinAbs q 0
  head-eq = cong (λ z → altSum (sinAbs q) (suc m) - z) (sym (sinAbs-zero≡q q))

------------------------------------------------------------------------
-- The first sine coefficient is quadratic
--
-- 首个正弦系数是二次的

-- Twice the second term equals the square, so the second term itself
-- stays below the square.
--
-- 第二项的两倍等于平方，故第二项本身不超过平方。
term-two≤sq : (q : ℚ) (0≤q : 0ℚ ≤ q) → term q (suc (suc zero)) ≤ q * q
term-two≤sq q 0≤q =
  begin≤ (term q (suc (suc zero)))
    ≈⟨ sym (*-identityˡ (term q (suc (suc zero)))) ⟩
  1ℚ * term q (suc (suc zero))
    ≤⟨ *-mono-≤-nonNeg 0≤1 (1≤embed-suc (suc zero))
         (term-nonNeg q 0≤q (suc (suc zero))) ≤-refl ⟩
  2ℚ * term q (suc (suc zero))
    ≈⟨ term-two-square q ⟩
  q * q
  ≤∎

-- The first sine coefficient is the third term, whose second factor is
-- at most one, so the quadratic bound of the second term carries over.
--
-- 首个正弦系数是第三项，其第二个因子不大于一，故第二项的二次界随之传递。
sinAbs-one≤sq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) → sinAbs q 1 ≤ q * q
sinAbs-one≤sq q 0≤q q≤2 =
  begin≤ (sinAbs q 1)
    ≈⟨ term-suc q (suc (suc zero)) ⟩
  term q (suc (suc zero)) * _÷_ q (embed (suc (suc (suc zero))))
    {{sucNonZero (suc (suc zero))}}
    ≤⟨ *-mono-≤-nonNeg (term-nonNeg q 0≤q (suc (suc zero))) (term-two≤sq q 0≤q)
         (div-suc-nonNeg q 0≤q (suc (suc zero)))
         (quot-le-suc q 0≤q (suc (suc zero))
           (≤-trans q≤2 (embed-mono-≤ (s≤s (s≤s (z≤n {1})))))) ⟩
  (q * q) * 1ℚ
    ≈⟨ *-identityʳ (q * q) ⟩
  q * q
  ≤∎

------------------------------------------------------------------------
-- The sine remainder against the point, in quadratic form
--
-- 正弦余项相对该点的二次形

-- The remainder is dominated by the first tail coefficient, which is
-- itself below the square, so the remainder stays quadratic.
--
-- 余项被首个尾部系数控制，而该系数本身不超过平方，故余项保持二次。
sin-gap-sq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
           → ∣ altSum (sinAbs q) (suc m) - q ∣ ≤ q * q
sin-gap-sq q 0≤q q≤2 m =
  ≤-trans (sin-gap-q3 q 0≤q q≤2 m) (sinAbs-one≤sq q 0≤q q≤2)
