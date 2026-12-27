------------------------------------------------------------------------
-- The weighted gap of the arctangent slope powers
--
-- 反正切斜率幂的加权间隙
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.AtanPowGap where

open import Data.Nat using (ℕ; _^_) renaming (_+_ to _+ℕ_; _*_ to _ℕ*_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; *-comm; *-identityˡ; +-mono-≤; +-identityˡ)
open import Data.Rational.Solver
open +-*-Solver using (solve; _:+_; _:*_; _:-_; _:=_)
open import Relation.Binary.PropositionalEquality using (refl; cong₂; sym)

open import Base.RationalRing using (0≤1)
open import Real using (embed; 2ℚ; 2ℚ≡1+1)
open import Real.Interval.Atan.Core using (qpow)
open import Real.Interval.Atan.PowBridge using (powQ-qpow)
open import Real.Interval.Kit using (powQ-diff; *-mono-≤-nonNeg; 0≤diff)
open import Real.Interval.Node using (mul-nonNeg)
open import Real.Interval.Rational using (powQ)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.Bounds using (le-self-add)

------------------------------------------------------------------------
-- The gap of the squared bases
--
-- 平方底数的间隙

-- The squared gap is the plain gap times the sum of the bases, and on
-- the unit interval that sum is at most two.
--
-- 平方间隙等于底线间隙乘两底之和，而单位区间上该和不超过二。
sq-mul-gap : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
           → q' * q' - q * q ≤ 2ℚ * (q' - q)
sq-mul-gap q q' 0≤q q≤q' q'≤1 = begin≤
  q' * q' - q * q
    ≈⟨ solve 2 (λ a b → ((a :* a) :- (b :* b)) := ((a :- b) :* (a :+ b)))
         refl q' q ⟩
  (q' - q) * (q' + q)
    ≤⟨ *-mono-≤-nonNeg (0≤diff q≤q') (≤-refl {q' - q}) sum-nonNeg sum≤2 ⟩
  (q' - q) * 2ℚ
    ≈⟨ *-comm (q' - q) 2ℚ ⟩
  2ℚ * (q' - q)
  ≤∎
  where
  -- The two bases add up to at most two.
  --
  -- 两底之和不超过二。
  sum≤2 : q' + q ≤ 2ℚ
  sum≤2 =
    ≤-trans (+-mono-≤ {q'} {1ℚ} {q} {1ℚ} q'≤1 (≤-trans q≤q' q'≤1))
      (≤-reflexive (sym 2ℚ≡1+1))

  -- The two bases add up to a non-negative sum.
  --
  -- 两底之和非负。
  sum-nonNeg : 0ℚ ≤ q' + q
  sum-nonNeg =
    ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
      (+-mono-≤ {0ℚ} {q'} {0ℚ} {q} (≤-trans 0≤q q≤q') 0≤q)

------------------------------------------------------------------------
-- The weighted gap bound
--
-- 加权间隙界

-- The powers of the squared bases differ by the gap of the bases times
-- the geometric weight of the library's power-gap estimate, which is
-- taken from Kit rather than proved again.
--
-- 平方底数的幂差由底数间隙乘上本库幂差估计的几何权重控制；该估计直接引自
-- Kit 而不重证。
qpow-gap-lip : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
               (k : ℕ)
             → qpow (q' * q') k - qpow (q * q) k
               ≤ embed ((k +ℕ 2) ℕ* 2 ^ k) * (2ℚ * (q' - q))
qpow-gap-lip q q' 0≤q q≤q' q'≤1 k = begin≤
  qpow (q' * q') k - qpow (q * q) k
    ≈⟨ cong₂ _-_ (sym (powQ-qpow (q' * q') k)) (sym (powQ-qpow (q * q) k)) ⟩
  powQ (q' * q') k - powQ (q * q) k
    ≤⟨ powQ-diff (q' * q') (q * q) (2ℚ * (q' - q))
         (mul-nonNeg 0≤q 0≤q)
         (*-mono-≤-nonNeg 0≤q q≤q' 0≤q q≤q')
         sq≤2
         (sq-mul-gap q q' 0≤q q≤q' q'≤1) k ⟩
  embed ((k +ℕ 2) ℕ* 2 ^ k) * (2ℚ * (q' - q))
  ≤∎
  where
  -- One lies below two.
  --
  -- 一不超过二。
  one≤two : 1ℚ ≤ 2ℚ
  one≤two =
    ≤-trans (le-self-add {p = 1ℚ} {q = 1ℚ} 0≤1)
      (≤-reflexive (sym 2ℚ≡1+1))

  -- The squared upper base stays below two.
  --
  -- 平方后的上底不超过二。
  sq≤2 : q' * q' ≤ 2ℚ
  sq≤2 = begin≤
    q' * q'
      ≤⟨ *-mono-≤-nonNeg (≤-trans 0≤q q≤q') q'≤1
           (≤-trans 0≤q q≤q') q'≤1 ⟩
    1ℚ * 1ℚ
      ≈⟨ *-identityˡ 1ℚ ⟩
    1ℚ
      ≤⟨ one≤two ⟩
    2ℚ
    ≤∎
