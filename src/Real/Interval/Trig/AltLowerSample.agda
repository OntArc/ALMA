------------------------------------------------------------------------
-- Positivity of the sampled indices
--
-- 采样下标的正性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.AltLowerSample where

open import Data.Nat using (ℕ; suc; z≤n; s≤s) renaming (_≤_ to _≤N_)
open import Data.Nat.Properties as ℕP using () renaming (≤-trans to ≤N-trans)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _*_; _-_)
open import Data.Rational.Properties using (≤-trans; ≤-reflexive)
open import Relation.Binary.PropositionalEquality using (sym; cong₂; _≡_)

open import Real using (CauchySeq; 2ℚ; half)
open CauchySeq using () renaming (μ to seq-μ)
open import Real.CauchyToInterval using (a; M; K; μK0≤M)
open import Real.Interval using (embedℚ)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Exp.UpperBound using (term-two-eq)
open import Real.Interval.Trig.AltLower using (altSum-lower-pos)
open import Real.Interval.Trig.CosWideOne using (cauchy-ge-embed)
open import Real.Interval.Trig.Order using
  (cosqW; cosW-mod; cosPairW; cosAbs-zero≡1)
open import Real.Interval.Trig.Series using (altSeq)
open import Real.Interval.Trig.Term using (cosAbs; cosAbs-dec; cosAbs-nonNeg)
open import Real.Interval.Trig.Wide using (unit≤2)

------------------------------------------------------------------------
-- Sampled indices are positive
--
-- 采样下标为正

-- A sampled index is positive as soon as the modulus at level zero is: the
-- prefix maximum dominates that modulus at every level.
--
-- 只要第零层的模数为正，采样下标即为正：前缀最大值在每一层都支配该模数。
M-pos : (x : CauchySeq) (n : ℕ) → 1 ≤N seq-μ x (K 0) → 1 ≤N M x n
M-pos x n 1≤μ = ≤N-trans 1≤μ (μK0≤M x n)

-- The modulus of the wide cosine is a successor at every level, so the
-- sampled indices of its sequence are positive everywhere.
--
-- 宽域余弦的模数在每一层都是后继，故其序列的采样下标处处为正。
module CosSampled (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) where
  -- The Cauchy sequence of partial sums that carries the wide cosine.
  --
  -- 承载宽域余弦的部分和柯西序列。
  seq : CauchySeq
  seq = altSeq (cosAbs q) (λ k → suc (cosW-mod k)) (cosPairW q 0≤q q≤2)

  -- Its modulus is a successor already at level zero.
  --
  -- 其模数在第零层已是后继。
  μ-pos : 1 ≤N seq-μ seq (K 0)
  μ-pos = s≤s z≤n

  -- Hence every sampled index is positive.
  --
  -- 于是每个采样下标都为正。
  index-pos : (n : ℕ) → 1 ≤N M seq n
  index-pos n = M-pos seq n μ-pos

------------------------------------------------------------------------
-- The sampled lower bound on the unit interval
--
-- 单位区间上的采样下界

-- On the unit interval the cosine coefficients decrease from the first one, so
-- the sampled partial sums stay above the first pair, whose value is one minus
-- a halved square.
--
-- 在单位区间上余弦系数自首项起递减，故采样的部分和始终不低于第一对，而第一对
-- 的值是一减去半个平方。
module CosSampledUnit (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) where
  -- Two bounds the unit interval.
  --
  -- 二界住单位区间。
  q≤2 : q ≤ 2ℚ
  q≤2 = unit≤2 q q≤1

  -- The sequence carrying the wide cosine, at the two-bound.
  --
  -- 在二的界下承载宽域余弦的序列。
  seq : CauchySeq
  seq = CosSampled.seq q 0≤q q≤2

  -- Its sampled indices are positive.
  --
  -- 其采样下标为正。
  index-pos : (n : ℕ) → 1 ≤N M seq n
  index-pos = CosSampled.index-pos q 0≤q q≤2

  -- The coefficients decrease, and are non-negative.
  --
  -- 系数递减且非负。
  dec : ∀ n → cosAbs q (suc n) ≤ cosAbs q n
  dec = cosAbs-dec q 0≤q q≤1

  nonNeg : ∀ n → 0ℚ ≤ cosAbs q n
  nonNeg = cosAbs-nonNeg q 0≤q

  -- The first pair is one minus a halved square.
  --
  -- 第一对是一减去半个平方。
  head-eq : cosAbs q 0 - cosAbs q 1 ≡ 1ℚ - q * (q * half)
  head-eq = cong₂ _-_ (cosAbs-zero≡1 q) (term-two-eq q)

  -- Hence every sample stays above that value.
  --
  -- 于是每个采样都不低于该值。
  sample-lower : (n : ℕ) → 1ℚ - q * (q * half) ≤ a seq n
  sample-lower n =
    ≤-trans (≤-reflexive (sym head-eq))
            (altSum-lower-pos (cosAbs q) dec nonNeg (M seq n) (index-pos n))

------------------------------------------------------------------------
-- The lower bound lifted to the reals
--
-- 下界搬到实数层

-- The sampling bridge turns the rational bound into an interval inequality:
-- the wide cosine stays above one minus a halved square.
--
-- 采样桥把有理界化成区间不等式：宽域余弦始终在一减去半个平方之上。
sample-embed : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
             → embedℚ (1ℚ - q * (q * half)) ≤ℝ cosqW q 0≤q (unit≤2 q q≤1)
sample-embed q 0≤q q≤1 =
  cauchy-ge-embed (CosSampledUnit.seq q 0≤q q≤1)
    (1ℚ - q * (q * half)) (CosSampledUnit.sample-lower q 0≤q q≤1)
