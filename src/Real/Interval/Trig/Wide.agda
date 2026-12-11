------------------------------------------------------------------------
-- The wide cosine agrees with the cosine of the unit interval
--
-- 宽域余弦与单位区间余弦一致
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Wide where

open import Data.Nat using (ℕ; zero) renaming (_≤_ to _≤ℕ_)
import Data.Nat.Base as NB
open import Data.Product using (Σ; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_)
open import Data.Rational.Base using (1/_; positive) renaming (-_ to neg)
open import Data.Rational.Properties using (≤-trans; +-inverseʳ)
open import Relation.Binary.PropositionalEquality using (subst; sym)
open import Relation.Nullary.Negation using (¬_)

open import Real using (embed; ε; 0<ε; embed-mono-≤; 2ℚ; CauchySeq; _s≈_)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.RetractCauchy using (cauchy→realI-cong)
open import Real.Interval.Trig.Order using (cosq; cosqW; cosq-pos; cosq-nonzero)
open import Real.Interval.Trig.Term using (cosAbs)

------------------------------------------------------------------------
-- Consistency of the wide cosine with the unit interval
--
-- 宽域余弦与单位区间的一致性

-- Every point of the unit interval lies within two.
--
-- 单位区间的每一点都在二以内。
unit≤2 : (q : ℚ) (q≤1 : q ≤ 1ℚ) → q ≤ 2ℚ
unit≤2 q q≤1 = ≤-trans q≤1 (embed-mono-≤ (NB.s≤s NB.z≤n))

-- A partial sum is symmetrically close to itself at every precision.
--
-- 每个部分和在任何精度下都与自身对称接近。
cosGap : (q : ℚ) (n k : ℕ)
  → (altSum (cosAbs q) n + neg (altSum (cosAbs q) n)) < ε k
cosGap q n k =
  subst (λ z → z < ε k) (sym (+-inverseʳ (altSum (cosAbs q) n))) (0<ε k)

-- The two series share one sequence, so they agree as Cauchy sequences
-- whatever moduli their records carry.
--
-- 两个级数共用同一序列，故无论记录里带什么模数，作为 Cauchy 序列都一致。
cosSeq-agree : (q : ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → _s≈_ (altSum (cosAbs q) n) (altSum (cosAbs q) n) k)
cosSeq-agree q k = zero , (λ n _ → cosGap q n k , cosGap q n k)

-- The wide cosine and the unit-interval cosine denote the same real.
--
-- 宽域余弦与单位区间余弦表示同一个实数。
cosqW≈cosq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → cosqW q 0≤q (unit≤2 q q≤1) ≈ℝ cosq q 0≤q q≤1
cosqW≈cosq q 0≤q q≤1 = cauchy→realI-cong (cosSeq-agree q)

------------------------------------------------------------------------
-- Sign of the wide cosine below one
--
-- 一以下的宽域余弦符号

-- The wide cosine is positive on the unit interval, since it coincides
-- there with the unit cosine.
--
-- 宽域余弦在单位区间上为正，因为在那里它与单位余弦重合。
cosqW-pos : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → 0ℝ <ℝ cosqW q 0≤q (unit≤2 q q≤1)
cosqW-pos q 0≤q q≤1 =
  ≈-<-respʳ (≈ℝ-sym (cosqW≈cosq q 0≤q q≤1)) (cosq-pos q 0≤q q≤1)

-- Hence it is non-negative there.
--
-- 故它在那里非负。
cosqW-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → 0ℝ ≤ℝ cosqW q 0≤q (unit≤2 q q≤1)
cosqW-nonNeg q 0≤q q≤1 = <⇒≤ℝ (cosqW-pos q 0≤q q≤1)

-- And it has no zero there.
--
-- 且它在那里没有零点。
cosqW-nonzero : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → ¬_ (cosqW q 0≤q (unit≤2 q q≤1) ≈ℝ 0ℝ)
cosqW-nonzero q 0≤q q≤1 w≈0 =
  cosq-nonzero q 0≤q q≤1 (≈ℝ-trans (≈ℝ-sym (cosqW≈cosq q 0≤q q≤1)) w≈0)
