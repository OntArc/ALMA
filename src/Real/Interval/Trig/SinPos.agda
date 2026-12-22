------------------------------------------------------------------------
-- Positivity of the diagonal sine
--
-- 对角正弦的正性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinPos where

open import Data.Rational using (0ℚ; 1ℚ; _<_; _≤_; ℚ)
open import Data.Rational.Properties using (<⇒≤)
open import Relation.Nullary using (¬_)

open import Real using (2ℚ)
open import Real.CauchyToInterval using (point)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ)
open import Real.Interval.Trig.Order using (sinq-nonzero; sinq-pos)
open import Real.Interval.Trig.SinDiaReal using (sinDia)
open import Real.Interval.Trig.SinPoint using (sinDiaPoint≈sinqW)
open import Real.Interval.Trig.SinWideLower using (sinqW-nonzero; sinqW-pos)
open import Real.Interval.Trig.SinWideNonNeg using (sinDiaPoint≈sinq)

------------------------------------------------------------------------
-- Positivity and nonvanishing
--
-- 正性与非零

-- The diagonal sine is positive at a nonnegative rational point of the
-- unit interval.
--
-- 对角正弦在单位区间的非负有理点上为正。
sinDiaPoint-pos : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → 0ℝ <ℝ sinDia (point q)
sinDiaPoint-pos q 0<q q≤1 =
  ≈-<-respʳ (≈ℝ-sym (sinDiaPoint≈sinq q 0<q q≤1))
    (sinq-pos q 0<q q≤1)

-- The diagonal sine does not vanish at a nonnegative rational point of
-- the unit interval.
--
-- 对角正弦在单位区间的非负有理点上不为零。
sinDiaPoint-nonzero : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → ¬_ (sinDia (point q) ≈ℝ 0ℝ)
sinDiaPoint-nonzero q 0<q q≤1 h =
  sinq-nonzero q 0<q q≤1 (≈ℝ-trans (≈ℝ-sym (sinDiaPoint≈sinq q 0<q q≤1)) h)

-- The diagonal sine is nonnegative at a nonnegative rational point of the
-- unit interval.
--
-- 对角正弦在单位区间的非负有理点上非负。
sinDiaPoint-nonNeg : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → 0ℝ ≤ℝ sinDia (point q)
sinDiaPoint-nonNeg q 0<q q≤1 = <⇒≤ℝ (sinDiaPoint-pos q 0<q q≤1)

------------------------------------------------------------------------
-- Sign at positive wide arguments
--
-- 正宽域点上的符号

-- The diagonal sine is positive at every positive argument up to two.
--
-- 对角正弦在每个不超过二的正点上都为正。
sinDiaPoint-pos-wide : (q : ℚ) (0<q : 0ℚ < q) (q≤2 : q ≤ 2ℚ)
  → 0ℝ <ℝ sinDia (point q)
sinDiaPoint-pos-wide q 0<q q≤2 =
  ≈-<-respʳ (≈ℝ-sym (sinDiaPoint≈sinqW q (<⇒≤ 0<q) q≤2))
    (sinqW-pos q 0<q q≤2)

-- The diagonal sine is nonzero at every positive argument up to two.
--
-- 对角正弦在每个不超过二的正点上都非零。
sinDiaPoint-nonzero-wide : (q : ℚ) (0<q : 0ℚ < q) (q≤2 : q ≤ 2ℚ)
  → ¬ (sinDia (point q) ≈ℝ 0ℝ)
sinDiaPoint-nonzero-wide q 0<q q≤2 t≈0 =
  sinqW-nonzero q 0<q q≤2
    (≈ℝ-trans (≈ℝ-sym (sinDiaPoint≈sinqW q (<⇒≤ 0<q) q≤2)) t≈0)
