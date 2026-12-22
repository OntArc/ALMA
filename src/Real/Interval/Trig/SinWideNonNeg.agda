------------------------------------------------------------------------
-- Non-negativity of the diagonal and wide sine
--
-- 对角与宽正弦的非负性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinWideNonNeg where

open import Data.Empty using (⊥-elim)
open import Data.Rational using (0ℚ; 1ℚ; _<_; _≤_; ℚ)
open import Data.Rational.Properties using
  (<-cmp; <-≤-trans; <⇒≤; ≤-refl; ≤-trans; ≤⇒≯)
open import Function using (case_of_)
open import Relation.Binary using (Tri; tri<; tri>; tri≈)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; refl; sym)

open import Base.RationalRing using (0≤1)
open import Real using (2ℚ)
open import Real.CauchyToInterval using (point)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Kit using (≈ℝ-of-eq)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ; ≈⇒≤ℝ; ≤ℝ-resp-≈)
open import Real.Interval.Trig.Order using (sinq)
open import Real.Interval.Trig.SinDiaCong using (sinDia-cong)
open import Real.Interval.Trig.SinDiaReal using (sinDia)
open import Real.Interval.Trig.SinMonoReal using (sinq-mono)
open import Real.Interval.Trig.SinPoint using
  (sinDiaPoint-zero; sinDiaPoint≈sinqW)
open import Real.Interval.Trig.SinWide using (sinqW; sinqW≈sinq)
open import Real.Interval.Trig.SinWideLower using (sinqW-pos)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.IntervalEquiv using (centre)

------------------------------------------------------------------------
-- Wide non-negativity
--
-- 宽域非负性

-- The diagonal sine is non-negative at every positive argument up to two.
--
-- 对角正弦在每个不超过二的正点上都非负。
sinDiaPoint-nonNeg-wide : (q : ℚ) (0<q : 0ℚ < q) (q≤2 : q ≤ 2ℚ)
  → 0ℝ ≤ℝ sinDia (point q)
sinDiaPoint-nonNeg-wide q 0<q q≤2 =
  <⇒≤ℝ (≈-<-respʳ (≈ℝ-sym (sinDiaPoint≈sinqW q (<⇒≤ 0<q) q≤2))
    (sinqW-pos q 0<q q≤2))

------------------------------------------------------------------------
-- Closed window
--
-- 闭窗口

-- The diagonal sine is non-negative at every argument between zero and
-- two.
--
-- 对角正弦在每个介于零与二之间的点上都非负。
sinDiaPoint-nonNeg-all : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → 0ℝ ≤ℝ sinDia (point q)
sinDiaPoint-nonNeg-all q 0≤q q≤2 =
  case <-cmp 0ℚ q of λ
    { (tri< 0<q _ _) → sinDiaPoint-nonNeg-wide q 0<q q≤2
    ; (tri≈ _ q≡0 _) →
      ≈⇒≤ℝ (≈ℝ-sym (≈ℝ-trans
        (sinDia-cong (point q) (point 0ℚ)
          (≈ℝ-of-eq (point q) (point 0ℚ)
            (λ n → cong (λ z → centre z n) (cong point (sym q≡0)))))
        sinDiaPoint-zero))
    ; (tri> _ _ q<0) → ⊥-elim (≤⇒≯ 0≤q q<0)
    }

------------------------------------------------------------------------
-- Zero and non-negativity
--
-- 零点与非负性

-- The wide sine vanishes at the origin.
--
-- 宽正弦在原点处消失。
sinqW-zero : sinqW 0ℚ (≤-refl {0ℚ}) (unit≤2 0ℚ 0≤1) ≈ℝ 0ℝ
sinqW-zero =
  ≈ℝ-trans
    (≈ℝ-sym (sinDiaPoint≈sinqW 0ℚ (≤-refl {0ℚ}) (unit≤2 0ℚ 0≤1)))
    sinDiaPoint-zero

-- The wide sine is non-negative on the closed wide window.
--
-- 宽正弦在闭宽窗口上非负。
sinqW-nonNeg-wide : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → 0ℝ ≤ℝ sinqW q 0≤q q≤2
sinqW-nonNeg-wide q 0≤q q≤2 =
  ≤ℝ-resp-≈ {x = 0ℝ} {x' = 0ℝ}
    {y = sinDia (point q)} {y' = sinqW q 0≤q q≤2}
    ≈ℝ-refl (sinDiaPoint≈sinqW q 0≤q q≤2)
    (sinDiaPoint-nonNeg-all q 0≤q q≤2)

------------------------------------------------------------------------
-- The unit-interval bridge
--
-- 单位区间桥

-- The diagonal sine agrees with the unit sine at a nonnegative rational
-- point of the unit interval.
--
-- 对角正弦在单位区间的非负有理点上与单位正弦一致。
sinDiaPoint≈sinq : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → sinDia (point q) ≈ℝ sinq q 0<q q≤1
sinDiaPoint≈sinq q 0<q q≤1 =
  ≈ℝ-trans (sinDiaPoint≈sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1))
    (sinqW≈sinq q 0<q q≤1)

------------------------------------------------------------------------
-- Pointwise monotonicity
--
-- 点值单调性

-- The diagonal sine is monotone on the unit interval of rational points.
--
-- 对角正弦在有理点的单位区间上单调。
sinDiaPoint-mono≤ : (q r : ℚ) (0<q : 0ℚ < q) (q≤r : q ≤ r)
                    (r≤1 : r ≤ 1ℚ)
                  → sinDia (point q) ≤ℝ sinDia (point r)
sinDiaPoint-mono≤ q r 0<q q≤r r≤1 =
  ≤ℝ-resp-≈
    (≈ℝ-sym (sinDiaPoint≈sinq q 0<q (≤-trans q≤r r≤1)))
    (≈ℝ-trans
      (≈ℝ-sym (sinqW≈sinq r (<-≤-trans 0<q q≤r) r≤1))
      (≈ℝ-sym (sinDiaPoint≈sinqW r (<⇒≤ (<-≤-trans 0<q q≤r))
        (unit≤2 r r≤1))))
    (sinq-mono q r 0<q q≤r r≤1)

------------------------------------------------------------------------
-- Case split on the left endpoint
--
-- 左端点的分情形

-- The three comparisons of the left endpoint with zero are handled
-- separately.
--
-- 左端点与零的三种比较分别处理。
mono-closed-case : 
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
  → Tri (0ℚ < q) (0ℚ ≡ q) (q < 0ℚ)
  → sinDia (point q) ≤ℝ sinDia (point r)
mono-closed-case q r 0≤q q≤r r≤1 (tri< 0<q _ _) =
  sinDiaPoint-mono≤ q r 0<q q≤r r≤1
mono-closed-case q r 0≤q q≤r r≤1 (tri≈ _ refl _) =
  ≤ℝ-resp-≈
    {x = 0ℝ} {x' = sinDia (point q)}
    {y = sinDia (point r)} {y' = sinDia (point r)}
    (≈ℝ-sym (≈ℝ-trans
      (sinDia-cong (point q) (point 0ℚ)
        (≈ℝ-of-eq (point q) (point 0ℚ)
          (λ n → cong (λ z → centre z n) (sym (cong point refl)))))
      sinDiaPoint-zero))
    ≈ℝ-refl
    (sinDiaPoint-nonNeg-all r (≤-trans 0≤q q≤r) (unit≤2 r r≤1))
mono-closed-case q r 0≤q q≤r r≤1 (tri> _ _ q<0) =
  ⊥-elim (≤⇒≯ 0≤q q<0)

------------------------------------------------------------------------
-- Closed left endpoint
--
-- 闭左端点

-- The diagonal sine is monotone on points of the unit interval, allowing
-- the left endpoint to vanish.
--
-- 对角正弦在单位区间的点上单调，左端点允许取零。
sinDiaPoint-mono≤-closed : 
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
  → sinDia (point q) ≤ℝ sinDia (point r)
sinDiaPoint-mono≤-closed q r 0≤q q≤r r≤1 =
  mono-closed-case q r 0≤q q≤r r≤1 (<-cmp 0ℚ q)
