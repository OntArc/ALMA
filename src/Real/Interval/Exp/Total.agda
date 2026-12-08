------------------------------------------------------------------------
-- Total exponential: padded bracket arithmetic
--
-- 全指数：带余量括号的算术
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Exp.Total where

open import Data.Nat using (ℕ)
open import Data.Rational using (ℚ; 0ℚ; _+_; _*_; _≤_)
open import Data.Rational.Properties using
  (*-distribʳ-+; +-mono-≤; ≤-refl; ≤-trans)
open import Relation.Binary.PropositionalEquality using (subst; sym)

open import Real using (half)
open import Real.IntervalEquiv using (l; u; width)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (1ℝ; _+ℝ_)
open import Real.Interval.Exp.Full using (expq-total)
open import Real.Interval.Exp.Width using (expq-total-width)
open import Real.Interval.Kit using (halveQ)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (≤ℝ→l≤u)

------------------------------------------------------------------------
-- Halving a padded width
--
-- 带余量宽度的减半

-- If both parts of a padded width halve, so does their sum. This is the
-- arithmetic core of the nesting clause for a bracket whose width is a
-- value increment plus a representation error.
--
-- 若带余量宽度的两部分各自减半，其和也减半。这是「宽度由值增量与表示
-- 误差相加而成」的括号之嵌套条件的算术核心。
pad-halve :
  (w w' e e' : ℚ)
  → w' ≤ halveQ w → e' ≤ halveQ e
  → w' + e' ≤ halveQ (w + e)
pad-halve w w' e e' w'≤ e'≤ =
  subst (λ z → w' + e' ≤ z)
    (sym (*-distribʳ-+ half w e))
    (+-mono-≤ w'≤ e'≤)

------------------------------------------------------------------------
-- Lower endpoint against the padded upper endpoint
--
-- 下端点对带余量的上端点

-- The lower endpoint of the exponential at the upper argument never
-- exceeds the upper endpoint of the padded exponential at the lower
-- argument. This is the first half of the nesting estimate.
--
-- 以上端自变量取值的指数之下端点，不超过以下端自变量取值的带余量指数
-- 之上端点。这是嵌套估计的前一半。
l-exp≤u-exp-pad :
  (x : RealI) (E y : ℚ) (n : ℕ) (0≤y : 0ℚ ≤ y)
  (hlip : expq-total (width x n) ≤ℝ 1ℝ +ℝ embedℚ y)
  (ceil : expq-total (l x n) ≤ℝ embedℚ E)
  → l (expq-total (u x n)) n
    ≤ u (expq-total (l x n) +ℝ embedℚ (E * y)) n
l-exp≤u-exp-pad x E y n 0≤y hlip ceil =
  ≤ℝ→l≤u (expq-total-width x E y n 0≤y hlip ceil) n
