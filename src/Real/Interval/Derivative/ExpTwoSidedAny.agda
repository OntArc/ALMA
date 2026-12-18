------------------------------------------------------------------------
-- The two-sided derivative of the exponential away from the origin
--
-- 指数在原点之外的双侧导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.ExpTwoSidedAny where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Derivative.Domain using
  (DerivAt-dom-at; deriv-two-sided)
open import Real.Interval.Derivative.ExpGeneral using (exp-deriv-any)
open import Real.Interval.Derivative.ExpLeftAny using (exp-deriv-left-any)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)

------------------------------------------------------------------------
-- Both sides at once
--
-- 两侧一并给出

-- The right-hand reading at a point of the domain and the left-hand
-- reading at the same point are combined by the framework lemma, each side
-- keeping the radius its own estimate needs.
--
-- 定义域一点处的右导数读法与同一点的左导数读法由框架引理合成，两侧各保留自己
-- 的估计所需的半径。
exp-deriv-two-sided-any : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAt-dom-at expℝ x 0≤x (expℝ x 0≤x)
exp-deriv-two-sided-any x 0≤x =
  deriv-two-sided expℝ x 0≤x (expℝ x 0≤x)
    (exp-deriv-any x 0≤x) (exp-deriv-left-any x 0≤x)
