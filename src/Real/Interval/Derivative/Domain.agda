------------------------------------------------------------------------
-- Right derivatives of functions defined on a domain
--
-- 定义域上的函数的右导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Domain where

open import Data.Product using (Σ; _×_)
open import Data.Rational using (ℚ; 0ℚ; _<_)

open import Real using (ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)

------------------------------------------------------------------------
-- The right derivative inside a domain
--
-- 定义域内的右导数

-- A partial function needs a proof of membership at every point where it
-- is evaluated, so the moved point carries its proof as a parameter
-- The residual is written inline rather than through a defined
-- subtraction: a defined residual is closed under `RealI`, so Agda has to
-- unfold it to expose the two endpoints of the comparison, and that
-- unfolding would drag the cut itself into every comparison
-- The membership proof stays a variable for the same reason
--
-- 偏函数在每一处被求值的点上都需要成员证明，故被移动的那个点把它的证明作为
-- 参数携带。
-- 残差直接写出而不经定义过的减法：定义过的残差对 `RealI` 封闭，Agda 必须
-- 展开它才能露出比较的两端，而这种展开会把割本身拖进每一次比较。
-- 成员证明保持为变量，也是同一个理由。
DerivAtʳ-dom : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
               (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l : RealI) → Set
DerivAtʳ-dom f x 0≤x l =
  ∀ k → Σ ℚ (λ d → (0ℚ < d) ×
    ∀ h (0<h : 0ℝ <ℝ h) (h<d : h <ℝ embedℚ d)
      (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
        ( ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) ≤ℝ embedℚ (ε k) *ℝ h )
        × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ h)) ≤ℝ ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) ) )
