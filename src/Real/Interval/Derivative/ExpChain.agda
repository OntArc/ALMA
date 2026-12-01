------------------------------------------------------------------------
-- The derivative of the exponential composed with a rising inner function
--
-- 指数与上升内层复合的导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.ExpChain where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-identityˡ; +ℝ-comm)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Chain using (deriv-chain-mono)
open import Real.Interval.Derivative.ExpGeneral using (exp-deriv-any)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using
  (expℝ-cong; expℝ-pos; expℝ-strict-mono)
open import Real.Interval.Elementary.ExpContinuous using (sub-pos-of-lt)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLaws using (<-+mono; ≈-<-resp)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ)

------------------------------------------------------------------------
-- Exponential of a strictly rising inner function
--
-- 严格上升内层的指数

-- The exponential differentiated at the inner value times the inner slope.
-- The inner rise supplies the right increment the outer derivative needs,
-- and congruence of the exponential carries the outer residual onto it.
--
-- 指数在内层取值处求导，再乘以内层斜率。内层上升提供外层导数所需的右增量，
-- 指数的同余则把外层残差搬到该处。
deriv-exp-comp :
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l : RealI) (0<l : 0ℝ <ℝ l)
  (0≤g : ∀ (y : RealI) (p : 0ℝ ≤ℝ y) → 0ℝ ≤ℝ g y p)
  (rise : ∀ (h : RealI) (0<h : 0ℝ <ℝ h) (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
            0ℝ <ℝ (g (x +ℝ h) 0≤x+h -ℝ g x 0≤x)) →
  (dg : DerivAtʳ-dom g x 0≤x l) →
  DerivAtʳ-dom (λ y p → expℝ (g y p) (0≤g y p)) x 0≤x
    (expℝ (g x 0≤x) (0≤g x 0≤x) *ℝ l)
deriv-exp-comp g x 0≤x l 0<l 0≤g rise dg =
  deriv-chain-mono expℝ g x 0≤x l (expℝ (g x 0≤x) (0≤g x 0≤x))
    0<l (expℝ-pos (g x 0≤x) (0≤g x 0≤x))
    (λ y y' p q y≈ → expℝ-cong y y' p q y≈)
    0≤g rise dg (exp-deriv-any (g x 0≤x) (0≤g x 0≤x))

------------------------------------------------------------------------
-- Strict increase from a positive difference
--
-- 由正差得严格上升

-- Adding a positive difference on the right pushes a point strictly up.
--
-- 在右侧加正差，把点严格推高。
lt-add-pos : (x h : RealI) → 0ℝ <ℝ h → x <ℝ x +ℝ h
lt-add-pos x h 0<h =
  let
    s0 : 0ℝ +ℝ x <ℝ h +ℝ x
    s0 = <-+mono 0ℝ h x 0<h

    s1 : x <ℝ h +ℝ x
    s1 = ≈-<-resp {x = 0ℝ +ℝ x} {y = x} (+ℝ-identityˡ x) s0

    s2 : x <ℝ x +ℝ h
    s2 = ≈-<-respʳ (+ℝ-comm h x) s1
  in
    s2

------------------------------------------------------------------------
-- The exponential as a nonnegative inner function
--
-- 以指数作为非负内层

-- Positivity reads off as nonnegativity, which is what an inner function
-- feeding the exponential has to supply.
--
-- 正性读作非负性，这正是喂给指数的内层所须提供的东西。
expℝ-nonNeg : (y : RealI) (p : 0ℝ ≤ℝ y) → 0ℝ ≤ℝ expℝ y p
expℝ-nonNeg y p = <⇒≤ℝ (expℝ-pos y p)

-- The exponential rises strictly, so its increment is a legitimate right
-- increment for the outer derivative.
--
-- 指数严格上升，故其增量可作为外层导数所需的右增量。
exp-rise : (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (h : RealI) (0<h : 0ℝ <ℝ h) (0≤x+h : 0ℝ ≤ℝ x +ℝ h)
  → 0ℝ <ℝ (expℝ (x +ℝ h) 0≤x+h -ℝ expℝ x 0≤x)
exp-rise x 0≤x h 0<h 0≤x+h =
  sub-pos-of-lt (expℝ x 0≤x) (expℝ (x +ℝ h) 0≤x+h)
    (expℝ-strict-mono x (x +ℝ h) 0≤x 0≤x+h (lt-add-pos x h 0<h))

------------------------------------------------------------------------
-- The exponential of the exponential
--
-- 指数的指数

-- The inner exponential supplies both the rising increment and the slope,
-- and the outer derivative is the exponential evaluated at the inner value.
--
-- 内层指数同时提供上升增量与斜率，外层导数则是内层取值处的指数。
deriv-exp-exp : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → expℝ (expℝ y p) (expℝ-nonNeg y p)) x 0≤x
    (expℝ (expℝ x 0≤x) (expℝ-nonNeg x 0≤x) *ℝ expℝ x 0≤x)
deriv-exp-exp x 0≤x =
  deriv-exp-comp expℝ x 0≤x (expℝ x 0≤x) (expℝ-pos x 0≤x)
    expℝ-nonNeg (exp-rise x 0≤x) (exp-deriv-any x 0≤x)

