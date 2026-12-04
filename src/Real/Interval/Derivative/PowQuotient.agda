------------------------------------------------------------------------
-- The quotient by a shifted power
--
-- 除以平移幂的商
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.PowQuotient where

open import Data.Nat using (ℕ; suc)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.Derivative.Band using (InBand)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Pow using (pslope)
open import Real.Interval.Derivative.ProductBand using (band-self)
open import Real.Interval.Derivative.Quotient using (div-fun; div-inv; div-inv-sq; deriv-div-mono)
open import Real.Interval.Derivative.Recip using (above-pos)
open import Real.Interval.Derivative.RecipShift using
  (deriv-shift-pow; pow-shift-le; slope-nonNeg; slope-pos)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Pow using (_^ℝ_; ^ℝ-pos)

------------------------------------------------------------------------
-- The quotient rule at a shifted power
--
-- 平移幂上的商律

-- Dividing a differentiable function by a positive power of a shifted line
-- keeps the quotient rule, with the power-rule slope of the denominator in
-- place of a general one.
--
-- 可微函数除以平移直线的正幂仍取商律，分母斜率换成幂律斜率。
deriv-div-shift-pow :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (c : RealI) (0<c : 0ℝ <ℝ c)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ)
  (l : RealI) (0<l : 0ℝ <ℝ l)
  (Xb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (bx : InBand (f x 0≤x) Xb)
  (df : DerivAtʳ-dom f x 0≤x l) →
  DerivAtʳ-dom
    (div-fun f (λ y p → (y +ℝ c) ^ℝ suc n)
      (c ^ℝ suc n) (^ℝ-pos c 0<c (suc n))
      (λ y p → pow-shift-le c y p 0<c (suc n)))
    x 0≤x
    ((l *ℝ div-inv ((x +ℝ c) ^ℝ suc n)
              (above-pos (c ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
                (^ℝ-pos c 0<c (suc n)) (pow-shift-le c x 0≤x 0<c (suc n))))
      -ℝ ((f x 0≤x *ℝ pslope (x +ℝ c) n) *ℝ
          div-inv-sq ((x +ℝ c) ^ℝ suc n)
            (above-pos (c ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
              (^ℝ-pos c 0<c (suc n)) (pow-shift-le c x 0≤x 0<c (suc n)))))
deriv-div-shift-pow f c 0<c x 0≤x n l 0<l Xb 0≤Xb bx df =
  deriv-div-mono f (λ y p → (y +ℝ c) ^ℝ suc n) x 0≤x
    l (pslope (x +ℝ c) n) 0<l (slope-pos x c 0≤x 0<c n)
    Xb 0≤Xb bx
    (pslope (x +ℝ c) n) (c ^ℝ suc n)
    (band-self (pslope (x +ℝ c) n) (slope-nonNeg x c 0≤x 0<c n))
    (slope-nonNeg x c 0≤x 0<c n)
    (^ℝ-pos c 0<c (suc n))
    (λ y p → pow-shift-le c y p 0<c (suc n))
    df (deriv-shift-pow c 0<c x 0≤x n)
