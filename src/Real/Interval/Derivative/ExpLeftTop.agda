------------------------------------------------------------------------
-- The left derivative of the exponential at the origin
--
-- 指数在原点处的左导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.ExpLeftTop where

open import Data.Nat using (ℕ)
open import Data.Product using (_,_)

open import Real using (ε; 0<ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using (negℝ-negℝ; +ℝ-identityˡ)
open import Real.Interval.Derivative.Domain using (DerivAtˡ-dom)
open import Real.Interval.Derivative.ExpLeftBudget using
  (E3≤E0; exp-left-res-upper; exp-left-res-lower; residual-at-upper
  ; residual-at-lower)
open import Real.Interval.Derivative.Mul using (sub-cong)
open import Real.Interval.Derivative.Precision using (k3)
open import Real.Interval.Elementary.ExpNeg using (expInv; nonNeg-neg)
open import Real.Interval.Elementary.ExpSigned using (0<-negℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-identityˡ)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ; <-≤ℝ-trans; ≤ℝ-resp-≈)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Shifting the residual across the origin
--
-- 把残差搬过原点

-- The residual of the right derivative is the residual of the left one.
--
-- 右导数的残差正是左导数的残差。
residual-shift : (h t : RealI) (0≤t : 0ℝ ≤ℝ t) (h≈ : h ≈ℝ negℝ t) →
  ((expInv t 0≤t -ℝ 1ℝ) -ℝ (1ℝ *ℝ h)) ≈ℝ ((expInv t 0≤t -ℝ 1ℝ) +ℝ t)
residual-shift h t 0≤t h≈ =
  beginℝ
    (expInv t 0≤t -ℝ 1ℝ) -ℝ (1ℝ *ℝ h)
      ≈ℝ⟨ sub-cong (expInv t 0≤t -ℝ 1ℝ) (expInv t 0≤t -ℝ 1ℝ)
            (1ℝ *ℝ h) (negℝ t) ≈ℝ-refl (≈ℝ-trans (*ℝ-identityˡ h) h≈) ⟩
    (expInv t 0≤t -ℝ 1ℝ) -ℝ negℝ t
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-negℝ t) ⟩
    (expInv t 0≤t -ℝ 1ℝ) +ℝ t
  ∎ℝ

------------------------------------------------------------------------
-- The two sides at the origin
--
-- 原点处的两侧

-- The residual shift at the point read off a negative increment.
--
-- 负增量所读出的点上的残差平移。
residual-shift-at : (k : ℕ) (h : RealI) (h<0 : h <ℝ 0ℝ)
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 k)))) →
  ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
    ≈ℝ ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) +ℝ negℝ h)
residual-shift-at k h h<0 h>negd =
  residual-shift h (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
    (≈ℝ-sym (negℝ-negℝ h))

-- The residual bounds of the deeper rung, read from above in the shape
-- the split consumes.
--
-- 更深一层折半的残差界，取分解所读的形状，自上读出。
residual-upper-at : (k : ℕ) (h : RealI) (h<0 : h <ℝ 0ℝ)
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 k)))) →
  ( (expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) +ℝ negℝ h
      ≤ℝ embedℚ (ε k) *ℝ negℝ h )
residual-upper-at k h h<0 h>negd =
  residual-at-upper k (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
    (0<-negℝ h h<0) (<-≤ℝ-trans h>negd (E3≤E0 (k3 k)))
    (exp-left-res-upper k (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
      (0<-negℝ h h<0) h>negd)
    (exp-left-res-lower k (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
      (0<-negℝ h h<0) h>negd)

-- The same bounds read from below.
--
-- 同样两条界自下读出。
residual-lower-at : (k : ℕ) (h : RealI) (h<0 : h <ℝ 0ℝ)
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 k)))) →
  ( negℝ (embedℚ (ε k) *ℝ negℝ h)
      ≤ℝ (expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) +ℝ negℝ h )
residual-lower-at k h h<0 h>negd =
  residual-at-lower k (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
    (0<-negℝ h h<0) (<-≤ℝ-trans h>negd (E3≤E0 (k3 k)))
    (exp-left-res-upper k (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
      (0<-negℝ h h<0) h>negd)
    (exp-left-res-lower k (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
      (0<-negℝ h h<0) h>negd)

------------------------------------------------------------------------
-- The left derivative at the origin
--
-- 原点处的左导数

-- The one-sided residuals at the origin, read as differences from the
-- increment itself.
--
-- 原点处的单侧残差，写成对增量本身的差。
exp-left-upper : (k : ℕ) (h : RealI) (h<0 : h <ℝ 0ℝ)
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 k)))) →
  ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
    ≤ℝ embedℚ (ε k) *ℝ negℝ h
exp-left-upper k h h<0 h>negd =
  ≤ℝ-resp-≈ (≈ℝ-sym (residual-shift-at k h h<0 h>negd)) ≈ℝ-refl
    (residual-upper-at k h h<0 h>negd)

-- The lower bound of the exponential quotient on the negative side.
--
-- 负侧指数商的下界。
exp-left-lower : (k : ℕ) (h : RealI) (h<0 : h <ℝ 0ℝ)
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 k)))) →
  ( 0ℝ -ℝ (embedℚ (ε k) *ℝ negℝ h) )
    ≤ℝ ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
exp-left-lower k h h<0 h>negd =
  ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (residual-shift-at k h h<0 h>negd))
    (≤ℝ-resp-≈ (≈ℝ-sym (+ℝ-identityˡ (negℝ (embedℚ (ε k) *ℝ negℝ h))))
      ≈ℝ-refl (residual-lower-at k h h<0 h>negd))

-- The left derivative of the exponential at the origin is one.
--
-- 指数在原点处的左导数为壹。
exp-deriv-left : DerivAtˡ-dom
  (λ h h<0 → expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))) 1ℝ 1ℝ
exp-deriv-left k =
  ε (k3 (k3 k)) , 0<ε (k3 (k3 k)) ,
  (λ h h<0 h>negd →
    (exp-left-upper k h h<0 h>negd , exp-left-lower k h h<0 h>negd))
