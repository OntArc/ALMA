------------------------------------------------------------------------
-- Lipschitz estimate for the total exponent on a nonneg base
--
-- 全指数在非负底上的 Lipschitz 估计
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Exp.TotalLip where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_)
open import Data.Rational.Properties using (≤-trans)

open import Base.RationalRing using (0≤1)
open import Real.Archimedean using (le-add-right)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (_+ℝ_)
open import Real.Interval.Equiv using (≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Exp.Core using (expq; expPartial)
open import Real.Interval.Exp.Lipschitz using (expq-lip; expPartial-bound)
open import Real.Interval.Exp.Order using (expPartial-le-param)
open import Real.Interval.Exp.Full using (expq-total; expq-total-nonNeg)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (≤ℝ-resp-≈)

------------------------------------------------------------------------
-- Shift estimate
--
-- 移位估计

-- The one-sided increment bound of escxpq-lip, transported to the total
-- exponent so that callers never mix the two branches.
--
-- 把 escxpq-lip 的单侧增量界搬到全指数上，使调用方不再混用两个分支。
expq-total-lip-shift : (p h : ℚ) (0≤p : 0ℚ ≤ p) (0≤h : 0ℚ ≤ h) (C : ℚ)
                       (bnd : (j : ℕ) → expPartial (p + h) j ≤ C) →
  expq-total (p + h) ≤ℝ expq-total p +ℝ embedℚ (h * (1ℚ + C))
expq-total-lip-shift p h 0≤p 0≤h C bnd =
  let 0≤ph : 0ℚ ≤ p + h
      0≤ph = ≤-trans 0≤p (le-add-right p h 0≤h)
      core = expq-lip p h 0≤p 0≤h 0≤ph C bnd
  in ≤ℝ-resp-≈ (≈ℝ-sym (expq-total-nonNeg (p + h) 0≤ph))
                (+ℝ-cong (≈ℝ-sym (expq-total-nonNeg p 0≤p)) ≈ℝ-refl)
                core

-- The same estimate with a constant read off a ceiling U above the
-- shifted base, so that a whole bracket shares one Lipschitz constant.
--
-- 同一估计，但常数由高于移位底的上界 U 读出，使整个括号共用一个
-- Lipschitz 常数。
expq-total-lip-ceil : (p h U : ℚ) (0≤p : 0ℚ ≤ p) (0≤h : 0ℚ ≤ h)
                      (ph≤U : p + h ≤ U) (0≤U : 0ℚ ≤ U)
                      (d : ℚ) (0<d : 0ℚ < d) →
  Σ ℚ (λ C → expq-total (p + h) ≤ℝ expq-total p +ℝ embedℚ (h * C))
expq-total-lip-ceil p h U 0≤p 0≤h ph≤U 0≤U d 0<d =
  let 0≤ph : 0ℚ ≤ p + h
      0≤ph = ≤-trans 0≤p (le-add-right p h 0≤h)
      B = proj₁ (expPartial-bound U 0≤U d 0<d)
      bndU = proj₂ (expPartial-bound U 0≤U d 0<d)
      bnd1 : (j : ℕ) → expPartial (p + h) j ≤ B
      bnd1 j = ≤-trans (expPartial-le-param (p + h) U 0≤ph ph≤U j) (bndU j)
      bnd : (j : ℕ) → expPartial (p + h) j ≤ B + 1ℚ
      bnd j = ≤-trans (bnd1 j) (le-add-right B 1ℚ 0≤1)
  in 1ℚ + (B + 1ℚ) , expq-total-lip-shift p h 0≤p 0≤h (B + 1ℚ) bnd
