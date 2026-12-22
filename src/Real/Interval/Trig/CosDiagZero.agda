------------------------------------------------------------------------
-- Sign facts for the diagonal cosine at embedded rationals
--
-- 对角余弦在嵌入有理点上的符号事实
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosDiagZero where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _<_)
import Data.Rational.Properties as RP
open import Data.Sum using (_⊎_)
open import Relation.Nullary.Negation using (¬_)

open import Real using (2ℚ)
open import Real.CauchyToInterval using (point)
open import Real.Interval using (embedℚ)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLaws using (≈-<-resp)
open import Real.Interval.Trig.CosDiag using (cosDia)
open import Real.Interval.Trig.CosDiagPoint using (cosDiaPoint≈cosqW)
open import Real.Interval.Trig.CosZeroRange using
  (cosqW-zero-locus; cosqW-neg-above; cosqW-no-zero-outside)
open import Real.Interval.Trig.ZeroBound using
  (q-lo2; 0≤q-lo2; q-lo2≤2; q-hi2; 0≤q-hi2; q-hi2≤2; cosW-pos-below; lo2-top
  ; hi2-floor; cosqW-lo2-bound; cosqW-hi2-bound; cosqW-hi2<lo2)

------------------------------------------------------------------------
-- Zero locus of the diagonal cosine at an embedded point
--
-- 嵌入点处对角余弦的零点位置

-- A zero at an embedded point can only sit inside the window.
--
-- 嵌入点处的零点只能落在窗口内部。
cosDiaPoint-zero-locus : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → cosDia (point q) ≈ℝ 0ℝ
  → (q-lo2 < q) × (q < q-hi2)
cosDiaPoint-zero-locus q 0≤q q≤2 c≈0 =
  cosqW-zero-locus q 0≤q q≤2
    (≈ℝ-trans (≈ℝ-sym (cosDiaPoint≈cosqW q 0≤q q≤2)) c≈0)

------------------------------------------------------------------------
-- Signs outside the window
--
-- 窗口之外的符号

-- Below the window the diagonal cosine is positive.
--
-- 窗口之下对角余弦为正。
cosDiaPoint-pos-below : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤lo2 : q ≤ q-lo2)
  → 0ℝ <ℝ cosDia (point q)
cosDiaPoint-pos-below q 0≤q q≤lo2 =
  ≈-<-respʳ
    (≈ℝ-sym (cosDiaPoint≈cosqW q 0≤q (RP.≤-trans q≤lo2 q-lo2≤2)))
    (cosW-pos-below q 0≤q q≤lo2)

-- Above the window the diagonal cosine is negative.
--
-- 窗口之上对角余弦为负。
cosDiaPoint-neg-above : (q : ℚ) (0≤q : 0ℚ ≤ q) (hi2≤q : q-hi2 ≤ q) (q≤2 : q ≤ 2ℚ)
  → cosDia (point q) <ℝ 0ℝ
cosDiaPoint-neg-above q 0≤q hi2≤q q≤2 =
  ≈-<-resp
    (≈ℝ-sym (cosDiaPoint≈cosqW q 0≤q q≤2))
    (cosqW-neg-above q 0≤q hi2≤q q≤2)

------------------------------------------------------------------------
-- Quantitative bracket at the fine endpoints
--
-- 细端点处的定量夹逼

-- The diagonal cosine at the lower endpoint is positive and capped by
-- the twelve-term ceiling.
--
-- 下端点处对角余弦为正，且不超过十二项的上界。
cosDiaPoint-lo2-bound :
  (0ℝ <ℝ cosDia (point q-lo2))
    × (cosDia (point q-lo2) ≤ℝ embedℚ lo2-top)
cosDiaPoint-lo2-bound =
  cosDiaPoint-pos-below q-lo2 0≤q-lo2 RP.≤-refl ,
  λ h →
    proj₂ cosqW-lo2-bound
      (≈-<-respʳ (cosDiaPoint≈cosqW q-lo2 0≤q-lo2 q-lo2≤2) h)

-- The diagonal cosine at the upper endpoint is negative and bounded
-- below by the twelve-term floor.
--
-- 上端点处对角余弦为负，且不小于十二项的下界。
cosDiaPoint-hi2-bound :
  (embedℚ hi2-floor ≤ℝ cosDia (point q-hi2))
    × (cosDia (point q-hi2) <ℝ 0ℝ)
cosDiaPoint-hi2-bound =
  (λ h →
    proj₁ cosqW-hi2-bound
      (≈-<-resp (cosDiaPoint≈cosqW q-hi2 0≤q-hi2 q-hi2≤2) h)) ,
  cosDiaPoint-neg-above q-hi2 0≤q-hi2 RP.≤-refl q-hi2≤2

-- The value at the upper endpoint lies strictly below the value at the
-- lower endpoint.
--
-- 上端点处的值严格低于下端点处的值。
cosDiaPoint-hi2<lo2 : cosDia (point q-hi2) <ℝ cosDia (point q-lo2)
cosDiaPoint-hi2<lo2 =
  ≈-<-respʳ
    (≈ℝ-sym (cosDiaPoint≈cosqW q-lo2 0≤q-lo2 q-lo2≤2))
    (≈-<-resp
      (≈ℝ-sym (cosDiaPoint≈cosqW q-hi2 0≤q-hi2 q-hi2≤2))
      cosqW-hi2<lo2)

-- Outside the fine bracket the diagonal cosine has no zero.
--
-- 细带之外对角余弦没有零点。
cosDiaPoint-no-zero-outside :
  (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → (q ≤ q-lo2) ⊎ (q-hi2 ≤ q)
  → ¬ (cosDia (point q) ≈ℝ 0ℝ)
cosDiaPoint-no-zero-outside q 0≤q q≤2 s c≈0 =
  cosqW-no-zero-outside q 0≤q q≤2 s
    (≈ℝ-trans
      (≈ℝ-sym (cosDiaPoint≈cosqW q 0≤q q≤2)) c≈0)
