------------------------------------------------------------------------
-- The obstruction to the point form and the sign below one
--
-- 点式的障碍与一以下的符号
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.LogSign where

open import Data.Empty using (⊥)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Elementary.Log using (log-total-strict-mono)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-one)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_; <-irrefl)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)

------------------------------------------------------------------------
-- The point form is not inhabited
--
-- 点式不被居住

-- A certificate whose function is the logarithm itself would need a
-- positivity family over the whole non-negative axis, and zero would then
-- be strictly positive, which the irreflexivity of the strict order
-- forbids.
--
-- 以对数本身为函数的证书，需要覆盖整条非负轴的正性族，而零于是必须严格为
-- 正，严格序的禁自反性禁止这一点。
no-global-pos : ((z : RealI) → 0ℝ ≤ℝ z → 0ℝ <ℝ z) → ⊥
no-global-pos W' = <-irrefl 0ℝ (W' 0ℝ (<-irrefl 0ℝ))

------------------------------------------------------------------------
-- The logarithm is negative below one
--
-- 一以下的对数为负

-- The multiplication law writes a factor as the exponential of its
-- logarithm, and the exponential only accepts a non-negative exponent.
-- Below one the logarithm is strictly negative, so that exponent does not
-- exist and the law's hypothesis cannot be dropped: every base-uniform
-- shift of the entry would need a logarithm law that survives here.
--
-- 乘法律把因子写成其对数的指数，而指数只接受非负指数。一以下对数严格为负，
-- 该指数不存在，定律的前提因此不可去掉：入口若要基统一地平移，就需要一条
-- 在这里也成立的对数定律。
log-below-one-neg :
  (b : RealI) (0<b : 0ℝ <ℝ b) (b<1 : b <ℝ 1ℝ) →
  logℝ-total b 0<b <ℝ 0ℝ
log-below-one-neg b 0<b b<1 =
  ≈-<-respʳ {x = logℝ-total b 0<b}
    {y = logℝ-total 1ℝ 0ℝ<ℝ1ℝ} {z = 0ℝ}
    log-total-one
    (log-total-strict-mono b 1ℝ 0<b 0ℝ<ℝ1ℝ b<1)

-- A point below one cannot have a non negative logarithm.
--
-- 低于一的点，其对数不可能非负。
log-below-one-not-nonNeg :
  (b : RealI) (0<b : 0ℝ <ℝ b) (b<1 : b <ℝ 1ℝ) →
  (0ℝ ≤ℝ logℝ-total b 0<b) → ⊥
log-below-one-not-nonNeg b 0<b b<1 0≤log =
  0≤log (log-below-one-neg b 0<b b<1)
