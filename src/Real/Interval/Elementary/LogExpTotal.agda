------------------------------------------------------------------------
-- The logarithm inverts the total exponential, at every point
--
-- 对数在全域指数上逐点往返
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.LogExpTotal where

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; negℝ)
open import Real.Interval.ArithLaws using (negℝ-negℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-trans)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-pos)
open import Real.Interval.Elementary.ExpNeg using (nonNeg-neg)
open import Real.Interval.Elementary.ExpTotal using (expT; expT-eq; expT-pos)
open import Real.Interval.Elementary.LogInverse using (log-exp-roundtrip)
open import Real.Interval.Elementary.LogRecip using (log-recip)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-cong)
open import Real.Interval.Mul.Order using (≈-neg)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- The logarithm of the total exponential
--
-- 全域指数之上的对数

-- On the non-negative half the total exponential is the ordinary one,
-- so the roundtrip proved in `LogInverse` applies unchanged.
--
-- 非负半轴上全域指数就是通常的指数，故 `LogInverse` 的往返律原样适用。
log-expT-nonNeg : (x : RealI) (0≤x : 0ℝ ≤ℝ x) → logℝ-total (expT x) (expT-pos x) ≈ℝ x
log-expT-nonNeg x 0≤x =
  ≈ℝ-trans (log-total-cong (expT x) (expℝ x 0≤x) (expT-pos x) (expℝ-pos x 0≤x) (expT-eq x (inj₁ 0≤x))) (log-exp-roundtrip x 0≤x)

-- On the negative half the total exponential is the reciprocal of the
-- exponential at the mirror point, which is non-negative.
--
-- 负半轴上全域指数是镜像点处指数之倒数，而镜像点非负。
log-expT-total : (x : RealI) (x<0 : x <ℝ 0ℝ) → logℝ-total (expT x) (expT-pos x) ≈ℝ logℝ-total (recipℝ (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))) (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))) (recipℝ-pos (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))) (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))))
log-expT-total x x<0 = log-total-cong (expT x) (recipℝ (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))) (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))) (expT-pos x) (recipℝ-pos (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))) (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))) (expT-eq x (inj₂ x<0))

-- The logarithm of that reciprocal is the negated logarithm of the mirror
-- point, by the reciprocal identity for `log`.
--
-- 该倒数之上的对数等于镜像点对数的取负，由 `log` 的倒数恒等式给出。
log-expT-recip : (x : RealI) (x<0 : x <ℝ 0ℝ) → logℝ-total (recipℝ (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))) (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))) (recipℝ-pos (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))) (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))) ≈ℝ negℝ (logℝ-total (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))) (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))))
log-expT-recip x x<0 = log-recip (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))) (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))

-- The negated logarithm at the mirror point returns the argument itself,
-- because that point is non-negative and double negation is identity.
--
-- 镜像点对数的取负回到自变量本身，因该点非负且双重取负为恒等。
log-expT-mirror : (x : RealI) (x<0 : x <ℝ 0ℝ) → negℝ (logℝ-total (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))) (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))) ≈ℝ x
log-expT-mirror x x<0 = ≈ℝ-trans (≈-neg (log-exp-roundtrip (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))) (negℝ-negℝ x)

-- The three steps above compose into the roundtrip on the negative half.
--
-- 上述三步在负半轴上合成为往返律。
log-expT-neg : (x : RealI) (x<0 : x <ℝ 0ℝ) → logℝ-total (expT x) (expT-pos x) ≈ℝ x
log-expT-neg x x<0 =
  beginℝ
    logℝ-total (expT x) (expT-pos x)
  ≈ℝ⟨ log-expT-total x x<0 ⟩
    logℝ-total (recipℝ (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))) (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))) (recipℝ-pos (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))) (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))))
  ≈ℝ⟨ log-expT-recip x x<0 ⟩
    negℝ (logℝ-total (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))) (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))))
  ≈ℝ⟨ log-expT-mirror x x<0 ⟩
    x
  ∎ℝ

-- The logarithm inverts the total exponential, the sign of the argument
-- being given as data because the order of the reals is not decidable.
--
-- 对数在全域指数上往返；因实数序不可判定，自变量的符号作为数据给出。
log-expT : (x : RealI) (s : (0ℝ ≤ℝ x) ⊎ (x <ℝ 0ℝ)) → logℝ-total (expT x) (expT-pos x) ≈ℝ x
log-expT x (inj₁ 0≤x) = log-expT-nonNeg x 0≤x
log-expT x (inj₂ x<0) = log-expT-neg x x<0
