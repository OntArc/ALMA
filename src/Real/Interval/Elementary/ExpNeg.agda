------------------------------------------------------------------------
-- The exponential at a negative logarithm
--
-- 负对数处的指数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.ExpNeg where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; negℝ)
open import Real.Interval.ArithLaws using (negℝ-0ℝ)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-pos; expℝ-cong)
open import Real.Interval.Elementary.Log using (exp-log-roundtrip)
open import Real.Interval.Elementary.LogRecip using (log-recip)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-nonPos; log-total-nonNeg)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLaws using (≈-<-resp)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (≤ℝ-neg; ≤ℝ-resp-≈; <⇒≤ℝ)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using
  (recipℝ-pos; recipℝ-cong; recipℝ-invol; recipℝ-1)
open import Real.Interval.RecipOrder using (recipℝ-strict-antitone-of)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

-- Negation maps a non-positive real to a non-negative one.
--
-- 取负把非正实数映为非负实数。
nonNeg-neg : (x : RealI) → x ≤ℝ 0ℝ → 0ℝ ≤ℝ negℝ x
nonNeg-neg x x≤0 =
  ≤ℝ-resp-≈ negℝ-0ℝ ≈ℝ-refl (≤ℝ-neg {x = x} {y = 0ℝ} x≤0)

-- The exponential at a non-negative argument, read as a real.
--
-- 非负自变量处的指数，作为实数读出。
expInv : (a : RealI) (0≤a : 0ℝ ≤ℝ a) → RealI
expInv a 0≤a = recipℝ (expℝ a 0≤a) (expℝ-pos a 0≤a)

-- A positive real below one has a reciprocal above one.
--
-- 小于一的正实数其倒数大于一。
one<recip : (y : RealI) (0<y : 0ℝ <ℝ y) (y<1 : y <ℝ 1ℝ) →
  1ℝ <ℝ recipℝ y 0<y
one<recip y 0<y y<1 =
  ≈-<-resp recipℝ-1 (recipℝ-strict-antitone-of y 1ℝ 0<y 0ℝ<ℝ1ℝ y<1)

-- The exponential of the negated logarithm is the reciprocal.
--
-- 负对数处的指数等于倒数。
exp-neg-log : (y : RealI) (0<y : 0ℝ <ℝ y) (y<1 : y <ℝ 1ℝ) →
  expℝ (negℝ (logℝ-total y 0<y))
        (nonNeg-neg (logℝ-total y 0<y) (log-total-nonPos y 0<y (<⇒≤ℝ y<1)))
    ≈ℝ recipℝ y 0<y
exp-neg-log y 0<y y<1 =
  ≈ℝ-trans
    (expℝ-cong (negℝ (logℝ-total y 0<y)) (logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y))
      (nonNeg-neg (logℝ-total y 0<y) (log-total-nonPos y 0<y (<⇒≤ℝ y<1)))
      (log-total-nonNeg (recipℝ y 0<y) (recipℝ-pos y 0<y)
        (<⇒≤ℝ (one<recip y 0<y y<1)))
      (≈ℝ-sym (log-recip y 0<y)))
    (exp-log-roundtrip (recipℝ y 0<y) (recipℝ-pos y 0<y) (one<recip y 0<y y<1))

-- Below one the round trip holds with the exponential read at the
-- negated logarithm.
--
-- 在一以下，往返等式以负对数处的指数成立。
exp-log-roundtrip-below-one : (y : RealI) (0<y : 0ℝ <ℝ y) (y<1 : y <ℝ 1ℝ) →
  expInv (negℝ (logℝ-total y 0<y))
         (nonNeg-neg (logℝ-total y 0<y) (log-total-nonPos y 0<y (<⇒≤ℝ y<1)))
    ≈ℝ y
exp-log-roundtrip-below-one y 0<y y<1 =
  beginℝ
    expInv (negℝ (logℝ-total y 0<y))
           (nonNeg-neg (logℝ-total y 0<y) (log-total-nonPos y 0<y (<⇒≤ℝ y<1)))
      ≈ℝ⟨ recipℝ-cong
             (expℝ (negℝ (logℝ-total y 0<y))
                   (nonNeg-neg (logℝ-total y 0<y)
                     (log-total-nonPos y 0<y (<⇒≤ℝ y<1))))
             (recipℝ y 0<y)
             (expℝ-pos (negℝ (logℝ-total y 0<y))
               (nonNeg-neg (logℝ-total y 0<y)
                 (log-total-nonPos y 0<y (<⇒≤ℝ y<1))))
             (recipℝ-pos y 0<y)
             (exp-neg-log y 0<y y<1) ⟩
    recipℝ (recipℝ y 0<y) (recipℝ-pos y 0<y)
      ≈ℝ⟨ recipℝ-invol y 0<y ⟩
    y ∎ℝ
