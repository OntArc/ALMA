------------------------------------------------------------------------
-- The logarithm of a reciprocal
--
-- 倒数的对数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.LogRecip where

open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; +ℝ-identityˡ; +ℝ-identityʳ; +ℝ-inverseʳ)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.LogMul using (log-mul-general)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-cong; log-total-one)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Order using (pos*pos; +ℝ-cong)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

-- A sum that vanishes has its second summand equal to the negated
-- first one.
--
-- 和为零时，第二个加数等于第一个加数的相反数。
sum-zero-right : ∀ a b → a +ℝ b ≈ℝ 0ℝ → b ≈ℝ negℝ a
sum-zero-right a b h =
  beginℝ
    b
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-identityʳ b) ⟩
    b +ℝ 0ℝ
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (+ℝ-inverseʳ a)) ⟩
    b +ℝ (a +ℝ negℝ a)
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc b a (negℝ a)) ⟩
    (b +ℝ a) +ℝ negℝ a
      ≈ℝ⟨ +ℝ-cong (+ℝ-comm b a) ≈ℝ-refl ⟩
    (a +ℝ b) +ℝ negℝ a
      ≈ℝ⟨ +ℝ-cong h ≈ℝ-refl ⟩
    0ℝ +ℝ negℝ a
      ≈ℝ⟨ +ℝ-identityˡ (negℝ a) ⟩
    negℝ a ∎ℝ

-- The logarithm of a product of a positive real and its reciprocal is
-- zero.
--
-- 正实数与其倒数之积的对数为零。
log-prod-zero : ∀ y → (0<y : 0ℝ <ℝ y) →
  logℝ-total (y *ℝ recipℝ y 0<y)
    (pos*pos y (recipℝ y 0<y) 0<y (recipℝ-pos y 0<y)) ≈ℝ 0ℝ
log-prod-zero y 0<y =
  ≈ℝ-trans
    (log-total-cong (y *ℝ recipℝ y 0<y) 1ℝ
      (pos*pos y (recipℝ y 0<y) 0<y (recipℝ-pos y 0<y)) 0ℝ<ℝ1ℝ
      (*ℝ-inverse-pos y 0<y))
    log-total-one

-- The logarithms of a positive real and of its reciprocal sum to zero.
--
-- 正实数与其倒数的对数之和为零。
log-sum-zero : ∀ y → (0<y : 0ℝ <ℝ y) →
  logℝ-total y 0<y +ℝ logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y) ≈ℝ 0ℝ
log-sum-zero y 0<y =
  ≈ℝ-trans (≈ℝ-sym (log-mul-general y (recipℝ y 0<y) 0<y (recipℝ-pos y 0<y)))
    (log-prod-zero y 0<y)

-- The logarithm of a reciprocal is the negated logarithm.
--
-- 倒数的对数等于对数的相反数。
log-recip : ∀ y → (0<y : 0ℝ <ℝ y) →
  logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y) ≈ℝ negℝ (logℝ-total y 0<y)
log-recip y 0<y =
  sum-zero-right (logℝ-total y 0<y) (logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y))
    (log-sum-zero y 0<y)
