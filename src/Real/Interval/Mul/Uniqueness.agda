------------------------------------------------------------------------
-- Uniqueness of one-sided inverses in the multiplicative monoid
--
-- 乘法幺半群中单侧逆的唯一性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Mul.Uniqueness where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-assoc; *ℝ-identityˡ; *ℝ-identityʳ)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Left and right inverses of one element coincide
--
-- 同一元素的左逆与右逆相等

-- A two sided inverse of the same element is unique.
--
-- 同一元素的双侧逆唯一。
inverse-unique : (a b s : RealI) → a *ℝ s ≈ℝ 1ℝ → s *ℝ b ≈ℝ 1ℝ → a ≈ℝ b
inverse-unique a b s a*s s*b =
  beginℝ
    a
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-identityʳ a) ⟩
    a *ℝ 1ℝ
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym s*b) ⟩
    a *ℝ (s *ℝ b)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc a s b) ⟩
    (a *ℝ s) *ℝ b
      ≈ℝ⟨ *ℝ-cong a*s ≈ℝ-refl ⟩
    1ℝ *ℝ b
      ≈ℝ⟨ *ℝ-identityˡ b ⟩
    b
  ∎ℝ
