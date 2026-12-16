------------------------------------------------------------------------
-- One-step monotonicity of alternating partial sums
--
-- 交错部分和的一步单调性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Series.Step where

open import Data.Nat using (ℕ; suc)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_) renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-monoʳ-≤; +-identityʳ; +-assoc; neg-antimono-≤
  ; neg-distribˡ-*; *-identityˡ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-0)
open import Real.Interval.Atan.Core using (sign; altSum; altSum-suc)
open import Real.Interval.Kit using (0≤diff)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.Order using (neg-one-mul)

-- A positive signed step adds the current term to the partial sum.
--
-- 正号步进把当前项加到部分和上。
altSum-suc-pos : (a : ℕ → ℚ) (d : ℕ) → sign d ≡ 1ℚ
  → altSum a (suc d) ≡ altSum a d + a d
altSum-suc-pos a d sd = begin
    altSum a (suc d)
  ≡⟨ altSum-suc a d ⟩
    altSum a d + sign d * a d
  ≡⟨ cong (λ z → altSum a d + z) (cong (λ z → z * a d) sd) ⟩
    altSum a d + 1ℚ * a d
  ≡⟨ cong (λ z → altSum a d + z) (*-identityˡ (a d)) ⟩
    altSum a d + a d
  ∎

-- A negative signed step adds the negated current term to the partial sum.
--
-- 负号步进把取负后的当前项加到部分和上。
altSum-suc-neg : (a : ℕ → ℚ) (d : ℕ) → sign d ≡ neg 1ℚ
  → altSum a (suc d) ≡ altSum a d + neg (a d)
altSum-suc-neg a d sd = begin
    altSum a (suc d)
  ≡⟨ altSum-suc a d ⟩
    altSum a d + sign d * a d
  ≡⟨ cong (λ z → altSum a d + z) (cong (λ z → z * a d) sd) ⟩
    altSum a d + neg 1ℚ * a d
  ≡⟨ cong (λ z → altSum a d + z) (neg-one-mul (a d)) ⟩
    altSum a d + neg (a d)
  ∎

-- A positive signed step raises the partial sum.
--
-- 带正号的步进抬高部分和。
altSum-step-up : (a : ℕ → ℚ) (d : ℕ)
               → 0ℚ ≤ a d → sign d ≡ 1ℚ
               → altSum a d ≤ altSum a (suc d)
altSum-step-up a d 0≤a sd = begin≤
    altSum a d
  ≤⟨ ≤-reflexive (sym (+-identityʳ (altSum a d))) ⟩
    altSum a d + 0ℚ
  ≤⟨ +-monoʳ-≤ (altSum a d) 0≤a ⟩
    altSum a d + a d
  ≤⟨ ≤-reflexive (sym (altSum-suc-pos a d sd)) ⟩
    altSum a (suc d)
  ≤∎

-- A negative signed step lowers the partial sum.
--
-- 带负号的步进压低部分和。
altSum-step-down : (a : ℕ → ℚ) (d : ℕ)
                 → 0ℚ ≤ a d → sign d ≡ neg 1ℚ
                 → altSum a (suc d) ≤ altSum a d
altSum-step-down a d 0≤a sd = begin≤
    altSum a (suc d)
  ≤⟨ ≤-reflexive (altSum-suc-neg a d sd) ⟩
    altSum a d + neg (a d)
  ≤⟨ +-monoʳ-≤ (altSum a d)
      (≤-trans (neg-antimono-≤ 0≤a) (≤-reflexive neg-0)) ⟩
    altSum a d + 0ℚ
  ≤⟨ ≤-reflexive (+-identityʳ (altSum a d)) ⟩
    altSum a d
  ≤∎

-- The sign flips at every step, which is definitional.
--
-- 符号每步翻转，这是定义性事实。
sign-suc : (d : ℕ) → sign (suc d) ≡ neg (sign d)
sign-suc d = refl

-- A positive step followed by a negative one raises the sum by the gap
-- between two consecutive terms.
--
-- 先正后负的一步把和抬高两项之差。
altSum-two-step-eq : (a : ℕ → ℚ) (d : ℕ) → sign d ≡ 1ℚ
                   → altSum a (suc (suc d)) ≡ altSum a d + (a d + neg (a (suc d)))
altSum-two-step-eq a d sd = begin
    altSum a (suc (suc d))
  ≡⟨ altSum-suc-neg a (suc d) (trans (sign-suc d) (cong neg sd)) ⟩
    altSum a (suc d) + neg (a (suc d))
  ≡⟨ cong (λ z → z + neg (a (suc d))) (altSum-suc-pos a d sd) ⟩
    (altSum a d + a d) + neg (a (suc d))
  ≡⟨ +-assoc (altSum a d) (a d) (neg (a (suc d))) ⟩
    altSum a d + (a d + neg (a (suc d)))
  ∎

-- Two steps of a decreasing series do not lower the sum.
--
-- 递减级数的两步不会压低和。
altSum-two-step-up : (a : ℕ → ℚ) (d : ℕ)
                   → (∀ n → a (suc n) ≤ a n) → 0ℚ ≤ a d
                   → sign d ≡ 1ℚ → altSum a d ≤ altSum a (suc (suc d))
altSum-two-step-up a d dec 0≤a sd = begin≤
    altSum a d
  ≤⟨ ≤-reflexive (sym (+-identityʳ (altSum a d))) ⟩
    altSum a d + 0ℚ
  ≤⟨ +-monoʳ-≤ (altSum a d) (0≤diff (dec d)) ⟩
    altSum a d + (a d + neg (a (suc d)))
  ≤⟨ ≤-reflexive (sym (altSum-two-step-eq a d sd)) ⟩
    altSum a (suc (suc d))
  ≤∎
