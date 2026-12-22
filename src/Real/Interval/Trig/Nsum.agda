------------------------------------------------------------------------
-- Constant and delta sums
--
-- 常序列与差序列的和
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Nsum where

open import Data.Nat using (_<_; suc; zero; ℕ)
import Data.Nat.Properties as NP
open import Data.Rational using (0ℚ; 1ℚ; _*_; _+_; _≤_; ℚ)
open import Data.Rational.Properties using
  (*-distribʳ-+; *-identityˡ; *-zeroˡ; +-identityʳ; +-identityˡ; +-mono-≤
  ; ≤-reflexive; ≤-trans)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; module ≡-Reasoning; refl; sym; trans)
open ≡-Reasoning

open import Real using (embed)
open import Real.Interval.Trig.Coeff using (nsumQ)
open import Real.Interval.Trig.CosDiagBound using (embed-suc)

------------------------------------------------------------------------
-- Shifting the count to the left factor
--
-- 把计数移到左因子上

-- Moving the count to the left factor turns the successor into an
-- addition.
--
-- 把计数移到左因子将后继写成加法。
step-eq : (n : ℕ) (c : ℚ) → embed n * c + c ≡ embed (suc n) * c
step-eq n c = sym (begin
  embed (suc n) * c
    ≡⟨ cong (_* c) (embed-suc n) ⟩
  (embed n + 1ℚ) * c
    ≡⟨ *-distribʳ-+ c (embed n) 1ℚ ⟩
  embed n * c + 1ℚ * c
    ≡⟨ cong (embed n * c +_) (*-identityˡ c) ⟩
  embed n * c + c
  ∎)

------------------------------------------------------------------------
-- The constant bound
--
-- 常数界

-- A sum of terms below a constant is below the count times the constant.
--
-- 每项不超过常数的和不超过项数乘以该常数。
nsumQ-const : (f : ℕ → ℚ) (c : ℚ) (n : ℕ)
  → (∀ i → i < n → f i ≤ c) → nsumQ f n ≤ embed n * c
nsumQ-const f c zero h = ≤-reflexive (sym (*-zeroˡ c))
nsumQ-const f c (suc n) h =
  ≤-trans
    (+-mono-≤
      (nsumQ-const f c n (λ i lt → h i (NP.m<n⇒m<1+n lt)))
      (h n (NP.n<1+n n)))
    (≤-reflexive (step-eq n c))

------------------------------------------------------------------------
-- Vanishing sums
--
-- 消失的和

-- A sum of vanishing summands vanishes.
--
-- 逐项消失的和为零。
nsumQ-zero : (f : ℕ → ℚ) (n : ℕ)
  → (∀ k → k < n → f k ≡ 0ℚ) → nsumQ f n ≡ 0ℚ
nsumQ-zero f zero h = refl
nsumQ-zero f (suc n) h =
  trans
    (cong₂ _+_
      (nsumQ-zero f n (λ k p → h k (NP.≤-trans p (NP.n≤1+n n))))
      (h n (NP.n<1+n n)))
    (+-identityˡ 0ℚ)

------------------------------------------------------------------------
-- A summand supported at one index
--
-- 单点支撑的被加项

-- The summand supported at index one.
--
-- 支撑在指标一处的被加项。
delta₁ : ℚ → ℕ → ℚ
delta₁ v zero = 0ℚ
delta₁ v (suc zero) = v
delta₁ v (suc (suc k)) = 0ℚ

-- The sum of a single supported summand is its value.
--
-- 单点支撑的被加项之和等于该值。
nsumQ-delta₁ : (v : ℚ) (n : ℕ)
  → nsumQ (delta₁ v) (suc (suc n)) ≡ v
nsumQ-delta₁ v zero =
  trans (cong (_+ v) (+-identityˡ 0ℚ)) (+-identityˡ v)
nsumQ-delta₁ v (suc n) =
  trans (cong (_+ 0ℚ) (nsumQ-delta₁ v n)) (+-identityʳ v)
