------------------------------------------------------------------------
-- Modulus alignment for the diagonal cosine
--
-- 对角余弦的模数对齐
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosDoubleModulus where

open import Data.Nat using (ℕ; suc; _⊔_) renaming (_≤_ to _≤ℕ_; _*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (0ℚ; 1ℚ; _+_; _-_; _<_; _≤_; ∣_∣)
open import Data.Rational.Properties using
  (≤-reflexive; ≤-refl; <⇒≤; <-≤-trans; +-mono-≤; +-identityʳ)
open import Relation.Binary.PropositionalEquality using (sym)

open import Base.RationalRing using (0<1)
open import Real using (CauchySeq; ε; 2ℚ; 2ℚ≡1+1; embed-pos→≥1)
open import Real.CauchyToInterval using (K; K-dom; M; μ≤M)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (_+ℝ_)
open import Real.Interval.Trig.CosDiag using
  (cosDiaConst; 0≤cosDiaConst; 2≤cosDiaConst; cosDiaSeq; cosDiaMod; cosDiaMod≡)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Reasoning.Nat using (beginℕ≤_; _≈ℕ⟨_⟩_; _≤ℕ⟨_⟩_; _≤ℕ∎)
open import Real.IntervalEquiv using (bound-w; centre; realI→cauchy)

------------------------------------------------------------------------
-- The level floor of the diagonal modulus
--
-- 对角模数的层数下界

-- One is below two.
--
-- 一不超过二。
1≤2ℚ : 1ℚ ≤ 2ℚ
1≤2ℚ = begin≤ 1ℚ
  ≤⟨ ≤-reflexive (sym (+-identityʳ 1ℚ)) ⟩
  1ℚ + 0ℚ
  ≤⟨ +-mono-≤ (≤-refl {1ℚ}) (<⇒≤ 0<1) ⟩
  1ℚ + 1ℚ
  ≤⟨ ≤-reflexive (sym 2ℚ≡1+1) ⟩
  2ℚ
  ≤∎

-- The merge constant of the diagonal cosine is at least one.
--
-- 对角余弦的合并常数不小于一。
1≤cosDiaConst : (x : RealI) → 1ℚ ≤ cosDiaConst x
1≤cosDiaConst x = begin≤ 1ℚ
  ≤⟨ 1≤2ℚ ⟩
  2ℚ
  ≤⟨ 2≤cosDiaConst x ⟩
  cosDiaConst x
  ≤∎

-- The merge constant of the diagonal cosine is positive.
--
-- 对角余弦的合并常数为正。
cosDiaConst-pos : (x : RealI) → 0ℚ < cosDiaConst x
cosDiaConst-pos x = <-≤-trans 0<1 (1≤cosDiaConst x)

-- The witness of the basis bound is at least one.
--
-- 基数界的见证至少为一。
1≤cosBasis : (x : RealI) → 1 ≤ℕ proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x))
1≤cosBasis x =
  embed-pos→≥1 (proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x)))
    (<-≤-trans (cosDiaConst-pos x)
      (proj₂ (bound-w (cosDiaConst x) (0≤cosDiaConst x))))

-- The diagonal modulus dominates its level.
--
-- 对角模数支配其层数。
cosDiaMod-lb : (x : RealI) (k : ℕ) → k ≤ℕ cosDiaMod x k
cosDiaMod-lb x k = beginℕ≤ k
  ≤ℕ⟨ NP.n≤1+n k ⟩
  suc k
  ≤ℕ⟨ step2 ⟩
  proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x)) *ℕ suc k
  ≤ℕ⟨ NP.n≤1+n (proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x)) *ℕ suc k) ⟩
  suc (proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x)) *ℕ suc k)
  ≤ℕ⟨ NP.≤-reflexive (sym (cosDiaMod≡ x k)) ⟩
  cosDiaMod x k
  ≤ℕ∎
  where
  step2 : suc k ≤ℕ proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x)) *ℕ suc k
  step2 = beginℕ≤ suc k
    ≈ℕ⟨ sym (NP.*-identityˡ (suc k)) ⟩
    1 *ℕ suc k
    ≤ℕ⟨ NP.*-mono-≤ (1≤cosBasis x) (NP.≤-refl {suc k}) ⟩
    proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x)) *ℕ suc k
    ≤ℕ∎

------------------------------------------------------------------------
-- Dominance of the sampling level
--
-- 采样层数的主导

-- The sampling level eventually dominates any fixed level.
--
-- 采样层数最终支配任一固定的层数。
M-dom : (w : CauchySeq) (μdom : (k : ℕ) → k ≤ℕ CauchySeq.μ w k) (j : ℕ)
  → Σ ℕ (λ N → (n : ℕ) → N ≤ℕ n → j ≤ℕ M w n)
M-dom w μdom j = j , λ n j≤n →
  NP.≤-trans (NP.≤-trans j≤n (K-dom n))
    (NP.≤-trans (μdom (K n)) (μ≤M w n))

------------------------------------------------------------------------
-- Alignment of the two diagonal samples
--
-- 两个对角样本的对齐

-- The cosine samples of a representative and of its double agree once
-- both moduli have been passed, so the two frozen arguments coincide.
--
-- 代表元与其自身相加的余弦样本，在两侧模数都越过之后一致，
-- 从而两个冻结自变量重合。
sample-align : (x : RealI) (j : ℕ)
  → Σ ℕ (λ N → (n : ℕ) → N ≤ℕ n
      → ∣ centre x (M (cosDiaSeq x) n) - centre x (M (cosDiaSeq (x +ℝ x)) n) ∣ < ε j)
sample-align x j =
  let
    w = realI→cauchy x
    N₁ = proj₁ (M-dom (cosDiaSeq x) (cosDiaMod-lb x) (CauchySeq.μ w j))
    h₁ = proj₂ (M-dom (cosDiaSeq x) (cosDiaMod-lb x) (CauchySeq.μ w j))
    N₂ = proj₁ (M-dom (cosDiaSeq (x +ℝ x)) (cosDiaMod-lb (x +ℝ x)) (CauchySeq.μ w j))
    h₂ = proj₂ (M-dom (cosDiaSeq (x +ℝ x)) (cosDiaMod-lb (x +ℝ x)) (CauchySeq.μ w j))
  in N₁ ⊔ N₂ , λ n N≤n →
       CauchySeq.cauchy w j (M (cosDiaSeq x) n) (M (cosDiaSeq (x +ℝ x)) n)
         (h₁ n (NP.≤-trans (NP.m≤m⊔n N₁ N₂) N≤n))
         (h₂ n (NP.≤-trans (NP.m≤n⊔m N₁ N₂) N≤n))
