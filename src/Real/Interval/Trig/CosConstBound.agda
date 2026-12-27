------------------------------------------------------------------------
-- The cosine sum constant is an embedded natural number
--
-- 余弦和常数是一个自然数的嵌入

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosConstBound where

open import Data.Nat using (ℕ; suc)
  renaming (_+_ to _+ℕ_; _*_ to _*ℕ_; _^_ to _^ℕ_)
open import Data.Product using (Σ; _,_)
open import Data.Rational using (ℚ; 1ℚ; _+_; _*_) renaming (_≤_ to _≤ℚ_)
open import Data.Rational.Properties using (≤-reflexive; *-identityʳ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (embed; 2ℚ; embed-+-hom; embed-*-hom)
open import Real.IntervalEquiv using (recipPow2)
open import Real.Interval.Series.Bounds using (recipPow2-0)
open import Real.Interval.Trig.CosDiagBound using (coefK; cosDiaCoefConst; cosDiaSumConst)
open import Real.Interval.Trig.CosDiagTail using (diaW-const)

------------------------------------------------------------------------
-- The pieces are embedded natural numbers
--
-- 三个构件都是自然数的嵌入

-- The telescoping constant is four.
--
-- 望远镜化常数为四。
diaW-eq : diaW-const ≡ embed 4
diaW-eq = begin
  2ℚ * embed 2 * recipPow2 0
    ≡⟨ cong (λ (z : ℚ) → (2ℚ * embed 2) * z) recipPow2-0 ⟩
  (2ℚ * embed 2) * 1ℚ
    ≡⟨ *-identityʳ (2ℚ * embed 2) ⟩
  2ℚ * embed 2
    ≡⟨ sym (embed-*-hom 2 2) ⟩
  embed (2 *ℕ 2)
  ∎

-- The wide coefficient as a natural number.
--
-- 宽系数写成一个自然数。
coefKn : (B : ℕ) → ℕ
coefKn B = (2 *ℕ (3 +ℕ B)) *ℕ (B ^ℕ (2 *ℕ (3 +ℕ B)))

-- The wide coefficient is that natural number embedded.
--
-- 宽系数是该自然数的嵌入。
coefK-eq : (B : ℕ) → coefK B ≡ embed (coefKn B)
coefK-eq B = begin
  embed (2 *ℕ (3 +ℕ B)) * embed (B ^ℕ (2 *ℕ (3 +ℕ B)))
    ≡⟨ sym (embed-*-hom (2 *ℕ (3 +ℕ B)) (B ^ℕ (2 *ℕ (3 +ℕ B)))) ⟩
  embed (coefKn B)
  ∎

-- The middle coefficient as a natural number.
--
-- 中段系数写成一个自然数。
coefCn : (B : ℕ) → ℕ
coefCn B = (3 +ℕ B) *ℕ coefKn B +ℕ coefKn B *ℕ 4

-- The middle coefficient is that natural number embedded.
--
-- 中段系数是该自然数的嵌入。
coefConst-eq : (B : ℕ) → cosDiaCoefConst B ≡ embed (coefCn B)
coefConst-eq B = begin
  embed (3 +ℕ B) * coefK B + coefK B * diaW-const
    ≡⟨ cong₂ (λ (a b : ℚ) → a + b)
         (cong (λ (z : ℚ) → embed (3 +ℕ B) * z) (coefK-eq B))
         (cong (λ (z : ℚ) → z * diaW-const) (coefK-eq B)) ⟩
  embed (3 +ℕ B) * embed (coefKn B) + embed (coefKn B) * diaW-const
    ≡⟨ cong (λ (z : ℚ) → embed (3 +ℕ B) * embed (coefKn B) + embed (coefKn B) * z) diaW-eq ⟩
  embed (3 +ℕ B) * embed (coefKn B) + embed (coefKn B) * embed 4
    ≡⟨ cong₂ (λ (a b : ℚ) → a + b)
         (sym (embed-*-hom (3 +ℕ B) (coefKn B)))
         (sym (embed-*-hom (coefKn B) 4)) ⟩
  embed ((3 +ℕ B) *ℕ coefKn B) + embed (coefKn B *ℕ 4)
    ≡⟨ sym (embed-+-hom ((3 +ℕ B) *ℕ coefKn B) (coefKn B *ℕ 4)) ⟩
  embed (coefCn B)
  ∎

------------------------------------------------------------------------
-- The sum constant is bounded by an embedded natural number
--
-- 和常数由一个嵌入的自然数界住

-- The coefficient sum of a middle gap is an embedded natural number, so
-- it is dominated by an explicitly computable index.
--
-- 中段差的系数和是某个自然数的嵌入，因而被一个显式可算的下标压住。
cosDiaSumConst-bound : (N : ℕ) → Σ ℕ (λ J → cosDiaSumConst N ≤ℚ embed J)
cosDiaSumConst-bound N = (suc (coefCn (N +ℕ 2)) , ≤-reflexive eq)
  where
  eq : cosDiaSumConst N ≡ embed (suc (coefCn (N +ℕ 2)))
  eq = begin
    1ℚ + cosDiaCoefConst (N +ℕ 2)
      ≡⟨ cong (1ℚ +_) (coefConst-eq (N +ℕ 2)) ⟩
    1ℚ + embed (coefCn (N +ℕ 2))
      ≡⟨ sym (embed-+-hom 1 (coefCn (N +ℕ 2))) ⟩
    embed (1 +ℕ coefCn (N +ℕ 2))
    ∎
