------------------------------------------------------------------------
-- Remaining algebraic laws for additive negation
--
-- 加法取负的剩余代数定律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.NegLaws where

open import Data.Rational using (ℚ; _+_; _-_) renaming (-_ to neg)
open import Data.Rational.Properties using (neg-distrib-+)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; sym; trans; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive)
open import Real.IntervalEquiv using (centre)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (_+ℝ_; negℝ)
open import Real.Interval.Embed using (centre-embedℚ)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using (≈ℝ-of-eq)
open import Real.Interval.Node using (centre-add; centre-neg)

------------------------------------------------------------------------
-- Negation distributes over addition.
--
-- 取负对加法分配。
negℝ-+-distrib : (x y : RealI) →
  negℝ (x +ℝ y) ≈ℝ negℝ x +ℝ negℝ y
negℝ-+-distrib x y = ≈ℝ-of-eq _ _ λ n →
  begin
    centre (negℝ (x +ℝ y)) n
      ≡⟨ centre-neg (x +ℝ y) n ⟩
    neg (centre (x +ℝ y) n)
      ≡⟨ cong neg (centre-add x y n) ⟩
    neg (centre x n + centre y n)
      ≡⟨ neg-distrib-+ (centre x n) (centre y n) ⟩
    neg (centre x n) + neg (centre y n)
      ≡⟨ sym (cong₂ _+_ (centre-neg x n) (centre-neg y n)) ⟩
    centre (negℝ x) n + centre (negℝ y) n
      ≡⟨ sym (centre-add (negℝ x) (negℝ y) n) ⟩
    centre (negℝ x +ℝ negℝ y) n
  ∎

------------------------------------------------------------------------
-- Negation and the rational embedding
--
-- 取负与有理嵌入

-- Negating the embedding of a negative rational returns the positive
-- embedding: the centres agree pointwise, so the two nodes are equal.
--
-- 嵌入的负有理点取负后回到正嵌入：两者中心逐点相等，故两节点相等。
neg-emb-neg : (q : ℚ) → negℝ (embedℚ (neg q)) ≈ℝ embedℚ q
neg-emb-neg q = ≈ℝ-of-eq (negℝ (embedℚ (neg q))) (embedℚ q) λ n →
  begin
    centre (negℝ (embedℚ (neg q))) n
      ≡⟨ centre-neg (embedℚ (neg q)) n ⟩
    neg (centre (embedℚ (neg q)) n)
      ≡⟨ cong neg (centre-embedℚ (neg q) n) ⟩
    neg (neg q)
      ≡⟨ neg-involutive q ⟩
    q
      ≡⟨ sym (centre-embedℚ q n) ⟩
    centre (embedℚ q) n
  ∎
