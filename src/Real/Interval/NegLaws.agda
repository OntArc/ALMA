------------------------------------------------------------------------
-- Remaining algebraic laws for additive negation
--
-- 加法取负的剩余代数定律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.NegLaws where

open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Rational using (ℚ; _+_; _-_; ∣_∣) renaming (-_ to neg)
open import Data.Rational.Properties using (neg-distrib-+; ≤-reflexive; ≤-<-trans)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; sym; trans; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-diff-abs)
open import Real.IntervalEquiv using (centre)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (_+ℝ_; negℝ)
open import Real.Interval.ArithLaws using (negℝ-negℝ)
open import Real.Interval.Embed using (embedℚ-neg)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-trans)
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
-- Negation and equivalence
--
-- 取负与等价

-- Negation leaves the distance between the centres of one real unchanged.
--
-- 取负不改变同一个实数各中心之间的距离。
negℝ-centre-abs : (x y : RealI) (n : ℕ)
  → (∣ (centre (negℝ x) n - centre (negℝ y) n) ∣) ≡ (∣ (centre x n - centre y n) ∣)
negℝ-centre-abs x y n =
  trans (cong ∣_∣ (cong₂ _-_ (centre-neg x n) (centre-neg y n)))
        (neg-diff-abs (centre x n) (centre y n))

-- Equivalence is preserved by negation.
--
-- 等价关系被取负保持。
negℝ-cong : {x y : RealI} → x ≈ℝ y → negℝ x ≈ℝ negℝ y
negℝ-cong {x} {y} h k =
  proj₁ (h k) , λ n n≥ →
    ≤-<-trans (≤-reflexive (negℝ-centre-abs x y n)) (proj₂ (h k) n n≥)

------------------------------------------------------------------------
-- Negation and the rational embedding
--
-- 取负与有理嵌入

-- Negating the embedding of a negative rational returns the positive
-- embedding: embedℚ-neg moves the sign inside, and negℝ-negℝ cancels
-- the double negation.
--
-- 嵌入的负有理点取负后回到正嵌入：embedℚ-neg 把符号搬进嵌入内部，
-- negℝ-negℝ 消去双重取负。
neg-emb-neg : (q : ℚ) → negℝ (embedℚ (neg q)) ≈ℝ embedℚ q
neg-emb-neg q =
  ≈ℝ-trans (negℝ-cong (embedℚ-neg q)) (negℝ-negℝ (embedℚ q))
