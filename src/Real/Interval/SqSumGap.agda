------------------------------------------------------------------------
-- Tolerance budgets of a square sum and of a square difference
--
-- 平方和与平方差的容差预算
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.SqSumGap where

open import Data.Rational using (ℚ; _+_; _-_; _*_; _≤_; ∣_∣)
  renaming (-_ to neg)
open import Data.Rational.Properties using
  (+-assoc; +-comm; neg-distrib-+; ∣p+q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣; +-mono-≤
  ; ≤-reflexive)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; sym; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (sub-add-split)
open import Real.Interval.Kit using (sq-gap)
open import Real.Interval.Reasoning using (begin≤_; _≤∎; _≤⟨_⟩_; _≈⟨_⟩_)

------------------------------------------------------------------------
-- Splitting the difference of two square sums
--
-- 拆开两个平方和之差

-- The difference of the two square sums is the sum of the two differences
-- of squares, which is the shape the square-gap lemma acts on.
--
-- 两个平方和之差是两个平方差之和，这正是平方差引理作用的形状。
sum-sq-split : (a b c d : ℚ)
             → (a * a - c * c) + (b * b - d * d)
               ≡ a * a + b * b - (c * c + d * d)
sum-sq-split a b c d = begin
    (a * a - c * c) + (b * b - d * d)
      ≡⟨ +-assoc (a * a) (neg (c * c)) (b * b + neg (d * d)) ⟩
    a * a + (neg (c * c) + (b * b + neg (d * d)))
      ≡⟨ cong (a * a +_) (sym (+-assoc (neg (c * c)) (b * b) (neg (d * d)))) ⟩
    a * a + ((neg (c * c) + b * b) + neg (d * d))
      ≡⟨ cong (λ t → a * a + (t + neg (d * d))) (+-comm (neg (c * c)) (b * b)) ⟩
    a * a + ((b * b + neg (c * c)) + neg (d * d))
      ≡⟨ cong (a * a +_) (+-assoc (b * b) (neg (c * c)) (neg (d * d))) ⟩
    a * a + (b * b + (neg (c * c) + neg (d * d)))
      ≡⟨ sym (+-assoc (a * a) (b * b) (neg (c * c) + neg (d * d))) ⟩
    a * a + b * b + (neg (c * c) + neg (d * d))
      ≡⟨ cong ((a * a + b * b) +_) (sym (neg-distrib-+ (c * c) (d * d))) ⟩
    a * a + b * b - (c * c + d * d)
    ∎

------------------------------------------------------------------------
-- The square sum moves at most twice the single square gap
--
-- 平方和至多移动单个平方差的两倍

-- Two bases bounded by one constant and each apart from its partner by the
-- same tolerance leave the two square sums apart by the same single-square
-- budget taken twice.
--
-- 两个底数由同一常数界住、且各自与搭档相差同一容差时，两个平方和之差不超过
-- 单个平方差预算的两倍。
sqSumGap : (a b c d K δ : ℚ)
         → ∣ a ∣ ≤ K → ∣ b ∣ ≤ K → ∣ a - c ∣ ≤ δ → ∣ b - d ∣ ≤ δ
         → ∣ a * a + b * b - (c * c + d * d) ∣
           ≤ δ * (K + (K + δ)) + δ * (K + (K + δ))
sqSumGap a b c d K δ a≤K b≤K ac≤δ bd≤δ =
  begin≤ ∣ a * a + b * b - (c * c + d * d) ∣
    ≤⟨ ≤-reflexive (cong ∣_∣ (sym (sum-sq-split a b c d))) ⟩
    ∣ (a * a - c * c) + (b * b - d * d) ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (a * a - c * c) (b * b - d * d) ⟩
    ∣ a * a - c * c ∣ + ∣ b * b - d * d ∣
    ≤⟨ +-mono-≤ (sq-gap a c K δ a≤K ac≤δ) (sq-gap b d K δ b≤K bd≤δ) ⟩
    δ * (K + (K + δ)) + δ * (K + (K + δ))
    ≤∎

------------------------------------------------------------------------
-- The gap of a difference of squares
--
-- 平方差的差界

-- The difference of two squares subtracted by the difference of two partner
-- squares splits into a square gap plus a negated one, and the negation
-- leaves the absolute value untouched.
--
-- 两个平方之差减去两个搭档平方之差，拆成一个平方差加一个取了负的平方差；
-- 取负不改变绝对值。
sqDiffGap : (a b c d K δ : ℚ)
          → ∣ a ∣ ≤ K → ∣ b ∣ ≤ K → ∣ a - c ∣ ≤ δ → ∣ b - d ∣ ≤ δ
          → ∣ a * a - b * b - (c * c - d * d) ∣
            ≤ δ * (K + (K + δ)) + δ * (K + (K + δ))
sqDiffGap a b c d K δ a≤K b≤K ac≤δ bd≤δ =
  begin≤ ∣ a * a - b * b - (c * c - d * d) ∣
    ≈⟨ cong ∣_∣ (sub-add-split (a * a) (c * c) (neg (b * b)) (neg (d * d))) ⟩
    ∣ (a * a - c * c) + (neg (b * b) - neg (d * d)) ∣
    ≈⟨ cong (λ t → ∣ (a * a - c * c) + t ∣)
         (sym (neg-distrib-+ (b * b) (neg (d * d)))) ⟩
    ∣ (a * a - c * c) + neg (b * b - d * d) ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (a * a - c * c) (neg (b * b - d * d)) ⟩
    ∣ a * a - c * c ∣ + ∣ neg (b * b - d * d) ∣
    ≈⟨ cong (∣ a * a - c * c ∣ +_) (∣-p∣≡∣p∣ (b * b - d * d)) ⟩
    ∣ a * a - c * c ∣ + ∣ b * b - d * d ∣
    ≤⟨ +-mono-≤ (sq-gap a c K δ a≤K ac≤δ) (sq-gap b d K δ b≤K bd≤δ) ⟩
    δ * (K + (K + δ)) + δ * (K + (K + δ))
    ≤∎
