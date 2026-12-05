------------------------------------------------------------------------
-- The halving chain of the precision at the real level
--
-- 精度折半链的实数层面读法
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Precision where

open import Data.Nat using (ℕ; suc; _*_)
open import Data.Rational.Properties using (<⇒≤)
open import Relation.Binary.PropositionalEquality using (cong; subst)

open import Real using (ε; 0<ε; ε-half)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_)
open import Real.Interval.Embed using (embedℚ-+)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (≤ℝ-refl; ≤ℝ-resp-≈; ≤ℝ-self-add)

------------------------------------------------------------------------
-- The halving chain of the precision, at the real level
--
-- 精度折半链的实数层面读法

-- Indices of the halving chain: each step doubles the level, so that
-- the precision at `k1 k` is half of the precision at `k`, and so on.
--
-- 折半链的层级：每进一步把层级加倍，故 `k1 k` 处的精度是 `k` 处精度的一半，
-- 依此类推。
k1 : ℕ → ℕ
k1 k = suc (2 * k)

k2 : ℕ → ℕ
k2 k = suc (2 * k1 k)

k3 : ℕ → ℕ
k3 k = suc (2 * k2 k)

-- The chain of embedded precisions, from the top precision down to the
-- deepest one.
--
-- 嵌入后的精度链，从顶层精度直到最深一层。
E0 : ℕ → RealI
E0 k = embedℚ (ε k)

E1 : ℕ → RealI
E1 k = embedℚ (ε (k1 k))

E2 : ℕ → RealI
E2 k = embedℚ (ε (k2 k))

E3 : ℕ → RealI
E3 k = embedℚ (ε (k3 k))

-- Halving at the real level: the two halves of a precision add up to it.
--
-- 实数层面的折半：某精度的两份半数相加回到该精度。
halve-two : (n : ℕ) →
  embedℚ (ε (suc (2 * n))) +ℝ embedℚ (ε (suc (2 * n))) ≈ℝ embedℚ (ε n)
halve-two n =
  subst (λ z → embedℚ (ε (suc (2 * n))) +ℝ embedℚ (ε (suc (2 * n))) ≈ℝ z)
    (cong embedℚ (ε-half n))
    (≈ℝ-sym (embedℚ-+ (ε (suc (2 * n))) (ε (suc (2 * n)))))

-- Halvings up from the third-level precision: two, four and eight copies
-- of it are the second-level, the first-level and the top precisions.
--
-- 从第三层精度向上的折半：它的两份、四份与八份分别是第二层、第一层与顶层精度。
p2 : (k : ℕ) → E3 k +ℝ E3 k ≈ℝ E2 k
p2 k = halve-two (k2 k)

p4 : (k : ℕ) →
  (E3 k +ℝ E3 k) +ℝ (E3 k +ℝ E3 k) ≈ℝ E1 k
p4 k = ≈ℝ-trans (+ℝ-cong (p2 k) (p2 k)) (halve-two (k1 k))

p8 : (k : ℕ) →
  ((E3 k +ℝ E3 k) +ℝ (E3 k +ℝ E3 k))
    +ℝ ((E3 k +ℝ E3 k) +ℝ (E3 k +ℝ E3 k)) ≈ℝ E0 k
p8 k = ≈ℝ-trans (+ℝ-cong (p4 k) (p4 k)) (halve-two k)

-- One halving rung is monotone: the first-level precision lies below the
-- top one.
--
-- 一次折半是单调的：第一层精度低于顶层精度。
E1≤E0 : (k : ℕ) → E1 k ≤ℝ E0 k
E1≤E0 k =
  ≤ℝ-trans
    (≤ℝ-self-add (E1 k) (E1 k)
      (embed-nonNeg (ε (k1 k)) (<⇒≤ (0<ε (k1 k)))))
    (≤ℝ-resp-≈ ≈ℝ-refl (halve-two k) (≤ℝ-refl {E1 k +ℝ E1 k}))
