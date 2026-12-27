------------------------------------------------------------------------
-- Doubling at the real level: halving, and the doubled argument's unit window
--
-- 实数层的加倍：折半，以及二倍自变量的单位窗口
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosDoubleReal where

open import Data.Nat using (ℕ; suc; _⊔_) renaming (_≤_ to _≤ℕ_; _*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 1ℚ; _*_; _+_; _-_; _<_; _≤_; ∣_∣)
open import Data.Rational.Properties using
  (*-identityʳ; *-cancelˡ-≤-pos; ≤-trans; ≤-reflexive; ≤-<-trans)
open import Relation.Binary.PropositionalEquality using (sym; cong)

open import Real using (2ℚ; ε; embed-suc-pos)
open import Real.CauchyToInterval using (M)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_)
open import Real.Interval.Bounded using (bound)
open import Real.Interval.Kit using (add-self)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Limit using (centre-product-gap; eps-add-below)
open import Real.Interval.Node using (centre-add; centre-sub)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.CosAddGap using (diff-diff-le)
open import Real.Interval.Trig.CosBase using (abs-centre≤two)
open import Real.Interval.Trig.CosDiag using (cosDia; cosDiaSeq)
open import Real.Interval.Trig.CosDiaClose using (abs-double)
open import Real.Interval.Trig.SinDiaReal using (sinDia)
open import Real.IntervalEquiv using (centre)

------------------------------------------------------------------------
-- Halving an estimate
--
-- 折半估计

-- A rational whose double is at most two is at most one: the doubling is
-- rewritten as a multiplication by two and the positive factor is cancelled.
--
-- 二倍不超过二的有理数不超过一：加倍写成乘二，再消去正因子二。
halve-of-double : (a : ℚ) → a + a ≤ 2ℚ → a ≤ 1ℚ
halve-of-double a a2≤2 =
  *-cancelˡ-≤-pos 2ℚ {{embed-suc-pos {1}}}
    (begin≤ (2ℚ * a) ≈⟨ sym (add-self a) ⟩
     a + a           ≤⟨ a2≤2 ⟩
     2ℚ              ≈⟨ sym (*-identityʳ 2ℚ) ⟩
     2ℚ * 1ℚ         ≤∎)

------------------------------------------------------------------------
-- The sampled centre at the doubled argument
--
-- 二倍自变量上的采样中心

-- The sampled centre of the argument of a doubled real lies in the unit
-- interval: the centre of the doubled argument is twice the centre of the
-- argument, and the doubled argument is within the width-two window.
--
-- 二倍自变量处，其自变量的采样中心落在单位区间内：二倍自变量的中心是自变量
-- 中心的两倍，而二倍自变量本身在宽度二的窗口内。
centre-half-of-double : (x : RealI) (xb : bound (x +ℝ x) ≤ 2ℚ) (n : ℕ)
  → ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣ ≤ 1ℚ
centre-half-of-double x xb n =
  let
    m = M (cosDiaSeq (x +ℝ x)) n
    q : ℚ
    q = centre x m
  in halve-of-double ∣ q ∣
       (begin≤ (∣ q ∣ + ∣ q ∣)
          ≈⟨ sym (abs-double q) ⟩
        ∣ q + q ∣
          ≈⟨ cong ∣_∣ (sym (centre-add x x m)) ⟩
        ∣ centre (x +ℝ x) m ∣
          ≤⟨ abs-centre≤two (x +ℝ x) m xb ⟩
        2ℚ
          ≤∎)

------------------------------------------------------------------------
-- The squared difference of the diagonal samples
--
-- 对角样本的平方差

-- The centre of a squared difference differs from the squared difference
-- of the centres by the two product gaps.
--
-- 平方差的中心与中心之平方差，相差两个乘积间隙。
diagSq-le : (x : RealI) (n : ℕ)
  → ∣ centre (cosDia x *ℝ cosDia x -ℝ sinDia x *ℝ sinDia x) n
      - (centre (cosDia x) n * centre (cosDia x) n
         - centre (sinDia x) n * centre (sinDia x) n) ∣
    ≤ ∣ centre (cosDia x *ℝ cosDia x) n
          - centre (cosDia x) n * centre (cosDia x) n ∣
      + ∣ centre (sinDia x *ℝ sinDia x) n
          - centre (sinDia x) n * centre (sinDia x) n ∣
diagSq-le x n =
  ≤-trans
    (≤-reflexive
      (cong (λ z → ∣ z
        - (centre (cosDia x) n * centre (cosDia x) n
           - centre (sinDia x) n * centre (sinDia x) n) ∣)
        (centre-sub (cosDia x *ℝ cosDia x) (sinDia x *ℝ sinDia x) n)))
    (diff-diff-le (centre (cosDia x *ℝ cosDia x) n)
      (centre (sinDia x *ℝ sinDia x) n)
      (centre (cosDia x) n * centre (cosDia x) n)
      (centre (sinDia x) n * centre (sinDia x) n))

-- The centre of the squared difference of two diagonal samples equals the
-- squared difference of the centres, up to a tolerance.
--
-- 对角样本平方差的中心等于其中心之平方差，误差在容差之内。
diagSq-gap : (x : RealI) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia x *ℝ cosDia x -ℝ sinDia x *ℝ sinDia x) n
          - (centre (cosDia x) n * centre (cosDia x) n
             - centre (sinDia x) n * centre (sinDia x) n) ∣
        < ε k)
diagSq-gap x k =
  NC ⊔ NS , λ n N≤n →
    ≤-<-trans (diagSq-le x n)
      (eps-add-below _ _ k
        (hC n (NP.≤-trans (NP.m≤m⊔n NC NS) N≤n))
        (hS n (NP.≤-trans (NP.m≤n⊔m NC NS) N≤n)))
  where
  j : ℕ
  j = suc (2 *ℕ k)

  NC : ℕ
  NC = proj₁ (centre-product-gap (cosDia x) (cosDia x) j)

  hC : ∀ n → NC ≤ℕ n
     → ∣ centre (cosDia x *ℝ cosDia x) n
         - centre (cosDia x) n * centre (cosDia x) n ∣ < ε j
  hC = proj₂ (centre-product-gap (cosDia x) (cosDia x) j)

  NS : ℕ
  NS = proj₁ (centre-product-gap (sinDia x) (sinDia x) j)

  hS : ∀ n → NS ≤ℕ n
     → ∣ centre (sinDia x *ℝ sinDia x) n
         - centre (sinDia x) n * centre (sinDia x) n ∣ < ε j
  hS = proj₂ (centre-product-gap (sinDia x) (sinDia x) j)
