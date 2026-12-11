------------------------------------------------------------------------
-- Upper bounds for sine and cosine on the unit interval
--
-- 单位区间上正弦与余弦的上界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Upper where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _-_; _+_)
open import Data.Rational.Base using () renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; <⇒≤; <-irrefl; <-trans; <-≤-trans; +-assoc; +-comm
  ; +-identityˡ; +-identityʳ; +-monoˡ-<; +-monoʳ-<; +-mono-<)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; subst; subst₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (sub-shift-cancel)
open import Real using (CauchySeq)
open import Real.CauchyToInterval using (M; a; cauchy→realI)
open import Real.IntervalEquiv using (l; u)
open import Real.Interval using (RealI; embedℚ; δ; δ-pos)
open import Real.Interval.Arith using (1ℝ)
open import Real.Interval.Atan.Core using (altSum; altSum-bounds)
open import Real.Interval.Atan.Total using (one<half-pi)
open import Real.Interval.Exp.Ceil using (cauchy-l; cauchy-u)
open import Real.Interval.Node using (l-dyadic; u-dyadic)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (≤ℝ-<trans)
open import Real.Interval.Pi.Core using (half-pi)
open import Real.Interval.Reasoning using (_<⟨_⟩≤⟨_⟩≤[_])
open import Real.Interval.Trig.Term using
  (sinAbs; cosAbs; sinAbs-dec; cosAbs-dec; sinAbs-nonNeg; cosAbs-nonNeg)
open import Real.Interval.Trig.Order using
  (sinq; cosq; sinAbs-zero≡q; cosAbs-zero≡1; δ-double-pos)
open import Real.Interval.Trig.SinMonoReal using (sinSeq)
open import Real.Interval.Trig.MonoReal using (cosSeq)

------------------------------------------------------------------------
-- Shifting a level inequality by one more radius
--
-- 把层级不等式再左移一个半径

-- Adding one more radius to the difference side keeps the inequality
-- strict and moves the doubled radius to the left.
--
-- 在差的一侧再加一个半径，严格性保持，二倍半径随之移到左侧。
delta-shift : (d b a : ℚ) → d + b < a - d → b + (d + d) < a
delta-shift d b a h =
  subst (λ z → z < a)
    (begin
      (d + b) + d
        ≡⟨ +-assoc d b d ⟩
      d + (b + d)
        ≡⟨ cong (d +_) (+-comm b d) ⟩
      d + (d + b)
        ≡⟨ sym (+-assoc d d b) ⟩
      (d + d) + b
        ≡⟨ +-comm (d + d) b ⟩
      b + (d + d)
        ∎)
    (subst (λ z → (d + b) + d < z) (sub-shift-cancel a d)
      (+-monoˡ-< d h))

------------------------------------------------------------------------
-- Limits of bounded partial sums
--
-- 有界部分和的极限

-- A positive increment keeps every rational below its own right shift.
--
-- 正增量把每个有理数压在其自身的右移之下。
shifted-lt : (b d : ℚ) → 0ℚ < d → b < b + d
shifted-lt b d 0<d =
  subst (λ z → z < b + d) (+-identityʳ b) (+-monoʳ-< b 0<d)

-- A separating level would force a sampled partial sum above its own
-- bound, contradicting the bound at that level.
--
-- 分离层级会迫使某个采样部分和越过它自己的上界，与该层级上的上界
-- 矛盾。
level-refute : (x : CauchySeq) (b : ℚ) (hb : (n : ℕ) → a x n ≤ b) (n : ℕ)
             → u (embedℚ b) n < l (cauchy→realI x) n → ⊥
level-refute x b hb n h =
  <-irrefl refl
    (_<⟨_⟩≤⟨_⟩≤[_] b
      (shifted-lt b (δ n + δ n) (δ-double-pos n))
      (<⇒≤ (delta-shift (δ n) b (a x n)
        (subst₂ _<_ (u-dyadic b n) (cauchy-l x n) h)))
      (hb n))

-- A sequence whose sampled partial sums stay below a rational bound has
-- its real limit below that bound.
--
-- 采样部分和不超过有理上界的序列，其实数极限也不超过该上界。
limit≤bound : (x : CauchySeq) (b : ℚ) (hb : (n : ℕ) → a x n ≤ b)
            → cauchy→realI x ≤ℝ embedℚ b
limit≤bound x b hb (n , h) = level-refute x b hb n h

------------------------------------------------------------------------
-- Sine and cosine bounded by one
--
-- 正弦与余弦以一为界

-- The sine partial sums stay below the first coefficient, which is the
-- base itself.
--
-- 正弦部分和不超过首项系数，而首项系数就是底数本身。
sinq-partial≤q : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
               → (n : ℕ) → a (sinSeq q (<⇒≤ 0<q) q≤1) n ≤ q
sinq-partial≤q q 0<q q≤1 n =
  subst (λ z → a (sinSeq q (<⇒≤ 0<q) q≤1) n ≤ z) (sinAbs-zero≡q q)
    (proj₂ (altSum-bounds (sinAbs q) (sinAbs-dec q (<⇒≤ 0<q) q≤1)
      (sinAbs-nonNeg q (<⇒≤ 0<q)) (M (sinSeq q (<⇒≤ 0<q) q≤1) n)))

-- The cosine partial sums stay below the first coefficient, which is one.
--
-- 余弦部分和不超过首项系数，而首项系数是一。
cosq-partial≤1 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
               → (n : ℕ) → a (cosSeq q 0≤q q≤1) n ≤ 1ℚ
cosq-partial≤1 q 0≤q q≤1 n =
  subst (λ z → a (cosSeq q 0≤q q≤1) n ≤ z) (cosAbs-zero≡1 q)
    (proj₂ (altSum-bounds (cosAbs q) (cosAbs-dec q 0≤q q≤1)
      (cosAbs-nonNeg q 0≤q) (M (cosSeq q 0≤q q≤1) n)))

-- A rational at most one embeds below one.
--
-- 不超过一的有理数嵌入后低于一。
embedℚ≤one : (q : ℚ) (q≤1 : q ≤ 1ℚ) → embedℚ q ≤ℝ 1ℝ
embedℚ≤one q q≤1 (n , h) =
  <-irrefl refl
    (_<⟨_⟩≤⟨_⟩≤[_] 1ℚ
      (shifted-lt 1ℚ (δ n + δ n) (δ-double-pos n))
      (<⇒≤ (delta-shift (δ n) 1ℚ q
        (subst₂ _<_ (u-dyadic 1ℚ n)
          (trans (l-dyadic q n) (+-comm (neg (δ n)) q)) h)))
      q≤1)

-- Sine is at most one on the unit interval.
--
-- 正弦在单位区间上不超过一。
sinq≤1 : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
       → sinq q 0<q q≤1 ≤ℝ 1ℝ
sinq≤1 q 0<q q≤1 =
  ≤ℝ-trans
    (limit≤bound (sinSeq q (<⇒≤ 0<q) q≤1) q (sinq-partial≤q q 0<q q≤1))
    (embedℚ≤one q q≤1)

-- Cosine is at most one on the unit interval.
--
-- 余弦在单位区间上不超过一。
cosq≤1 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
       → cosq q 0≤q q≤1 ≤ℝ 1ℝ
cosq≤1 q 0≤q q≤1 =
  limit≤bound (cosSeq q 0≤q q≤1) 1ℚ (cosq-partial≤1 q 0≤q q≤1)

------------------------------------------------------------------------
-- Sine and cosine below π/2
--
-- 正弦与余弦低于 π/2

-- Sine values on the unit interval stay below π/2, since they stay below
-- one and one is below π/2.
--
-- 单位区间上的正弦值低于 π/2：它们不超过一，而一低于 π/2。
sinq<half-pi : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
             → sinq q 0<q q≤1 <ℝ half-pi
sinq<half-pi q 0<q q≤1 = ≤ℝ-<trans (sinq≤1 q 0<q q≤1) one<half-pi

-- Cosine values on the unit interval stay below π/2 for the same reason.
--
-- 单位区间上的余弦值出于同一理由低于 π/2。
cosq<half-pi : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
             → cosq q 0≤q q≤1 <ℝ half-pi
cosq<half-pi q 0≤q q≤1 = ≤ℝ-<trans (cosq≤1 q 0≤q q≤1) one<half-pi
