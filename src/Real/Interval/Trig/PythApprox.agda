------------------------------------------------------------------------
-- Squaring, Pythagoras approximation and centre alignment
--
-- 平方、勾股近似与中心对齐
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.PythApprox where

open import Data.Nat using (ℕ; suc; _⊔_)
  renaming (_≤_ to _≤ℕ_; _*_ to _*ℕ_; _+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _*_; _+_; _-_; _<_; _≤_; ∣_∣)
open import Data.Rational.Properties using
  (0≤∣p∣; *-comm; *-identityʳ; *-cancelˡ-≤-pos; ≤-refl; ≤-trans; ≤-reflexive
  ; ≤-<-trans; <⇒≤; +-mono-≤; +-identityˡ)
open import Relation.Binary.PropositionalEquality using
  (sym; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1)
open import Real using
  (0<ε; 2ℚ; 2ℚ≡1+1; module CauchySeq; ε; embed; embed-mono-≤; embed-suc-pos)
open import Real.Archimedean using (ε-≤-1; ε-scale)
open import Real.CauchyToInterval using (M)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; abs-swap; add-self; le-plus; sq-gap; tri-diff)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Limit using (centre-product-gap; eps-add-below)
open import Real.Interval.Node using (centre-add; centre-sub)
open import Real.Interval.Rational using (mag)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Trig.CosAddGap using (diff-diff-le)
open import Real.Interval.Trig.CosDiag using (cosDia; cosDiaSeq)
open import Real.Interval.Trig.CosDoubleCentre using
  (centre-mag-cosqW; centre-mag-sinqW; 0≤double-abs)
open import Real.Interval.Trig.CosDiaClose using
  (abs-double; cosDia-gap-centre; cosqW-eq; cosqWAt; cosqWAt-centre; doubleCentre
  ; doubleCentre-eq; three-parts)
open import Real.Interval.Trig.DoubleDepth using
  (cosqW-depth-close; sinqW-depth-close)
open import Real.Interval.Trig.Limit using (ε-level)
open import Real.Interval.Trig.Order using (cosqW)
open import Real.Interval.Trig.RepBound using (abs-centre≤two-mag)
open import Real.Interval.Trig.SinDiaClose using
  (sinDia-gap-centre; sinqWAt; sinqWAt-centre)
open import Real.Interval.Trig.SinDiaReal using (sinDia; sinDiaSeq)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.IntervalEquiv using (bound-w; centre)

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
-- interval once the doubled argument's centre is bounded by two: the sampled
-- centre doubles, and the doubling is cancelled by the halving.
--
-- 二倍自变量的中心被二界住时，其自变量的采样中心落在单位区间内：采样中心加倍，
-- 再被折半消去。
centre-half-of-double-c : (x : RealI) (cb : (m : ℕ) → ∣ centre (x +ℝ x) m ∣ ≤ 2ℚ) (n : ℕ)
  → ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣ ≤ 1ℚ
centre-half-of-double-c x cb n =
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
          ≤⟨ cb m ⟩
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

------------------------------------------------------------------------
-- The depth bridge of the wide cosine
--
-- 宽域余弦的深度桥

-- Inside the unit window the gap of two squares is bounded by the gap of
-- the bases times the fixed constant one plus one plus one.
--
-- 在单位窗内，两个平方之差由两底之差乘以固定常数「一加一加一」界住。
sq-close-unit : (a b δ : ℚ)
  → 0ℚ ≤ δ → δ ≤ 1ℚ
  → ∣ a ∣ ≤ 1ℚ → ∣ b ∣ ≤ 1ℚ → ∣ a - b ∣ ≤ δ
  → ∣ a * a - b * b ∣ ≤ δ * (1ℚ + (1ℚ + 1ℚ))
sq-close-unit a b δ 0≤δ δ≤1 a≤1 b≤1 ab≤δ =
  ≤-trans (sq-gap a b 1ℚ δ a≤1 ab≤δ)
    (*-mono-≤-nonNeg 0≤δ (≤-refl {δ}) 0≤K K≤3)
  where
  0≤K : 0ℚ ≤ 1ℚ + (1ℚ + δ)
  0≤K = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
          (+-mono-≤ 0≤1 (+-mono-≤ 0≤1 0≤δ))

  K≤3 : 1ℚ + (1ℚ + δ) ≤ 1ℚ + (1ℚ + 1ℚ)
  K≤3 = +-mono-≤ (≤-refl {1ℚ}) (+-mono-≤ (≤-refl {1ℚ}) δ≤1)

------------------------------------------------------------------------
-- The cosine factor at the doubled depth
--
-- 二倍深度处的余弦因子

-- The wide cosine centre at the doubled sampling depth is the centre of
-- the diagonal cosine, to any tolerance.
--
-- 二倍采样深度处的宽域余弦中心等于对角余弦的中心，误差在任意容差之内。
cos-cen-close :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
          - centre (cosDia x) n ∣ < ε k)
cos-cen-close x xb k = N , step
  where
  J : ℕ
  J = suc (2 *ℕ k)

  N₁ : ℕ
  N₁ = proj₁ (cosqW-depth-close x xb J)

  h₁ : ∀ n → N₁ ≤ℕ n
     → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq x) n) ∣
                   (0≤∣p∣ (centre x (M (cosDiaSeq x) n)))
                   (abs-centre≤two-mag x (M (cosDiaSeq x) n) xb)) n
         - centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n ∣ < ε J
  h₁ = proj₂ (cosqW-depth-close x xb J)

  N₂ : ℕ
  N₂ = proj₁ (cosDia-gap-centre x xb J)

  h₂ : ∀ n → N₂ ≤ℕ n
     → ∣ centre (cosDia x) n - cosqWAt x xb n ∣ < ε J
  h₂ = proj₂ (cosDia-gap-centre x xb J)

  N : ℕ
  N = N₁ ⊔ N₂

  step : ∀ n → N ≤ℕ n
       → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
           - centre (cosDia x) n ∣ < ε k
  step n N≤n =
    let
      c₁ : ℚ
      c₁ = centre x (M (cosDiaSeq x) n)
      c₂ : ℚ
      c₂ = centre x (M (cosDiaSeq (x +ℝ x)) n)
      W₁ : ℚ
      W₁ = centre (cosqW ∣ c₁ ∣ (0≤∣p∣ c₁)
                     (abs-centre≤two-mag x (M (cosDiaSeq x) n) xb)) n
      W₂ : ℚ
      W₂ = centre (cosqW ∣ c₂ ∣ (0≤∣p∣ c₂)
                     (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
      D : ℚ
      D = centre (cosDia x) n
      N₁≤n : N₁ ≤ℕ n
      N₁≤n = NP.≤-trans (NP.m≤m⊔n N₁ N₂) N≤n
      N₂≤n : N₂ ≤ℕ n
      N₂≤n = NP.≤-trans (NP.m≤n⊔m N₁ N₂) N≤n
      g₁a : ∣ W₁ - W₂ ∣ < ε J
      g₁a = h₁ n N₁≤n
      g₁ : ∣ W₂ - W₁ ∣ < ε J
      g₁ = ≤-<-trans (≤-reflexive (abs-swap W₂ W₁)) g₁a
      h₂' : ∣ D - W₁ ∣ < ε J
      h₂' = ≤-<-trans
              (≤-reflexive (cong (λ z → ∣ D - z ∣) (sym (cosqWAt-centre x xb n))))
              (h₂ n N₂≤n)
      g₂ : ∣ W₁ - D ∣ < ε J
      g₂ = ≤-<-trans (≤-reflexive (abs-swap W₁ D)) h₂'
      sum : ∣ W₂ - W₁ ∣ + ∣ W₁ - D ∣ < ε k
      sum = eps-add-below _ _ k g₁ g₂
    in ≤-<-trans (tri-diff W₂ W₁ D) sum

------------------------------------------------------------------------
-- The sine factor at the doubled depth
--
-- 二倍深度处的正弦因子

-- The wide sine centre at the doubled sampling depth is the centre of the
-- diagonal sine, to any tolerance.
--
-- 二倍采样深度处的宽域正弦中心等于对角正弦的中心，误差在任意容差之内。
sin-cen-close :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
          - centre (sinDia x) n ∣ < ε k)
sin-cen-close x xb k = N , step
  where
  J : ℕ
  J = suc (2 *ℕ k)

  N₁ : ℕ
  N₁ = proj₁ (sinqW-depth-close x xb J)

  N₂ : ℕ
  N₂ = proj₁ (sinDia-gap-centre x xb J)

  h₂ : ∀ n → N₂ ≤ℕ n
     → ∣ centre (sinDia x) n - sinqWAt x xb n ∣ < ε J
  h₂ = proj₂ (sinDia-gap-centre x xb J)

  N : ℕ
  N = N₁ ⊔ N₂

  step : ∀ n → N ≤ℕ n
       → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
           - centre (sinDia x) n ∣ < ε k
  step n N≤n =
    let
      c₂ : ℚ
      c₂ = centre x (M (sinDiaSeq (x +ℝ x)) n)
      W₁ : ℚ
      W₁ = centre (sinqW ∣ centre x (M (sinDiaSeq x) n) ∣
                     (0≤∣p∣ (centre x (M (sinDiaSeq x) n)))
                     (abs-centre≤two-mag x (M (sinDiaSeq x) n) xb)) n
      W₂ : ℚ
      W₂ = centre (sinqW ∣ c₂ ∣ (0≤∣p∣ c₂)
                     (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
      D : ℚ
      D = centre (sinDia x) n
      N₁≤n : N₁ ≤ℕ n
      N₁≤n = NP.≤-trans (NP.m≤m⊔n N₁ N₂) N≤n
      N₂≤n : N₂ ≤ℕ n
      N₂≤n = NP.≤-trans (NP.m≤n⊔m N₁ N₂) N≤n
      g₁a : ∣ W₁ - W₂ ∣ < ε J
      g₁a = proj₂ (sinqW-depth-close x xb J) n N₁≤n
      g₁ : ∣ W₂ - W₁ ∣ < ε J
      g₁ = ≤-<-trans (≤-reflexive (abs-swap W₂ W₁)) g₁a
      h₂' : ∣ D - W₁ ∣ < ε J
      h₂' = ≤-<-trans
              (≤-reflexive (cong (λ z → ∣ D - z ∣) (sym (sinqWAt-centre x xb n))))
              (h₂ n N₂≤n)
      g₂ : ∣ W₁ - D ∣ < ε J
      g₂ = ≤-<-trans (≤-reflexive (abs-swap W₁ D)) h₂'
      sum : ∣ W₂ - W₁ ∣ + ∣ W₁ - D ∣ < ε k
      sum = eps-add-below _ _ k g₁ g₂
    in ≤-<-trans (tri-diff W₂ W₁ D) sum

-- Doubling a unit-interval centre stays inside the width-two window.
--
-- 单位区间内的中心加倍后仍在宽度二的窗口内。
double-sum≤two-c :
  (x : RealI) (cb : (m : ℕ) → ∣ centre (x +ℝ x) m ∣ ≤ 2ℚ) (n : ℕ)
  → ∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
      + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣ ≤ 2ℚ
double-sum≤two-c x cb n =
  begin≤ ∣ q + q ∣
    ≈⟨ abs-double q ⟩
    ∣ q ∣ + ∣ q ∣
    ≤⟨ +-mono-≤ q≤1 q≤1 ⟩
    1ℚ + 1ℚ
    ≈⟨ sym 2ℚ≡1+1 ⟩
    2ℚ
    ≤∎
  where
  q : ℚ
  q = centre x (M (cosDiaSeq (x +ℝ x)) n)

  q≤1 : ∣ q ∣ ≤ 1ℚ
  q≤1 = centre-half-of-double-c x cb n

------------------------------------------------------------------------
-- The two forms of the doubled argument
--
-- 二倍自变量的两种写法

-- The absolute sampled centre and the absolute doubled sample are the same
-- rational, so the two wide cosines have the same centres past one fixed
-- threshold.
--
-- 采样中心的绝对值与加倍样本的绝对值是同一个有理数，故两条宽域余弦在同一个
-- 固定门槛之后有相同的中心。
double-cen-align-c :
  (x : RealI) (cb : (m : ℕ) → ∣ centre (x +ℝ x) m ∣ ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW (doubleCentre x n)
                    (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
                    (cb (M (cosDiaSeq (x +ℝ x)) n))) n
          - centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
                          + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                        (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)
                              + centre x (M (cosDiaSeq (x +ℝ x)) n)))
                        (double-sum≤two-c x cb n)) n ∣ < ε k)
double-cen-align-c x cb k = N , step
  where
  N : ℕ
  N = suc (suc (k +ℕ 1 *ℕ k +ℕ 1 *ℕ suc (k +ℕ 1 *ℕ k)))

  step : ∀ n → N ≤ℕ n
       → ∣ centre (cosqW (doubleCentre x n)
                     (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
                     (cb (M (cosDiaSeq (x +ℝ x)) n))) n
           - centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
                           + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                         (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)
                               + centre x (M (cosDiaSeq (x +ℝ x)) n)))
                         (double-sum≤two-c x cb n)) n ∣ < ε k
  step n N≤n =
    proj₂
      (cosqW-eq (doubleCentre x n)
        ∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
          + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
        (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
        (cb (M (cosDiaSeq (x +ℝ x)) n))
        (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)
              + centre x (M (cosDiaSeq (x +ℝ x)) n)))
        (double-sum≤two-c x cb n)
        (doubleCentre-eq x n)
        k)
      n N≤n

------------------------------------------------------------------------
-- The squared base at the doubled depth
--
-- 二倍深度处的平方底

-- The square of the wide cosine centre at the doubled depth is the square
-- of the diagonal centre, to any tolerance.
--
-- 二倍深度处宽域余弦中心的平方等于对角中心之平方，误差在任意容差之内。
sq-cos-close :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
            * centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                        (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                        (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
          - centre (cosDia x) n * centre (cosDia x) n ∣ < ε k)
sq-cos-close x xb k = N₁ , step
  where
  J : ℕ
  J = ε-level k

  C : ℚ
  C = 1ℚ + (1ℚ + 1ℚ)

  0≤C : 0ℚ ≤ C
  0≤C = +-mono-≤ 0≤1 (+-mono-≤ 0≤1 0≤1)

  b : ℕ
  b = proj₁ (bound-w C 0≤C)

  C≤b : C ≤ embed b
  C≤b = proj₂ (bound-w C 0≤C)

  C≤sb : C ≤ embed (suc b)
  C≤sb = ≤-trans C≤b (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  j : ℕ
  j = proj₁ (ε-scale b J)

  bεj : embed (suc b) * ε j < ε J
  bεj = proj₂ (ε-scale b J)

  N₁ : ℕ
  N₁ = proj₁ (cos-cen-close x xb j)

  h₁ : ∀ n → N₁ ≤ℕ n
     → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                   (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                   (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
         - centre (cosDia x) n ∣ < ε j
  h₁ = proj₂ (cos-cen-close x xb j)

  step : ∀ n → N₁ ≤ℕ n
       → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
             * centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                         (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                         (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
           - centre (cosDia x) n * centre (cosDia x) n ∣ < ε k
  step n N≤n =
    let
      q : ℚ
      q = centre x (M (cosDiaSeq (x +ℝ x)) n)
      0≤q : 0ℚ ≤ ∣ q ∣
      0≤q = 0≤∣p∣ q
      q≤2 : ∣ q ∣ ≤ 2ℚ
      q≤2 = abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb
      W : ℚ
      W = centre (cosqW ∣ q ∣ 0≤q q≤2) n
      c : ℚ
      c = centre (cosDia x) n
      0≤εj : 0ℚ ≤ ε j
      0≤εj = <⇒≤ (0<ε j)
      0≤εJ : 0ℚ ≤ ε J
      0≤εJ = <⇒≤ (0<ε J)
      W≤1 : ∣ W ∣ ≤ 1ℚ
      W≤1 = centre-mag-cosqW ∣ q ∣ 0≤q q≤2 n
      diff≤ : ∣ W - c ∣ ≤ ε j
      diff≤ = <⇒≤ (h₁ n N≤n)
      mid : ℚ
      mid = 1ℚ + (1ℚ + ε j)
      0≤mid : 0ℚ ≤ mid
      0≤mid = +-mono-≤ 0≤1 (+-mono-≤ 0≤1 0≤εj)
      mid≤C : mid ≤ C
      mid≤C = +-mono-≤ (≤-refl {1ℚ}) (+-mono-≤ (≤-refl {1ℚ}) (ε-≤-1 j))
      t₁ : ∣ W * W - c * c ∣ ≤ ε j * mid
      t₁ = sq-gap W c 1ℚ (ε j) W≤1 diff≤
      t₂ : ε j * mid ≤ ε j * C
      t₂ = *-mono-≤-nonNeg 0≤εj (≤-refl {ε j}) 0≤mid mid≤C
      t₃ : ε j * C ≤ embed (suc b) * ε j
      t₃ = ≤-trans (≤-reflexive (*-comm (ε j) C))
             (*-mono-≤-nonNeg 0≤C C≤sb 0≤εj (≤-refl {ε j}))
      main≤ : ∣ W * W - c * c ∣ ≤ ε J + (ε J + ε J)
      main≤ = begin≤ ∣ W * W - c * c ∣
        ≤⟨ t₁ ⟩
        ε j * mid
        ≤⟨ t₂ ⟩
        ε j * C
        ≤⟨ t₃ ⟩
        embed (suc b) * ε j
        ≤⟨ <⇒≤ bεj ⟩
        ε J
        ≤⟨ le-plus (ε J) (ε J + ε J) (+-mono-≤ 0≤εJ 0≤εJ) ⟩
        ε J + (ε J + ε J)
        ≤∎
    in ≤-<-trans main≤ (three-parts k)

------------------------------------------------------------------------
-- The squared base at the doubled depth, sine side
--
-- 二倍深度处的平方底（正弦侧）

-- The square of the wide sine centre at the doubled depth is the square of
-- the diagonal sine centre, to any tolerance.
--
-- 二倍深度处宽域正弦中心的平方等于对角正弦中心之平方，误差在任意容差之内。
sq-sin-close :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
            * centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                        (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                        (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
          - centre (sinDia x) n * centre (sinDia x) n ∣ < ε k)
sq-sin-close x xb k = N₁ , step
  where
  J : ℕ
  J = ε-level k

  C : ℚ
  C = 2ℚ + (2ℚ + 1ℚ)

  0≤C : 0ℚ ≤ C
  0≤C = +-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤1)

  b : ℕ
  b = proj₁ (bound-w C 0≤C)

  C≤b : C ≤ embed b
  C≤b = proj₂ (bound-w C 0≤C)

  C≤sb : C ≤ embed (suc b)
  C≤sb = ≤-trans C≤b (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  j : ℕ
  j = proj₁ (ε-scale b J)

  bεj : embed (suc b) * ε j < ε J
  bεj = proj₂ (ε-scale b J)

  N₁ : ℕ
  N₁ = proj₁ (sin-cen-close x xb j)

  h₁ : ∀ n → N₁ ≤ℕ n
     → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                   (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                   (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
         - centre (sinDia x) n ∣ < ε j
  h₁ = proj₂ (sin-cen-close x xb j)

  step : ∀ n → N₁ ≤ℕ n
       → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
             * centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                         (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                         (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
           - centre (sinDia x) n * centre (sinDia x) n ∣ < ε k
  step n N≤n =
    let
      q : ℚ
      q = centre x (M (sinDiaSeq (x +ℝ x)) n)
      0≤q : 0ℚ ≤ ∣ q ∣
      0≤q = 0≤∣p∣ q
      q≤2 : ∣ q ∣ ≤ 2ℚ
      q≤2 = abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb
      W : ℚ
      W = centre (sinqW ∣ q ∣ 0≤q q≤2) n
      c : ℚ
      c = centre (sinDia x) n
      0≤εj : 0ℚ ≤ ε j
      0≤εj = <⇒≤ (0<ε j)
      0≤εJ : 0ℚ ≤ ε J
      0≤εJ = <⇒≤ (0<ε J)
      W≤2 : ∣ W ∣ ≤ 2ℚ
      W≤2 = centre-mag-sinqW ∣ q ∣ 0≤q q≤2 n
      diff≤ : ∣ W - c ∣ ≤ ε j
      diff≤ = <⇒≤ (h₁ n N≤n)
      mid : ℚ
      mid = 2ℚ + (2ℚ + ε j)
      0≤mid : 0ℚ ≤ mid
      0≤mid = +-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤εj)
      mid≤C : mid ≤ C
      mid≤C = +-mono-≤ (≤-refl {2ℚ}) (+-mono-≤ (≤-refl {2ℚ}) (ε-≤-1 j))
      t₁ : ∣ W * W - c * c ∣ ≤ ε j * mid
      t₁ = sq-gap W c 2ℚ (ε j) W≤2 diff≤
      t₂ : ε j * mid ≤ ε j * C
      t₂ = *-mono-≤-nonNeg 0≤εj (≤-refl {ε j}) 0≤mid mid≤C
      t₃ : ε j * C ≤ embed (suc b) * ε j
      t₃ = ≤-trans (≤-reflexive (*-comm (ε j) C))
             (*-mono-≤-nonNeg 0≤C C≤sb 0≤εj (≤-refl {ε j}))
      main≤ : ∣ W * W - c * c ∣ ≤ ε J + (ε J + ε J)
      main≤ = begin≤ ∣ W * W - c * c ∣
        ≤⟨ t₁ ⟩
        ε j * mid
        ≤⟨ t₂ ⟩
        ε j * C
        ≤⟨ t₃ ⟩
        embed (suc b) * ε j
        ≤⟨ <⇒≤ bεj ⟩
        ε J
        ≤⟨ le-plus (ε J) (ε J + ε J) (+-mono-≤ 0≤εJ 0≤εJ) ⟩
        ε J + (ε J + ε J)
        ≤∎
    in ≤-<-trans main≤ (three-parts k)

------------------------------------------------------------------------
-- The doubled absolute centre and its wide cosine
--
-- 加倍的绝对中心与其宽域余弦

-- The doubled absolute centre stays inside the width-two window.
--
-- 加倍的绝对中心仍在宽度二的窗口内。
abs-sum≤two-c : (x : RealI) (cb : (m : ℕ) → ∣ centre (x +ℝ x) m ∣ ≤ 2ℚ) (n : ℕ)
  → ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
    + ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣ ≤ 2ℚ
abs-sum≤two-c x cb n =
  begin≤ ∣ q ∣ + ∣ q ∣
    ≤⟨ +-mono-≤ q≤1 q≤1 ⟩
    1ℚ + 1ℚ
    ≈⟨ sym 2ℚ≡1+1 ⟩
    2ℚ
    ≤∎
  where
  q : ℚ
  q = centre x (M (cosDiaSeq (x +ℝ x)) n)

  q≤1 : ∣ q ∣ ≤ 1ℚ
  q≤1 = centre-half-of-double-c x cb n

-- The doubled cosine centre is the wide cosine centre at the doubled
-- absolute centre, to any accuracy. The two arguments are the absolute
-- sampled centre and its doubled form, which agree after the moved sign is
-- absorbed by the even cosine.
--
-- 加倍后的余弦中心即二倍绝对中心处的宽域余弦中心，误差在任意精度之内。两个自
-- 变量分别是采样中心的绝对值与其加倍形，移动的符号被偶余弦吸收后二者一致。
cosqW-double-align-c :
  (x : RealI) (cb : (m : ℕ) → ∣ centre (x +ℝ x) m ∣ ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW (doubleCentre x n)
                    (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
                    (cb (M (cosDiaSeq (x +ℝ x)) n))) n
          - centre (cosqW (∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                          + ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣)
                        (0≤double-abs (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                        (abs-sum≤two-c x cb n)) n ∣ < ε k)
cosqW-double-align-c x cb k = N , step
  where
  K : ℕ
  K = suc (2 *ℕ k)

  N₁ : ℕ
  N₁ = proj₁ (double-cen-align-c x cb K)

  N₂ : ℕ
  N₂ = suc (suc (K +ℕ 1 *ℕ K +ℕ 1 *ℕ suc (K +ℕ 1 *ℕ K)))

  N : ℕ
  N = N₁ ⊔ N₂

  A : ℕ → ℚ
  A n = centre (cosqW (doubleCentre x n)
                (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
                (cb (M (cosDiaSeq (x +ℝ x)) n))) n

  B : ℕ → ℚ
  B n = centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
                      + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)
                          + centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (double-sum≤two-c x cb n)) n

  C : ℕ → ℚ
  C n = centre (cosqW (∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                      + ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣)
                    (0≤double-abs (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-sum≤two-c x cb n)) n

  g₁ : (n : ℕ) → N ≤ℕ n → ∣ A n - B n ∣ < ε K
  g₁ n N≤n =
    proj₂ (double-cen-align-c x cb K) n
      (NP.≤-trans (NP.m≤m⊔n N₁ N₂) N≤n)

  g₂ : (n : ℕ) → N ≤ℕ n → ∣ B n - C n ∣ < ε K
  g₂ n N≤n =
    proj₂ (cosqW-eq (∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
                    + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣)
                    (∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                    + ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣)
            (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)
                  + centre x (M (cosDiaSeq (x +ℝ x)) n)))
            (double-sum≤two-c x cb n)
            (0≤double-abs (centre x (M (cosDiaSeq (x +ℝ x)) n)))
            (abs-sum≤two-c x cb n)
            (abs-double (centre x (M (cosDiaSeq (x +ℝ x)) n)))
            K) n
      (NP.≤-trans (NP.m≤n⊔m N₁ N₂) N≤n)

  step : ∀ n → N ≤ℕ n → ∣ A n - C n ∣ < ε k
  step n N≤n =
    ≤-<-trans (tri-diff (A n) (B n) (C n))
      (eps-add-below _ _ k (g₁ n N≤n) (g₂ n N≤n))
