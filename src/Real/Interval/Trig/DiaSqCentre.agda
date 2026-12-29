------------------------------------------------------------------------
-- The diagonal square sum, its error and the layer at its own depth
--
-- 对角平方和：误差，以及在其自身采样深度上的那一层
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaSqCentre where

open import Data.Nat using (ℕ; suc) renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _<_; _≤_; _+_; _-_; _*_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; <⇒≤; ≤-<-trans; +-mono-≤; ∣p+q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣
  ; 0≤∣p∣; <-respˡ-≡)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; sym; trans)

open import Base.RationalRing using (neg-sub)
open import Real using (ε; embed; 0<ε; 2ℚ)
open import Real.Archimedean using (ε-scale; ε-≤-1)
open import Real.CauchyToInterval using (M; centre-cauchy→realI)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.Rational using (diff-chain; mag)
open import Real.Interval.Reasoning using (begin≤_; _≤∎; _≈⟨_⟩_; _≤⟨_⟩_)
open import Real.Interval.Reasoning.Nat using (beginℕ≤_; _≤ℕ⟨_⟩_; _≤ℕ∎)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.SqBudget using (sqBudget)
open import Real.Interval.SqSumGap using (sqSumGap)
open import Real.Interval.Trig.CentreAlign using (cosW-align; sinW-align)
open import Real.Interval.Trig.CosDiaClose using (cosDiaCentre; dia-lb)
open import Real.Interval.Trig.CosDiag using
  (cosDia; cosDiaSeq; cosDiaCauchyBound; cosDiaMod; cosDiaMod-bound)
open import Real.Interval.Trig.CosDiagTail using (cosDiaTerm)
open import Real.Interval.Trig.CosDoubleModulus using (1≤2ℚ)
open import Real.Interval.Trig.CosTotal using (cosBoundN)
open import Real.Interval.Trig.Order using (cosqW; cosW-mod)
open import Real.Interval.Trig.Pythagoras using (module SumSqAt)
open import Real.Interval.Trig.RepBound using (abs-centre≤two-mag)
open import Real.Interval.Trig.SinDiaClose using (sinDia-lb)
open import Real.Interval.Trig.SinDiaReal using
  (sinDia; sinDiaSeq; sinDiaCauchyBound; sinDiaMu; sinDiaMu-bound)
open import Real.Interval.Trig.SinDiag using (sinDiaTerm)
open import Real.Interval.Trig.SinWide using (sinOdd; sinqW; sinOdd≡sinAbs)
open import Real.Interval.Trig.Term using (cosAbs; sinAbs)
open import Real.Interval.Trig.WideUpper using
  (cosAbs-abs≤one-q2; sinOdd-abs≤two-q2)
open import Real.IntervalEquiv using (centre)

------------------------------------------------------------------------
-- Two arithmetic shapes used below
--
-- 下文用到的两个算术形状

-- The absolute value of a difference is symmetric.
--
-- 差的绝对值对称。
abs-sub-sym : (p q : ℚ) → ∣ p - q ∣ ≡ ∣ q - p ∣
abs-sub-sym p q = trans (sym (∣-p∣≡∣p∣ (p - q))) (cong ∣_∣ (neg-sub p q))

------------------------------------------------------------------------
-- The square sum at the centre of a wide pair
--
-- 宽域一对中心处的平方和

-- The squared centre of the wide cosine plus the squared centre of the wide
-- sine stays within the tolerance of the square sum one.
--
-- 宽域余弦中心的平方加宽域正弦中心的平方，落在平方和一这个常数的容差范围内。
module _ (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) where

  module Th = SumSqAt q 0≤q q≤2

  sumSqCentre : (k : ℕ)
    → Σ ℕ (λ N → ∀ n → N ≤ℕ n
        → ∣ centre (cosqW q 0≤q q≤2) n * centre (cosqW q 0≤q q≤2) n
          + centre (sinqW q 0≤q q≤2) n * centre (sinqW q 0≤q q≤2) n - 1ℚ ∣
          < ε k)
  sumSqCentre k =
    let
      j : ℕ
      j = proj₁ (ε-scale 10 k)
      h11 : embed 11 * ε j < ε k
      h11 = proj₂ (ε-scale 10 k)
      δ : ℚ
      δ = ε j
      0<δ : 0ℚ < δ
      0<δ = 0<ε j
      0≤δ : 0ℚ ≤ δ
      0≤δ = <⇒≤ 0<δ
      δ≤1 : δ ≤ 1ℚ
      δ≤1 = ε-≤-1 j
      N1 , a1 = cosW-align q 0≤q q≤2 j
      N2 , a2 = sinW-align q 0≤q q≤2 j
      N3 , a3 = Th.sumSq-converges δ 0<δ
    in (N1 +ℕ N2) +ℕ N3 ,
       λ n N≤n →
         let
           A = altSum (cosAbs q) (suc n)
           B = altSum (sinOdd q) (suc n)
           C = centre (cosqW q 0≤q q≤2) n
           S = centre (sinqW q 0≤q q≤2) n
           n1 : N1 ≤ℕ n
           n1 = beginℕ≤ N1
             ≤ℕ⟨ NP.m≤m+n N1 N2 ⟩
             N1 +ℕ N2
             ≤ℕ⟨ NP.m≤m+n (N1 +ℕ N2) N3 ⟩
             (N1 +ℕ N2) +ℕ N3
             ≤ℕ⟨ N≤n ⟩
             n
             ≤ℕ∎
           n2 : N2 ≤ℕ n
           n2 = beginℕ≤ N2
             ≤ℕ⟨ NP.m≤n+m N2 N1 ⟩
             N1 +ℕ N2
             ≤ℕ⟨ NP.m≤m+n (N1 +ℕ N2) N3 ⟩
             (N1 +ℕ N2) +ℕ N3
             ≤ℕ⟨ N≤n ⟩
             n
             ≤ℕ∎
           n3 : N3 ≤ℕ suc n
           n3 = NP.≤-trans
             (beginℕ≤ N3
               ≤ℕ⟨ NP.m≤n+m N3 (N1 +ℕ N2) ⟩
               (N1 +ℕ N2) +ℕ N3
               ≤ℕ⟨ N≤n ⟩
               n
               ≤ℕ∎)
             (NP.n≤1+n n)
           g3 : ∣ A * A + B * B - 1ℚ ∣ < δ
           g3 = a3 (suc n) n3
           hA : ∣ A ∣ ≤ 2ℚ
           hA = ≤-trans (cosAbs-abs≤one-q2 q 0≤q q≤2 (suc n)) 1≤2ℚ
           hB : ∣ B ∣ ≤ 2ℚ
           hB = sinOdd-abs≤two-q2 q 0≤q q≤2 (suc n)
           d1 : ∣ A - C ∣ ≤ δ
           d1 =
             begin≤ ∣ A - C ∣
               ≈⟨ abs-sub-sym A C ⟩
               ∣ C - A ∣
               ≤⟨ <⇒≤ (a1 n n1) ⟩
               δ
               ≤∎
           d2 : ∣ B - S ∣ ≤ δ
           d2 =
             begin≤ ∣ B - S ∣
               ≈⟨ abs-sub-sym B S ⟩
               ∣ S - B ∣
               ≤⟨ <⇒≤ (a2 n n2) ⟩
               δ
               ≤∎
           W : ℚ
           W = 2ℚ + (2ℚ + δ)
           sq : ∣ A * A + B * B - (C * C + S * S) ∣ ≤ δ * W + δ * W
           sq = sqSumGap A B C S 2ℚ δ hA hB d1 d2
           part1 : ∣ C * C + S * S - (A * A + B * B) ∣ ≤ δ * W + δ * W
           part1 =
             begin≤ ∣ C * C + S * S - (A * A + B * B) ∣
               ≈⟨ abs-sub-sym (C * C + S * S) (A * A + B * B) ⟩
               ∣ A * A + B * B - (C * C + S * S) ∣
               ≤⟨ sq ⟩
               δ * W + δ * W
               ≤∎
           reshape : C * C + S * S - 1ℚ
                     ≡ (C * C + S * S - (A * A + B * B)) + (A * A + B * B - 1ℚ)
           reshape = sym (diff-chain (C * C + S * S) (A * A + B * B) 1ℚ)
           tri : ∣ C * C + S * S - 1ℚ ∣
                 ≤ ∣ C * C + S * S - (A * A + B * B) ∣ + ∣ A * A + B * B - 1ℚ ∣
           tri =
             begin≤ ∣ C * C + S * S - 1ℚ ∣
               ≈⟨ cong ∣_∣ reshape ⟩
               ∣ (C * C + S * S - (A * A + B * B)) + (A * A + B * B - 1ℚ) ∣
               ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (C * C + S * S - (A * A + B * B))
                     (A * A + B * B - 1ℚ) ⟩
               ∣ C * C + S * S - (A * A + B * B) ∣ + ∣ A * A + B * B - 1ℚ ∣
               ≤∎
           step1 : ∣ C * C + S * S - 1ℚ ∣ ≤ δ * W + δ * W + δ
           step1 =
             begin≤ ∣ C * C + S * S - 1ℚ ∣
               ≤⟨ tri ⟩
               ∣ C * C + S * S - (A * A + B * B) ∣ + ∣ A * A + B * B - 1ℚ ∣
               ≤⟨ +-mono-≤ part1 (<⇒≤ g3) ⟩
               δ * W + δ * W + δ
               ≤∎
           step2 : ∣ C * C + S * S - 1ℚ ∣ ≤ embed 11 * δ
           step2 = ≤-trans step1 (sqBudget δ 0≤δ δ≤1)
         in ≤-<-trans step2 h11

------------------------------------------------------------------------
-- One level for every point of the wide range
--
-- 宽域内所有点共用一层

-- The squared centre sum is within one tolerance of one, at a level that
-- does not depend on the point.
--
-- 平方和中心与一相差不超过一个容差，且所用层级与点无关。
sumSqCentreU : (j : ℕ)
  → Σ ℕ (λ N → ∀ (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ) → N ≤ℕ n
      → ∣ centre (cosqW q 0≤q q≤2) n * centre (cosqW q 0≤q q≤2) n
        + centre (sinqW q 0≤q q≤2) n * centre (sinqW q 0≤q q≤2) n - 1ℚ ∣
        < ε j)
sumSqCentreU j =
  proj₁ (sumSqCentre 0ℚ ≤-refl 0≤2ℚ j) ,
  (λ q 0≤q q≤2 n N≤n → proj₂ (sumSqCentre q 0≤q q≤2 j) n N≤n)

------------------------------------------------------------------------
-- The squared diagonal pair sits at one
--
-- 对角一对的平方落在了一上

-- The squared diagonal cosine plus the squared diagonal sine is within the
-- tolerance of one once the layer passes a uniform bound. The bound comes
-- from the point-uniform square-sum centre and the point-independent
-- alignment moduli, so it does not depend on the layer's own centre.
--
-- 对角余弦之平方加对角正弦之平方，自某一与层无关的界起落在平方和一的容差
-- 内。该界由点一致的平方和中心与点无关的对齐模数拼成，故不依赖该层自身的中
-- 心。
diaSqErr : (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ cosDiaTerm x n * cosDiaTerm x n
          + sinDiaTerm x n * sinDiaTerm x n - 1ℚ ∣ < ε k)
diaSqErr x xb k =
  let
    j : ℕ
    j = proj₁ (ε-scale 10 k)
    h11 : embed 11 * ε j < ε k
    h11 = proj₂ (ε-scale 10 k)
    δ : ℚ
    δ = ε j
    0<δ : 0ℚ < δ
    0<δ = 0<ε j
    0≤δ : 0ℚ ≤ δ
    0≤δ = <⇒≤ 0<δ
    δ≤1 : δ ≤ 1ℚ
    δ≤1 = ε-≤-1 j
    N1 : ℕ
    N1 = proj₁ (sumSqCentreU j)
    N2 : ℕ
    N2 = cosW-mod j
  in N1 +ℕ N2 ,
     λ n N≤n →
       let
         p : ℚ
         p = ∣ centre x n ∣
         0≤p : 0ℚ ≤ p
         0≤p = 0≤∣p∣ (centre x n)
         p≤2 : p ≤ 2ℚ
         p≤2 = abs-centre≤two-mag x n xb
         A : ℚ
         A = cosDiaTerm x n
         B : ℚ
         B = sinDiaTerm x n
         C : ℚ
         C = centre (cosqW p 0≤p p≤2) (2 +ℕ cosBoundN x +ℕ n)
         S : ℚ
         S = centre (sinqW p 0≤p p≤2) (2 +ℕ cosBoundN x +ℕ n)
         n1 : N1 ≤ℕ n
         n1 = beginℕ≤ N1
           ≤ℕ⟨ NP.m≤m+n N1 N2 ⟩
           N1 +ℕ N2
           ≤ℕ⟨ N≤n ⟩
           n
           ≤ℕ∎
         n2 : N2 ≤ℕ n
         n2 = beginℕ≤ N2
           ≤ℕ⟨ NP.m≤n+m N2 N1 ⟩
           N1 +ℕ N2
           ≤ℕ⟨ N≤n ⟩
           n
           ≤ℕ∎
         Lb : n ≤ℕ 2 +ℕ cosBoundN x +ℕ n
         Lb = NP.m≤n+m n (2 +ℕ cosBoundN x)
         g3 : ∣ C * C + S * S - 1ℚ ∣ < δ
         g3 = proj₂ (sumSqCentreU j) p 0≤p p≤2
                (2 +ℕ cosBoundN x +ℕ n) (NP.≤-trans n1 Lb)
         d1 : ∣ A - C ∣ ≤ δ
         d1 = begin≤ ∣ A - C ∣
                ≈⟨ abs-sub-sym A C ⟩
                ∣ C - A ∣
                ≤⟨ <⇒≤ (proj₂ (cosW-align p 0≤p p≤2 j)
                      (2 +ℕ cosBoundN x +ℕ n) (NP.≤-trans n2 Lb)) ⟩
                δ
              ≤∎
         d2 : ∣ B - S ∣ ≤ δ
         d2 = begin≤ ∣ B - S ∣
                ≈⟨ cong (λ z → ∣ z - S ∣)
                     (altSum-cong (sinAbs p) (sinOdd p)
                       (λ i → sym (sinOdd≡sinAbs p i)) (3 +ℕ cosBoundN x +ℕ n)) ⟩
                ∣ altSum (sinOdd p) (3 +ℕ cosBoundN x +ℕ n) - S ∣
                ≈⟨ abs-sub-sym (altSum (sinOdd p) (3 +ℕ cosBoundN x +ℕ n)) S ⟩
                ∣ S - altSum (sinOdd p) (3 +ℕ cosBoundN x +ℕ n) ∣
                ≤⟨ <⇒≤ (proj₂ (sinW-align p 0≤p p≤2 j)
                      (2 +ℕ cosBoundN x +ℕ n) (NP.≤-trans n2 Lb)) ⟩
                δ
              ≤∎
         hA : ∣ A ∣ ≤ 2ℚ
         hA = ≤-trans
           (cosAbs-abs≤one-q2 p 0≤p p≤2 (3 +ℕ cosBoundN x +ℕ n)) 1≤2ℚ
         hB : ∣ B ∣ ≤ 2ℚ
         hB = begin≤ ∣ B ∣
                ≈⟨ cong ∣_∣
                     (altSum-cong (sinAbs p) (sinOdd p)
                       (λ i → sym (sinOdd≡sinAbs p i)) (3 +ℕ cosBoundN x +ℕ n)) ⟩
                ∣ altSum (sinOdd p) (3 +ℕ cosBoundN x +ℕ n) ∣
                ≤⟨ sinOdd-abs≤two-q2 p 0≤p p≤2 (3 +ℕ cosBoundN x +ℕ n) ⟩
                2ℚ
              ≤∎
         W : ℚ
         W = 2ℚ + (2ℚ + δ)
         sq : ∣ A * A + B * B - (C * C + S * S) ∣ ≤ δ * W + δ * W
         sq = sqSumGap A B C S 2ℚ δ hA hB d1 d2
         reshape : A * A + B * B - 1ℚ
                   ≡ (A * A + B * B - (C * C + S * S)) + (C * C + S * S - 1ℚ)
         reshape = sym (diff-chain (A * A + B * B) (C * C + S * S) 1ℚ)
         tri : ∣ A * A + B * B - 1ℚ ∣
               ≤ ∣ A * A + B * B - (C * C + S * S) ∣
                 + ∣ C * C + S * S - 1ℚ ∣
         tri = begin≤ ∣ A * A + B * B - 1ℚ ∣
                 ≈⟨ cong ∣_∣ reshape ⟩
                 ∣ (A * A + B * B - (C * C + S * S)) + (C * C + S * S - 1ℚ) ∣
                 ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (A * A + B * B - (C * C + S * S))
                       (C * C + S * S - 1ℚ) ⟩
                 ∣ A * A + B * B - (C * C + S * S) ∣
                   + ∣ C * C + S * S - 1ℚ ∣
               ≤∎
         step1 : ∣ A * A + B * B - 1ℚ ∣ ≤ δ * W + δ * W + δ
         step1 = begin≤ ∣ A * A + B * B - 1ℚ ∣
                   ≤⟨ tri ⟩
                   ∣ A * A + B * B - (C * C + S * S) ∣
                     + ∣ C * C + S * S - 1ℚ ∣
                   ≤⟨ +-mono-≤ sq (<⇒≤ g3) ⟩
                   δ * W + δ * W + δ
                 ≤∎
         step2 : ∣ A * A + B * B - 1ℚ ∣ ≤ embed 11 * δ
         step2 = ≤-trans step1 (sqBudget δ 0≤δ δ≤1)
       in ≤-<-trans step2 h11

------------------------------------------------------------------------
-- The centre of the diagonal sine reads its sampled index
--
-- 对角正弦的中心读到它的采样下标

-- The centre of the diagonal sine is the diagonal term at the sampled
-- index; the cosine case is CosDiaClose.cosDiaCentre.
--
-- 对角正弦的中心是对角项在采样下标处的取值；余弦情形见
-- CosDiaClose.cosDiaCentre。
centre-sinDia : (x : RealI) (n : ℕ)
  → centre (sinDia x) n ≡ sinDiaTerm x (M (sinDiaSeq x) n)
centre-sinDia x n = centre-cauchy→realI (sinDiaSeq x) n

------------------------------------------------------------------------
-- The squared pair at the sampling depth
--
-- 采样深度上的平方一对

-- The two centres at the doubled layer, squared and summed, sit at one.
-- The sampled index of the cosine and that of the sine differ, so both are
-- carried to their common sum and the two carry-over gaps are absorbed by
-- one square-sum patch.
--
-- 把二倍层上的两个中心平方后相加，结果落在一上。余弦与正弦的采样下标不同，
-- 故二者先被搬到共同的求和下标，两段搬运差由同一份平方和补丁吸收。
diaSqLevel : (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia x) (n +ℕ n) * centre (cosDia x) (n +ℕ n)
          + centre (sinDia x) (n +ℕ n) * centre (sinDia x) (n +ℕ n) - 1ℚ ∣ < ε k)
diaSqLevel x xb k =
  let
    j : ℕ
    j = proj₁ (ε-scale 10 k)
    h11 : embed 11 * ε j < ε k
    h11 = proj₂ (ε-scale 10 k)
    δ : ℚ
    δ = ε j
    0≤δ : 0ℚ ≤ δ
    0≤δ = <⇒≤ (0<ε j)
    δ≤1 : δ ≤ 1ℚ
    δ≤1 = ε-≤-1 j
    N0 : ℕ
    N0 = proj₁ (diaSqErr x xb j)
    Nb1 : ℕ
    Nb1 = N0 +ℕ cosDiaMod x j
    Nb2 : ℕ
    Nb2 = Nb1 +ℕ sinDiaMu x j
    Nb3 : ℕ
    Nb3 = Nb2 +ℕ N0
  in Nb3 ,
     λ n N≤n →
       let
         Mc : ℕ
         Mc = M (cosDiaSeq x) (n +ℕ n)
         Ms : ℕ
         Ms = M (sinDiaSeq x) (n +ℕ n)
         D : ℕ
         D = Mc +ℕ Ms
         Ac : ℚ
         Ac = cosDiaTerm x Mc
         Bc : ℚ
         Bc = sinDiaTerm x Ms
         AD : ℚ
         AD = cosDiaTerm x D
         BD : ℚ
         BD = sinDiaTerm x D
         W : ℚ
         W = 2ℚ + (2ℚ + δ)
         n0 : N0 ≤ℕ n
         n0 = beginℕ≤ N0
           ≤ℕ⟨ NP.m≤m+n N0 (cosDiaMod x j) ⟩
           Nb1
           ≤ℕ⟨ NP.m≤m+n Nb1 (sinDiaMu x j) ⟩
           Nb2
           ≤ℕ⟨ NP.m≤m+n Nb2 N0 ⟩
           Nb3
           ≤ℕ⟨ N≤n ⟩
           n
           ≤ℕ∎
         hc : cosDiaMod x j ≤ℕ n
         hc = beginℕ≤ cosDiaMod x j
           ≤ℕ⟨ NP.m≤n+m (cosDiaMod x j) N0 ⟩
           Nb1
           ≤ℕ⟨ NP.m≤m+n Nb1 (sinDiaMu x j) ⟩
           Nb2
           ≤ℕ⟨ NP.m≤m+n Nb2 N0 ⟩
           Nb3
           ≤ℕ⟨ N≤n ⟩
           n
           ≤ℕ∎
         hs : sinDiaMu x j ≤ℕ n
         hs = beginℕ≤ sinDiaMu x j
           ≤ℕ⟨ NP.m≤n+m (sinDiaMu x j) Nb1 ⟩
           Nb2
           ≤ℕ⟨ NP.m≤m+n Nb2 N0 ⟩
           Nb3
           ≤ℕ⟨ N≤n ⟩
           n
           ≤ℕ∎
         hc2 : cosDiaMod x j ≤ℕ n +ℕ n
         hc2 = NP.≤-trans hc (NP.m≤m+n n n)
         hs2 : sinDiaMu x j ≤ℕ n +ℕ n
         hs2 = NP.≤-trans hs (NP.m≤m+n n n)
         nMc : n +ℕ n ≤ℕ Mc
         nMc = NP.≤-trans (NP.m≤n⇒m≤1+n NP.≤-refl) (dia-lb x (n +ℕ n))
         nMs : n +ℕ n ≤ℕ Ms
         nMs = NP.≤-trans (NP.m≤n⇒m≤1+n NP.≤-refl) (sinDia-lb x (n +ℕ n))
         McD : Mc ≤ℕ D
         McD = NP.m≤m+n Mc Ms
         MsD : Ms ≤ℕ D
         MsD = NP.m≤n+m Ms Mc
         hcM : cosDiaMod x j ≤ℕ Mc
         hcM = NP.≤-trans hc2 nMc
         hsM : sinDiaMu x j ≤ℕ Ms
         hsM = NP.≤-trans hs2 nMs
         hcD : cosDiaMod x j ≤ℕ D
         hcD = NP.≤-trans hcM McD
         hsD : sinDiaMu x j ≤ℕ D
         hsD = NP.≤-trans hsM MsD
         n0D : N0 ≤ℕ D
         n0D = NP.≤-trans n0 (NP.≤-trans (NP.m≤m+n n n) (NP.≤-trans nMc McD))
         cA : centre (cosDia x) (n +ℕ n) ≡ Ac
         cA = cosDiaCentre x (n +ℕ n)
         cB : centre (sinDia x) (n +ℕ n) ≡ Bc
         cB = centre-sinDia x (n +ℕ n)
         dC : ∣ Ac - AD ∣ ≤ δ
         dC = ≤-trans
           (cosDiaCauchyBound x (cosDiaMod x j) Mc D hcM hcD)
           (<⇒≤ (cosDiaMod-bound x j))
         dS : ∣ Bc - BD ∣ ≤ δ
         dS = ≤-trans
           (sinDiaCauchyBound x (sinDiaMu x j) Ms D hsM hsD)
           (<⇒≤ (sinDiaMu-bound x j))
         hAc : ∣ Ac ∣ ≤ 2ℚ
         hAc = ≤-trans
           (cosAbs-abs≤one-q2 ∣ centre x Mc ∣ (0≤∣p∣ (centre x Mc))
             (abs-centre≤two-mag x Mc xb) (3 +ℕ cosBoundN x +ℕ Mc))
           1≤2ℚ
         hBc : ∣ Bc ∣ ≤ 2ℚ
         hBc = begin≤ ∣ Bc ∣
                 ≈⟨ cong ∣_∣ (altSum-cong (sinAbs ∣ centre x Ms ∣) (sinOdd ∣ centre x Ms ∣)
                       (λ i → sym (sinOdd≡sinAbs ∣ centre x Ms ∣ i))
                       (3 +ℕ cosBoundN x +ℕ Ms)) ⟩
                 ∣ altSum (sinOdd ∣ centre x Ms ∣) (3 +ℕ cosBoundN x +ℕ Ms) ∣
                 ≤⟨ sinOdd-abs≤two-q2 ∣ centre x Ms ∣ (0≤∣p∣ (centre x Ms))
                       (abs-centre≤two-mag x Ms xb) (3 +ℕ cosBoundN x +ℕ Ms) ⟩
                 2ℚ
               ≤∎
         sq : ∣ Ac * Ac + Bc * Bc - (AD * AD + BD * BD) ∣ ≤ δ * W + δ * W
         sq = sqSumGap Ac Bc AD BD 2ℚ δ hAc hBc dC dS
         g5 : ∣ AD * AD + BD * BD - 1ℚ ∣ < δ
         g5 = proj₂ (diaSqErr x xb j) D n0D
         split : Ac * Ac + Bc * Bc - 1ℚ
                 ≡ (Ac * Ac + Bc * Bc - (AD * AD + BD * BD))
                   + (AD * AD + BD * BD - 1ℚ)
         split = sym (diff-chain (Ac * Ac + Bc * Bc) (AD * AD + BD * BD) 1ℚ)
         tri : ∣ Ac * Ac + Bc * Bc - 1ℚ ∣
               ≤ ∣ Ac * Ac + Bc * Bc - (AD * AD + BD * BD) ∣
                 + ∣ AD * AD + BD * BD - 1ℚ ∣
         tri = begin≤ ∣ Ac * Ac + Bc * Bc - 1ℚ ∣
                 ≈⟨ cong ∣_∣ split ⟩
                 ∣ (Ac * Ac + Bc * Bc - (AD * AD + BD * BD))
                   + (AD * AD + BD * BD - 1ℚ) ∣
                 ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (Ac * Ac + Bc * Bc - (AD * AD + BD * BD))
                       (AD * AD + BD * BD - 1ℚ) ⟩
                 ∣ Ac * Ac + Bc * Bc - (AD * AD + BD * BD) ∣
                   + ∣ AD * AD + BD * BD - 1ℚ ∣
               ≤∎
         step1 : ∣ Ac * Ac + Bc * Bc - 1ℚ ∣ ≤ δ * W + δ * W + δ
         step1 = begin≤ ∣ Ac * Ac + Bc * Bc - 1ℚ ∣
                   ≤⟨ tri ⟩
                   ∣ Ac * Ac + Bc * Bc - (AD * AD + BD * BD) ∣
                     + ∣ AD * AD + BD * BD - 1ℚ ∣
                   ≤⟨ +-mono-≤ sq (<⇒≤ g5) ⟩
                   δ * W + δ * W + δ
                 ≤∎
         step2 : ∣ Ac * Ac + Bc * Bc - 1ℚ ∣ ≤ embed 11 * δ
         step2 = ≤-trans step1 (sqBudget δ 0≤δ δ≤1)
         inner : ∣ Ac * Ac + Bc * Bc - 1ℚ ∣ < ε k
         inner = ≤-<-trans step2 h11
         eC : centre (cosDia x) (n +ℕ n) * centre (cosDia x) (n +ℕ n)
                + centre (sinDia x) (n +ℕ n) * centre (sinDia x) (n +ℕ n) - 1ℚ
              ≡ Ac * Ac + Bc * Bc - 1ℚ
         eC = cong₂ (λ a b → a + b - 1ℚ) (cong₂ _*_ cA cA) (cong₂ _*_ cB cB)
       in <-respˡ-≡ (sym (cong ∣_∣ eC)) inner
