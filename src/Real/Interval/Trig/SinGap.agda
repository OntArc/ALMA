------------------------------------------------------------------------
-- The diagonal sine gap
--
-- 对角正弦的差界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinGap where

open import Data.Nat using (ℕ; suc; _∸_) renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational using (ℚ; 0ℚ; _≤_; _*_; _+_; _-_; ∣_∣)
open import Data.Rational.Properties using
  (≤-trans; ≤-reflexive; ≤-refl; *-comm; +-mono-≤; 0≤∣p∣)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (*ʳ-sub)
open import Real using (embed; embed-+-hom; 0≤embed; 2ℚ)
open import Real.Interval using (RealI)
open import Real.Interval.AbsMul using (abs-lip)
open import Real.Interval.Atan.Core using (altSum; altSum-diff)
open import Real.Interval.Exp.Core using (term)
open import Real.Interval.Exp.Factorial using
  (invProd; term-factorial; termClosed; invProd-nonNeg)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; tri-diff; abs-swap)
open import Real.Interval.Node using (mul-nonNeg)
open import Real.Interval.Rational using (powQ)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.SumTools using
  (sumTo; sumTo-mono; sumTo-scale; sumTo-nonNeg; altSum-diff-abs)
open import Real.Interval.Trig.CosDiagBound using
  (0≤B+2; 0≤cosDiaSumConst; 1≤cosDiaT; abs-gap-left; cosDiaSumBound
  ; cosDiaSumConst; cosDiaTcomm; gap-shuffle-tail; powQ-gap-abs)
open import Real.Interval.Trig.CosTotal using (cosBoundN; centre≤cosBoundN)
open import Real.Interval.Trig.SinDiag using
  (sinAbs≤cos-bound; sinAbs-suc; sinDiaTerm; sinDiaTail; sinDiaTailConst)
open import Real.Interval.Trig.Term using
  (sinAbs; sinAbs-nonNeg; cosAbs; cosAbs-nonNeg; cosIdx)
open import Real.IntervalEquiv using
  (centre; recipPow2; width-nV; centre-diff≤)

------------------------------------------------------------------------
-- Factoring the sine coefficient difference
--
-- 正弦系数差的因子分解

-- The sine coefficient difference factors out the factorial inverse at
-- the shifted index.
--
-- 正弦系数之差在平移下标上析出阶乘倒数因子。
sinDiffFactor : (q r : ℚ) (t : ℕ)
  → sinAbs q t - sinAbs r t
    ≡ invProd (suc (cosIdx t))
      * (powQ q (suc (cosIdx t)) - powQ r (suc (cosIdx t)))
sinDiffFactor q r t = begin
  sinAbs q t - sinAbs r t
    ≡⟨ cong₂ _-_ (sinAbs-suc q t) (sinAbs-suc r t) ⟩
  term q (suc (cosIdx t)) - term r (suc (cosIdx t))
    ≡⟨ cong₂ _-_
         (term-factorial q (suc (cosIdx t)))
         (term-factorial r (suc (cosIdx t))) ⟩
  termClosed q (suc (cosIdx t)) - termClosed r (suc (cosIdx t))
    ≡⟨ sym (*ʳ-sub (powQ q (suc (cosIdx t)))
           (powQ r (suc (cosIdx t))) (invProd (suc (cosIdx t))) ) ⟩
  (powQ q (suc (cosIdx t)) - powQ r (suc (cosIdx t)))
    * invProd (suc (cosIdx t))
    ≡⟨ *-comm (powQ q (suc (cosIdx t)) - powQ r (suc (cosIdx t)))
         (invProd (suc (cosIdx t))) ⟩
  invProd (suc (cosIdx t))
    * (powQ q (suc (cosIdx t)) - powQ r (suc (cosIdx t)))
  ∎

-- Two sine coefficients at bounded bases differ by the base gap times a
-- widened sine coefficient.
--
-- 两个有界底数处的正弦系数之差不超过底数间距乘以放大后的正弦系数。
sinAbs-gap-abs : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r)
                 (B : ℚ) (0≤B : 0ℚ ≤ B) (q≤B : q ≤ B) (r≤B : r ≤ B)
                 (t : ℕ)
               → ∣ sinAbs q t - sinAbs r t ∣
                 ≤ ∣ q - r ∣ * sinAbs (B + 2ℚ) t
sinAbs-gap-abs q r 0≤q 0≤r B 0≤B q≤B r≤B t =
  begin≤ ∣ sinAbs q t - sinAbs r t ∣
    ≈⟨ cong ∣_∣ (sinDiffFactor q r t) ⟩
    ∣ invProd (suc (cosIdx t))
      * (powQ q (suc (cosIdx t)) - powQ r (suc (cosIdx t))) ∣
    ≈⟨ abs-gap-left (invProd (suc (cosIdx t)))
         (powQ q (suc (cosIdx t)) - powQ r (suc (cosIdx t)))
         (invProd-nonNeg (suc (cosIdx t))) ⟩
    invProd (suc (cosIdx t))
      * ∣ powQ q (suc (cosIdx t)) - powQ r (suc (cosIdx t)) ∣
    ≤⟨ *-mono-≤-nonNeg {a = invProd (suc (cosIdx t))}
         {a' = invProd (suc (cosIdx t))}
         {b = ∣ powQ q (suc (cosIdx t)) - powQ r (suc (cosIdx t)) ∣}
         {b' = ∣ q - r ∣ * powQ (B + 2ℚ) (suc (cosIdx t))}
         (invProd-nonNeg (suc (cosIdx t))) ≤-refl
         (0≤∣p∣ (powQ q (suc (cosIdx t)) - powQ r (suc (cosIdx t))))
         (powQ-gap-abs q r 0≤q 0≤r B 0≤B q≤B r≤B (suc (cosIdx t))) ⟩
    invProd (suc (cosIdx t))
      * (∣ q - r ∣ * powQ (B + 2ℚ) (suc (cosIdx t)))
    ≈⟨ gap-shuffle-tail (invProd (suc (cosIdx t))) ∣ q - r ∣
         (powQ (B + 2ℚ) (suc (cosIdx t))) ⟩
    ∣ q - r ∣ * (invProd (suc (cosIdx t))
      * powQ (B + 2ℚ) (suc (cosIdx t)))
    ≈⟨ cong (λ z → ∣ q - r ∣ * z)
         (*-comm (invProd (suc (cosIdx t)))
           (powQ (B + 2ℚ) (suc (cosIdx t)))) ⟩
    ∣ q - r ∣ * (powQ (B + 2ℚ) (suc (cosIdx t))
      * invProd (suc (cosIdx t)))
    ≈⟨ cong (λ z → ∣ q - r ∣ * z)
         (sym (term-factorial (B + 2ℚ) (suc (cosIdx t))) ) ⟩
    ∣ q - r ∣ * term (B + 2ℚ) (suc (cosIdx t))
    ≈⟨ cong (λ z → ∣ q - r ∣ * z) (sym (sinAbs-suc (B + 2ℚ) t)) ⟩
    ∣ q - r ∣ * sinAbs (B + 2ℚ) t
  ≤∎

------------------------------------------------------------------------
-- Bounding the sine sum by a truncation-free constant
--
-- 正弦和与截断无关的常数界

-- The constant attached to the sine sum of a base.
--
-- 底数正弦和所配的常数。
sinDiaSumConst : (N : ℕ) → ℚ
sinDiaSumConst N = embed (N +ℕ 2) * cosDiaSumConst N

-- The sine sum constant is non-negative.
--
-- 正弦和常数非负。
0≤sinDiaSumConst : (N : ℕ) → 0ℚ ≤ sinDiaSumConst N
0≤sinDiaSumConst N =
  mul-nonNeg (0≤embed (N +ℕ 2)) (0≤cosDiaSumConst N)

-- The sine sum of the widened base is bounded independently of its
-- truncation.
--
-- 放大底数的正弦和与截断无关地被常数界住。
sinDiaSumBound : (N : ℕ) (T : ℕ)
  → sumTo (sinAbs (embed N + 2ℚ)) T ≤ sinDiaSumConst N
sinDiaSumBound N T =
  begin≤ sumTo (sinAbs (embed N + 2ℚ)) T
    ≤⟨ sumTo-mono (sinAbs (embed N + 2ℚ))
         (λ t → cosAbs (embed N + 2ℚ) t * embed (N +ℕ 2))
         (λ t → sinAbs≤cos-bound (embed N + 2ℚ) (0≤B+2 (embed N) (0≤embed N))
           (N +ℕ 2) (≤-reflexive (sym (embed-+-hom N 2))) t) T ⟩
    sumTo (λ t → cosAbs (embed N + 2ℚ) t * embed (N +ℕ 2)) T
    ≈⟨ sumTo-scale (cosAbs (embed N + 2ℚ)) (embed (N +ℕ 2)) T ⟩
    sumTo (cosAbs (embed N + 2ℚ)) T * embed (N +ℕ 2)
    ≤⟨ *-mono-≤-nonNeg
         {a = sumTo (cosAbs (embed N + 2ℚ)) T}
         {a' = cosDiaSumConst N}
         {b = embed (N +ℕ 2)} {b' = embed (N +ℕ 2)}
         (sumTo-nonNeg (cosAbs (embed N + 2ℚ))
           (λ t → cosAbs-nonNeg (embed N + 2ℚ) (0≤B+2 (embed N) (0≤embed N)) t)
           T)
         (cosDiaSumBound N T) (0≤embed (N +ℕ 2)) ≤-refl ⟩
    cosDiaSumConst N * embed (N +ℕ 2)
    ≈⟨ *-comm (cosDiaSumConst N) (embed (N +ℕ 2)) ⟩
    embed (N +ℕ 2) * cosDiaSumConst N
  ≤∎

-- The middle segment of two sine truncations is controlled by the gap
-- times the truncation-free sine constant, with no order hypothesis.
--
-- 两正弦截断的中段由间距乘以截断无关的正弦常数控制，且无需序前提。
sinDiaMidSym : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (N : ℕ)
                (q≤N : q ≤ embed N) (r≤N : r ≤ embed N)
                (T : ℕ) (1≤T : 1 ≤ℕ T)
              → ∣ altSum (sinAbs q) T - altSum (sinAbs r) T ∣
                ≤ ∣ q - r ∣ * sinDiaSumConst N
sinDiaMidSym q r 0≤q 0≤r N q≤N r≤N T 1≤T =
  begin≤ ∣ altSum (sinAbs q) T - altSum (sinAbs r) T ∣
    ≈⟨ cong ∣_∣ (altSum-diff (sinAbs q) (sinAbs r) T) ⟩
    ∣ altSum (λ t → sinAbs q t - sinAbs r t) T ∣
    ≤⟨ altSum-diff-abs (sinAbs q) (sinAbs r) T 1≤T ⟩
    sumTo (λ t → ∣ sinAbs q t - sinAbs r t ∣) (T ∸ 1)
    ≤⟨ sumTo-mono (λ t → ∣ sinAbs q t - sinAbs r t ∣)
         (λ t → sinAbs (embed N + 2ℚ) t * ∣ q - r ∣)
         (λ t → ≤-trans
           (sinAbs-gap-abs q r 0≤q 0≤r (embed N) (0≤embed N) q≤N r≤N t)
           (≤-reflexive (*-comm ∣ q - r ∣ (sinAbs (embed N + 2ℚ) t))))
         (T ∸ 1) ⟩
    sumTo (λ t → sinAbs (embed N + 2ℚ) t * ∣ q - r ∣) (T ∸ 1)
    ≈⟨ sumTo-scale (sinAbs (embed N + 2ℚ)) ∣ q - r ∣ (T ∸ 1) ⟩
    sumTo (sinAbs (embed N + 2ℚ)) (T ∸ 1) * ∣ q - r ∣
    ≈⟨ *-comm (sumTo (sinAbs (embed N + 2ℚ)) (T ∸ 1)) ∣ q - r ∣ ⟩
    ∣ q - r ∣ * sumTo (sinAbs (embed N + 2ℚ)) (T ∸ 1)
    ≤⟨ *-mono-≤-nonNeg
         {a = ∣ q - r ∣} {a' = ∣ q - r ∣}
         {b = sumTo (sinAbs (embed N + 2ℚ)) (T ∸ 1)}
         {b' = sinDiaSumConst N}
         (0≤∣p∣ (q - r)) ≤-refl
         (sumTo-nonNeg (sinAbs (embed N + 2ℚ))
           (λ t → sinAbs-nonNeg (embed N + 2ℚ) (0≤B+2 (embed N) (0≤embed N)) t)
           (T ∸ 1))
         (sinDiaSumBound N (T ∸ 1)) ⟩
    ∣ q - r ∣ * sinDiaSumConst N
  ≤∎

------------------------------------------------------------------------
-- The diagonal sine gap
--
-- 对角正弦的差界

-- Two diagonal sine terms differ by the two tail remainders and the
-- middle gap.
--
-- 对角正弦两项之差由两段尾巴余项与中段差共同界住。
sinDiaGap : (x : RealI) (N n m : ℕ) (N≤n : N ≤ℕ n) (N≤m : N ≤ℕ m)
  → ∣ sinDiaTerm x n - sinDiaTerm x m ∣
    ≤ sinDiaTailConst x * recipPow2 n
      + (sinDiaSumConst (cosBoundN x) * width-nV x N
         + sinDiaTailConst x * recipPow2 m)
sinDiaGap x N n m N≤n N≤m =
  let B = cosBoundN x
      T = 3 +ℕ B +ℕ n +ℕ m
      c₁ = sinDiaTailConst x
      S = sinDiaSumConst B
      W = width-nV x N
      An = altSum (sinAbs ∣ centre x n ∣)
      Am = altSum (sinAbs ∣ centre x m ∣)
      q = ∣ centre x n ∣
      r = ∣ centre x m ∣
  in ≤-trans
       (tri-diff (sinDiaTerm x n) (An T) (sinDiaTerm x m))
       (+-mono-≤
         (≤-trans (≤-reflexive (sym (abs-swap (An T) (sinDiaTerm x n))))
           (sinDiaTail x n m))
         (≤-trans
           (tri-diff (An T) (Am T) (sinDiaTerm x m))
           (+-mono-≤
             (begin≤ ∣ An T - Am T ∣
               ≤⟨ sinDiaMidSym q r (0≤∣p∣ (centre x n)) (0≤∣p∣ (centre x m))
                    B (centre≤cosBoundN x n) (centre≤cosBoundN x m)
                    T (1≤cosDiaT B n m) ⟩
               ∣ q - r ∣ * S
               ≤⟨ *-mono-≤-nonNeg (0≤∣p∣ (∣ centre x n ∣ - ∣ centre x m ∣))
                    (≤-trans (abs-lip (centre x n) (centre x m))
                      (centre-diff≤ x N n m N≤n N≤m))
                    (0≤sinDiaSumConst B) ≤-refl ⟩
               W * S
               ≈⟨ *-comm W S ⟩
               S * W
             ≤∎)
             (≤-trans
               (≤-reflexive
                 (cong (λ z → ∣ altSum (sinAbs r) z - sinDiaTerm x m ∣)
                   (cosDiaTcomm B n m)))
               (sinDiaTail x m n)))))
