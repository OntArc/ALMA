------------------------------------------------------------------------
-- Geometric majorants, the Cauchy estimate and the cosine limit
--
-- 几何量标、Cauchy 估计与余弦极限值
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosCauchy where

open import Data.Nat using
  (ℕ; zero; suc; z≤n; s≤s; _∸_; NonZero; pred; ≢-nonZero)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; proj₁; proj₂; _,_)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; -_; _*_; _≤_; _<_; ∣_∣; nonNegative)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-<-trans; ≤-reflexive; ≤-total; <⇒≤; +-mono-≤; +-identityˡ
  ; +-assoc; +-identityʳ; *-assoc; *-identityˡ; *-identityʳ; *-zeroˡ; *-zeroʳ
  ; *-comm; *-distribʳ-+; *-distribˡ-+; +-comm; neg-antimono-≤; ∣p∣≡p∨∣p∣≡-p
  ; ∣p+q∣≤∣p∣+∣q∣; ∣p*q∣≡∣p∣*∣q∣; +-inverseʳ; ∣-p∣≡∣p∣; <-irrefl
  ; 0≤p⇒∣p∣≡p; 0≤∣p∣; *-monoʳ-≤-nonNeg; *-monoˡ-≤-nonNeg; *-cancelˡ-≤-pos
  ; neg-distribʳ-*; <-≤-trans; neg-distribˡ-*; neg-distrib-+; ⊔-lub)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂)

open import Real using
  (CauchySeq; ε; 0<ε; embed; 0≤embed; 2ℚ; 2ℚ≡1+1; half; _≈_; _s≈_; embed-*-hom
  ; embed-+-hom; embed-mono-≤; embed-suc-pos)
open import Real.CauchyToInterval using
  (cauchy→realI; point; centre-point; centre-cauchy→realI)
open import Real.IntervalEquiv using (centre; recipPow2)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using (altSum; shift; sign; altSum-suc)
open import Real.Interval.Bounded using (bound; m≤m+nℚ)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using
  (recipPow2-bound; 0≤recipPow2; two-half; *-mono-≤-nonNeg; 2ℚ*half≡1; 0≤half
  ; 1-half≡half; half+half≡1)
open import Real.Interval.RetractCauchy using (cauchy→realI-cong)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≤⟨_⟩_; _≤∎; _≤⟨_⟩≈[_]; _≤⟨_⟩<[_]; _≤⟨_⟩≤⟨_⟩<[_])
open import Real.Interval.Series.SumTools
open import Real.Interval.Trig.Series using (altLimit; altSeq)
open import Real.Interval.Trig.CosSeqCore

------------------------------------------------------------------------
-- Geometric sums of the dyadic reciprocals
--
-- 二进倒数的几何和

-- Shifted cosine terms are dominated by the shifted reciprocal scale.
--
-- 平移的余弦项由平移倒数量标优控。
cosShift≤geo : (x : RealI) (xb : bound x ≤ embed 3) (n d : ℕ)
  → totSum (λ j → cosTerm x (n +ℕ j)) d
    ≤ totSum (λ j → embed 9 * recipPow2 (n +ℕ j)) d
cosShift≤geo x xb n d =
  totSum-mono (λ j → cosTerm x (n +ℕ j))
    (λ j → embed 9 * recipPow2 (n +ℕ j))
    (λ j → cosTerm≤geo x xb (n +ℕ j)) d

-- The scaled total collapses to the scaled geometric sum.
--
-- 缩放的总额收成缩放的几何和。
cosShift≤nine : (x : RealI) (xb : bound x ≤ embed 3) (n d : ℕ)
  → totSum (λ j → cosTerm x (n +ℕ j)) d ≤ embed 9 * rSum n d
cosShift≤nine x xb n d =
  begin≤ totSum (λ j → cosTerm x (n +ℕ j)) d
    ≤⟨ cosShift≤geo x xb n d ⟩
    totSum (λ j → embed 9 * recipPow2 (n +ℕ j)) d
    ≤⟨ ≤-reflexive (totSum-scale (embed 9) (λ j → recipPow2 (n +ℕ j)) d) ⟩
    embed 9 * rSum n d
    ≤∎

-- The wide scale dominates the scaled geometric sum.
--
-- 宽量标优控缩放后的几何和。
nineRSum≤wide : (n d : ℕ) → embed 9 * rSum n d ≤ wideC * recipPow2 n
nineRSum≤wide n d =
  begin≤ embed 9 * rSum n d
    ≤⟨ *-mono-≤-nonNeg {a = embed 9} {a' = embed 9} {b = rSum n d}
         {b' = 2ℚ * recipPow2 n} (0≤embed 9) (≤-refl {embed 9})
         (rSum-nonNeg n d) (rSum≤ n d) ⟩
    embed 9 * (2ℚ * recipPow2 n)
    ≤⟨ ≤-reflexive (sym (*-assoc (embed 9) 2ℚ (recipPow2 n))) ⟩
    wideC * recipPow2 n
    ≤∎

-- A tail of cosine partial sums is bounded by the wide reciprocal scale.
--
-- 余弦部分和的尾部由宽倒数量标界住。
sumBound : (x : RealI) (xb : bound x ≤ embed 3) (n d : ℕ)
  → totSum (λ j → cosTerm x (n +ℕ j)) d ≤ wideC * recipPow2 n
sumBound x xb n d =
  begin≤ totSum (λ j → cosTerm x (n +ℕ j)) d
    ≤⟨ cosShift≤nine x xb n d ⟩
    embed 9 * rSum n d
    ≤⟨ nineRSum≤wide n d ⟩
    wideC * recipPow2 n
    ≤∎

-- From the modulus on, the shifted partial sums differ by less than the
-- k-th precision.
--
-- 自模数起，平移的部分和相差不足第 k 层精度。
partial-lt : (x : RealI) (xb : bound x ≤ embed 3) (k n d : ℕ)
  → cosMod k ≤ℕ n
  → ∣ altSum (cosTerm x) (n +ℕ d) - altSum (cosTerm x) n ∣ < ε k
partial-lt x xb k n d N≤n =
  begin< ∣ altSum (cosTerm x) (n +ℕ d) - altSum (cosTerm x) n ∣
    ≤⟨ altSum-tail-abs≤totSum (cosTerm x) (cosTerm-nonNeg x) n d ⟩≤⟨
    sumBound x xb n d ⟩<[
    proj₂ (recipPow2-bound wideC 0≤wideC k) n N≤n ]

-- The Cauchy estimate on the two possible orders of the indices.
--
-- 在两种下标次序上的柯西估计。
cosPairBoth : (x : RealI) (xb : bound x ≤ embed 3) (k n m : ℕ)
  → cosMod k ≤ℕ n → cosMod k ≤ℕ m → (n ≤ℕ m) ⊎ (m ≤ℕ n)
  → ∣ altSum (cosTerm x) n - altSum (cosTerm x) m ∣ < ε k
cosPairBoth x xb k n m N≤n N≤m (inj₁ n≤m) =
  ≤-<-trans
    (≤-reflexive
      (trans (cong (λ z → ∣ altSum (cosTerm x) n - z ∣)
               (sym (cong (altSum (cosTerm x)) (NP.m+[n∸m]≡n {n} {m} n≤m))))
             (abs-alt-swap (cosTerm x) n (n +ℕ (m ∸ n)))))
    (partial-lt x xb k n (m ∸ n) N≤n)
cosPairBoth x xb k n m N≤n N≤m (inj₂ m≤n) =
  ≤-<-trans
    (≤-reflexive (cong (λ z → ∣ z - altSum (cosTerm x) m ∣)
      (sym (cong (altSum (cosTerm x)) (NP.m+[n∸m]≡n {m} {n} m≤n)))))
    (partial-lt x xb k m (n ∸ m) N≤m)

-- The Cauchy estimate for the cosine partial sums.
--
-- 余弦部分和的柯西估计。
cosPair-bound : (x : RealI) (xb : bound x ≤ embed 3) (k n m : ℕ)
  → cosMod k ≤ℕ n → cosMod k ≤ℕ m
  → ∣ altSum (cosTerm x) n - altSum (cosTerm x) m ∣ < ε k
cosPair-bound x xb k n m N≤n N≤m =
  cosPairBoth x xb k n m N≤n N≤m (NP.≤-total n m)

-- The cosine of a bounded representative.
--
-- 有界代表的余弦。
cosLimit : (x : RealI) (xb : bound x ≤ embed 3) → RealI
cosLimit x xb = altLimit (cosTerm x) cosMod (cosPair-bound x xb)

-- The cosine series of a representative as a Cauchy sequence.
--
-- 代表元余弦级数作为柯西序列。
cosAltSeq : (x : RealI) (xb : bound x ≤ embed 3) → CauchySeq
cosAltSeq x xb = altSeq (cosTerm x) cosMod (cosPair-bound x xb)

-- The cosine limit is the real number of the cosine series.
--
-- 余弦极限就是余弦级数对应的实数。
cosLimit-alt : (x : RealI) (xb : bound x ≤ embed 3)
             → cosLimit x xb ≡ cauchy→realI (cosAltSeq x xb)
cosLimit-alt x xb = refl

-- Equality of the cosine series yields equality of the cosine limits.
--
-- 余弦级数相等蕴含余弦极限相等。
cosLimit-eq-of-alt : (x : RealI) (xb : bound x ≤ embed 3)
                     (y : RealI) (yb : bound y ≤ embed 3)
                   → cosAltSeq x xb ≈ cosAltSeq y yb
                   → cosLimit x xb ≈ℝ cosLimit y yb
cosLimit-eq-of-alt x xb y yb h =
  cauchy→realI-cong h
