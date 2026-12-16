------------------------------------------------------------------------
-- Cosine sequence of a bounded representative
--
-- 有界代表上的余弦序列
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosSeqCore where

open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s; NonZero; pred; ≢-nonZero)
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
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂)

open import Base.RationalRing using
  (0≤1; 0<1; neg-sub; sub-shift-cancel; swap-mid; flip3; sub-add-split
  ; neg-involutive; neg-0)
open import Real using
  (CauchySeq; ε; 0<ε; embed; 0≤embed; 2ℚ; 2ℚ≡1+1; half; _s≈_; embed-*-hom
  ; embed-+-hom; embed-mono-≤; embed-suc-pos)
open import Real.IntervalEquiv using (centre; recipPow2)
open import Real.Interval using (RealI)
open import Real.Interval.Bounded using (bound; m≤m+nℚ)
open import Real.Interval.Kit using
  (recipPow2-bound; 0≤recipPow2; two-half; *-mono-≤-nonNeg; 2ℚ*half≡1; 0≤half
  ; 1-half≡half; half+half≡1; abs-swap; sub≤self; abs-lt-two; one≤two-mul)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≤⟨_⟩_; _≤∎; _≤⟨_⟩≈[_]; _≤⟨_⟩<[_]; _≤⟨_⟩≤⟨_⟩<[_])
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Trig.Term using
  (cosAbs; cosIdx; cosIdx-eq; cosAbs-nonNeg; cosAbs-geo-three)
open import Real.Interval.Trig.RepBound using (centre-abs≤bound)

------------------------------------------------------------------------
-- Difference bounds of non-negative terms
--
-- 非负项差的界

-- The n-th cosine coefficient of the n-th centre, which is the n-th term
-- of the cosine sequence.
--
-- 第 n 个中心在第 n 层的余弦系数，即余弦序列的第 n 项。
cosTerm : (x : RealI) (n : ℕ) → ℚ
cosTerm x n = cosAbs ∣ centre x n ∣ (suc (suc (suc n)))

-- The cosine term is non-negative.
--
-- 余弦项非负。
cosTerm-nonNeg : (x : RealI) (n : ℕ) → 0ℚ ≤ cosTerm x n
cosTerm-nonNeg x n =
  cosAbs-nonNeg ∣ centre x n ∣ (0≤∣p∣ (centre x n)) (suc (suc (suc n)))

-- The geometric constant of the wide estimate: nine times two.
--
-- 宽估计的几何常数：九乘二。
wideC : ℚ
wideC = embed 9 * 2ℚ

-- The wide constant is non-negative.
--
-- 宽常数非负。
0≤wideC : 0ℚ ≤ wideC
0≤wideC =
  begin≤ 0ℚ
    ≤⟨ ≤-reflexive (sym (*-zeroˡ 0ℚ)) ⟩
    0ℚ * 0ℚ
    ≤⟨ *-mono-≤-nonNeg {a = 0ℚ} {a' = embed 9} {b = 0ℚ} {b' = 2ℚ}
         (≤-refl {0ℚ}) (0≤embed 9) (≤-refl {0ℚ}) 0≤2ℚ ⟩
    wideC
    ≤∎

-- The modulus of the cosine sequence is the dyadic modulus of the wide
-- constant.
--
-- 余弦序列的模数取宽常数的二进模数。
cosMod : ℕ → ℕ
cosMod k = proj₁ (recipPow2-bound wideC 0≤wideC k)

-- Nine times a dyadic reciprocal dominates every cosine term.
--
-- 九乘二进倒数优控每个余弦项。
cosTerm≤geo : (x : RealI) (xb : bound x ≤ embed 3) (n : ℕ)
  → cosTerm x n ≤ embed 9 * recipPow2 n
cosTerm≤geo x xb n =
  cosAbs-geo-three ∣ centre x n ∣ (0≤∣p∣ (centre x n))
    (≤-trans (centre-abs≤bound x n) xb) n

-- The cosine term also stays below the wide reciprocal scale.
--
-- 余弦项同时落在宽倒数量标之下。
cosTerm≤wide : (x : RealI) (xb : bound x ≤ embed 3) (n : ℕ)
  → cosTerm x n ≤ wideC * recipPow2 n
cosTerm≤wide x xb n =
  begin≤ cosTerm x n
    ≤⟨ cosTerm≤geo x xb n ⟩
    embed 9 * recipPow2 n
    ≤⟨ *-mono-≤-nonNeg {a = embed 9} {a' = embed 9} {b = recipPow2 n}
         {b' = 2ℚ * recipPow2 n} (0≤embed 9) (≤-refl {embed 9})
         (0≤recipPow2 n) (one≤two-mul (recipPow2 n) (0≤recipPow2 n)) ⟩
    embed 9 * (2ℚ * recipPow2 n)
    ≤⟨ ≤-reflexive (sym (*-assoc (embed 9) 2ℚ (recipPow2 n))) ⟩
    wideC * recipPow2 n
    ≤∎

-- Beyond the modulus every cosine term falls below the k-th precision.
--
-- 越过模数之后，每个余弦项都落在第 k 层精度之下。
cosTerm-lt : (x : RealI) (xb : bound x ≤ embed 3) (k n : ℕ)
  → cosMod k ≤ℕ n → cosTerm x n < ε k
cosTerm-lt x xb k n N≤n =
  begin< cosTerm x n
    ≤⟨ cosTerm≤wide x xb n ⟩<[
    proj₂ (recipPow2-bound wideC 0≤wideC k) n N≤n ]

-- Two cosine terms beyond the modulus differ by less than the k-th
-- precision in one direction.
--
-- 越过模数的两个余弦项，在一个方向上相差不足第 k 层精度。
cosGap-lt : (x : RealI) (xb : bound x ≤ embed 3) (k a b : ℕ)
  → cosMod k ≤ℕ a → cosMod k ≤ℕ b
  → cosTerm x a - cosTerm x b < ε k
cosGap-lt x xb k a b Na Nb =
  begin< cosTerm x a - cosTerm x b
    ≤⟨ sub≤self (cosTerm x a) (cosTerm x b) (cosTerm-nonNeg x b) ⟩<[
    cosTerm-lt x xb k a Na ]

-- A representative whose uniform bound stays below three yields a Cauchy
-- sequence of cosine coefficients.
--
-- 一致界不超过三的代表给出余弦系数的柯西序列。
cosSeq-bound : (x : RealI) (xb : bound x ≤ embed 3) → CauchySeq
cosSeq-bound x xb = record
  { f = cosTerm x
  ; μ = cosMod
  ; cauchy = λ k n m n≥ m≥ →
      abs-lt-two (cosTerm x n - cosTerm x m) (ε k)
        (cosGap-lt x xb k n m n≥ m≥)
        (≤-<-trans (≤-reflexive (neg-sub (cosTerm x n) (cosTerm x m)))
          (cosGap-lt x xb k m n m≥ n≥))
  }
