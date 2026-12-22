------------------------------------------------------------------------
-- The diagonal sine as a real function
--
-- 对角正弦作为实函数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinDiaReal where

open import Data.Nat using (ℕ; suc; s≤s; _⊔_)
  renaming (_≤_ to _≤ℕ_; _*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _<_; _*_; _+_; _-_; ∣_∣)
open import Data.Rational.Properties using
  (≤-trans; ≤-reflexive; ≤-refl; ≤-<-trans; *-assoc; +-mono-≤; *-distribʳ-+)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (CauchySeq; ε)
open import Real.CauchyToInterval using (cauchy→realI)
open import Real.Interval using (RealI)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; recipPow2-bound; recipPow2-mono; 0≤recipPow2)
open import Real.Interval.Node using (mul-nonNeg; 0≤width-n)
open import Real.Interval.Rational using (0≤sum)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.CosTotal using (cosBoundN)
open import Real.Interval.Trig.SinDiag using
  (sinDiaTerm; sinDiaTailConst; 0≤sinDiaTailConst)
open import Real.Interval.Trig.SinGap
open import Real.IntervalEquiv using (recipPow2; width-nV; width; bound-w)

------------------------------------------------------------------------
-- The diagonal sine as a real function
--
-- 对角正弦作为实函数

-- The combined constant of the diagonal sine bound.
--
-- 对角正弦界的合并常数。
sinDiaConst : (x : RealI) → ℚ
sinDiaConst x =
  sinDiaTailConst x
    + (sinDiaSumConst (cosBoundN x) * width x 0 + sinDiaTailConst x)

-- The combined constant is non-negative.
--
-- 合并常数非负。
0≤sinDiaConst : (x : RealI) → 0ℚ ≤ sinDiaConst x
0≤sinDiaConst x =
  0≤sum (sinDiaTailConst x)
    (sinDiaSumConst (cosBoundN x) * width x 0 + sinDiaTailConst x)
    (0≤sinDiaTailConst x)
    (0≤sum (sinDiaSumConst (cosBoundN x) * width x 0) (sinDiaTailConst x)
      (mul-nonNeg (0≤sinDiaSumConst (cosBoundN x)) (0≤width-n x 0))
      (0≤sinDiaTailConst x))

-- Multiplication distributes over the combined constant.
--
-- 乘法对合并常数分配。
sinDiaConst-mul : (x : RealI) (R : ℚ)
  → sinDiaConst x * R
    ≡ sinDiaTailConst x * R
      + ((sinDiaSumConst (cosBoundN x) * width x 0) * R
         + sinDiaTailConst x * R)
sinDiaConst-mul x R = begin
  sinDiaConst x * R
    ≡⟨ *-distribʳ-+ R (sinDiaTailConst x)
         (sinDiaSumConst (cosBoundN x) * width x 0 + sinDiaTailConst x) ⟩
  sinDiaTailConst x * R
    + (sinDiaSumConst (cosBoundN x) * width x 0 + sinDiaTailConst x) * R
    ≡⟨ cong (λ z → sinDiaTailConst x * R + z)
         (*-distribʳ-+ R (sinDiaSumConst (cosBoundN x) * width x 0)
           (sinDiaTailConst x)) ⟩
  sinDiaTailConst x * R
    + ((sinDiaSumConst (cosBoundN x) * width x 0) * R
       + sinDiaTailConst x * R)
  ∎

-- Two diagonal sine terms are controlled by the combined constant.
--
-- 对角正弦两项由合并常数控制。
sinDiaCauchyBound : (x : RealI) (N n m : ℕ) (N≤n : N ≤ℕ n) (N≤m : N ≤ℕ m)
  → ∣ sinDiaTerm x n - sinDiaTerm x m ∣ ≤ sinDiaConst x * recipPow2 N
sinDiaCauchyBound x N n m N≤n N≤m =
  ≤-trans (sinDiaGap x N n m N≤n N≤m)
    (begin≤ sinDiaTailConst x * recipPow2 n
       + (sinDiaSumConst (cosBoundN x) * width-nV x N
          + sinDiaTailConst x * recipPow2 m)
       ≤⟨ +-mono-≤
            (*-mono-≤-nonNeg (0≤sinDiaTailConst x) ≤-refl
              (0≤recipPow2 n) (recipPow2-mono N≤n))
            (+-mono-≤
              (≤-reflexive (sym (*-assoc (sinDiaSumConst (cosBoundN x))
                (width x 0) (recipPow2 N))))
              (*-mono-≤-nonNeg (0≤sinDiaTailConst x) ≤-refl
                (0≤recipPow2 m) (recipPow2-mono N≤m))) ⟩
       sinDiaTailConst x * recipPow2 N
       + ((sinDiaSumConst (cosBoundN x) * width x 0) * recipPow2 N
          + sinDiaTailConst x * recipPow2 N)
       ≤⟨ ≤-reflexive (sym (sinDiaConst-mul x (recipPow2 N))) ⟩
       sinDiaConst x * recipPow2 N
       ≤∎)

-- The diagonal sine modulus.
--
-- 对角正弦模数。
sinDiaSeqMod : (x : RealI) (k : ℕ) → ℕ
sinDiaSeqMod x k =
  proj₁ (recipPow2-bound (sinDiaConst x) (0≤sinDiaConst x) k)

-- From the modulus on, the combined bound falls below the precision.
--
-- 自模数起，合并界落在精度之下。
sinDiaSeqMod-bound : (x : RealI) (k : ℕ)
  → sinDiaConst x * recipPow2 (sinDiaSeqMod x k) < ε k
sinDiaSeqMod-bound x k =
  proj₂ (recipPow2-bound (sinDiaConst x) (0≤sinDiaConst x) k)
    (sinDiaSeqMod x k) (NP.≤-refl)

-- The modulus expands to the arithmetic form of its witness.
--
-- 模数按其见证的算术形式展开。
sinDiaSeqMod≡ : (x : RealI) (k : ℕ)
  → sinDiaSeqMod x k
    ≡ suc (proj₁ (bound-w (sinDiaConst x) (0≤sinDiaConst x)) *ℕ suc k)
sinDiaSeqMod≡ x k = refl

-- The diagonal sine modulus is monotone in the precision level.
--
-- 对角正弦模数对精度层单调。
sinDiaSeqMod-mono : (x : RealI) (j k : ℕ) → j ≤ℕ k
  → sinDiaSeqMod x j ≤ℕ sinDiaSeqMod x k
sinDiaSeqMod-mono x j k j≤k =
  NP.≤-trans (NP.≤-reflexive (sinDiaSeqMod≡ x j))
    (NP.≤-trans
      (s≤s (NP.*-monoʳ-≤ (proj₁ (bound-w (sinDiaConst x) (0≤sinDiaConst x)))
        (s≤s j≤k)))
      (NP.≤-reflexive (sym (sinDiaSeqMod≡ x k))))

-- The sampling modulus, raised to grow at least like the identity.
--
-- 采样模数，抬到至少按恒等增长。
sinDiaMu : (x : RealI) (k : ℕ) → ℕ
sinDiaMu x k = sinDiaSeqMod x k ⊔ suc k

-- The sampling modulus is at least the raw diagonal modulus.
--
-- 采样模数不小于原始对角模数。
sinDiaMu-lb : (x : RealI) (k : ℕ) → sinDiaSeqMod x k ≤ℕ sinDiaMu x k
sinDiaMu-lb x k = NP.m≤m⊔n (sinDiaSeqMod x k) (suc k)

-- The sampling modulus grows at least like the identity.
--
-- 采样模数至少按恒等增长。
sinDiaMu-suc : (x : RealI) (k : ℕ) → suc k ≤ℕ sinDiaMu x k
sinDiaMu-suc x k = NP.m≤n⊔m (sinDiaSeqMod x k) (suc k)

-- The sampling modulus still puts the combined bound below the target
-- precision.
--
-- 采样模数仍使合并界落在目标精度之下。
sinDiaMu-bound : (x : RealI) (k : ℕ)
  → sinDiaConst x * recipPow2 (sinDiaMu x k) < ε k
sinDiaMu-bound x k =
  ≤-<-trans
    (*-mono-≤-nonNeg {a = sinDiaConst x} {a' = sinDiaConst x}
      {b = recipPow2 (sinDiaMu x k)} {b' = recipPow2 (sinDiaSeqMod x k)}
      (0≤sinDiaConst x) (≤-refl)
      (0≤recipPow2 (sinDiaMu x k)) (recipPow2-mono (sinDiaMu-lb x k)))
    (sinDiaSeqMod-bound x k)

-- The diagonal sine series is a Cauchy sequence.
--
-- 对角正弦级数是柯西序列。
sinDiaSeq : (x : RealI) → CauchySeq
sinDiaSeq x = record
  { f = sinDiaTerm x
  ; μ = sinDiaMu x
  ; cauchy = λ k n m N≤n N≤m →
      ≤-<-trans
        (sinDiaCauchyBound x (sinDiaMu x k) n m N≤n N≤m)
        (sinDiaMu-bound x k)
  }

-- The sine of a real number, defined on the diagonal.
--
-- 实数的正弦，按对角方式定义。
sinDia : RealI → RealI
sinDia x = cauchy→realI (sinDiaSeq x)
