------------------------------------------------------------------------
-- The diagonal cosine as a real function
--
-- 对角余弦作为实函数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosDiag where

open import Data.Nat using (ℕ; suc; z≤n; s≤s)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_; _*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _*_; _+_; _-_; ∣_∣)
open import Data.Rational.Properties using
  (≤-trans; ≤-reflexive; ≤-refl; ≤-<-trans; +-mono-≤; +-identityʳ; *-assoc
  ; *-distribʳ-+; *-identityˡ; <⇒≤)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0<1)
open import Real using (0≤embed; 2ℚ; embed-mono-≤; embed1≡1; CauchySeq; ε)
open import Real.CauchyToInterval using (cauchy→realI)
open import Real.Interval using (RealI)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; 0≤recipPow2; recipPow2-bound; recipPow2-mono)
open import Real.Interval.Node using (mul-nonNeg; 0≤width-n)
open import Real.Interval.Rational using (0≤sum)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.CosDiagBound
open import Real.Interval.Trig.CosDiagTail
open import Real.Interval.Trig.CosTotal using (cosBoundN; cosGeo-const)
open import Real.IntervalEquiv using (recipPow2; width-nV; width; bound-w)

------------------------------------------------------------------------
-- The diagonal cosine as a real function
--
-- 对角余弦作为实函数

-- The combined constant of the diagonal cosine bound.
--
-- 对角余弦界的合并常数。
cosDiaConst : (x : RealI) → ℚ
cosDiaConst x =
  cosDiaTailConst x
    + (cosDiaSumConst (cosBoundN x) * width x 0 + cosDiaTailConst x)

-- The combined constant is non-negative.
--
-- 合并常数非负。
0≤cosDiaConst : (x : RealI) → 0ℚ ≤ cosDiaConst x
0≤cosDiaConst x =
  0≤sum (cosDiaTailConst x)
    (cosDiaSumConst (cosBoundN x) * width x 0 + cosDiaTailConst x)
    (0≤cosDiaTailConst x)
    (0≤sum (cosDiaSumConst (cosBoundN x) * width x 0) (cosDiaTailConst x)
      (mul-nonNeg (0≤cosDiaSumConst (cosBoundN x)) (0≤width-n x 0))
      (0≤cosDiaTailConst x))

-- Multiplication distributes over the combined constant.
--
-- 乘法对合并常数分配。
cosDiaConst-mul : (x : RealI) (R : ℚ)
  → cosDiaConst x * R
    ≡ cosDiaTailConst x * R
      + ((cosDiaSumConst (cosBoundN x) * width x 0) * R
         + cosDiaTailConst x * R)
cosDiaConst-mul x R = begin
  cosDiaConst x * R
    ≡⟨ *-distribʳ-+ R (cosDiaTailConst x)
         (cosDiaSumConst (cosBoundN x) * width x 0 + cosDiaTailConst x) ⟩
  cosDiaTailConst x * R
    + (cosDiaSumConst (cosBoundN x) * width x 0 + cosDiaTailConst x) * R
    ≡⟨ cong (λ z → cosDiaTailConst x * R + z)
         (*-distribʳ-+ R (cosDiaSumConst (cosBoundN x) * width x 0)
           (cosDiaTailConst x)) ⟩
  cosDiaTailConst x * R
    + ((cosDiaSumConst (cosBoundN x) * width x 0) * R
       + cosDiaTailConst x * R)
  ∎

-- Two diagonal cosine terms are controlled by the combined constant.
--
-- 对角余弦两项由合并常数控制。
cosDiaCauchyBound : (x : RealI) (N n m : ℕ) (N≤n : N ≤ℕ n) (N≤m : N ≤ℕ m)
  → ∣ cosDiaTerm x n - cosDiaTerm x m ∣ ≤ cosDiaConst x * recipPow2 N
cosDiaCauchyBound x N n m N≤n N≤m =
  ≤-trans (cosDiaGap x N n m N≤n N≤m)
    (begin≤ cosDiaTailConst x * recipPow2 n
       + (cosDiaSumConst (cosBoundN x) * width-nV x N
          + cosDiaTailConst x * recipPow2 m)
       ≤⟨ +-mono-≤
            (*-mono-≤-nonNeg (0≤cosDiaTailConst x) ≤-refl
              (0≤recipPow2 n) (recipPow2-mono N≤n))
            (+-mono-≤
              (≤-reflexive (sym (*-assoc (cosDiaSumConst (cosBoundN x))
                (width x 0) (recipPow2 N))))
              (*-mono-≤-nonNeg (0≤cosDiaTailConst x) ≤-refl
                (0≤recipPow2 m) (recipPow2-mono N≤m))) ⟩
       cosDiaTailConst x * recipPow2 N
       + ((cosDiaSumConst (cosBoundN x) * width x 0) * recipPow2 N
          + cosDiaTailConst x * recipPow2 N)
       ≤⟨ ≤-reflexive (sym (cosDiaConst-mul x (recipPow2 N))) ⟩
       cosDiaConst x * recipPow2 N
       ≤∎)

-- The natural bound is at least one.
--
-- 自然界数至少为一。
1≤cosBoundN : (x : RealI) → 1 ≤ℕ cosBoundN x
1≤cosBoundN x = s≤s z≤n

-- The wide constant is at least one on a positive bound.
--
-- 宽常数在正界上至少为一。
1≤cosGeo-const : (B : ℕ) (1≤B : 1 ≤ℕ B) → 1ℚ ≤ cosGeo-const B
1≤cosGeo-const B 1≤B =
  ≤-trans (≤-reflexive (sym embed1≡1))
    (embed-mono-≤ (one≤pow B (2 *ℕ (3 +ℕ B)) 1≤B))

-- The tail constant is at least two.
--
-- 尾常数至少为二。
2≤cosDiaTailConst : (x : RealI) → 2ℚ ≤ cosDiaTailConst x
2≤cosDiaTailConst x =
  ≤-trans (≤-reflexive (sym (*-identityˡ 2ℚ)))
    (*-mono-≤-nonNeg {a = 1ℚ} {a' = cosGeo-const (cosBoundN x)}
      {b = 2ℚ} {b' = 2ℚ}
      (<⇒≤ 0<1) (1≤cosGeo-const (cosBoundN x) (1≤cosBoundN x))
      (0≤embed 2) (≤-refl {2ℚ}))

-- The common constant of a representative is at least two.
--
-- 代表元的公共常数至少为二。
2≤cosDiaConst : (x : RealI) → 2ℚ ≤ cosDiaConst x
2≤cosDiaConst x =
  ≤-trans (≤-reflexive (sym (+-identityʳ 2ℚ)))
    (+-mono-≤ (2≤cosDiaTailConst x) 0≤rest)
  where
  rest : ℚ
  rest = cosDiaSumConst (cosBoundN x) * width x 0 + cosDiaTailConst x

  0≤rest : 0ℚ ≤ rest
  0≤rest =
    0≤sum (cosDiaSumConst (cosBoundN x) * width x 0) (cosDiaTailConst x)
      (mul-nonNeg (0≤cosDiaSumConst (cosBoundN x)) (0≤width-n x 0))
      (0≤cosDiaTailConst x)

-- The diagonal cosine modulus.
--
-- 对角余弦的模数。
cosDiaMod : (x : RealI) (k : ℕ) → ℕ
cosDiaMod x k = proj₁ (recipPow2-bound (cosDiaConst x) (0≤cosDiaConst x) k)

-- From the modulus on, the combined bound falls below the precision.
--
-- 自模数起，合并界落在精度之下。
cosDiaMod-bound : (x : RealI) (k : ℕ)
  → cosDiaConst x * recipPow2 (cosDiaMod x k) < ε k
cosDiaMod-bound x k =
  proj₂ (recipPow2-bound (cosDiaConst x) (0≤cosDiaConst x) k)
    (cosDiaMod x k) (NP.≤-refl)

-- The modulus expands to the arithmetic form of its witness.
--
-- 模数按其见证的算术形式展开。
cosDiaMod≡ : (x : RealI) (k : ℕ)
  → cosDiaMod x k
    ≡ suc (proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x)) *ℕ suc k)
cosDiaMod≡ x k = refl

-- The diagonal cosine modulus is monotone in the precision level.
--
-- 对角余弦模数对精度层单调。
cosDiaMod-mono : (x : RealI) (j k : ℕ) → j ≤ℕ k
  → cosDiaMod x j ≤ℕ cosDiaMod x k
cosDiaMod-mono x j k j≤k =
  NP.≤-trans (NP.≤-reflexive (cosDiaMod≡ x j))
    (NP.≤-trans
      (s≤s (NP.*-monoʳ-≤ (proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x)))
        (s≤s j≤k)))
      (NP.≤-reflexive (sym (cosDiaMod≡ x k))))

-- The diagonal cosine series is a Cauchy sequence.
--
-- 对角余弦级数是柯西序列。
cosDiaSeq : (x : RealI) → CauchySeq
cosDiaSeq x = record
  { f = cosDiaTerm x
  ; μ = cosDiaMod x
  ; cauchy = λ k n m N≤n N≤m →
      ≤-<-trans
        (cosDiaCauchyBound x (cosDiaMod x k) n m N≤n N≤m)
        (cosDiaMod-bound x k)
  }

-- The cosine of a real number, defined on the diagonal.
--
-- 实数的余弦，按对角方式定义。
cosDia : RealI → RealI
cosDia x = cauchy→realI (cosDiaSeq x)
