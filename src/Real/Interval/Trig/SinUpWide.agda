------------------------------------------------------------------------
-- Wide sine upper triangle decay
--
-- 宽域正弦上三角的衰减
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinUpWide where

open import Data.Nat using (ℕ; suc; s≤s; z≤n; _∸_)
  renaming (_≤_ to _≤ℕ_; _+_ to _+ℕ_; _*_ to _*ℕ_)
import Data.Nat.Base as NB
import Data.Nat.Properties as NP
open import Data.Product using (proj₁)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _*_; ∣_∣)
open import Data.Rational.Base using (positive; nonNegative)
open import Data.Rational.Properties using
  (≤-<-trans; ≤-reflexive; ≤-trans; *-comm; *-assoc; *-identityʳ; *-identityˡ
  ; *-distribʳ-+; *-monoʳ-<-pos; *-monoˡ-≤-nonNeg; <-respʳ-≡)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Real using
  (0<embed; embed-mono-≤; 2ℚ; 2ℚ≡1+1; ε; ε-half; embed1≡1)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Trig.SumShift using (nsumQ-cong)
open import Real.Interval.Trig.SumSquare using
  (cosRowB; up-term; up-abs-le; nsumQ-mono-≤; nsumQ-mulˡ)
open import Real.Interval.Trig.SinDiag using (sinAbs≤cos-bound)
open import Real.Interval.Trig.SinStepBound using (cosRowB-add-le; row-tail-bound)
open import Real.Interval.Trig.Term using
  (sinAbs; cosAbs; sinAbs-nonNeg; term-dec-of; cosAbs-lt-ε)
open import Real.Interval.Exp.Core using (term)
open import Real.Interval.Atan.Core using (idx; idx-suc)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.Interval.Kit using (recipPow2-bound; *-mono-≤-nonNeg)

------------------------------------------------------------------------
-- Sine coefficients decrease up to two
--
-- 二以内的正弦系数递减

-- The denominator after the first odd index is at least two.
--
-- 首个奇下标之后的第一个分母至少为二。
two≤suc-idx : (n : ℕ) → 2 ≤ℕ suc (idx n)
two≤suc-idx n = s≤s (s≤s (z≤n {n +ℕ n}))

-- The denominator two odd steps ahead is also at least two.
--
-- 再前进一个奇下标后的分母也至少为二。
two≤suc-suc-idx : (n : ℕ) → 2 ≤ℕ suc (suc (idx n))
two≤suc-suc-idx n = s≤s (s≤s (z≤n {idx n}))

-- Sine coefficients decrease for any base up to two.
--
-- 底数不超过二时，正弦系数递减。
sinAbs-dec-wide : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
                → sinAbs q (suc n) ≤ sinAbs q n
sinAbs-dec-wide q 0≤q q≤2 n = begin≤
  term q (idx (suc n))
    ≤⟨ ≤-reflexive (cong (λ z → term q z) (idx-suc n)) ⟩
  term q (suc (suc (idx n)))
    ≤⟨ term-dec-of q 0≤q (suc (idx n)) b2 ⟩
  term q (suc (idx n))
    ≤⟨ term-dec-of q 0≤q (idx n) b1 ⟩
  term q (idx n)
  ≤∎
  where
    b2 = ≤-trans q≤2 (embed-mono-≤ (two≤suc-suc-idx n))
    b1 = ≤-trans q≤2 (embed-mono-≤ (two≤suc-idx n))

------------------------------------------------------------------------
-- Sine coefficients against cosine coefficients
--
-- 正弦系数对照余弦系数

-- A sine coefficient is at most twice the cosine coefficient up to two.
--
-- 底数不超过二时，正弦系数至多为余弦系数的两倍。
sinAbs≤twoCos : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
              → sinAbs q n ≤ 2ℚ * cosAbs q n
sinAbs≤twoCos q 0≤q q≤2 n =
  ≤-trans (sinAbs≤cos-bound q 0≤q 2 q≤2 n)
    (≤-reflexive (*-comm (cosAbs q n) 2ℚ))

-- A sine coefficient is at most the cosine coefficient up to one.
--
-- 底数不超过一时，正弦系数至多为余弦系数。
sinAbs≤cosAbs : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
              → sinAbs q n ≤ cosAbs q n
sinAbs≤cosAbs q 0≤q q≤1 n =
  ≤-trans
    (sinAbs≤cos-bound q 0≤q 1
      (≤-trans q≤1 (≤-reflexive (sym embed1≡1))) n)
    (≤-reflexive
      (trans (cong (cosAbs q n *_) (sym embed1≡1))
             (*-identityʳ (cosAbs q n))))

------------------------------------------------------------------------
-- The sine upper triangle
--
-- 正弦上三角

-- The sine upper triangle is bounded by the sine cosine row.
--
-- 正弦上三角被正弦余弦行界住。
sin-up-abs-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r)
                (r≤1 : r ≤ 1ℚ) (n : ℕ)
              → ∣ up-term (sinAbs q) (sinAbs r) (suc n) ∣
                ≤ cosRowB (sinAbs q) (sinAbs r) (suc n)
sin-up-abs-le q r 0≤q 0≤r r≤1 n =
  up-abs-le (sinAbs q) (sinAbs r) (suc n)
    (λ k k<sucn → row-tail-bound (sinAbs r)
      (sinAbs-dec-wide r 0≤r (unit≤2 r r≤1))
      (sinAbs-nonNeg r 0≤r)
      (suc n ∸ k) (suc n ∸ (suc n ∸ k)))
    (sinAbs-nonNeg q 0≤q)

-- The sine cosine row is at most twice the cosine row.
--
-- 正弦余弦行至多为余弦行的两倍。
cosRowB-sin≤twoCos : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
                     (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
                   → cosRowB (sinAbs q) (sinAbs r) n
                     ≤ 2ℚ * cosRowB (cosAbs q) (cosAbs r) n
cosRowB-sin≤twoCos q r 0≤q q≤2 0≤r r≤1 n =
  ≤-trans
    (nsumQ-mono-≤
      (λ i → sinAbs q i * sinAbs r (suc (n ∸ i)))
      (λ i → (2ℚ * cosAbs q i) * cosAbs r (suc (n ∸ i)))
      (suc n)
      (λ i i<n →
        *-mono-≤-nonNeg
          (sinAbs-nonNeg q 0≤q i)
          (sinAbs≤twoCos q 0≤q q≤2 i)
          (sinAbs-nonNeg r 0≤r (suc (n ∸ i)))
          (sinAbs≤cosAbs r 0≤r r≤1 (suc (n ∸ i)))))
    (≤-reflexive
      (trans
        (nsumQ-cong
          (λ i → (2ℚ * cosAbs q i) * cosAbs r (suc (n ∸ i)))
          (λ i → 2ℚ * (cosAbs q i * cosAbs r (suc (n ∸ i))))
          (suc n)
          (λ i i<n → *-assoc 2ℚ (cosAbs q i) (cosAbs r (suc (n ∸ i)))))
        (nsumQ-mulˡ 2ℚ (λ i → cosAbs q i * cosAbs r (suc (n ∸ i))) (suc n))))

-- Scaling the cosine row by two passes through the sum bound.
--
-- 余弦行乘以二穿过和上界。
two-cosRow≤two-cos : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (n : ℕ)
                   → 2ℚ * cosRowB (cosAbs q) (cosAbs r) (suc n)
                     ≤ 2ℚ * cosAbs (q + r) (suc (suc n))
two-cosRow≤two-cos q r 0≤q 0≤r n =
  *-monoˡ-≤-nonNeg 2ℚ {{nonNegative 0≤2ℚ}}
    (cosRowB-add-le q r 0≤q 0≤r (suc n))

-- Two times the cosine of the sum is below the precision once the modulus
-- at the halved level is reached.
--
-- 两份半层精度相加回到原精度。
two-mul-eps : (k : ℕ) → 2ℚ * ε (suc (2 *ℕ k)) ≡ ε k
two-mul-eps k =
  begin
    2ℚ * ε (suc (2 *ℕ k))
      ≡⟨ cong (λ z → z * ε (suc (2 *ℕ k))) (sym 2ℚ≡1+1) ⟩
    (1ℚ + 1ℚ) * ε (suc (2 *ℕ k))
      ≡⟨ *-distribʳ-+ (ε (suc (2 *ℕ k))) 1ℚ 1ℚ ⟩
    1ℚ * ε (suc (2 *ℕ k)) + 1ℚ * ε (suc (2 *ℕ k))
      ≡⟨ cong₂ _+_ (*-identityˡ (ε (suc (2 *ℕ k))))
                  (*-identityˡ (ε (suc (2 *ℕ k)))) ⟩
    ε (suc (2 *ℕ k)) + ε (suc (2 *ℕ k))
      ≡⟨ ε-half k ⟩
    ε k
  ∎

------------------------------------------------------------------------
-- Wide sine upper triangle decay
--
-- 宽域正弦上三角的衰减

-- The sine upper triangle is bounded by twice the cosine of the sum.
--
-- 正弦上三角被和余弦的两倍界住。
sin-up-wide-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
                 (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
               → ∣ up-term (sinAbs q) (sinAbs r) (suc n) ∣
                 ≤ 2ℚ * cosAbs (q + r) (suc (suc n))
sin-up-wide-le q r 0≤q q≤2 0≤r r≤1 n =
  begin≤ ∣ up-term (sinAbs q) (sinAbs r) (suc n) ∣
    ≤⟨ sin-up-abs-le q r 0≤q 0≤r r≤1 n ⟩
    cosRowB (sinAbs q) (sinAbs r) (suc n)
    ≤⟨ cosRowB-sin≤twoCos q r 0≤q q≤2 0≤r r≤1 (suc n) ⟩
    2ℚ * cosRowB (cosAbs q) (cosAbs r) (suc n)
    ≤⟨ two-cosRow≤two-cos q r 0≤q 0≤r n ⟩
    2ℚ * cosAbs (q + r) (suc (suc n)) ≤∎

-- The wide sine upper triangle falls below the level once the halved
-- modulus is reached.
--
-- 到达半层模数后，宽域正弦上三角落在精度之下。
-- 到达半层模数后，两倍和余弦落在精度之下。
two-cos-lt-eps : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
                 (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                 (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
                 (k n : ℕ)
               → proj₁ (recipPow2-bound 2ℚ 0≤2ℚ (suc (2 *ℕ k))) ≤ℕ n
               → 2ℚ * cosAbs (q + r) (suc (suc n)) < ε k
two-cos-lt-eps q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 k n N≤n =
  <-respʳ-≡ (two-mul-eps k)
    (*-monoʳ-<-pos 2ℚ {{positive (0<embed 1)}}
      (cosAbs-lt-ε (q + r) 0≤qr qr≤2 (suc (2 *ℕ k)) (suc n)
        (NP.≤-trans N≤n (NP.n≤1+n n))))

-- The wide sine upper-triangle term is below the precision at the doubled level.
--
-- 宽域正弦上三角项在双倍层级下低于精度。
sin-up-below-wide : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
                    (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                    (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
                    (k n : ℕ)
                  → proj₁ (recipPow2-bound 2ℚ 0≤2ℚ (suc (2 *ℕ k))) ≤ℕ n
                  → ∣ up-term (sinAbs q) (sinAbs r) (suc n) ∣ < ε k
sin-up-below-wide q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 k n N≤n =
  ≤-<-trans (sin-up-wide-le q r 0≤q q≤2 0≤r r≤1 n)
    (two-cos-lt-eps q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 k n N≤n)
