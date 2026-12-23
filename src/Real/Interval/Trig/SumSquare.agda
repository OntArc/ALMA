------------------------------------------------------------------------
-- The squared partial sum, double-sum exchange and finite-sum order laws
--
-- 部分和平方、双和交换与有限和序律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SumSquare where

open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _∸_) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational as ℚR using (ℚ; 0ℚ; 1ℚ; _+_; _*_; ∣_∣)
  renaming (_≤_ to _≤ℚ_)
open import Data.Rational.Properties using
  (*-assoc; *-identityˡ; *-distribˡ-+; +-assoc; +-identityˡ; ≤-reflexive
  ; *-zeroʳ; ≤-refl; ≤-trans; +-mono-≤; ∣p*q∣≡∣p∣*∣q∣; ∣p+q∣≤∣p∣+∣q∣
  ; 0≤p⇒∣p∣≡p; 0≤∣p∣)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (swap-mid)
open import Real.Interval.Atan.Core using
  (altSum; altSum-suc; sign; sign-add; sign-abs)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Node using (mul-nonNeg)
open import Real.Interval.Trig.Coeff using (nsumQ)
open import Real.Interval.Trig.RowConv
open import Real.Interval.Trig.SumShift using
  (nsumQ-mul; nsumQ-cong; nsumQ-add; nsumQ-prefix-≤)

------------------------------------------------------------------------
-- The square of the partial sums
--
-- 部分和之积的方形双和

-- The product of the two partial sums is an outer sum over the first
-- index.
--
-- 两个部分和之积是关于第一个指标的外层和。
prod-inner : (a b : ℕ → ℚ) (n : ℕ)
           → nsumQ (a) (suc n) * nsumQ b (suc n)
             ≡ nsumQ (λ i → a i * nsumQ b (suc n)) (suc n)
prod-inner a b n = sym (nsumQ-mul (a) (nsumQ b (suc n)) (suc n))

-- Each inner sum splits at the diagonal, leaving the upper triangle.
--
-- 每个内层和在斜线处劈开，余下上三角。
prod-split-point : (a b : ℕ → ℚ) (k n : ℕ)
                  → a k * nsumQ b (suc n)
                    ≡ a k *
                        (nsumQ b (suc (n ∸ k))
                         + nsumQ (λ j → b (suc (n ∸ k) +ℕ j))
                             (n ∸ (n ∸ k)))
prod-split-point a b k n =
  cong (a k *_)
       (nsumQ-prefix-≤ (b) (n ∸ k) n (NP.m∸n≤m n k))

-- Each inner sum splits at the diagonal, leaving the upper triangle.
--
-- 每个内层和在斜线处劈开，余下上三角。
prod-split-a : (a b : ℕ → ℚ) (n : ℕ)
             → nsumQ (λ i → a i * nsumQ b (suc n)) (suc n)
               ≡ nsumQ (λ i → a i *
                   (nsumQ b (suc (n ∸ i))
                    + nsumQ (λ j → b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))))
                 (suc n)
prod-split-a a b n =
  nsumQ-cong
    (λ i → a i * nsumQ b (suc n))
    (λ i → a i *
       (nsumQ b (suc (n ∸ i))
        + nsumQ (λ j → b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))))
    (suc n)
    (λ k _ → prod-split-point a b k n)

-- Each summand distributes over the two halves.
--
-- 每个被加项对两半分配。
prod-dist : (a b : ℕ → ℚ) (k n : ℕ)
          → a k *
              (nsumQ b (suc (n ∸ k))
               + nsumQ (λ j → b (suc (n ∸ k) +ℕ j)) (n ∸ (n ∸ k)))
            ≡ a k * nsumQ b (suc (n ∸ k))
              + a k *
                nsumQ (λ j → b (suc (n ∸ k) +ℕ j)) (n ∸ (n ∸ k))
prod-dist a b k n =
  *-distribˡ-+ (a k)
    (nsumQ b (suc (n ∸ k)))
    (nsumQ (λ j → b (suc (n ∸ k) +ℕ j)) (n ∸ (n ∸ k)))

-- The distributed form is a sum of two outer sums.
--
-- 分配形是两个外层和之和。
prod-split-b1 : (a b : ℕ → ℚ) (n : ℕ)
              → nsumQ (λ i → a i *
                    (nsumQ b (suc (n ∸ i))
                     + nsumQ (λ j → b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))))
                  (suc n)
                ≡ nsumQ (λ i → a i * nsumQ b (suc (n ∸ i))
                     + a i *
                       nsumQ (λ j → b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i)))
                  (suc n)
prod-split-b1 a b n =
  nsumQ-cong
    (λ i → a i *
       (nsumQ b (suc (n ∸ i))
        + nsumQ (λ j → b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))))
    (λ i → a i * nsumQ b (suc (n ∸ i))
         + a i *
           nsumQ (λ j → b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i)))
    (suc n)
    (λ k _ → prod-dist a b k n)

-- The two halves separate into two outer sums.
--
-- 两半分成两个外层和。
prod-split-b : (a b : ℕ → ℚ) (n : ℕ)
             → nsumQ (λ i → a i *
                   (nsumQ b (suc (n ∸ i))
                    + nsumQ (λ j → b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))))
                 (suc n)
               ≡ nsumQ (λ i → a i * nsumQ b (suc (n ∸ i))) (suc n)
                 + nsumQ (λ i → a i *
                     nsumQ (λ j → b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))) (suc n)
prod-split-b a b n =
  trans (prod-split-b1 a b n)
        (nsumQ-add
          (λ i → a i * nsumQ b (suc (n ∸ i)))
          (λ i → a i *
             nsumQ (λ j → b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i)))
          (suc n))

-- The square splits into the outer form and the two halves.
--
-- 方形双和劈成外层形与两半。
prod-sq-a : (a b : ℕ → ℚ) (n : ℕ)
          → nsumQ (a) (suc n) * nsumQ b (suc n)
            ≡ nsumQ (λ i → a i *
                (nsumQ b (suc (n ∸ i))
                 + nsumQ (λ j → b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))))
              (suc n)
prod-sq-a a b n = trans (prod-inner a b n) (prod-split-a a b n)

-- The square as the diagonal part plus the upper triangle.
--
-- 方形双和写成斜线部分加上三角。
prod-sq-split : (a b : ℕ → ℚ) (n : ℕ)
              → nsumQ (a) (suc n) * nsumQ b (suc n)
                ≡ nsumQ (λ i → a i * nsumQ b (suc (n ∸ i))) (suc n)
                  + nsumQ (λ i → a i *
                      nsumQ (λ j → b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))) (suc n)
prod-sq-split a b n = trans (prod-sq-a a b n) (prod-split-b a b n)

------------------------------------------------------------------------
-- The double sum exchange
--
-- 双和交换

-- The row sum of the cosine convolution.
--
-- 余弦卷积的行和。
convRow : (a b : ℕ → ℚ) (k : ℕ) → ℚ
convRow a b k = nsumQ (λ i → a i * b (k ∸ i)) (suc k)

-- The outer sum of the row sums.
--
-- 行和的外层和。
convSum : (a b : ℕ → ℚ) (n : ℕ) → ℚ
convSum a b n = nsumQ (convRow a b) (suc n)

-- The outer sum grouped by the first index.
--
-- 按第一个指标分组的外层和。
cosRowT : (a b : ℕ → ℚ) (n : ℕ) → ℚ
cosRowT a b n = nsumQ (λ i → a i * nsumQ b (suc (n ∸ i))) (suc n)

-- The upper triangle of the new grouping.
--
-- 新分组的侧翼项。
cosRowB : (a b : ℕ → ℚ) (n : ℕ) → ℚ
cosRowB a b n = nsumQ (λ i → a i * b (suc (n ∸ i))) (suc n)

-- The tail index agrees with the shorter prefix.
--
-- 尾部指标与较短前缀一致。
conv-swap-e : (a b : ℕ → ℚ) (n : ℕ)
            → nsumQ (λ i → a i * b (suc n ∸ i)) (suc n)
              ≡ cosRowB a b n
conv-swap-e a b n =
  nsumQ-cong
    (λ i → a i * b (suc n ∸ i))
    (λ i → a i * b (suc (n ∸ i)))
    (suc n)
    (λ k k<s → cong (a k *_)
                 (cong (b) (NP.∸-suc (NP.≤-pred k<s))))

-- The row sum peels its last term.
--
-- 行和在末项处劈开。
conv-swap-d1 : (a b : ℕ → ℚ) (n : ℕ)
             → convRow a b (suc n)
               ≡ nsumQ (λ i → a i * b (suc n ∸ i)) (suc n)
                 + a (suc n) * b (suc n ∸ suc n)
conv-swap-d1 a b n = refl

-- The last term aligns with the zero index.
--
-- 末项对齐到零指标。
conv-swap-d2 : (a b : ℕ → ℚ) (n : ℕ)
             → nsumQ (λ i → a i * b (suc n ∸ i)) (suc n)
               + a (suc n) * b (suc n ∸ suc n)
               ≡ nsumQ (λ i → a i * b (suc n ∸ i)) (suc n)
                 + a (suc n) * b 0
conv-swap-d2 a b n =
  trans (conv-swap-d1 a b n)
        (cong (λ z → nsumQ (λ i → a i * b (suc n ∸ i)) (suc n)
                      + a (suc n) * z)
              (cong (b) (NP.n∸n≡0 (suc n))))

-- The row sum peels its last term and aligns the indices.
--
-- 行和劈出末项并对齐指标。
conv-swap-d : (a b : ℕ → ℚ) (n : ℕ)
            → convRow a b (suc n) ≡ cosRowB a b n + a (suc n) * b 0
conv-swap-d a b n =
  trans (conv-swap-d2 a b n)
        (cong (λ z → z + a (suc n) * b 0) (conv-swap-e a b n))

-- The inner sum of a row splits its last term.
--
-- 行的内层和劈出末项。
conv-swap-t1 : (a b : ℕ → ℚ) (i n : ℕ) → i ≤ n
             → a i * nsumQ b (suc (suc n ∸ i))
               ≡ a i *
                   (nsumQ b (suc (n ∸ i)) + b (suc (n ∸ i)))
conv-swap-t1 a b i n i≤n =
  cong (a i *_)
       (trans (cong (λ m → nsumQ b (suc m)) (NP.∸-suc i≤n)) refl)

-- The split summand distributes over its two parts.
--
-- 劈开后的被加项对两部分分配。
conv-swap-dist : (a b : ℕ → ℚ) (k n : ℕ)
               → a k *
                   (nsumQ b (suc (n ∸ k)) + b (suc (n ∸ k)))
                 ≡ a k * nsumQ b (suc (n ∸ k))
                   + a k * b (suc (n ∸ k))
conv-swap-dist a b k n =
  *-distribˡ-+ (a k) (nsumQ b (suc (n ∸ k)))
    (b (suc (n ∸ k)))

-- Every row summand splits into its prefix and its last term.
--
-- 每个行被加项劈成前缀与末项。
conv-swap-t2 : (a b : ℕ → ℚ) (n : ℕ)
             → nsumQ (λ i → a i * nsumQ b (suc (suc n ∸ i))) (suc n)
               ≡ cosRowT a b n + cosRowB a b n
conv-swap-t2 a b n =
  trans (nsumQ-cong
          (λ i → a i * nsumQ b (suc (suc n ∸ i)))
          (λ i → a i * nsumQ b (suc (n ∸ i))
               + a i * b (suc (n ∸ i)))
          (suc n)
          (λ k k<s → trans (conv-swap-t1 a b k n (NP.≤-pred k<s))
                        (conv-swap-dist a b k n)))
        (nsumQ-add
          (λ i → a i * nsumQ b (suc (n ∸ i)))
          (λ i → a i * b (suc (n ∸ i)))
          (suc n))

-- The empty tail index collapses to the empty sum.
--
-- 空的尾部指标退化为空和。
conv-swap-t3 : (a b : ℕ → ℚ) (n : ℕ)
             → nsumQ b (suc (suc n ∸ suc n)) ≡ nsumQ b (suc 0)
conv-swap-t3 a b n =
  cong (λ m → nsumQ b (suc m)) (NP.n∸n≡0 (suc n))

-- The outer sum at the next level splits into the row sums.
--
-- 下一层的外层和劈成行和。
conv-swap-t4 : (a b : ℕ → ℚ) (n : ℕ)
             → nsumQ (λ i → a i * nsumQ b (suc (suc n ∸ i))) (suc (suc n))
               ≡ (cosRowT a b n + cosRowB a b n)
                 + a (suc n) * nsumQ b (suc 0)
conv-swap-t4 a b n =
  cong₂ _+_ (conv-swap-t2 a b n)
         (cong (a (suc n) *_) (conv-swap-t3 a b n))

-- The empty prefix is zero, so the last term is a single product.
--
-- 空前缀为零，故末项是单个乘积。
conv-swap-last : (a b : ℕ → ℚ) (n : ℕ)
               → a (suc n) * nsumQ b (suc 0)
                 ≡ a (suc n) * b 0
conv-swap-last a b n = cong (a (suc n) *_) (+-identityˡ (b 0))

-- The zero case on the left side.
--
-- 左端的零情形。
conv-swap-base-L : (a b : ℕ → ℚ)
                 → 0ℚ + (0ℚ + a 0 * b 0) ≡ a 0 * b 0
conv-swap-base-L a b =
  trans (+-identityˡ (0ℚ + a 0 * b 0))
        (+-identityˡ (a 0 * b 0))

-- A one-term sum is the term itself.
--
-- 单项和即该项。
conv-swap-zero : (a b : ℕ → ℚ) → nsumQ b (suc 0) ≡ b 0
conv-swap-zero a b = +-identityˡ (b 0)

-- The zero case on the right side.
--
-- 右端的零情形。
conv-swap-base-R : (a b : ℕ → ℚ)
                 → 0ℚ + a 0 * nsumQ b (suc 0)
                   ≡ a 0 * b 0
conv-swap-base-R a b =
  trans (+-identityˡ (a 0 * nsumQ b (suc 0)))
        (cong (a 0 *_) (conv-swap-zero a b))

-- The successor case on the left side.
--
-- 左端后继情形。
conv-swap-step : (a b : ℕ → ℚ) (n : ℕ)
               → convSum a b n ≡ cosRowT a b n
               → convSum a b (suc n)
                 ≡ (cosRowT a b n + cosRowB a b n)
                   + a (suc n) * b 0
conv-swap-step a b n ih =
  trans (cong₂ _+_ ih (conv-swap-d a b n))
        (sym (+-assoc (cosRowT a b n) (cosRowB a b n)
                (a (suc n) * b 0)))

-- The successor case on the right side.
--
-- 右端后继情形。
conv-swap-step2 : (a b : ℕ → ℚ) (n : ℕ)
                → cosRowT a b (suc n)
                  ≡ (cosRowT a b n + cosRowB a b n)
                    + a (suc n) * b 0
conv-swap-step2 a b n =
  trans (conv-swap-t4 a b n)
        (cong (λ z → (cosRowT a b n + cosRowB a b n) + z) (conv-swap-last a b n))

-- The double sum exchanges its two orders.
--
-- 双重和交换求和次序。
conv-swap : (a b : ℕ → ℚ) (n : ℕ) → convSum a b n ≡ cosRowT a b n
conv-swap a b zero = trans (conv-swap-base-L a b) (sym (conv-swap-base-R a b))
conv-swap a b (suc n) =
  trans (conv-swap-step a b n (conv-swap a b n))
        (sym (conv-swap-step2 a b n))

------------------------------------------------------------------------
-- Partial sums as nested sums
--
-- 部分和作为嵌套和

-- A partial sum is the signed weighted sum of its terms.
--
-- 部分和即其带符号项之和。
altSum-nsumQ : (a : ℕ → ℚ) (d : ℕ)
             → altSum a d ≡ nsumQ (λ j → sign j * a j) d
altSum-nsumQ a zero    = refl
altSum-nsumQ a (suc d) =
  trans (altSum-suc a d) (cong (λ z → z + sign d * a d) (altSum-nsumQ a d))

-- The product of two partial sums nests the second inside the first.
--
-- 两个部分和之积把第二个嵌进第一项的每一项。
altSum-mul : (a b : ℕ → ℚ) (n : ℕ)
           → altSum a (suc n) * altSum b (suc n)
             ≡ nsumQ (λ i → sign i * a i * altSum b (suc n)) (suc n)
altSum-mul a b n =
  trans (cong (λ z → z * altSum b (suc n)) (altSum-nsumQ a (suc n)))
        (sym (nsumQ-mul (λ j → sign j * a j) (altSum b (suc n)) (suc n)))

------------------------------------------------------------------------
-- The signed square
--
-- 带号方形

-- The signed coefficients of a series.
--
-- 级数的带符号系数。
altCoef : (a : ℕ → ℚ) (i : ℕ) → ℚ
altCoef a i = sign i * a i

-- The triangle part of the signed square.
--
-- 带号方形的三角部分。
tri-term : (a b : ℕ → ℚ) (n : ℕ) → ℚ
tri-term a b n = nsumQ (λ i → altCoef a i * nsumQ (altCoef b) (suc (n ∸ i))) (suc n)

-- The upper triangle of the signed square.
--
-- 带号方形的上三角部分。
up-term : (a b : ℕ → ℚ) (n : ℕ) → ℚ
up-term a b n =
  nsumQ (λ i → altCoef a i *
      nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))) (suc n)

-- Two partial sums are the sums of their signed coefficients.
--
-- 两个部分和即其带符号系数之和。
altSum-mul-sign : (a b : ℕ → ℚ) (n : ℕ)
                → altSum a (suc n) * altSum b (suc n)
                  ≡ nsumQ (altCoef a) (suc n) * nsumQ (altCoef b) (suc n)
altSum-mul-sign a b n =
  cong₂ _*_ (altSum-nsumQ a (suc n)) (altSum-nsumQ b (suc n))

-- The signed square takes the distributed form.
--
-- 带号方形取分配形。
altSum-mul-dist : (a b : ℕ → ℚ) (n : ℕ)
                → altSum a (suc n) * altSum b (suc n)
                  ≡ nsumQ (λ i → altCoef a i *
                      (nsumQ (altCoef b) (suc (n ∸ i))
                       + nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))))
                    (suc n)
altSum-mul-dist a b n =
  trans (altSum-mul-sign a b n) (prod-sq-a (altCoef a) (altCoef b) n)

-- The signed square splits at the diagonal.
--
-- 带号方形在斜线处劈开。
altSum-mul-split : (a b : ℕ → ℚ) (n : ℕ)
                 → altSum a (suc n) * altSum b (suc n)
                   ≡ tri-term a b n + up-term a b n
altSum-mul-split a b n =
  trans (altSum-mul-dist a b n) (prod-split-b (altCoef a) (altCoef b) n)

-- The signs of two splitting indices multiply to the sign of the index.
--
-- 两个劈开指标的符号相乘得到该指标的符号。
sign-row : (k i : ℕ) → i ≤ k → sign i * sign (k ∸ i) ≡ sign k
sign-row k i i≤k = trans (sym (sign-add i (k ∸ i))) (cong sign (∸-add i k i≤k))

-- A term of the signed row is the sign of the index times the plain term.
--
-- 带号行的一项是指标符号乘无符号项。
row-sign-term : (a b : ℕ → ℚ) (k i : ℕ) → i ≤ k
              → altCoef a i * altCoef b (k ∸ i) ≡ sign k * (a i * b (k ∸ i))
row-sign-term a b k i i≤k =
  trans (swap-mid (sign i) (a i) (sign (k ∸ i)) (b (k ∸ i)))
        (cong (λ s → s * (a i * b (k ∸ i))) (sign-row k i i≤k))

-- A constant factor pulls out of a sum on the left.
--
-- 常因子从和的左侧提出。
nsumQ-mulˡ : (c : ℚ) (f : ℕ → ℚ) (n : ℕ)
           → nsumQ (λ i → c * f i) n ≡ c * nsumQ f n
nsumQ-mulˡ c f zero = sym (*-zeroʳ c)
nsumQ-mulˡ c f (suc n) =
  trans (cong (λ z → z + c * f n) (nsumQ-mulˡ c f n))
        (sym (*-distribˡ-+ c (nsumQ f n) (f n)))

-- The row of signed coefficients is the sign of the index times the row.
--
-- 带号系数的行和是指标符号乘无符号行和。
convRow-sign : (a b : ℕ → ℚ) (k : ℕ)
             → convRow (altCoef a) (altCoef b) k ≡ sign k * convRow a b k
convRow-sign a b k =
  trans (nsumQ-cong
    (λ i → altCoef a i * altCoef b (k ∸ i))
    (λ i → sign k * (a i * b (k ∸ i)))
    (suc k)
    (λ i i<sk → row-sign-term a b k i (NP.≤-pred i<sk)))
    (nsumQ-mulˡ (sign k) (λ i → a i * b (k ∸ i)) (suc k))

-- The outer sum of the signed rows pulls the sign out of each row.
--
-- 带号行的外层和把符号逐行提出。
convSum-sign : (a b : ℕ → ℚ) (n : ℕ)
             → convSum (altCoef a) (altCoef b) n
               ≡ nsumQ (λ k → sign k * convRow a b k) (suc n)
convSum-sign a b n =
  nsumQ-cong (convRow (altCoef a) (altCoef b))
    (λ k → sign k * convRow a b k) (suc n)
    (λ k _ → convRow-sign a b k)

-- A signed sum is the alternating sum of its rows.
--
-- 带号和是其各行之和的交错和。
convSum-alt : (a b : ℕ → ℚ) (n : ℕ)
            → nsumQ (λ k → sign k * convRow a b k) (suc n)
              ≡ altSum (convRow a b) (suc n)
convSum-alt a b n = sym (altSum-nsumQ (convRow a b) (suc n))

-- The grouped sum at the first index is the outer sum of the rows.
--
-- 按第一指标分组之和即各行的外层和。
convSum-mid : (a b : ℕ → ℚ) (n : ℕ)
            → cosRowT (altCoef a) (altCoef b) n
              ≡ nsumQ (λ k → sign k * convRow a b k) (suc n)
convSum-mid a b n =
  trans (sym (conv-swap (altCoef a) (altCoef b) n)) (convSum-sign a b n)

-- The triangle of the signed square is the alternating sum of the rows.
--
-- 带号方形的三角部分即各行之交错和。
tri-signed : (a b : ℕ → ℚ) (n : ℕ)
           → tri-term a b n ≡ altSum (convRow a b) (suc n)
tri-signed a b n = trans (convSum-mid a b n) (convSum-alt a b n)

-- The signed square is the alternating row sum plus the upper triangle.
--
-- 带号方形即各行之交错和加上上三角。
altSum-mul-diag : (a b : ℕ → ℚ) (n : ℕ)
                → altSum a (suc n) * altSum b (suc n)
                  ≡ altSum (convRow a b) (suc n) + up-term a b n
altSum-mul-diag a b n =
  trans (altSum-mul-split a b n) (cong (λ z → z + up-term a b n) (tri-signed a b n))

------------------------------------------------------------------------
-- Non-negativity, monotonicity and the triangle inequality of finite sums
--
-- 有限和的非负性、单调性与三角不等式

-- Zero is below the sum of two zeros.
--
-- 零不大于两个零之和。
zero≤add-zero : 0ℚ ≤ℚ ℚR._+_ 0ℚ 0ℚ
zero≤add-zero = ≤-reflexive (sym (+-identityˡ 0ℚ))

-- The sum of two non-negative terms is non-negative.
--
-- 两个非负项之和非负。
nonNeg-add : (x y : ℚ) → 0ℚ ≤ℚ x → 0ℚ ≤ℚ y → 0ℚ ≤ℚ ℚR._+_ x y
nonNeg-add x y 0≤x 0≤y = ≤-trans zero≤add-zero (+-mono-≤ 0≤x 0≤y)

-- A sum of non-negative terms is non-negative.
--
-- 非负项之和非负。
nsumQ-nonNeg : (f : ℕ → ℚ) (0≤f : ∀ i → 0ℚ ≤ℚ f i) (n : ℕ)
             → 0ℚ ≤ℚ nsumQ f n
nsumQ-nonNeg f 0≤f zero    = ≤-refl
nsumQ-nonNeg f 0≤f (suc n) =
  nonNeg-add (nsumQ f n) (f n) (nsumQ-nonNeg f 0≤f n) (0≤f n)

-- A pointwise smaller sum over the same range is smaller.
--
-- 同一范围内逐项较小则和较小。
nsumQ-mono-≤ : (f g : ℕ → ℚ) (n : ℕ) (h : ∀ i → i < n → f i ≤ℚ g i)
             → nsumQ f n ≤ℚ nsumQ g n
nsumQ-mono-≤ f g zero    h = ≤-refl
nsumQ-mono-≤ f g (suc n) h =
  +-mono-≤ (nsumQ-mono-≤ f g n (λ i lt → h i (NP.m<n⇒m<1+n lt)))
    (h n (NP.n<1+n n))

-- A finite sum is bounded by the sum of the absolute values.
--
-- 有限和被其绝对值之和界住。
nsumQ-abs : (f : ℕ → ℚ) (n : ℕ)
          → ∣ nsumQ f n ∣ ≤ℚ nsumQ (λ i → ∣ f i ∣) n
nsumQ-abs f zero    = ≤-refl
nsumQ-abs f (suc n) =
  ≤-trans ((∣p+q∣≤∣p∣+∣q∣) (nsumQ f n) (f n))
          (+-mono-≤ (nsumQ-abs f n) (≤-refl))

-- A row of a convolution of two non-negative sequences is non-negative.
--
-- 两个非负序列的卷积行非负。
convRow-nonNeg : (a b : ℕ → ℚ) (0≤a : ∀ i → 0ℚ ≤ℚ a i)
                 (0≤b : ∀ i → 0ℚ ≤ℚ b i) (k : ℕ)
               → 0ℚ ≤ℚ convRow a b k
convRow-nonNeg a b 0≤a 0≤b k =
  nsumQ-nonNeg (λ i → a i * b (k ∸ i))
    (λ i → mul-nonNeg {p = a i} {q = b (k ∸ i)} (0≤a i) (0≤b (k ∸ i)))
    (suc k)

-- The signed coefficient keeps the modulus of its bare term.
--
-- 带号系数保留其裸项的模。
altCoef-abs : (a : ℕ → ℚ) (0≤a : ∀ i → 0ℚ ≤ℚ a i) (i : ℕ)
            → ∣ altCoef a i ∣ ≡ a i
altCoef-abs a 0≤a i = begin
  ∣ sign i * a i ∣     ≡⟨ (∣p*q∣≡∣p∣*∣q∣) (sign i) (a i) ⟩
  ∣ sign i ∣ * ∣ a i ∣ ≡⟨ cong₂ _*_ (sign-abs i) refl ⟩
  1ℚ * ∣ a i ∣      ≡⟨ *-identityˡ (∣ a i ∣) ⟩
  ∣ a i ∣           ≡⟨ 0≤p⇒∣p∣≡p (0≤a i) ⟩
  a i              ∎

-- The signed coefficient factors through the sign.
--
-- 带号系数可经符号重新结合。
altCoef-split : (a : ℕ → ℚ) (i : ℕ) (y : ℚ) → (sign i * a i) * y ≡ sign i * (a i * y)
altCoef-split a i y = *-assoc (sign i) (a i) y

-- The product of a sign with a term has the modulus of the term.
--
-- 符号与裸项之积取裸项的模。
sign-mul-abs : (i : ℕ) (y : ℚ) → ∣ sign i * y ∣ ≡ ∣ y ∣
sign-mul-abs i y = begin
  ∣ sign i * y ∣ ≡⟨ (∣p*q∣≡∣p∣*∣q∣) (sign i) y ⟩
  ∣ sign i ∣ * ∣ y ∣ ≡⟨ cong₂ _*_ (sign-abs i) refl ⟩
  1ℚ * ∣ y ∣ ≡⟨ *-identityˡ (∣ y ∣) ⟩
  ∣ y ∣ ∎

-- A signed coefficient multiplied by a term strips the sign under the modulus.
--
-- 带号系数与裸项之积在模下去掉符号。
altCoef-abs-mul : (a : ℕ → ℚ) (0≤a : ∀ i → 0ℚ ≤ℚ a i) (i : ℕ) (y : ℚ)
                → ∣ altCoef a i * y ∣ ≡ ∣ a i ∣ * ∣ y ∣
altCoef-abs-mul a 0≤a i y = begin
  ∣ altCoef a i * y ∣ ≡⟨ cong (λ z → ∣ z ∣) (altCoef-split a i y) ⟩
  ∣ sign i * (a i * y) ∣ ≡⟨ sign-mul-abs i (a i * y) ⟩
  ∣ a i * y ∣ ≡⟨ (∣p*q∣≡∣p∣*∣q∣) (a i) y ⟩
  ∣ a i ∣ * ∣ y ∣ ∎

-- Each triangle term is bounded by the product of the two moduli.
--
-- 每个三角项由两个模数之积界住。
up-term-abs-term : (a b : ℕ → ℚ) (n i : ℕ)
                   (hb : ∀ k → k < suc n
                      → ∣ nsumQ (λ j → altCoef b (suc (n ∸ k) +ℕ j)) (n ∸ (n ∸ k)) ∣ ≤ℚ b (suc (n ∸ k)))
                   (0≤a : ∀ i → 0ℚ ≤ℚ a i) (i<sucn : i < suc n)
                 → ∣ altCoef a i * nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i)) ∣
                   ≤ℚ a i * b (suc (n ∸ i))
up-term-abs-term a b n i hb 0≤a i<sucn =
  ≤-trans
    (≤-reflexive
      (trans (altCoef-abs-mul a 0≤a i (nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))))
             (cong (λ z → z * ∣ nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i)) ∣) (0≤p⇒∣p∣≡p (0≤a i)))))
    (*-mono-≤-nonNeg (0≤a i) ≤-refl (0≤∣p∣ (nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))))
      (hb i i<sucn))

-- The upper triangle is bounded by the antidiagonal of the moduli.
--
-- 上三角被模数的反对角线界住。
up-abs-le : (a b : ℕ → ℚ) (n : ℕ)
            (hb : ∀ k → k < suc n
               → ∣ nsumQ (λ j → altCoef b (suc (n ∸ k) +ℕ j)) (n ∸ (n ∸ k)) ∣
                 ≤ℚ b (suc (n ∸ k)))
            (0≤a : ∀ i → 0ℚ ≤ℚ a i)
          → ∣ up-term a b n ∣ ≤ℚ cosRowB a b n
up-abs-le a b n hb 0≤a =
  ≤-trans (nsumQ-abs (λ i → altCoef a i *
            nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))) (suc n))
          (nsumQ-mono-≤ _ (λ i → a i * b (suc (n ∸ i))) (suc n)
            (λ i lt → up-term-abs-term a b n i hb 0≤a lt))
