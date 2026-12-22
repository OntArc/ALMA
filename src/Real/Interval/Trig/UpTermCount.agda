------------------------------------------------------------------------
-- A counting bound for the upper triangle of the product
--
-- 乘积上三角的计数上界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.UpTermCount where

open import Data.Nat using (ℕ; suc; _∸_) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _*_; _≤_; ∣_∣)
open import Data.Rational.Properties using
  (≤-reflexive; ≤-refl; ≤-trans; *-zeroˡ; *-identityˡ; ∣p*q∣≡∣p∣*∣q∣
  ; 0≤∣p∣)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (embed; 0≤embed; embed-mono-≤)
open import Real.Interval.Atan.Core using (sign; sign-abs)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Trig.Coeff using (nsumQ)
open import Real.Interval.Trig.Nsum using (nsumQ-const)
open import Real.Interval.Trig.SumSquare using
  (altCoef; up-term; nsumQ-abs; nsumQ-mono-≤)

------------------------------------------------------------------------
-- The modulus of a signed coefficient
--
-- 带号系数的模

-- The sign does not change the modulus of a coefficient.
--
-- 符号不改变系数的模。
altCoef-abs' : (b : ℕ → ℚ) (k : ℕ) → ∣ altCoef b k ∣ ≡ ∣ b k ∣
altCoef-abs' b k = begin
  ∣ sign k * b k ∣
    ≡⟨ ∣p*q∣≡∣p∣*∣q∣ (sign k) (b k) ⟩
  ∣ sign k ∣ * ∣ b k ∣
    ≡⟨ cong (_* ∣ b k ∣) (sign-abs k) ⟩
  1ℚ * ∣ b k ∣
    ≡⟨ *-identityˡ ∣ b k ∣ ⟩
  ∣ b k ∣
  ∎

------------------------------------------------------------------------
-- The row bound
--
-- 行界

-- The inner tail is bounded by one constant per term.
--
-- 内层尾部逐项被同一个常数界住。
up-term-row₁ : (b : ℕ → ℚ) (B : ℚ) (b≤B : ∀ i → ∣ b i ∣ ≤ B) (n i : ℕ)
  → ∣ nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i)) ∣
    ≤ nsumQ (λ _ → B) (n ∸ (n ∸ i))
up-term-row₁ b B b≤B n i =
  ≤-trans
    (nsumQ-abs (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i)))
    (nsumQ-mono-≤ (λ j → ∣ altCoef b (suc (n ∸ i) +ℕ j) ∣)
                  (λ _ → B) (n ∸ (n ∸ i))
      (λ j _ → ≤-trans (≤-reflexive (altCoef-abs' b (suc (n ∸ i) +ℕ j)))
                       (b≤B (suc (n ∸ i) +ℕ j))))

-- The counted constant sum is bounded by its count.
--
-- 计数后的常数和被其项数界住。
up-term-row-mid : (b : ℕ → ℚ) (B : ℚ) (b≤B : ∀ i → ∣ b i ∣ ≤ B) (n i : ℕ)
  → ∣ nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i)) ∣
    ≤ embed (n ∸ (n ∸ i)) * B
up-term-row-mid b B b≤B n i =
  ≤-trans (up-term-row₁ b B b≤B n i)
    (nsumQ-const (λ _ → B) B (n ∸ (n ∸ i)) (λ _ _ → ≤-refl))

-- The count shifts to the full level.
--
-- 计数推移到整层。
up-term-row : (b : ℕ → ℚ) (B : ℚ) (0≤B : 0ℚ ≤ B) (b≤B : ∀ i → ∣ b i ∣ ≤ B)
  (n i : ℕ)
  → ∣ nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i)) ∣ ≤ embed n * B
up-term-row b B 0≤B b≤B n i =
  ≤-trans (up-term-row-mid b B b≤B n i)
    (*-mono-≤-nonNeg (0≤embed (n ∸ (n ∸ i)))
      (embed-mono-≤ (NP.m∸n≤m n (n ∸ i))) 0≤B (≤-refl {B}))

------------------------------------------------------------------------
-- The outer bound
--
-- 外层界

-- Each outer term is bounded by the product constant.
--
-- 每个外层项被乘积常数界住。
up-term-term : (a b : ℕ → ℚ) (A B : ℚ) (0≤B : 0ℚ ≤ B)
  (a≤A : ∀ i → ∣ a i ∣ ≤ A) (b≤B : ∀ i → ∣ b i ∣ ≤ B) (n i : ℕ)
  → ∣ altCoef a i * nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i)) ∣
    ≤ A * (embed n * B)
up-term-term a b A B 0≤B a≤A b≤B n i =
  let
    G = nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))
    prod-nonNeg : 0ℚ ≤ embed n * B
    prod-nonNeg = ≤-trans (≤-reflexive (sym (*-zeroˡ B)))
                    (*-mono-≤-nonNeg {a = 0ℚ} {a' = embed n} {b = B} {b' = B}
                      (≤-refl {0ℚ}) (0≤embed n) 0≤B (≤-refl {B}))
  in ≤-trans (≤-reflexive (∣p*q∣≡∣p∣*∣q∣ (altCoef a i) G))
       (*-mono-≤-nonNeg (0≤∣p∣ (altCoef a i))
           (≤-trans (≤-reflexive (altCoef-abs' a i)) (a≤A i))
         (0≤∣p∣ G) (up-term-row b B 0≤B b≤B n i))

-- The triangle bound and the term bound give the outer bound.
--
-- 三角不等式与逐项界给出外层界。
up-term-abs₁ : (a b : ℕ → ℚ) (A B : ℚ) (0≤B : 0ℚ ≤ B)
  (a≤A : ∀ i → ∣ a i ∣ ≤ A) (b≤B : ∀ i → ∣ b i ∣ ≤ B) (n : ℕ)
  → ∣ up-term a b n ∣ ≤ nsumQ (λ i → A * (embed n * B)) (suc n)
up-term-abs₁ a b A B 0≤B a≤A b≤B n =
  ≤-trans
    (nsumQ-abs (λ i → altCoef a i *
       nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i))) (suc n))
    (nsumQ-mono-≤ (λ i → ∣ altCoef a i *
        nsumQ (λ j → altCoef b (suc (n ∸ i) +ℕ j)) (n ∸ (n ∸ i)) ∣)
      (λ i → A * (embed n * B)) (suc n)
      (λ i _ → up-term-term a b A B 0≤B a≤A b≤B n i))

-- The outer sum is bounded by the count of the constant.
--
-- 外层和被该常数的计数界住。
up-term-abs₂ : (a b : ℕ → ℚ) (A B : ℚ) (0≤B : 0ℚ ≤ B)
  (a≤A : ∀ i → ∣ a i ∣ ≤ A) (n : ℕ)
  → nsumQ (λ i → A * (embed n * B)) (suc n)
    ≤ embed (suc n) * (A * (embed n * B))
up-term-abs₂ a b A B 0≤B a≤A n =
  nsumQ-const (λ _ → A * (embed n * B))
    (A * (embed n * B)) (suc n)
    (λ _ _ → ≤-refl {A * (embed n * B)})

------------------------------------------------------------------------
-- The counting bound
--
-- 计数上界

-- The upper triangle is bounded by the level count and the two constants.
--
-- 上三角被层计数与两个常数界住。
up-term-bound : (a b : ℕ → ℚ) (A B : ℚ) (0≤B : 0ℚ ≤ B)
  (a≤A : ∀ i → ∣ a i ∣ ≤ A) (b≤B : ∀ i → ∣ b i ∣ ≤ B) (n : ℕ)
  → ∣ up-term a b n ∣ ≤ embed (suc n) * (A * (embed n * B))
up-term-bound a b A B 0≤B a≤A b≤B n =
  ≤-trans (up-term-abs₁ a b A B 0≤B a≤A b≤B n)
          (up-term-abs₂ a b A B 0≤B a≤A n)
