------------------------------------------------------------------------
-- Halves of the sine coefficients and their step ratios
--
-- 正弦系数的两半分解与相邻比
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinHalfSplit where

open import Data.Nat using (ℕ; zero; suc; _<_; _∸_)
open import Data.Nat.Base using (z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Rational as ℚR using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_; ∣_∣)
  renaming (_≤_ to _≤ℚ_)
open import Data.Rational.Properties using
  (*-assoc; *-comm; *-identityˡ; *-identityʳ; *-distribˡ-+; *-distribʳ-+
  ; *-cancelˡ-≤-pos; neg-distribˡ-*; +-assoc; +-identityˡ; +-comm
  ; ≤-reflexive; ≤-<-trans; +-identityʳ; ≤-refl; ≤-trans; +-mono-≤
  ; ∣p*q∣≡∣p∣*∣q∣; ∣p+q∣≤∣p∣+∣q∣; 0≤p⇒∣p∣≡p; 0≤∣p∣; ∣-p∣≡∣p∣
  ; *-zeroˡ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Real using
  (embed; ε; 2ℚ; embed-*; embed-mono-≤; 0≤embed; embed-suc-pos; 2ℚ≡1+1)
open import Real.Interval.Atan.Core using
  (altSum; altSum-suc; altSum-bounds; altSum-diff; shift; sign)
open import Real.Interval.Exp.Factorial using (invProd; prod; invProd-mul-embed)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Rational using (powQ; powQ-suc)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≈⟨_⟩_; _≤∎)
open import Real.Interval.Trig.ParitySum using (bc; dbl)
open import Real.Interval.Trig.Term using
  (cosAbs; sinAbs; cosIdx; cosAbs-nonNeg; sinAbs-nonNeg)
open import Real.Interval.Trig.Limit using (altSum-cong)
open import Real.Interval.Trig.Coeff using (nsumQ; coef)
open import Real.Interval.Trig.SumShift using (nsumQ-mul; nsumQ-cong; dbl-∸)
open import Real.Interval.Trig.RowConv
open import Real.Interval.Trig.SumSquare
open import Real.Interval.Trig.SinStepBound

------------------------------------------------------------------------
-- The sine halves of the two factors
--
-- 两因子的正弦两半

-- The even half before the index is shifted.
--
-- 指标平移前的偶半。
sinEvenRaw : (q r : ℚ) (n : ℕ) → ℚ
sinEvenRaw q r n =
  nsumQ (λ i → coef (dbl i) (suc (dbl n) ∸ dbl i) * powQ q (dbl i) * powQ r (suc (dbl n) ∸ dbl i)) (suc n)

-- The even half after the index is shifted.
--
-- 指标平移后的偶半。
sinEvenNorm : (q r : ℚ) (n : ℕ) → ℚ
sinEvenNorm q r n =
  nsumQ (λ i → coef (dbl i) (suc (dbl (n ∸ i))) * powQ q (dbl i) * powQ r (suc (dbl (n ∸ i)))) (suc n)

-- The odd half before the index is shifted.
--
-- 指标平移前的奇半。
sinOddRaw : (q r : ℚ) (n : ℕ) → ℚ
sinOddRaw q r n =
  nsumQ (λ i → coef (suc (dbl i)) (suc (dbl n) ∸ suc (dbl i)) * powQ q (suc (dbl i)) * powQ r (suc (dbl n) ∸ suc (dbl i))) (suc n)

-- The odd half after the index is shifted.
--
-- 指标平移后的奇半。
sinOddNorm : (q r : ℚ) (n : ℕ) → ℚ
sinOddNorm q r n =
  nsumQ (λ i → coef (suc (dbl i)) (dbl (n ∸ i)) * powQ q (suc (dbl i)) * powQ r (dbl (n ∸ i))) (suc n)

-- The even half of the sine convolution.
--
-- 正弦卷积的偶半。
sinCosHalf : (q r : ℚ) (n : ℕ) → ℚ
sinCosHalf q r n = nsumQ (λ i → cosAbs q i * sinAbs r (n ∸ i)) (suc n)

-- The odd half of the sine convolution.
--
-- 正弦卷积的奇半。
sinSinHalf : (q r : ℚ) (n : ℕ) → ℚ
sinSinHalf q r n = nsumQ (λ i → sinAbs q i * cosAbs r (n ∸ i)) (suc n)

-- The mixed coefficient reaches the paired powers.
--
-- 混合系数化成幂与倒数的配对积。
coef-prod-mixed : (q r : ℚ) (a b : ℕ)
                → coef a b * powQ q a * powQ r b
                  ≡ (powQ q a * invProd a) * (powQ r b * invProd b)
coef-prod-mixed q r a b =
  trans (coef-prod-a (invProd a) (invProd b) (powQ q a) (powQ r b))
        (coef-prod-b (invProd a) (invProd b) (powQ q a) (powQ r b))

-- The even sine summand is a cosine factor times a sine factor.
--
-- 正弦偶被加项是一个余弦因子乘一个正弦因子。
sinEven-eq : (q r : ℚ) (i n : ℕ)
           → coef (dbl i) (suc (dbl (n ∸ i))) * powQ q (dbl i) * powQ r (suc (dbl (n ∸ i)))
             ≡ cosAbs q i * sinAbs r (n ∸ i)
sinEven-eq q r i n =
  trans (coef-prod-mixed q r (dbl i) (suc (dbl (n ∸ i))))
        (cong₂ _*_ (sym (cosAbs-dbl q i)) (sym (sinAbs-dbl r (n ∸ i))))

-- The odd sine summand is a sine factor times a cosine factor.
--
-- 正弦奇被加项是一个正弦因子乘一个余弦因子。
sinOdd-eq : (q r : ℚ) (i n : ℕ)
          → coef (suc (dbl i)) (dbl (n ∸ i)) * powQ q (suc (dbl i)) * powQ r (dbl (n ∸ i))
            ≡ sinAbs q i * cosAbs r (n ∸ i)
sinOdd-eq q r i n =
  trans (coef-prod-mixed q r (suc (dbl i)) (dbl (n ∸ i)))
        (cong₂ _*_ (sym (sinAbs-dbl q i)) (sym (cosAbs-dbl r (n ∸ i))))

-- Two successors cancel in the difference.
--
-- 两个后继在差中相消。
suc-∸-suc : (a b : ℕ) → suc a ∸ suc b ≡ a ∸ b
suc-∸-suc a b = refl

-- The even half reads through the shifted doubled difference.
--
-- 偶半经平移双倍差读出。
sinAbs-split-even : (q r : ℚ) (n : ℕ)
                  → sinAbs (q + r) n ≡ sinEvenNorm q r n + sinOddRaw q r n
sinAbs-split-even q r n = begin
  sinAbs (q + r) n
    ≡⟨ sinAbs-split q r n ⟩
  sinEvenRaw q r n + sinOddRaw q r n
    ≡⟨ cong (λ s → s + sinOddRaw q r n)
            (nsumQ-cong (λ k → coef (dbl k) (suc (dbl n) ∸ dbl k) * powQ q (dbl k) * powQ r (suc (dbl n) ∸ dbl k))
                        (λ k → coef (dbl k) (suc (dbl (n ∸ k))) * powQ q (dbl k) * powQ r (suc (dbl (n ∸ k))))
                        (suc n)
                        (λ k b → cong (λ z → coef (dbl k) z * powQ q (dbl k) * powQ r z)
                                      (suc-dbl-∸ k n (NP.≤-pred b)))) ⟩
  sinEvenNorm q r n + sinOddRaw q r n ∎

-- The odd half reads through the doubled difference.
--
-- 奇半经双倍差读出。
sinAbs-split-dbl : (q r : ℚ) (n : ℕ)
                 → sinAbs (q + r) n ≡ sinEvenNorm q r n + sinOddNorm q r n
sinAbs-split-dbl q r n = begin
  sinAbs (q + r) n
    ≡⟨ sinAbs-split-even q r n ⟩
  sinEvenNorm q r n + sinOddRaw q r n
    ≡⟨ cong (λ s → sinEvenNorm q r n + s)
            (nsumQ-cong (λ k → coef (suc (dbl k)) (suc (dbl n) ∸ suc (dbl k)) * powQ q (suc (dbl k)) * powQ r (suc (dbl n) ∸ suc (dbl k)))
                        (λ k → coef (suc (dbl k)) (dbl (n ∸ k)) * powQ q (suc (dbl k)) * powQ r (dbl (n ∸ k)))
                        (suc n)
                        (λ k _ → cong (λ z → coef (suc (dbl k)) z * powQ q (suc (dbl k)) * powQ r z)
                                      (trans (suc-∸-suc (dbl n) (dbl k)) (dbl-∸ k n)))) ⟩
  sinEvenNorm q r n + sinOddNorm q r n ∎

-- The sine of a sum splits into its cosine and sine convolutions.
--
-- 和的正心劈成余弦卷积与正弦卷积。
sinAbs-add : (q r : ℚ) (n : ℕ)
           → sinAbs (q + r) n ≡ sinCosHalf q r n + sinSinHalf q r n
sinAbs-add q r n = begin
  sinAbs (q + r) n
    ≡⟨ sinAbs-split-dbl q r n ⟩
  sinEvenNorm q r n + sinOddNorm q r n
    ≡⟨ cong (λ s → s + sinOddNorm q r n)
            (nsumQ-cong (λ k → coef (dbl k) (suc (dbl (n ∸ k))) * powQ q (dbl k) * powQ r (suc (dbl (n ∸ k))))
                        (λ k → cosAbs q k * sinAbs r (n ∸ k))
                        (suc n)
                        (λ k _ → sinEven-eq q r k n)) ⟩
  sinCosHalf q r n + sinOddNorm q r n
    ≡⟨ cong (λ s → sinCosHalf q r n + s)
            (nsumQ-cong (λ k → coef (suc (dbl k)) (dbl (n ∸ k)) * powQ q (suc (dbl k)) * powQ r (dbl (n ∸ k)))
                        (λ k → sinAbs q k * cosAbs r (n ∸ k))
                        (suc n)
                        (λ k _ → sinOdd-eq q r k n)) ⟩
  sinCosHalf q r n + sinSinHalf q r n ∎

-- The sine partial sums of a sum split the same way.
--
-- 和的正心部分和按同一方式劈开。
sinSum-eq : (q r : ℚ) (n : ℕ)
          → altSum (λ j → sinAbs (q + r) j) (suc n)
            ≡ altSum (λ j → sinCosHalf q r j + sinSinHalf q r j) (suc n)
sinSum-eq q r n =
  altSum-cong (λ j → sinAbs (q + r) j)
              (λ j → sinCosHalf q r j + sinSinHalf q r j)
              (λ k → sinAbs-add q r k)
              (suc n)

-- The sine correction at zero vanishes.
--
-- 正弦修正在零处消失。
convS-zero : (q r : ℚ) → convS q r 0 ≡ 0ℚ
convS-zero q r = refl

-- The sine correction at a successor is a full convolution row.
--
-- 正弦修正在后继处是一整条卷积行。
convS-suc : (q r : ℚ) (m : ℕ) → convS q r (suc m) ≡ convRow (sinAbs q) (sinAbs r) m
convS-suc q r m =
  nsumQ-cong (λ i → sinAbs q i * sinAbs r (suc m ∸ suc i))
             (λ i → sinAbs q i * sinAbs r (m ∸ i))
             (suc m)
             (λ i _ → cong (λ z → sinAbs q i * sinAbs r z) (suc-∸-suc m i))

-- The sine exponent at a successor steps twice through the power.
--
-- 后继处的正弦指数经两次幂步展开。
powQ-step2 : (q : ℚ) (k : ℕ)
           → powQ q (suc (suc (suc (dbl k)))) ≡ q * (q * powQ q (suc (dbl k)))
powQ-step2 q k =
  trans (powQ-suc q (suc (suc (dbl k))))
        (cong (q *_) (powQ-suc q (suc (dbl k))))

-- The inverse factorial at a successor steps twice through the factorials.
--
-- 后继处的倒数阶乘经两次阶乘步展开。
invProd-step2 : (k : ℕ)
              → invProd (suc (dbl k))
                ≡ invProd (suc (suc (suc (dbl k))))
                  * (embed (suc (suc (suc (dbl k)))) * embed (suc (suc (dbl k))))
invProd-step2 k = begin
  invProd (suc (dbl k))
    ≡⟨ sym (invProd-mul-embed (suc (dbl k))) ⟩
  invProd (suc (suc (dbl k))) * embed (suc (suc (dbl k)))
    ≡⟨ cong (λ z → z * embed (suc (suc (dbl k))))
                 (sym (invProd-mul-embed (suc (suc (dbl k))))) ⟩
  (invProd (suc (suc (suc (dbl k)))) * embed (suc (suc (suc (dbl k)))))
    * embed (suc (suc (dbl k)))
    ≡⟨ *-assoc (invProd (suc (suc (suc (dbl k)))))
                  (embed (suc (suc (suc (dbl k))))) (embed (suc (suc (dbl k)))) ⟩
  invProd (suc (suc (suc (dbl k))))
    * (embed (suc (suc (suc (dbl k)))) * embed (suc (suc (dbl k)))) ∎

-- The sine coefficient at a successor opens into powers and factorials.
--
-- 后继处的正弦系数展开成幂与阶乘。
sinAbs-step-a : (q : ℚ) (k : ℕ)
              → sinAbs q (suc k) * embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k))))
                ≡ (((q * (q * powQ q (suc (dbl k)))) * invProd (suc (suc (suc (dbl k)))))
                    * embed (suc (suc (dbl k)))) * embed (suc (suc (suc (dbl k))))
sinAbs-step-a q k = begin
  sinAbs q (suc k) * embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k))))
    ≡⟨ cong (λ z → z * embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k)))))
            (sinAbs-dbl q (suc k)) ⟩
  (powQ q (suc (suc (suc (dbl k)))) * invProd (suc (suc (suc (dbl k)))))
    * embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k))))
    ≡⟨ cong (λ z → ((z * invProd (suc (suc (suc (dbl k)))))
                    * embed (suc (suc (dbl k)))) * embed (suc (suc (suc (dbl k)))))
            (powQ-step2 q k) ⟩
  (((q * (q * powQ q (suc (dbl k)))) * invProd (suc (suc (suc (dbl k)))))
    * embed (suc (suc (dbl k)))) * embed (suc (suc (suc (dbl k)))) ∎

-- The tail of the opened form is a product of the two factorials.
--
-- 展开式的尾段是两个阶乘之积。
sinAbs-step-b1 : (q : ℚ) (k : ℕ)
               → (((q * (q * powQ q (suc (dbl k)))) * invProd (suc (suc (suc (dbl k)))))
                   * embed (suc (suc (dbl k)))) * embed (suc (suc (suc (dbl k))))
                 ≡ ((q * (q * powQ q (suc (dbl k)))) * invProd (suc (suc (suc (dbl k)))))
                   * (embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k)))))
sinAbs-step-b1 q k =
  *-assoc ((q * (q * powQ q (suc (dbl k)))) * invProd (suc (suc (suc (dbl k)))))
          (embed (suc (suc (dbl k)))) (embed (suc (suc (suc (dbl k)))))

-- The two factorials swap inside the tail.
--
-- 两个阶乘在尾段内交换。
sinAbs-step-b2 : (q : ℚ) (k : ℕ)
               → ((q * (q * powQ q (suc (dbl k)))) * invProd (suc (suc (suc (dbl k)))))
                 * (embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k)))))
                 ≡ ((q * (q * powQ q (suc (dbl k)))) * invProd (suc (suc (suc (dbl k)))))
                   * (embed (suc (suc (suc (dbl k)))) * embed (suc (suc (dbl k))))
sinAbs-step-b2 q k =
  cong (((q * (q * powQ q (suc (dbl k)))) * invProd (suc (suc (suc (dbl k))))) *_)
       (*-comm (embed (suc (suc (dbl k)))) (embed (suc (suc (suc (dbl k))))))

-- The inverse factorial pair moves in front of the tail.
--
-- 倒数阶乘对移到尾段前端。
sinAbs-step-b3 : (q : ℚ) (k : ℕ)
               → ((q * (q * powQ q (suc (dbl k)))) * invProd (suc (suc (suc (dbl k))))) * (embed (suc (suc (suc (dbl k)))) * embed (suc (suc (dbl k))))
                 ≡ (q * (q * powQ q (suc (dbl k)))) * (invProd (suc (suc (suc (dbl k)))) * (embed (suc (suc (suc (dbl k)))) * embed (suc (suc (dbl k)))))
sinAbs-step-b3 q k =
  *-assoc (q * (q * powQ q (suc (dbl k)))) (invProd (suc (suc (suc (dbl k))))) (embed (suc (suc (suc (dbl k)))) * embed (suc (suc (dbl k))))

-- The two factory steps fold back into one inverse factorial.
--
-- 两个阶乘步折回一个倒数阶乘。
sinAbs-step-b4 : (q : ℚ) (k : ℕ)
               → (q * (q * powQ q (suc (dbl k))))
                 * (invProd (suc (suc (suc (dbl k))))
                   * (embed (suc (suc (suc (dbl k)))) * embed (suc (suc (dbl k)))))
                 ≡ (q * (q * powQ q (suc (dbl k)))) * invProd (suc (dbl k))
sinAbs-step-b4 q k = cong ((q * (q * powQ q (suc (dbl k)))) *_) (sym (invProd-step2 k))

-- The two powers regroup into a square.
--
-- 两个幂重新组合成平方。
sinAbs-step-c1a : (q : ℚ) (k : ℕ)
                → (q * (q * powQ q (suc (dbl k)))) * invProd (suc (dbl k))
                  ≡ q * ((q * powQ q (suc (dbl k))) * invProd (suc (dbl k)))
sinAbs-step-c1a q k = *-assoc q (q * powQ q (suc (dbl k))) (invProd (suc (dbl k)))

-- The second regrouping moves the outer power inside.
--
-- 第二次重结合把外层幂移入括号内。
sinAbs-step-c1b : (q : ℚ) (k : ℕ)
                → q * ((q * powQ q (suc (dbl k))) * invProd (suc (dbl k)))
                  ≡ q * (q * (powQ q (suc (dbl k)) * invProd (suc (dbl k))))
sinAbs-step-c1b q k = cong (q *_) (*-assoc q (powQ q (suc (dbl k))) (invProd (suc (dbl k))))

-- The two regroupings compose into the square form.
--
-- 两次重结合合成平方形式。
sinAbs-step-c1 : (q : ℚ) (k : ℕ)
               → (q * (q * powQ q (suc (dbl k)))) * invProd (suc (dbl k))
                 ≡ q * (q * (powQ q (suc (dbl k)) * invProd (suc (dbl k))))
sinAbs-step-c1 q k = trans (sinAbs-step-c1a q k) (sinAbs-step-c1b q k)

-- The grouped powers are the doubled sine coefficient.
--
-- 组合后的幂是双倍正弦系数。
sinAbs-step-c2 : (q : ℚ) (k : ℕ)
               → q * (q * (powQ q (suc (dbl k)) * invProd (suc (dbl k))))
                 ≡ q * q * sinAbs q k
sinAbs-step-c2 q k =
  trans (sym (*-assoc q q (powQ q (suc (dbl k)) * invProd (suc (dbl k)))))
        (cong ((q * q) *_) (sym (sinAbs-dbl q k)))

-- The open form collapses to the folded sine coefficient.
--
-- 展开式收成折叠后的正弦系数。
sinAbs-step-open : (q : ℚ) (k : ℕ)
                 → sinAbs q (suc k) * embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k))))
                   ≡ (q * (q * powQ q (suc (dbl k)))) * invProd (suc (dbl k))
sinAbs-step-open q k = begin
  sinAbs q (suc k) * embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k))))
    ≡⟨ sinAbs-step-a q k ⟩
  (((q * (q * powQ q (suc (dbl k)))) * invProd (suc (suc (suc (dbl k)))))
    * embed (suc (suc (dbl k)))) * embed (suc (suc (suc (dbl k))))
    ≡⟨ sinAbs-step-b1 q k ⟩
  ((q * (q * powQ q (suc (dbl k)))) * invProd (suc (suc (suc (dbl k)))))
    * (embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k)))))
    ≡⟨ sinAbs-step-b2 q k ⟩
  ((q * (q * powQ q (suc (dbl k)))) * invProd (suc (suc (suc (dbl k)))))
    * (embed (suc (suc (suc (dbl k)))) * embed (suc (suc (dbl k))))
    ≡⟨ sinAbs-step-b3 q k ⟩
  (q * (q * powQ q (suc (dbl k))))
    * (invProd (suc (suc (suc (dbl k))))
      * (embed (suc (suc (suc (dbl k)))) * embed (suc (suc (dbl k)))))
    ≡⟨ sinAbs-step-b4 q k ⟩
  (q * (q * powQ q (suc (dbl k)))) * invProd (suc (dbl k)) ∎

-- The sine coefficient at a successor is the doubled one up to two factorials.
--
-- 后继处的正弦系数在差两个阶乘的意义上等于双倍系数。
sinAbs-step-mul : (q : ℚ) (k : ℕ)
                → sinAbs q (suc k) * embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k))))
                  ≡ q * q * sinAbs q k
sinAbs-step-mul q k = begin
  sinAbs q (suc k) * embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k))))
    ≡⟨ sinAbs-step-open q k ⟩
  (q * (q * powQ q (suc (dbl k)))) * invProd (suc (dbl k))
    ≡⟨ sinAbs-step-c1 q k ⟩
  q * (q * (powQ q (suc (dbl k)) * invProd (suc (dbl k))))
    ≡⟨ sinAbs-step-c2 q k ⟩
  q * q * sinAbs q k ∎

-- The square of a unit-interval rational is at most one.
--
-- 单位区间上有理数的平方不超过一。
sinAbs-q2-le : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
             → q * q ≤ℚ 1ℚ
sinAbs-q2-le q 0≤q q≤1 =
  ≤-trans (*-mono-≤-nonNeg {a = q} {a' = 1ℚ} {b = q} {b' = 1ℚ}
                             0≤q q≤1 0≤q q≤1)
          (≤-reflexive (*-identityˡ 1ℚ))

-- The square of a unit-interval rational is non-negative.
--
-- 单位区间上有理数的平方非负。
sinAbs-q2-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) → 0ℚ ≤ℚ q * q
sinAbs-q2-nonNeg q 0≤q =
  *-mono-≤-nonNeg {a = 0ℚ} {a' = q} {b = 0ℚ} {b' = q}
                    ≤-refl 0≤q ≤-refl 0≤q

-- Multiplying a non-negative coefficient by the squared ratio does not enlarge it.
--
-- 用平方比乘以非负系数不会放大它。
sinAbs-mul-le : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ) (k : ℕ)
              → (q * q) * sinAbs q k ≤ℚ sinAbs q k
sinAbs-mul-le q 0≤q q≤1 k =
  ≤-trans
    (*-mono-≤-nonNeg {a = q * q} {a' = 1ℚ * 1ℚ} {b = sinAbs q k} {b' = sinAbs q k}
                       (sinAbs-q2-nonNeg q 0≤q) (sinAbs-q2-le q 0≤q q≤1)
                       (sinAbs-nonNeg q 0≤q k) ≤-refl)
    (≤-reflexive (trans (cong (λ z → z * sinAbs q k) (*-identityˡ 1ℚ))
                          (*-identityˡ (sinAbs q k))))

-- Six is bounded by the two factorials of the successor index.
--
-- 六被后继下标处的两个阶乘控制。
sinAbs-emb-six : (k : ℕ)
               → embed 6 ≤ℚ embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k))))
sinAbs-emb-six k =
  ≤-trans (≤-reflexive (sym (embed-* 2 3)))
          (*-mono-≤-nonNeg (0≤embed 2)
                             (embed-mono-≤ {m = 2} {n = suc (suc (dbl k))} (s≤s (s≤s z≤n)))
                             (0≤embed 3)
                             (embed-mono-≤ {m = 3} {n = suc (suc (suc (dbl k)))}
                                              (s≤s (s≤s (s≤s z≤n)))))

-- The successor coefficient with both factorials attached is bounded by the coefficient.
--
-- 带两个阶乘的后继系数被该系数控制。
sinAbs-six-mid : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ) (k : ℕ)
               → sinAbs q (suc k) * embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k))))
                 ≤ℚ sinAbs q k
sinAbs-six-mid q 0≤q q≤1 k =
  ≤-trans (≤-reflexive (sinAbs-step-mul q k)) (sinAbs-mul-le q 0≤q q≤1 k)

-- Six times the successor coefficient is bounded by the coefficient.
--
-- 后继系数乘六被该系数控制。
sinAbs-step-six : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ) (k : ℕ)
                → sinAbs q (suc k) * embed 6 ≤ℚ sinAbs q k
sinAbs-step-six q 0≤q q≤1 k = begin≤
  sinAbs q (suc k) * embed 6
    ≤⟨ *-mono-≤-nonNeg (sinAbs-nonNeg q 0≤q (suc k)) ≤-refl
                         (0≤embed 6) (sinAbs-emb-six k) ⟩
  sinAbs q (suc k) * (embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k)))))
    ≈⟨ sym (*-assoc (sinAbs q (suc k)) (embed (suc (suc (dbl k))))
                        (embed (suc (suc (suc (dbl k)))))) ⟩
  sinAbs q (suc k) * embed (suc (suc (dbl k))) * embed (suc (suc (suc (dbl k))))
    ≤⟨ sinAbs-six-mid q 0≤q q≤1 k ⟩
  sinAbs q k ≤∎
