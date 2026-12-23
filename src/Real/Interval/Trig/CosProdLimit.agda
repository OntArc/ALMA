------------------------------------------------------------------------
-- Corrected cosine and sine products: gaps and limits
--
-- 修正余弦与正弦乘积：差界与极限
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosProdLimit where

open import Data.Nat using (suc; ℕ) renaming (_*_ to _ℕ*_; _≤_ to _≤ℕ_)
open import Data.Nat.Properties using (m≤n*m; m≤n⇒m≤1+n)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Rational using (-_; 0ℚ; 1ℚ; _*_; _+_; _-_; _<_; _≤_; ℚ; ∣_∣)
open import Data.Rational.Properties using
  (+-comm; +-identityʳ; +-identityˡ; <-≤-trans; <⇒≤; ∣-p∣≡∣p∣; ≤-<-trans
  ; ≤-reflexive)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; module ≡-Reasoning; sym; trans)
open ≡-Reasoning

open import Base.RationalRing using
  (neg-0; neg-involutive; sub-cancel-common; sub-sum-swap; sub-zero)
open import Real using (0<embed; 2ℚ; CauchySeq; _s≈_; _≈_; ε)
open import Real.CauchyToInterval using (cauchy→realI; centre-cauchy→realI)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.CloseEquiv using (abs-lt-right)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-trans)
open import Real.Interval.Kit using (recipPow2-bound; tri-diff; ≈ℝ-of-eq)
open import Real.Interval.LimitLaws using (ε-mono)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Limit using (eps-add-below)
open import Real.Interval.Node using (centre-0ℝ)
open import Real.Interval.RetractCauchy using (cauchy→realI-cong)
open import Real.Interval.Series.SumTools using (zeroSeq)
open import Real.Interval.Trig.AltLimitMul using (altLimit-mul)
open import Real.Interval.Trig.CauchyProduct using (mulSeq)
open import Real.Interval.Trig.CosAdd using (cos-up-below)
open import Real.Interval.Trig.CosAddPoint
open import Real.Interval.Trig.Order using (cosPairW; cosW-mod; cosqW)
open import Real.Interval.Trig.Series using (altSeq)
open import Real.Interval.Trig.SinWide using (sinOdd; sinPairW; sinqW)
open import Real.Interval.Trig.SumSquare using
  (altSum-mul-diag; convRow; up-term)
open import Real.Interval.Trig.Term using (cosAbs; sinAbs)

-- The even-length product correction splits into the diagonal term and
-- the sine row.
--
-- 偶数长度的乘积修正拆为对角项与正弦行。
cosProd-even-split : (q r : ℚ) (n : ℕ)
  → altSum (cosAbs q) (suc (suc n)) * altSum (cosAbs r) (suc (suc n))
    - altSum (cosAbs (q + r)) (suc (suc n))
    ≡ up-term (cosAbs q) (cosAbs r) (suc n)
      + altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
cosProd-even-split q r n = begin
  altSum (cosAbs q) (suc (suc n)) * altSum (cosAbs r) (suc (suc n))
    - altSum (cosAbs (q + r)) (suc (suc n))
    ≡⟨ cong₂ _-_ (altSum-mul-diag (cosAbs q) (cosAbs r) (suc n))
         (altSum-cosAbs-add-even q r n) ⟩
  (altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n))
      + up-term (cosAbs q) (cosAbs r) (suc n))
    - (altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n))
      - altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
    ≡⟨ sub-cancel-common
         (altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n)))
         (up-term (cosAbs q) (cosAbs r) (suc n))
         (- altSum (convRow (sinAbs q) (sinAbs r)) (suc n)) ⟩
  up-term (cosAbs q) (cosAbs r) (suc n)
    - - altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
    ≡⟨ cong (up-term (cosAbs q) (cosAbs r) (suc n) +_)
         (neg-involutive (altSum (convRow (sinAbs q) (sinAbs r)) (suc n))) ⟩
  up-term (cosAbs q) (cosAbs r) (suc n)
    + altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
  ∎

-- Subtracting the sine row from the cosine product leaves the cosine of
-- the sum plus only the upper triangle.
--
-- 余弦积减去正弦行后，与和角余弦只差上三角。
cosProd-even-corrected : (q r : ℚ) (n : ℕ)
  → altSum (cosAbs q) (suc (suc n)) * altSum (cosAbs r) (suc (suc n))
    - altSum (cosAbs (q + r)) (suc (suc n))
    - altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
    ≡ up-term (cosAbs q) (cosAbs r) (suc n)
cosProd-even-corrected q r n = begin
  altSum (cosAbs q) (suc (suc n)) * altSum (cosAbs r) (suc (suc n))
    - altSum (cosAbs (q + r)) (suc (suc n))
    - altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
    ≡⟨ cong (_- altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
         (cosProd-even-split q r n) ⟩
  (up-term (cosAbs q) (cosAbs r) (suc n)
      + altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
    - altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
    ≡⟨ trans (cong (λ z → z - altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
                (+-comm (up-term (cosAbs q) (cosAbs r) (suc n))
                        (altSum (convRow (sinAbs q) (sinAbs r)) (suc n))))
         (sub-sum-swap (altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
                       (up-term (cosAbs q) (cosAbs r) (suc n))) ⟩
  up-term (cosAbs q) (cosAbs r) (suc n) ∎

------------------------------------------------------------------------
-- Level bound for the corrected product
--
-- 修正后乘积的层级界

-- Once the level is past the schedule, the corrected product differs
-- from the cosine of the sum by less than epsilon.
--
-- 层级越过日程后，修正乘积与和角余弦之差小于 epsilon。
cosProd-even-gap : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r)
                   (r≤1 : r ≤ 1ℚ) (0≤qr : 0ℚ ≤ q + r)
                   (qr≤2 : q + r ≤ 2ℚ) (k n : ℕ)
                 → proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) ≤ℕ n
                 → ∣ altSum (cosAbs q) (suc (suc n))
                     * altSum (cosAbs r) (suc (suc n))
                     - altSum (cosAbs (q + r)) (suc (suc n))
                     - altSum (convRow (sinAbs q) (sinAbs r)) (suc n) ∣
                   < ε k
cosProd-even-gap q r 0≤q 0≤r r≤1 0≤qr qr≤2 k n N≤n =
  ≤-<-trans
    (≤-reflexive (cong ∣_∣ (cosProd-even-corrected q r n)))
    (cos-up-below q r 0≤q 0≤r r≤1 0≤qr qr≤2 k (suc n)
      (m≤n⇒m≤1+n N≤n))

------------------------------------------------------------------------
-- Level index and corrected term
--
-- 层级下标与修正项

-- The level index used by the corrected product estimate.
--
-- 修正乘积估计所用的层级下标。
cosProdN : ℕ → ℕ
cosProdN k = proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k)

-- The corrected product at an even level.
--
-- 偶数层上的修正乘积。
cosProdCorr : ℚ → ℚ → ℕ → ℚ
cosProdCorr q r n =
  altSum (cosAbs q) (suc (suc n)) * altSum (cosAbs r) (suc (suc n))
    - altSum (cosAbs (q + r)) (suc (suc n))
    - altSum (convRow (sinAbs q) (sinAbs r)) (suc n)

------------------------------------------------------------------------
-- Cauchy estimate
--
-- 柯西估计

-- At the half level the corrected product is Cauchy.
--
-- 在半层精度上，修正乘积是柯西的。
cosProd-even-cauchy : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r)
                      (r≤1 : r ≤ 1ℚ) (0≤qr : 0ℚ ≤ q + r)
                      (qr≤2 : q + r ≤ 2ℚ) (k n m : ℕ)
                    → cosProdN (suc (2 ℕ* k)) ≤ℕ n
                    → cosProdN (suc (2 ℕ* k)) ≤ℕ m
                    → ∣ cosProdCorr q r n - cosProdCorr q r m ∣ < ε k
cosProd-even-cauchy q r 0≤q 0≤r r≤1 0≤qr qr≤2 k n m Nn Nm =
  Data.Rational.Properties.≤-<-trans
    (Data.Rational.Properties.≤-trans
      (tri-diff (cosProdCorr q r n) 0ℚ (cosProdCorr q r m))
      (≤-reflexive
        (cong₂ _+_
          (cong ∣_∣ (sub-zero (cosProdCorr q r n)))
          (trans (cong ∣_∣ (+-identityˡ (- cosProdCorr q r m)))
                 (∣-p∣≡∣p∣ (cosProdCorr q r m))))))
    (eps-add-below ∣ cosProdCorr q r n ∣ ∣ cosProdCorr q r m ∣ k
      (cosProd-even-gap q r 0≤q 0≤r r≤1 0≤qr qr≤2
        (suc (2 ℕ* k)) n Nn)
      (cosProd-even-gap q r 0≤q 0≤r r≤1 0≤qr qr≤2
        (suc (2 ℕ* k)) m Nm))

------------------------------------------------------------------------
-- Sequence packaging
--
-- 序列包装

-- The corrected product with the half-level modulus is a Cauchy sequence.
--
-- 修正乘积配上半层模数构成柯西序列。
cosProdSeq : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r)
             (r≤1 : r ≤ 1ℚ) (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
           → CauchySeq
cosProdSeq q r 0≤q 0≤r r≤1 0≤qr qr≤2 = record
  { f = cosProdCorr q r
  ; μ = λ k → cosProdN (suc (2 ℕ* k))
  ; cauchy = cosProd-even-cauchy q r 0≤q 0≤r r≤1 0≤qr qr≤2
  }

------------------------------------------------------------------------
-- Zero limit
--
-- 零极限

-- The corrected product sequence is equivalent to the zero sequence.
--
-- 修正乘积序列与零序列等价。
cosProd≈zero : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r)
               (r≤1 : r ≤ 1ℚ) (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
             → cosProdSeq q r 0≤q 0≤r r≤1 0≤qr qr≤2 ≈ zeroSeq
cosProd≈zero q r 0≤q 0≤r r≤1 0≤qr qr≤2 k =
  cosProdN (suc (2 ℕ* k)) , body
  where
  body : ∀ n → cosProdN (suc (2 ℕ* k)) ≤ℕ n
       → _s≈_ (cosProdCorr q r n) 0ℚ k
  body n N≤n =
    let h0 : ∣ cosProdCorr q r n ∣ < ε (suc (2 ℕ* k))
        h0 = cosProd-even-gap q r 0≤q 0≤r r≤1 0≤qr qr≤2
               (suc (2 ℕ* k)) n N≤n
        hε : ∣ cosProdCorr q r n ∣ < ε k
        hε = <-≤-trans h0 (ε-mono {a = k} {b = suc (2 ℕ* k)}
               (m≤n⇒m≤1+n (m≤n*m k 2)))
        t : ℚ
        t = cosProdCorr q r n
        ht : t < ε k
        ht = abs-lt-right t (ε k) hε
        hneg : ∣ - t ∣ < ε k
        hneg = ≤-<-trans (≤-reflexive (∣-p∣≡∣p∣ t)) hε
        hn : - t < ε k
        hn = abs-lt-right (- t) (ε k) hneg
        eq : t + - 0ℚ ≡ t
        eq = trans (cong (t +_) (sym (neg-0))) (+-identityʳ t)
    in ≤-<-trans (≤-reflexive eq) ht
       , ≤-<-trans (≤-reflexive (+-identityˡ (- t))) hn

------------------------------------------------------------------------
-- Limit at zero
--
-- 零处的极限

-- The zero sequence tends to the zero real.
--
-- 零序列收敛到零实数。
cauchy→realI-zero : cauchy→realI zeroSeq ≈ℝ 0ℝ
cauchy→realI-zero =
  ≈ℝ-of-eq (cauchy→realI zeroSeq) 0ℝ
    (λ n → trans (centre-cauchy→realI zeroSeq n) (sym (centre-0ℝ n)))

-- The corrected product tends to the zero real.
--
-- 修正乘积收敛到零实数。
cosProd→0 : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r)
            (r≤1 : r ≤ 1ℚ) (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
          → cauchy→realI (cosProdSeq q r 0≤q 0≤r r≤1 0≤qr qr≤2) ≈ℝ 0ℝ
cosProd→0 q r 0≤q 0≤r r≤1 0≤qr qr≤2 =
  ≈ℝ-trans
    (cauchy→realI-cong (cosProd≈zero q r 0≤q 0≤r r≤1 0≤qr qr≤2))
    cauchy→realI-zero

------------------------------------------------------------------------
-- Cosine product interface
--
-- 余弦乘积接口

-- The product of two wide cosines is the completion of their pointwise
-- product sequence.
--
-- 两个宽域余弦之积是其逐点乘积序列的完备化。
cosqW-prod-limit : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ)
  → cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r r≤2
    ≈ℝ cauchy→realI
         (mulSeq (altSeq (cosAbs q) (λ k → suc (cosW-mod k))
                         (cosPairW q 0≤q q≤2))
                 (altSeq (cosAbs r) (λ k → suc (cosW-mod k))
                         (cosPairW r 0≤r r≤2)))
cosqW-prod-limit q 0≤q q≤2 r 0≤r r≤2 =
  altLimit-mul (cosAbs q) (λ k → suc (cosW-mod k))
    (cosPairW q 0≤q q≤2)
    (cosAbs r) (λ k → suc (cosW-mod k))
    (cosPairW r 0≤r r≤2)

------------------------------------------------------------------------
-- Product limit
--
-- 乘积极限

-- The product of two wide sines is the completion of their pointwise
-- product sequence.
--
-- 两个宽域正弦之积是其逐点乘积序列的完备化。
sinqW-prod-limit : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ)
  → sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2
    ≈ℝ cauchy→realI
         (mulSeq (altSeq (sinOdd q) (λ k → suc (cosW-mod k))
                         (sinPairW q 0≤q q≤2))
                 (altSeq (sinOdd r) (λ k → suc (cosW-mod k))
                         (sinPairW r 0≤r r≤2)))
sinqW-prod-limit q 0≤q q≤2 r 0≤r r≤2 =
  altLimit-mul (sinOdd q) (λ k → suc (cosW-mod k))
    (sinPairW q 0≤q q≤2)
    (sinOdd r) (λ k → suc (cosW-mod k))
    (sinPairW r 0≤r r≤2)
