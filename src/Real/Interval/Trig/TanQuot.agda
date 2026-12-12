------------------------------------------------------------------------
-- Tangent and cotangent read through sine and cosine
--
-- 正切与余切经由正弦余弦读出
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.TanQuot where

open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_)
open import Data.Rational.Properties using (<⇒≤)
open import Data.Sum using (inj₁)
open import Relation.Nullary.Negation using (¬_)

open import Real.Interval.Arith using (0ℝ; 1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Inverse using (*ℝ-inverse)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-assoc; *ℝ-comm; *ℝ-identityˡ; *ℝ-identityʳ)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.Order using (<-irrefl)
open import Real.Interval.Recip using (recipℝ; recipℝ')
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Trig.Order using
  (tanq; tanq-pos; sinq; sinq-pos; cosq; cosq-pos)

------------------------------------------------------------------------
-- Tangent times cosine returns sine
--
-- 正切乘余弦回到正弦

-- Multiplication by the cosine recovers the sine, because the tangent
-- carries the reciprocal of that cosine: the reciprocal cancels against
-- the cosine and the unit leaves the sine.
--
-- 乘以余弦即回到正弦，因为正切带着该余弦的倒数：倒数与余弦相消，单位
-- 元把正弦留下。
tanq-mul-cos : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → tanq q 0<q q≤1 *ℝ cosq q (<⇒≤ 0<q) q≤1 ≈ℝ sinq q 0<q q≤1
tanq-mul-cos q 0<q q≤1 =
  beginℝ
    tanq q 0<q q≤1 *ℝ cosq q (<⇒≤ 0<q) q≤1
  ≈ℝ⟨ *ℝ-assoc (sinq q 0<q q≤1)
         (recipℝ' (cosq q (<⇒≤ 0<q) q≤1) (inj₁ (cosq-pos q (<⇒≤ 0<q) q≤1)))
         (cosq q (<⇒≤ 0<q) q≤1) ⟩
    sinq q 0<q q≤1
      *ℝ (recipℝ' (cosq q (<⇒≤ 0<q) q≤1) (inj₁ (cosq-pos q (<⇒≤ 0<q) q≤1))
        *ℝ cosq q (<⇒≤ 0<q) q≤1)
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
         (*ℝ-comm (recipℝ' (cosq q (<⇒≤ 0<q) q≤1)
                   (inj₁ (cosq-pos q (<⇒≤ 0<q) q≤1)))
           (cosq q (<⇒≤ 0<q) q≤1)) ⟩
    sinq q 0<q q≤1
      *ℝ (cosq q (<⇒≤ 0<q) q≤1
        *ℝ recipℝ' (cosq q (<⇒≤ 0<q) q≤1) (inj₁ (cosq-pos q (<⇒≤ 0<q) q≤1)))
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
         (*ℝ-inverse (cosq q (<⇒≤ 0<q) q≤1)
           (inj₁ (cosq-pos q (<⇒≤ 0<q) q≤1))) ⟩
    sinq q 0<q q≤1 *ℝ 1ℝ
  ≈ℝ⟨ *ℝ-identityʳ (sinq q 0<q q≤1) ⟩
    sinq q 0<q q≤1 ∎ℝ

-- The tangent does not vanish at a positive point of the unit interval,
-- since it lies above zero there.
--
-- 正切在单位区间内的正点处不为零，因为它在这些点上位于零之上。
tanq-nonzero : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → ¬_ (tanq q 0<q q≤1 ≈ℝ 0ℝ)
tanq-nonzero q 0<q q≤1 t≈0 =
  <-irrefl 0ℝ (≈-<-respʳ t≈0 (tanq-pos q 0<q q≤1))

------------------------------------------------------------------------
-- Cotangent as cosine over sine
--
-- 余切即余弦除以正弦

-- Multiplication by the sine recovers the cosine from the cotangent, by
-- replacing the sine with the tangent times the cosine and then cancelling
-- the tangent against its reciprocal.
--
-- 以正弦乘余切即回到余弦：先把正弦换成正切乘余弦，再让正切与其倒数相消。
cotq-mul-sin : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1) *ℝ sinq q 0<q q≤1
    ≈ℝ cosq q (<⇒≤ 0<q) q≤1
cotq-mul-sin q 0<q q≤1 =
  beginℝ
    recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1) *ℝ sinq q 0<q q≤1
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (tanq-mul-cos q 0<q q≤1)) ⟩
    recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1)
      *ℝ (tanq q 0<q q≤1 *ℝ cosq q (<⇒≤ 0<q) q≤1)
  ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1))
         (tanq q 0<q q≤1) (cosq q (<⇒≤ 0<q) q≤1)) ⟩
    (recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1) *ℝ tanq q 0<q q≤1)
      *ℝ cosq q (<⇒≤ 0<q) q≤1
  ≈ℝ⟨ *ℝ-cong
         (*ℝ-comm (recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1))
           (tanq q 0<q q≤1)) ≈ℝ-refl ⟩
    (tanq q 0<q q≤1 *ℝ recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1))
      *ℝ cosq q (<⇒≤ 0<q) q≤1
  ≈ℝ⟨ *ℝ-cong
         (*ℝ-inverse (tanq q 0<q q≤1) (inj₁ (tanq-pos q 0<q q≤1))) ≈ℝ-refl ⟩
    1ℝ *ℝ cosq q (<⇒≤ 0<q) q≤1
  ≈ℝ⟨ *ℝ-identityˡ (cosq q (<⇒≤ 0<q) q≤1) ⟩
    cosq q (<⇒≤ 0<q) q≤1 ∎ℝ

-- The cotangent itself is the cosine times the reciprocal of the sine:
-- inserting the unit as the sine times its reciprocal and cancelling the
-- sine left over from the multiplication law yields the quotient form.
--
-- 余切本身即余弦乘正弦的倒数：把单位元写成正弦乘其倒数，再约去乘法律
-- 留下的正弦，即得商形式。
cotq-split : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1)
    ≈ℝ cosq q (<⇒≤ 0<q) q≤1 *ℝ recipℝ (sinq q 0<q q≤1) (sinq-pos q 0<q q≤1)
cotq-split q 0<q q≤1 =
  beginℝ
    recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1)
  ≈ℝ⟨ ≈ℝ-sym (*ℝ-identityʳ (recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1))) ⟩
    recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1) *ℝ 1ℝ
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
         (≈ℝ-sym (*ℝ-inverse (sinq q 0<q q≤1) (inj₁ (sinq-pos q 0<q q≤1)))) ⟩
    recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1)
      *ℝ (sinq q 0<q q≤1 *ℝ recipℝ (sinq q 0<q q≤1) (sinq-pos q 0<q q≤1))
  ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1))
         (sinq q 0<q q≤1) (recipℝ (sinq q 0<q q≤1) (sinq-pos q 0<q q≤1))) ⟩
    (recipℝ (tanq q 0<q q≤1) (tanq-pos q 0<q q≤1) *ℝ sinq q 0<q q≤1)
      *ℝ recipℝ (sinq q 0<q q≤1) (sinq-pos q 0<q q≤1)
  ≈ℝ⟨ *ℝ-cong (cotq-mul-sin q 0<q q≤1) ≈ℝ-refl ⟩
    cosq q (<⇒≤ 0<q) q≤1 *ℝ recipℝ (sinq q 0<q q≤1) (sinq-pos q 0<q q≤1) ∎ℝ

------------------------------------------------------------------------
-- Tangent times cotangent is the unit
--
-- 正切乘余切即单位元

-- Tangent and cotangent multiply to one: the tangent cancels against the
-- cosine inside the cotangent, and the sine left behind cancels against
-- the reciprocal of the sine.
--
-- 正切与余切之积为一：正切与余切里的余弦相消，剩下的正弦与其倒数相消。
tanq-mul-cot : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → tanq q 0<q q≤1
    *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ recipℝ (sinq q 0<q q≤1) (sinq-pos q 0<q q≤1))
    ≈ℝ 1ℝ
tanq-mul-cot q 0<q q≤1 =
  beginℝ
    tanq q 0<q q≤1
      *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ recipℝ (sinq q 0<q q≤1) (sinq-pos q 0<q q≤1))
  ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (tanq q 0<q q≤1) (cosq q (<⇒≤ 0<q) q≤1)
         (recipℝ (sinq q 0<q q≤1) (sinq-pos q 0<q q≤1))) ⟩
    (tanq q 0<q q≤1 *ℝ cosq q (<⇒≤ 0<q) q≤1)
      *ℝ recipℝ (sinq q 0<q q≤1) (sinq-pos q 0<q q≤1)
  ≈ℝ⟨ *ℝ-cong (tanq-mul-cos q 0<q q≤1) ≈ℝ-refl ⟩
    sinq q 0<q q≤1 *ℝ recipℝ (sinq q 0<q q≤1) (sinq-pos q 0<q q≤1)
  ≈ℝ⟨ *ℝ-inverse (sinq q 0<q q≤1) (inj₁ (sinq-pos q 0<q q≤1)) ⟩
    1ℝ ∎ℝ
