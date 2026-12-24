------------------------------------------------------------------------
-- Tangent addition formula
--
-- 正切加法公式
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.TanAdd where

open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _<_; _≤_)
open import Data.Rational.Properties using (<⇒≤)
open import Data.Sum using (inj₁)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.Division using (_/ℝ_; /ℝ-cong)
open import Real.Interval.Division.Laws using (*ℝ→/ℝ; *ℝ-cancel)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-assoc; *ℝ-comm; *ℝ-identityˡ; *ℝ-distribʳ-+; mul-shuffle)
open import Real.Interval.Mul.Order using
  (pos*pos; +ℝ-cong; ≈-<-respʳ; ≈-neg; negℝ-*ℝ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.Tendsto using (sub-cong)
open import Real.Interval.Trig.CosWideAddBounds using (cosqW-add)
open import Real.Interval.Trig.Order using (sinq; cosq; cosqW; tanq; cosq-pos)
open import Real.Interval.Trig.TanQuot using (tanq-mul-cos)
open import Real.Interval.Trig.SinAdd using (sinqW-add)
open import Real.Interval.Trig.SinWide using (sinqW; sinqW≈sinq)
open import Real.Interval.Trig.TanWide using
  (cosqW-irr; cosqW-trans; unit≤lo2; q2-of-lo2)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Unit-interval forms of the wide functions
--
-- 宽域函数在单位区间上的形式

cosqW-unit : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → cosqW q (<⇒≤ 0<q) (unit≤2 q q≤1) ≈ℝ cosq q (<⇒≤ 0<q) q≤1
cosqW-unit q 0<q q≤1 =
  beginℝ
    cosqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
      ≈ℝ⟨ cosqW-irr q (<⇒≤ 0<q) (<⇒≤ 0<q)
             (unit≤2 q q≤1) (q2-of-lo2 q (unit≤lo2 q q≤1)) ⟩
    cosqW q (<⇒≤ 0<q) (q2-of-lo2 q (unit≤lo2 q q≤1))
      ≈ℝ⟨ cosqW-trans q 0<q q≤1 ⟩
    cosq q (<⇒≤ 0<q) q≤1
  ∎ℝ

------------------------------------------------------------------------
-- Addition on the unit interval
--
-- 单位区间上的加法

sinq-add : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ)
  (0<qr : 0ℚ < q + r) (qr≤1 : q + r ≤ 1ℚ)
  → sinq (q + r) 0<qr qr≤1
    ≈ℝ sinq q 0<q q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1
       +ℝ cosq q (<⇒≤ 0<q) q≤1 *ℝ sinq r 0<r r≤1
sinq-add q r 0<q q≤1 0<r r≤1 0<qr qr≤1 =
  beginℝ
    sinq (q + r) 0<qr qr≤1
      ≈ℝ⟨ ≈ℝ-sym (sinqW≈sinq (q + r) 0<qr qr≤1) ⟩
    sinqW (q + r) (<⇒≤ 0<qr) (unit≤2 (q + r) qr≤1)
      ≈ℝ⟨ sinqW-add q r (<⇒≤ 0<q) q≤1 (<⇒≤ 0<r) r≤1
             (<⇒≤ 0<qr) (unit≤2 (q + r) qr≤1) ⟩
    sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
      *ℝ cosqW r (<⇒≤ 0<r) (unit≤2 r r≤1)
      +ℝ cosqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
        *ℝ sinqW r (<⇒≤ 0<r) (unit≤2 r r≤1)
      ≈ℝ⟨ +ℝ-cong
             (*ℝ-cong (sinqW≈sinq q 0<q q≤1) (cosqW-unit r 0<r r≤1))
             (*ℝ-cong (cosqW-unit q 0<q q≤1) (sinqW≈sinq r 0<r r≤1)) ⟩
    sinq q 0<q q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1
      +ℝ cosq q (<⇒≤ 0<q) q≤1 *ℝ sinq r 0<r r≤1
  ∎ℝ

cosq-add : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ)
  (0<qr : 0ℚ < q + r) (qr≤1 : q + r ≤ 1ℚ)
  → cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1
    -ℝ sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1
    ≈ℝ cosq (q + r) (<⇒≤ 0<qr) qr≤1
cosq-add q r 0<q q≤1 0<r r≤1 0<qr qr≤1 =
  beginℝ
    cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1
      -ℝ sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1
      ≈ℝ⟨ sub-cong
             (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
             (cosqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
               *ℝ cosqW r (<⇒≤ 0<r) (unit≤2 r r≤1))
             (sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1)
             (sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
               *ℝ sinqW r (<⇒≤ 0<r) (unit≤2 r r≤1))
             (*ℝ-cong (≈ℝ-sym (cosqW-unit q 0<q q≤1))
                       (≈ℝ-sym (cosqW-unit r 0<r r≤1)))
             (*ℝ-cong (≈ℝ-sym (sinqW≈sinq q 0<q q≤1))
                       (≈ℝ-sym (sinqW≈sinq r 0<r r≤1))) ⟩
    cosqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
      *ℝ cosqW r (<⇒≤ 0<r) (unit≤2 r r≤1)
      -ℝ sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
        *ℝ sinqW r (<⇒≤ 0<r) (unit≤2 r r≤1)
      ≈ℝ⟨ cosqW-add q r (<⇒≤ 0<q) q≤1 (<⇒≤ 0<r) r≤1 0<q 0<r
             (<⇒≤ 0<qr) qr≤1 ⟩
    cosqW (q + r) (<⇒≤ 0<qr) (unit≤2 (q + r) qr≤1)
      ≈ℝ⟨ cosqW-unit (q + r) 0<qr qr≤1 ⟩
    cosq (q + r) (<⇒≤ 0<qr) qr≤1
  ∎ℝ

neg-mul4 : (a b c d : RealI)
  → negℝ (a *ℝ b) *ℝ (c *ℝ d) ≈ℝ negℝ ((a *ℝ c) *ℝ (b *ℝ d))
neg-mul4 a b c d =
  beginℝ
    negℝ (a *ℝ b) *ℝ (c *ℝ d)
      ≈ℝ⟨ ≈ℝ-sym (negℝ-*ℝ (a *ℝ b) (c *ℝ d)) ⟩
    negℝ ((a *ℝ b) *ℝ (c *ℝ d))
      ≈ℝ⟨ ≈-neg (mul-shuffle a b c d) ⟩
    negℝ ((a *ℝ c) *ℝ (b *ℝ d))
  ∎ℝ

------------------------------------------------------------------------
-- The denominator of the addition formula
--
-- 加法公式的分母

tanGap : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ) → RealI
tanGap q r 0<q q≤1 0<r r≤1 =
  1ℝ -ℝ tanq q 0<q q≤1 *ℝ tanq r 0<r r≤1

tanGap-mul-cos : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ)
  (0<qr : 0ℚ < q + r) (qr≤1 : q + r ≤ 1ℚ)
  → tanGap q r 0<q q≤1 0<r r≤1
      *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
    ≈ℝ cosq (q + r) (<⇒≤ 0<qr) qr≤1
tanGap-mul-cos q r 0<q q≤1 0<r r≤1 0<qr qr≤1 =
  beginℝ
    tanGap q r 0<q q≤1 0<r r≤1
      *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
      ≈ℝ⟨ *ℝ-distribʳ-+
             (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
             1ℝ (negℝ (tanq q 0<q q≤1 *ℝ tanq r 0<r r≤1)) ⟩
    1ℝ *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
      +ℝ negℝ (tanq q 0<q q≤1 *ℝ tanq r 0<r r≤1)
        *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
      ≈ℝ⟨ +ℝ-cong
             (*ℝ-identityˡ (cosq q (<⇒≤ 0<q) q≤1
               *ℝ cosq r (<⇒≤ 0<r) r≤1))
             (neg-mul4 (tanq q 0<q q≤1) (tanq r 0<r r≤1)
               (cosq q (<⇒≤ 0<q) q≤1) (cosq r (<⇒≤ 0<r) r≤1)) ⟩
    cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1
      +ℝ negℝ ((tanq q 0<q q≤1 *ℝ cosq q (<⇒≤ 0<q) q≤1)
        *ℝ (tanq r 0<r r≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1))
      ≈ℝ⟨ +ℝ-cong
             ≈ℝ-refl
             (≈-neg (*ℝ-cong (tanq-mul-cos q 0<q q≤1)
                             (tanq-mul-cos r 0<r r≤1))) ⟩
    cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1
      +ℝ negℝ (sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1)
      ≈ℝ⟨ cosq-add q r 0<q q≤1 0<r r≤1 0<qr qr≤1 ⟩
    cosq (q + r) (<⇒≤ 0<qr) qr≤1
  ∎ℝ

------------------------------------------------------------------------
-- Positivity of the denominator
--
-- 分母的正性

tanGap-eq-quot : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ)
  (0<qr : 0ℚ < q + r) (qr≤1 : q + r ≤ 1ℚ)
  → tanGap q r 0<q q≤1 0<r r≤1
    ≈ℝ _/ℝ_ (cosq (q + r) (<⇒≤ 0<qr) qr≤1)
      (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
      (inj₁ (pos*pos (cosq q (<⇒≤ 0<q) q≤1)
        (cosq r (<⇒≤ 0<r) r≤1)
        (cosq-pos q (<⇒≤ 0<q) q≤1)
        (cosq-pos r (<⇒≤ 0<r) r≤1)))
tanGap-eq-quot q r 0<q q≤1 0<r r≤1 0<qr qr≤1 =
  ≈ℝ-sym
    (*ℝ→/ℝ (cosq (q + r) (<⇒≤ 0<qr) qr≤1)
      (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
      (tanGap q r 0<q q≤1 0<r r≤1)
      (inj₁ (pos*pos (cosq q (<⇒≤ 0<q) q≤1)
        (cosq r (<⇒≤ 0<r) r≤1)
        (cosq-pos q (<⇒≤ 0<q) q≤1)
        (cosq-pos r (<⇒≤ 0<r) r≤1)))
      (≈ℝ-sym (tanGap-mul-cos q r 0<q q≤1 0<r r≤1 0<qr qr≤1)))

tanGap-pos : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ)
  (0<qr : 0ℚ < q + r) (qr≤1 : q + r ≤ 1ℚ)
  → 0ℝ <ℝ tanGap q r 0<q q≤1 0<r r≤1
tanGap-pos q r 0<q q≤1 0<r r≤1 0<qr qr≤1 =
  ≈-<-respʳ
    (≈ℝ-sym (tanGap-eq-quot q r 0<q q≤1 0<r r≤1 0<qr qr≤1))
    (pos*pos (cosq (q + r) (<⇒≤ 0<qr) qr≤1)
      (recipℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
        (pos*pos (cosq q (<⇒≤ 0<q) q≤1)
          (cosq r (<⇒≤ 0<r) r≤1)
          (cosq-pos q (<⇒≤ 0<q) q≤1)
          (cosq-pos r (<⇒≤ 0<r) r≤1)))
      (cosq-pos (q + r) (<⇒≤ 0<qr) qr≤1)
      (recipℝ-pos (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
        (pos*pos (cosq q (<⇒≤ 0<q) q≤1)
          (cosq r (<⇒≤ 0<r) r≤1)
          (cosq-pos q (<⇒≤ 0<q) q≤1)
          (cosq-pos r (<⇒≤ 0<r) r≤1))))

------------------------------------------------------------------------
-- The cross-multiplied addition formula
--
-- 交叉相乘的加法公式

tanCross-left : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ)
  (0<qr : 0ℚ < q + r) (qr≤1 : q + r ≤ 1ℚ)
  → (tanq (q + r) 0<qr qr≤1 *ℝ tanGap q r 0<q q≤1 0<r r≤1)
      *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
    ≈ℝ sinq (q + r) 0<qr qr≤1
tanCross-left q r 0<q q≤1 0<r r≤1 0<qr qr≤1 =
  beginℝ
    (tanq (q + r) 0<qr qr≤1 *ℝ tanGap q r 0<q q≤1 0<r r≤1)
      *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
      ≈ℝ⟨ *ℝ-assoc (tanq (q + r) 0<qr qr≤1)
             (tanGap q r 0<q q≤1 0<r r≤1)
             (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1) ⟩
    tanq (q + r) 0<qr qr≤1
      *ℝ (tanGap q r 0<q q≤1 0<r r≤1
        *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
             (tanGap-mul-cos q r 0<q q≤1 0<r r≤1 0<qr qr≤1) ⟩
    tanq (q + r) 0<qr qr≤1 *ℝ cosq (q + r) (<⇒≤ 0<qr) qr≤1
      ≈ℝ⟨ tanq-mul-cos (q + r) 0<qr qr≤1 ⟩
    sinq (q + r) 0<qr qr≤1
  ∎ℝ

tanMulLeft : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ)
  → tanq q 0<q q≤1
      *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
    ≈ℝ sinq q 0<q q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1
tanMulLeft q r 0<q q≤1 0<r r≤1 =
  beginℝ
    tanq q 0<q q≤1
      *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (tanq q 0<q q≤1)
             (cosq q (<⇒≤ 0<q) q≤1) (cosq r (<⇒≤ 0<r) r≤1)) ⟩
    (tanq q 0<q q≤1 *ℝ cosq q (<⇒≤ 0<q) q≤1)
      *ℝ cosq r (<⇒≤ 0<r) r≤1
      ≈ℝ⟨ *ℝ-cong (tanq-mul-cos q 0<q q≤1) ≈ℝ-refl ⟩
    sinq q 0<q q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1
  ∎ℝ

tanMulRight : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ)
  → tanq r 0<r r≤1
      *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
    ≈ℝ sinq r 0<r r≤1 *ℝ cosq q (<⇒≤ 0<q) q≤1
tanMulRight q r 0<q q≤1 0<r r≤1 =
  beginℝ
    tanq r 0<r r≤1
      *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
             (*ℝ-comm (cosq q (<⇒≤ 0<q) q≤1)
               (cosq r (<⇒≤ 0<r) r≤1)) ⟩
    tanq r 0<r r≤1
      *ℝ (cosq r (<⇒≤ 0<r) r≤1 *ℝ cosq q (<⇒≤ 0<q) q≤1)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (tanq r 0<r r≤1)
             (cosq r (<⇒≤ 0<r) r≤1) (cosq q (<⇒≤ 0<q) q≤1)) ⟩
    (tanq r 0<r r≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
      *ℝ cosq q (<⇒≤ 0<q) q≤1
      ≈ℝ⟨ *ℝ-cong (tanq-mul-cos r 0<r r≤1) ≈ℝ-refl ⟩
    sinq r 0<r r≤1 *ℝ cosq q (<⇒≤ 0<q) q≤1
  ∎ℝ

tanCross-right : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ)
  (0<qr : 0ℚ < q + r) (qr≤1 : q + r ≤ 1ℚ)
  → (tanq q 0<q q≤1 +ℝ tanq r 0<r r≤1)
      *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
    ≈ℝ sinq (q + r) 0<qr qr≤1
tanCross-right q r 0<q q≤1 0<r r≤1 0<qr qr≤1 =
  beginℝ
    (tanq q 0<q q≤1 +ℝ tanq r 0<r r≤1)
      *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
      ≈ℝ⟨ *ℝ-distribʳ-+
             (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
             (tanq q 0<q q≤1) (tanq r 0<r r≤1) ⟩
    tanq q 0<q q≤1
      *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
      +ℝ tanq r 0<r r≤1
        *ℝ (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
      ≈ℝ⟨ +ℝ-cong (tanMulLeft q r 0<q q≤1 0<r r≤1)
                   (tanMulRight q r 0<q q≤1 0<r r≤1) ⟩
    sinq q 0<q q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1
      +ℝ sinq r 0<r r≤1 *ℝ cosq q (<⇒≤ 0<q) q≤1
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl
             (*ℝ-comm (sinq r 0<r r≤1) (cosq q (<⇒≤ 0<q) q≤1)) ⟩
    sinq q 0<q q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1
      +ℝ cosq q (<⇒≤ 0<q) q≤1 *ℝ sinq r 0<r r≤1
      ≈ℝ⟨ ≈ℝ-sym (sinq-add q r 0<q q≤1 0<r r≤1 0<qr qr≤1) ⟩
    sinq (q + r) 0<qr qr≤1
  ∎ℝ

tanCross : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ)
  (0<qr : 0ℚ < q + r) (qr≤1 : q + r ≤ 1ℚ)
  → tanq (q + r) 0<qr qr≤1 *ℝ tanGap q r 0<q q≤1 0<r r≤1
    ≈ℝ tanq q 0<q q≤1 +ℝ tanq r 0<r r≤1
tanCross q r 0<q q≤1 0<r r≤1 0<qr qr≤1 =
  *ℝ-cancel (tanq (q + r) 0<qr qr≤1 *ℝ tanGap q r 0<q q≤1 0<r r≤1)
    (tanq q 0<q q≤1 +ℝ tanq r 0<r r≤1)
    (cosq q (<⇒≤ 0<q) q≤1 *ℝ cosq r (<⇒≤ 0<r) r≤1)
    (inj₁ (pos*pos (cosq q (<⇒≤ 0<q) q≤1)
      (cosq r (<⇒≤ 0<r) r≤1)
      (cosq-pos q (<⇒≤ 0<q) q≤1)
      (cosq-pos r (<⇒≤ 0<r) r≤1)))
    (≈ℝ-trans (tanCross-left q r 0<q q≤1 0<r r≤1 0<qr qr≤1)
      (≈ℝ-sym (tanCross-right q r 0<q q≤1 0<r r≤1 0<qr qr≤1)))

------------------------------------------------------------------------
-- Tangent of a sum
--
-- 和的正切

tanq-add : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ)
  (0<qr : 0ℚ < q + r) (qr≤1 : q + r ≤ 1ℚ)
  → tanq (q + r) 0<qr qr≤1
    ≈ℝ _/ℝ_ (tanq q 0<q q≤1 +ℝ tanq r 0<r r≤1)
      (tanGap q r 0<q q≤1 0<r r≤1)
      (inj₁ (tanGap-pos q r 0<q q≤1 0<r r≤1 0<qr qr≤1))
tanq-add q r 0<q q≤1 0<r r≤1 0<qr qr≤1 =
  ≈ℝ-sym
    (*ℝ→/ℝ (tanq q 0<q q≤1 +ℝ tanq r 0<r r≤1)
      (tanGap q r 0<q q≤1 0<r r≤1)
      (tanq (q + r) 0<qr qr≤1)
      (inj₁ (tanGap-pos q r 0<q q≤1 0<r r≤1 0<qr qr≤1))
      (≈ℝ-sym (tanCross q r 0<q q≤1 0<r r≤1 0<qr qr≤1)))

------------------------------------------------------------------------
-- Doubling
--
-- 倍角

-- Doubling is the addition formula at equal arguments.
--
-- 倍角是两角相等的加法公式。
tanq-double : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<qq : 0ℚ < q + q) (qq≤1 : q + q ≤ 1ℚ)
  → tanq (q + q) 0<qq qq≤1
    ≈ℝ _/ℝ_ (tanq q 0<q q≤1 +ℝ tanq q 0<q q≤1)
      (tanGap q q 0<q q≤1 0<q q≤1)
      (inj₁ (tanGap-pos q q 0<q q≤1 0<q q≤1 0<qq qq≤1))
tanq-double q 0<q q≤1 0<qq qq≤1 =
  tanq-add q q 0<q q≤1 0<q q≤1 0<qq qq≤1

------------------------------------------------------------------------
-- Quadrupling
--
-- 四倍角

-- Two doublings give the quadruple angle, with the inner double value
-- written out by the doubling formula.
--
-- 两次加倍给出四倍角，内层的加倍值由倍角公式展开。
tanq-quad : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  (0<qq : 0ℚ < q + q) (qq≤1 : q + q ≤ 1ℚ)
  (0<qqqq : 0ℚ < (q + q) + (q + q))
  (qqqq≤1 : (q + q) + (q + q) ≤ 1ℚ)
  → tanq ((q + q) + (q + q)) 0<qqqq qqqq≤1
    ≈ℝ _/ℝ_
        (_/ℝ_ (tanq q 0<q q≤1 +ℝ tanq q 0<q q≤1)
          (tanGap q q 0<q q≤1 0<q q≤1)
          (inj₁ (tanGap-pos q q 0<q q≤1 0<q q≤1 0<qq qq≤1))
         +ℝ
         _/ℝ_ (tanq q 0<q q≤1 +ℝ tanq q 0<q q≤1)
          (tanGap q q 0<q q≤1 0<q q≤1)
          (inj₁ (tanGap-pos q q 0<q q≤1 0<q q≤1 0<qq qq≤1)))
      (tanGap (q + q) (q + q) 0<qq qq≤1 0<qq qq≤1)
      (inj₁ (tanGap-pos (q + q) (q + q) 0<qq qq≤1 0<qq qq≤1 0<qqqq qqqq≤1))
tanq-quad q 0<q q≤1 0<qq qq≤1 0<qqqq qqqq≤1 =
  ≈ℝ-trans
    (tanq-double (q + q) 0<qq qq≤1 0<qqqq qqqq≤1)
    (/ℝ-cong
      (inj₁ (tanGap-pos (q + q) (q + q) 0<qq qq≤1 0<qq qq≤1 0<qqqq qqqq≤1))
      (inj₁ (tanGap-pos (q + q) (q + q) 0<qq qq≤1 0<qq qq≤1 0<qqqq qqqq≤1))
      (+ℝ-cong (tanq-double q 0<q q≤1 0<qq qq≤1)
               (tanq-double q 0<q q≤1 0<qq qq≤1))
      ≈ℝ-refl)
