------------------------------------------------------------------------
-- Monotonicity of the tangent in the base
--
-- 正切关于底数单调
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.TanMono where

open import Data.Sum using (inj₁)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _-_; _+_)
open import Data.Rational.Properties using (≤-trans; <-≤-trans; <⇒≤)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ)
open import Real.Interval.Division using (_/ℝ_)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using
  (*ℝ-≤-mono; pos*pos; ≤-resp-≈ˡ; ≤-resp-≈ʳ)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-identityˡ; *ℝ-identityʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (<-≤ℝ-trans; <⇒≤ℝ)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.RecipOrder using (inv-right)
open import Real.Interval.Reasoning.Equiv
open import Real.Interval.Trig.Order using
  (sinq; cosq; tanq; sinq-pos; cosq-pos)
open import Real.Interval.Trig.SinMonoReal using (sinq-mono)
open import Real.Interval.Trig.MonoReal using (cosq-antitone)

------------------------------------------------------------------------
-- The reciprocal reverses the order
--
-- 倒数反向单调

-- A base times its reciprocal is one.
--
-- 底数乘其倒数为一。
y-recip : (y : RealI) (0<y : 0ℝ <ℝ y) → y *ℝ recipℝ y 0<y ≈ℝ 1ℝ
y-recip y 0<y =
  ≈ℝ-trans (*ℝ-comm y (recipℝ y 0<y)) (inv-right y 0<y)

-- A base times its reciprocal is one, read from the other side.
--
-- 底数乘其倒数为一，从另一侧读出。
x-recip : (x : RealI) (0<x : 0ℝ <ℝ x) → x *ℝ recipℝ x 0<x ≈ℝ 1ℝ
x-recip x 0<x =
  ≈ℝ-trans (*ℝ-comm x (recipℝ x 0<x)) (inv-right x 0<x)

-- A rational product clears the two reciprocals: the smaller base times
-- both reciprocals equals the reciprocal of the larger base.
--
-- 两个倒数由乘积消去：较小底数乘两个倒数等于较大底数的倒数。
recip-clear : (x y : RealI) (0<x : 0ℝ <ℝ x) (0<y : 0ℝ <ℝ y)
            → y *ℝ (recipℝ x 0<x *ℝ recipℝ y 0<y) ≈ℝ recipℝ x 0<x
recip-clear x y 0<x 0<y =
  beginℝ
    y *ℝ (recipℝ x 0<x *ℝ recipℝ y 0<y)
  ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc y (recipℝ x 0<x) (recipℝ y 0<y)) ⟩
    (y *ℝ recipℝ x 0<x) *ℝ recipℝ y 0<y
  ≈ℝ⟨ *ℝ-cong (*ℝ-comm y (recipℝ x 0<x)) ≈ℝ-refl ⟩
    (recipℝ x 0<x *ℝ y) *ℝ recipℝ y 0<y
  ≈ℝ⟨ *ℝ-assoc (recipℝ x 0<x) y (recipℝ y 0<y) ⟩
    recipℝ x 0<x *ℝ (y *ℝ recipℝ y 0<y)
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (y-recip y 0<y) ⟩
    recipℝ x 0<x *ℝ 1ℝ
  ≈ℝ⟨ *ℝ-identityʳ (recipℝ x 0<x) ⟩
    recipℝ x 0<x ∎ℝ

-- The larger base times both reciprocals equals the reciprocal of the
-- smaller base.
--
-- 较大底数乘两个倒数等于较小底数的倒数。
recip-clear' : (x y : RealI) (0<x : 0ℝ <ℝ x) (0<y : 0ℝ <ℝ y)
             → x *ℝ (recipℝ x 0<x *ℝ recipℝ y 0<y) ≈ℝ recipℝ y 0<y
recip-clear' x y 0<x 0<y =
  beginℝ
    x *ℝ (recipℝ x 0<x *ℝ recipℝ y 0<y)
  ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc x (recipℝ x 0<x) (recipℝ y 0<y)) ⟩
    (x *ℝ recipℝ x 0<x) *ℝ recipℝ y 0<y
  ≈ℝ⟨ *ℝ-cong (x-recip x 0<x) ≈ℝ-refl ⟩
    1ℝ *ℝ recipℝ y 0<y
  ≈ℝ⟨ *ℝ-identityˡ (recipℝ y 0<y) ⟩
    recipℝ y 0<y ∎ℝ

-- The product of the two reciprocals is non-negative.
--
-- 两个倒数之积非负。
recip-prod-nonNeg : (x y : RealI) (0<x : 0ℝ <ℝ x) (0<y : 0ℝ <ℝ y)
                  → 0ℝ ≤ℝ recipℝ x 0<x *ℝ recipℝ y 0<y
recip-prod-nonNeg x y 0<x 0<y =
  <⇒≤ℝ (pos*pos (recipℝ x 0<x) (recipℝ y 0<y)
    (recipℝ-pos x 0<x) (recipℝ-pos y 0<y))

-- Multiplying the order by the product of the two reciprocals.
--
-- 用两个倒数之积乘该序。
recip-step : (x y : RealI) (0<x : 0ℝ <ℝ x) (0<y : 0ℝ <ℝ y) (y≤x : y ≤ℝ x)
           → y *ℝ (recipℝ x 0<x *ℝ recipℝ y 0<y)
             ≤ℝ x *ℝ (recipℝ x 0<x *ℝ recipℝ y 0<y)
recip-step x y 0<x 0<y y≤x =
  *ℝ-≤-mono y x (recipℝ x 0<x *ℝ recipℝ y 0<y) y≤x
    (recip-prod-nonNeg x y 0<x 0<y)

-- The reciprocal is antitone on positive reals.
--
-- 倒数在正实数上反向单调。
recipℝ-antitone : (x y : RealI) (0<x : 0ℝ <ℝ x) (0<y : 0ℝ <ℝ y) (y≤x : y ≤ℝ x)
                → recipℝ x 0<x ≤ℝ recipℝ y 0<y
recipℝ-antitone x y 0<x 0<y y≤x =
  ≤-resp-≈ʳ
    (≤-resp-≈ˡ (recip-clear x y 0<x 0<y)
      (recip-step x y 0<x 0<y y≤x))
    (recip-clear' x y 0<x 0<y)

------------------------------------------------------------------------
-- Division is monotone in both arguments
--
-- 除法对两个变元单调

-- A fixed positive denominator keeps the order of the numerators.
--
-- 固定的正分母保持分子之间的序。
div-num-mono : (a c b : RealI) (0<b : 0ℝ <ℝ b) (a≤c : a ≤ℝ c)
             → _/ℝ_ a b (inj₁ 0<b) ≤ℝ _/ℝ_ c b (inj₁ 0<b)
div-num-mono a c b 0<b a≤c =
  *ℝ-≤-mono a c (recipℝ b 0<b) a≤c
    (<⇒≤ℝ (recipℝ-pos b 0<b))

-- A fixed non-negative numerator reverses the order of the denominators.
--
-- 固定的非负分子反转分母之间的序。
div-den-mono : (a b c : RealI) (0≤a : 0ℝ ≤ℝ a)
               (0<b : 0ℝ <ℝ b) (0<c : 0ℝ <ℝ c) (c≤b : c ≤ℝ b)
             → _/ℝ_ a b (inj₁ 0<b)
               ≤ℝ _/ℝ_ a c (inj₁ 0<c)
div-den-mono a b c 0≤a 0<b 0<c c≤b =
  ≤-resp-≈ʳ
    (≤-resp-≈ˡ (≈ℝ-sym (*ℝ-comm a (recipℝ b 0<b)))
      (*ℝ-≤-mono (recipℝ b 0<b) (recipℝ c 0<c) a
        (recipℝ-antitone b c 0<b 0<c c≤b) 0≤a))
    (≈ℝ-sym (*ℝ-comm a (recipℝ c 0<c)))

------------------------------------------------------------------------
-- The tangent increases in the base
--
-- 正切关于底数递增

-- The tangent increases in the base on the unit interval, its numerator
-- rising and its positive denominator falling.
--
-- 正切在单位区间上关于底数递增：分子上升，正分母下降。
tanq-mono : (q r : ℚ) (0<q : 0ℚ < q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
          → tanq q 0<q (≤-trans q≤r r≤1)
            ≤ℝ tanq r (<-≤-trans 0<q q≤r) r≤1
tanq-mono q r 0<q q≤r r≤1 =
  ≤ℝ-trans
    (div-num-mono (sinq q 0<q (≤-trans q≤r r≤1))
      (sinq r (<-≤-trans 0<q q≤r) r≤1)
      (cosq q (<⇒≤ 0<q) (≤-trans q≤r r≤1))
      (cosq-pos q (<⇒≤ 0<q) (≤-trans q≤r r≤1))
      (sinq-mono q r 0<q q≤r r≤1))
    (div-den-mono (sinq r (<-≤-trans 0<q q≤r) r≤1)
      (cosq q (<⇒≤ 0<q) (≤-trans q≤r r≤1))
      (cosq r (<⇒≤ (<-≤-trans 0<q q≤r)) r≤1)
      (<⇒≤ℝ (sinq-pos r (<-≤-trans 0<q q≤r) r≤1))
      (cosq-pos q (<⇒≤ 0<q) (≤-trans q≤r r≤1))
      (cosq-pos r (<⇒≤ (<-≤-trans 0<q q≤r)) r≤1)
      (cosq-antitone q r (<⇒≤ 0<q) (<⇒≤ (<-≤-trans 0<q q≤r)) q≤r r≤1))
