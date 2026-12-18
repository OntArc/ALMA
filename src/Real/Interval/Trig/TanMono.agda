------------------------------------------------------------------------
-- Monotonicity of the tangent in the base
--
-- 正切关于底数单调
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.TanMono where

open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _-_; _+_)
open import Data.Rational.Properties using (≤-trans; <-≤-trans; <⇒≤)
open import Data.Sum using (inj₁)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Division using (_/ℝ_)
open import Real.Interval.Equiv using (≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul.Order using (*ℝ-≤-mono; ≤-resp-≈ˡ; ≤-resp-≈ʳ)
open import Real.Interval.Mul.Laws using (*ℝ-comm)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (<⇒≤ℝ)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.RecipOrder using (recipℝ-antitone-of)
open import Real.Interval.Trig.Order using
  (sinq; cosq; tanq; sinq-pos; cosq-pos)
open import Real.Interval.Trig.SinMonoReal using (sinq-mono)
open import Real.Interval.Trig.MonoReal using (cosq-antitone)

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
        (recipℝ-antitone-of c b 0<c 0<b c≤b) 0≤a))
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
