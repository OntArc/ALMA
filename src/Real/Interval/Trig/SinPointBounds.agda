------------------------------------------------------------------------
-- Point-level bounds for the sine
--
-- 正弦的点层界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinPointBounds where

open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _*_; _-_; _≤_)
open import Data.Rational.Properties using
  (+-identityˡ; *-zeroˡ; ≤-refl; ≤-reflexive; ≤-trans)
open import Relation.Binary.PropositionalEquality using (sym)

open import Real using (half)
open import Real.CauchyToInterval using (point)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Elementary.ExpSigned using (negℝ-antitone)
open import Real.Interval.Embed using (embedℚ-sub)
open import Real.Interval.Equiv using (≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; 0≤half)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (≤ℝ-+-monoˡ; ≤ℝ-resp-≈; ≤ℝ-self-add)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)
open import Real.Interval.Trig.AltLower using (le-sub-right)
open import Real.Interval.Trig.CosPointBounds using (unit-sq-le; unit-sq-le-half)
open import Real.Interval.Trig.SinDiaReal using (sinDia)
open import Real.Interval.Trig.SinPoint using (sinDiaPoint≈sinqW)
open import Real.Interval.Trig.SinWideBounds using (sinqW-lower-sq; sinqW≤q-closed)
open import Real.Interval.Trig.Wide using (unit≤2)

------------------------------------------------------------------------
-- Linear bounds at embedded points
--
-- 嵌入点上的线性界

-- The diagonal sine is at most its base at an embedded rational of the unit
-- interval.
--
-- 在单位区间的嵌入有理点上，对角正弦不超过其底数。
sinDia-le-embed : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                → sinDia (point q) ≤ℝ embedℚ q
sinDia-le-embed q 0≤q q≤1 =
  ≤ℝ-resp-≈
    (≈ℝ-sym (sinDiaPoint≈sinqW q 0≤q (unit≤2 q q≤1)))
    ≈ℝ-refl
    (sinqW≤q-closed q 0≤q q≤1)

-- And it is at least its base minus a halved square there.
--
-- 而它在该处不低于底数减平方之半。
sinDia-lower : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
             → embedℚ (q - q * (q * half)) ≤ℝ sinDia (point q)
sinDia-lower q 0≤q q≤1 =
  ≤ℝ-resp-≈
    ≈ℝ-refl
    (≈ℝ-sym (sinDiaPoint≈sinqW q 0≤q (unit≤2 q q≤1)))
    (sinqW-lower-sq q 0≤q q≤1)

------------------------------------------------------------------------
-- The sine is non-negative
--
-- 正弦非负

-- On the unit interval the diagonal sine is non-negative: its lower bound is
-- the base minus a halved square, and a halved square does not exceed the
-- base.
--
-- 单位区间上对角正弦非负：下界是底数减去半个平方，而半个平方不超过底数。
sinDia-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → 0ℝ ≤ℝ sinDia (point q)
sinDia-nonNeg q 0≤q q≤1 =
  ≤ℝ-trans
    (embed-nonNeg (q - q * (q * half)) deficit-nonNeg)
    (sinDia-lower q 0≤q q≤1)
  where
  -- The deficit is non-negative.
  --
  -- 该缺额非负。
  deficit-nonNeg : 0ℚ ≤ q - q * (q * half)
  deficit-nonNeg = le-sub-right 0ℚ (q * (q * half)) q
    (≤-trans (≤-reflexive (+-identityˡ (q * (q * half))))
      (unit-sq-le q 0≤q q≤1))

------------------------------------------------------------------------
-- The residual against the base in normal form
--
-- 相对底数的残差正规范式

-- The sine stays between the base minus and the base plus a halved base at an
-- embedded rational of the unit interval. The lower side sharpens the square
-- in the deficit into one halved base, and the upper side adds a non-negative
-- halved base to the linear bound.
--
-- 在单位区间的嵌入有理点上，正弦落在「底数减底数之半」与「底数加底数之半」之间。
-- 下侧把缺额中的平方锐化成一次底数之半，上侧在线性界上加一个非负的底数之半。
sinDia-resid-bracket : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → (embedℚ q -ℝ embedℚ (q * half) ≤ℝ sinDia (point q))
    × (sinDia (point q) ≤ℝ embedℚ q +ℝ embedℚ (q * half))
sinDia-resid-bracket q 0≤q q≤1 = lower , upper
  where
  -- The halved base as a real.
  --
  -- 作为实数的底数之半。
  e : RealI
  e = embedℚ (q * half)

  -- The halved square as a real.
  --
  -- 作为实数的半个平方。
  e-sq : RealI
  e-sq = embedℚ (q * (q * half))

  -- The halved square does not exceed the halved base.
  --
  -- 半个平方不超过底数之半。
  sq≤half : q * (q * half) ≤ q * half
  sq≤half = unit-sq-le-half q 0≤q q≤1

  -- Subtracting the larger halved base leaves the smaller result.
  --
  -- 减去较大的底数之半留下较小的结果。
  shrink : embedℚ q -ℝ e ≤ℝ embedℚ q -ℝ e-sq
  shrink = ≤ℝ-+-monoˡ {x = negℝ e} {y = negℝ e-sq} {z = embedℚ q}
    (negℝ-antitone e-sq e (embedℚ-≤ (q * (q * half)) (q * half) sq≤half))

  lower : embedℚ q -ℝ e ≤ℝ sinDia (point q)
  lower = ≤ℝ-trans shrink
    (≤ℝ-resp-≈ (embedℚ-sub q (q * (q * half))) ≈ℝ-refl
      (sinDia-lower q 0≤q q≤1))

  -- The halved base is non-negative.
  --
  -- 底数之半非负。
  qhalf-nonNeg : 0ℚ ≤ q * half
  qhalf-nonNeg =
    ≤-trans (≤-reflexive (sym (*-zeroˡ half)))
      (*-mono-≤-nonNeg {a = 0ℚ} {a' = q} {b = half} {b' = half}
        (≤-refl {0ℚ}) 0≤q 0≤half (≤-refl {half}))

  upper : sinDia (point q) ≤ℝ embedℚ q +ℝ e
  upper = ≤ℝ-trans (sinDia-le-embed q 0≤q q≤1)
    (≤ℝ-self-add (embedℚ q) e (embed-nonNeg (q * half) qhalf-nonNeg))
