------------------------------------------------------------------------
-- Point-level bounds for the cosine
--
-- 余弦的点层界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosPointBounds where

open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _*_; _-_)
open import Data.Rational.Properties using
  (<⇒≤; *-identityˡ; *-identityʳ; *-zeroˡ; +-identityˡ; +-mono-≤; neg-antimono-≤
  ; ≤-refl; ≤-reflexive; ≤-trans)
open import Relation.Binary.PropositionalEquality using (sym)

open import Real using (half)
open import Real.CauchyToInterval using (point)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-comm; +ℝ-identityˡ; sub-add-cancelℝ; x-ℝx)
open import Real.Interval.Embed using (embedℚ-sub)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; 0≤half; half<1)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (≤ℝ-+-mono; ≤ℝ-resp-≈)
open import Real.Interval.Reasoning using (_≈⟨_⟩_; _≤∎; _≤⟨_⟩_; begin≤_)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.SubLaws using
  (sub-add-shift; sub-cancel-common; sub-sub)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)
open import Real.Interval.Trig.AltLower using (le-sub-right)
open import Real.Interval.Trig.AltLowerSample using (sample-embed)
open import Real.Interval.Trig.CosDiag using (cosDia)
open import Real.Interval.Trig.CosDiagPoint using (cosDia-point≈cosRep)
open import Real.Interval.Trig.CosTotal using (cosRep; cosRep-point≈cosqW)
open import Real.Interval.Trig.CosWideOne using (module OneBracket)
open import Real.Interval.Trig.Wide using (unit≤2)

------------------------------------------------------------------------
-- The bound at relational points
--
-- 关系点上的界

-- The total cosine satisfies the same bound at every embedded rational of the
-- unit interval.
--
-- 全域余弦在单位区间的每个嵌入有理点上都满足同一个界。
cosRep-lower : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
             → embedℚ (1ℚ - q * (q * half)) ≤ℝ cosRep (point q)
cosRep-lower q 0≤q q≤1 =
  ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (cosRep-point≈cosqW q 0≤q (unit≤2 q q≤1)))
    (sample-embed q 0≤q q≤1)

-- And so does the diagonal cosine.
--
-- 对角余弦亦然。
cosDia-lower : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
             → embedℚ (1ℚ - q * (q * half)) ≤ℝ cosDia (point q)
cosDia-lower q 0≤q q≤1 =
  ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (cosDia-point≈cosRep q 0≤q (unit≤2 q q≤1)))
    (cosRep-lower q 0≤q q≤1)

-- The cosine never exceeds one at an embedded rational of the unit interval,
-- which with the lower bound brackets it on both sides.
--
-- 在单位区间的嵌入有理点上余弦不超过一，与下界一起把它两侧夹住。
cosRep-le-one : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
              → cosRep (point q) ≤ℝ 1ℝ
cosRep-le-one q 0≤q q≤1 =
  ≤ℝ-resp-≈ (≈ℝ-sym (cosRep-point≈cosqW q 0≤q (unit≤2 q q≤1))) ≈ℝ-refl
    (OneBracket.le-one q 0≤q q≤1)

cosDia-le-one : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
              → cosDia (point q) ≤ℝ 1ℝ
cosDia-le-one q 0≤q q≤1 =
  ≤ℝ-resp-≈ (≈ℝ-sym (cosDia-point≈cosRep q 0≤q (unit≤2 q q≤1))) ≈ℝ-refl
    (cosRep-le-one q 0≤q q≤1)

------------------------------------------------------------------------
-- Two elementary bounds of the halved square
--
-- 半个平方的两个初等界

-- A halved product of a unit-interval rational stays below that rational.
--
-- 单位区间上有理数的乘积之半不超过该有理数本身。
unit-sq-le : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → q * (q * half) ≤ q
unit-sq-le q 0≤q q≤1 =
  ≤-trans
    (*-mono-≤-nonNeg {a = q} {a' = q} {b = q * half} {b' = 1ℚ}
      0≤q (≤-refl {q}) (qhalf-nonNeg q 0≤q q≤1) (qhalf-le-one q 0≤q q≤1))
    (≤-reflexive (*-identityʳ q))
  where
  -- The halved product is non-negative.
  --
  -- 乘积之半非负。
  qhalf-nonNeg : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) → 0ℚ ≤ r * half
  qhalf-nonNeg r 0≤r r≤1 =
    ≤-trans (≤-reflexive (sym (*-zeroˡ half)))
      (*-mono-≤-nonNeg {a = 0ℚ} {a' = r} {b = half} {b' = half}
        (≤-refl {0ℚ}) 0≤r 0≤half (≤-refl {half}))

  -- The halved product is at most one.
  --
  -- 乘积之半不超过一。
  qhalf-le-one : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) → r * half ≤ 1ℚ
  qhalf-le-one r 0≤r r≤1 =
    begin≤ (r * half)
      ≤⟨ *-mono-≤-nonNeg {a = r} {a' = 1ℚ} {b = half} {b' = half}
           0≤r r≤1 0≤half (≤-refl {half}) ⟩
    1ℚ * half
      ≈⟨ *-identityˡ half ⟩
    half
      ≤⟨ <⇒≤ half<1 ⟩
    1ℚ
    ≤∎

-- A halved product of a unit-interval rational stays below a half.
--
-- 单位区间上有理数的乘积之半不超过一半。
unit-sq-le-half : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → q * (q * half) ≤ q * half
unit-sq-le-half q 0≤q q≤1 =
  *-mono-≤-nonNeg {a = q} {a' = q} {b = q * half} {b' = half}
    0≤q (≤-refl {q})
    (≤-trans (≤-reflexive (sym (*-zeroˡ half)))
      (*-mono-≤-nonNeg {a = 0ℚ} {a' = q} {b = half} {b' = half}
        (≤-refl {0ℚ}) 0≤q 0≤half (≤-refl {half})))
    (≤-trans
      (*-mono-≤-nonNeg {a = q} {a' = 1ℚ} {b = half} {b' = half}
        0≤q q≤1 0≤half (≤-refl {half}))
      (≤-reflexive (*-identityˡ half)))

------------------------------------------------------------------------
-- The cosine is non-negative and its deficit from one is small
--
-- 余弦非负，且与一的差额很小

-- On the unit interval the diagonal cosine is non-negative: the lower bound
-- is the deficit of a halved square from one, which is non-negative.
--
-- 单位区间上对角余弦非负：下界是一减去半个平方，而该数非负。
cosDia-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → 0ℝ ≤ℝ cosDia (point q)
cosDia-nonNeg q 0≤q q≤1 =
  ≤ℝ-trans
    (embed-nonNeg (1ℚ - q * (q * half)) deficit-nonNeg)
    (cosDia-lower q 0≤q q≤1)
  where
  -- A halved square does not exceed one.
  --
  -- 半个平方不超过一。
  sq≤1 : q * (q * half) ≤ 1ℚ
  sq≤1 = ≤-trans (unit-sq-le q 0≤q q≤1) q≤1

  -- The deficit is non-negative.
  --
  -- 该缺额非负。
  deficit-nonNeg : 0ℚ ≤ 1ℚ - q * (q * half)
  deficit-nonNeg = le-sub-right 0ℚ (q * (q * half)) 1ℚ
    (≤-trans (≤-reflexive (+-identityˡ (q * (q * half)))) sq≤1)

-- The defect of the diagonal cosine from one is at most a half times the
-- base: the cosine is below one, and the deficit is compared against the
-- non-negative halved base.
--
-- 对角余弦与一的差额不超过底数之半：余弦在一之下，差额与非负的底数之半相比。
cosDia-resid-upper : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → cosDia (point q) -ℝ 1ℝ ≤ℝ embedℚ (q * half)
cosDia-resid-upper q 0≤q q≤1 =
  ≤ℝ-trans
    (≤ℝ-resp-≈ ≈ℝ-refl (x-ℝx 1ℝ)
      (≤ℝ-+-mono {x = cosDia (point q)} {y = 1ℝ} {z = negℝ 1ℝ}
        (cosDia-le-one q 0≤q q≤1)))
    (embed-nonNeg (q * half) qhalf-nonNeg)
  where
  -- The halved base is non-negative.
  --
  -- 底数之半非负。
  qhalf-nonNeg : 0ℚ ≤ q * half
  qhalf-nonNeg =
    ≤-trans (≤-reflexive (sym (*-zeroˡ half)))
      (*-mono-≤-nonNeg {a = 0ℚ} {a' = q} {b = half} {b' = half}
        (≤-refl {0ℚ}) 0≤q 0≤half (≤-refl {half}))

------------------------------------------------------------------------
-- The defect is bounded below as well
--
-- 差额的下界

-- The defect of the diagonal cosine from one is at least minus a half times
-- the base: the lower bound of the cosine is one minus a halved square, and
-- the halved square does not exceed the halved base, so after subtracting one
-- the defect stays above the negated halved base.
--
-- 对角余弦与一的差额至少是负的底数之半：余弦的下界是一减去半个平方，而半个平方
-- 不超过底数之半，故减去一后差额仍在负的底数之半之上。
cosDia-resid-lower : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → 0ℝ -ℝ embedℚ (q * half) ≤ℝ cosDia (point q) -ℝ 1ℝ
cosDia-resid-lower q 0≤q q≤1 =
  ≤ℝ-resp-≈ left-eq ≈ℝ-refl
    (≤ℝ-+-mono {x = 1ℝ -ℝ embedℚ (q * half)}
      {y = cosDia (point q)} {z = negℝ 1ℝ} step)
  where
  -- The halved base as a real.
  --
  -- 作为实数的底数之半。
  e : RealI
  e = embedℚ (q * half)

  -- The halved square does not exceed the halved base.
  --
  -- 半个平方不超过底数之半。
  sq≤half : q * (q * half) ≤ q * half
  sq≤half = unit-sq-le-half q 0≤q q≤1

  -- Subtracting a larger rational makes for a smaller difference.
  --
  -- 减数越大差越小。
  rational-sub : 1ℚ - q * half ≤ 1ℚ - q * (q * half)
  rational-sub = +-mono-≤ (≤-refl {1ℚ}) (neg-antimono-≤ sq≤half)

  -- The lower bound of the cosine at the point.
  --
  -- 该点上余弦的下界。
  step : 1ℝ -ℝ e ≤ℝ cosDia (point q)
  step = ≤ℝ-resp-≈ (embedℚ-sub 1ℚ (q * half)) ≈ℝ-refl
    (≤ℝ-trans
      (embedℚ-≤ (1ℚ - q * half) (1ℚ - q * (q * half)) rational-sub)
      (cosDia-lower q 0≤q q≤1))

  -- Subtracting one from both sides leaves the negated halved base.
  --
  -- 两侧减去一后留下负的底数之半。
  left-eq : (1ℝ -ℝ e) +ℝ negℝ 1ℝ ≈ℝ 0ℝ -ℝ e
  left-eq =
    beginℝ
      (1ℝ -ℝ e) +ℝ negℝ 1ℝ
    ≈ℝ⟨ sub-sub 1ℝ e 1ℝ ⟩
      1ℝ -ℝ (e +ℝ 1ℝ)
    ≈ℝ⟨ ≈ℝ-sym (+ℝ-cong (+ℝ-identityˡ 1ℝ) ≈ℝ-refl) ⟩
      (0ℝ +ℝ 1ℝ) -ℝ (e +ℝ 1ℝ)
    ≈ℝ⟨ sub-cancel-common 0ℝ e 1ℝ ⟩
      0ℝ -ℝ e
    ∎ℝ

-- The defect is bracketed by the two halved bases in the normal form the
-- derivative estimate consumes: the cosine sits between one minus and one
-- plus a halved base.
--
-- 差额被两个底数之半按导数估计所用的正规范式夹住：余弦落在一减底数之半与
-- 一加底数之半之间。
cosDia-resid-bracket : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → (1ℝ -ℝ embedℚ (q * half) ≤ℝ cosDia (point q))
    × (cosDia (point q) ≤ℝ 1ℝ +ℝ embedℚ (q * half))
cosDia-resid-bracket q 0≤q q≤1 = lower , upper
  where
  -- The halved base as a real.
  --
  -- 作为实数的底数之半。
  e : RealI
  e = embedℚ (q * half)

  -- Shifting the lower bound by one gives the left normal form.
  --
  -- 把下界平移一得到左侧的正规范式。
  lower-shift : (0ℝ -ℝ e) +ℝ 1ℝ ≈ℝ 1ℝ -ℝ e
  lower-shift =
    beginℝ
      (0ℝ -ℝ e) +ℝ 1ℝ
    ≈ℝ⟨ sub-add-shift 0ℝ e 1ℝ ⟩
      0ℝ +ℝ (1ℝ -ℝ e)
    ≈ℝ⟨ +ℝ-identityˡ (1ℝ -ℝ e) ⟩
      1ℝ -ℝ e
    ∎ℝ

  lower : 1ℝ -ℝ e ≤ℝ cosDia (point q)
  lower =
    ≤ℝ-resp-≈ lower-shift (sub-add-cancelℝ (cosDia (point q)) 1ℝ)
      (≤ℝ-+-mono {x = 0ℝ -ℝ e} {y = cosDia (point q) -ℝ 1ℝ} {z = 1ℝ}
        (cosDia-resid-lower q 0≤q q≤1))

  upper : cosDia (point q) ≤ℝ 1ℝ +ℝ e
  upper =
    ≤ℝ-resp-≈ (sub-add-cancelℝ (cosDia (point q)) 1ℝ) (+ℝ-comm e 1ℝ)
      (≤ℝ-+-mono {x = cosDia (point q) -ℝ 1ℝ} {y = e} {z = 1ℝ}
        (cosDia-resid-upper q 0≤q q≤1))
