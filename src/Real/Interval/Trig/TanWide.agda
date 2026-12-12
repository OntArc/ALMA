------------------------------------------------------------------------
-- Tangent extended up to the lower endpoint of the fine bracket
--
-- 正切延拓到细带的下端点
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.TanWide where

open import Data.Nat using (suc)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_)
open import Data.Rational.Properties as RP using (≤-trans; <⇒≤)
open import Data.Sum using (inj₁)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (refl)

open import Real using (2ℚ)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ)
open import Real.Interval.Division using (_/ℝ_)
open import Real.Interval.Division.Laws using (*ℝ-cancel)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Inverse using (*ℝ-inverse)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-assoc; *ℝ-comm; *ℝ-identityʳ)
open import Real.Interval.Mul.Order using (≈-<-respʳ; pos*pos)
open import Real.Interval.Order using (<-irrefl; _<ℝ_)
open import Real.Interval.Recip using (recipℝ; recipℝ')
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Trig.Limit using (altLimit-cong-eq)
open import Real.Interval.Trig.Order using
  (sinq; sinq-pos; cosq; cosqW; cosW-mod; cosPairW; tanq)
open import Real.Interval.Trig.SinWide using (sinOdd; sinqW; sinqW≈sinq; sinPairW)
open import Real.Interval.Trig.TanQuot using (tanq-mul-cos)
open import Real.Interval.Trig.Term using (cosAbs)
open import Real.Interval.Trig.Wide using (cosqW≈cosq; unit≤2)
open import Real.Interval.Trig.ZeroBound using (q-lo2; q-lo2≤2; cosW-pos-below)

------------------------------------------------------------------------
-- Arithmetic at the lower endpoint
--
-- 下端点处的算术

-- Every argument below the lower endpoint also lies below two.
--
-- 下端点在二以下，故其下的自变量也在二以下。
q2-of-lo2 : (q : ℚ) (q≤lo2 : q ≤ q-lo2) → q ≤ 2ℚ
q2-of-lo2 q q≤lo2 = ≤-trans q≤lo2 q-lo2≤2

-- One lies below the lower endpoint.
--
-- 一位于下端点之下。
one≤lo2 : 1ℚ ≤ q-lo2
one≤lo2 = from-yes (RP._≤?_ 1ℚ q-lo2)

-- Every argument of the unit interval lies below the lower endpoint.
--
-- 单位区间的自变量都在下端点之下。
unit≤lo2 : (q : ℚ) (q≤1 : q ≤ 1ℚ) → q ≤ q-lo2
unit≤lo2 q q≤1 = ≤-trans q≤1 one≤lo2

------------------------------------------------------------------------
-- The bound witnesses of the wide sine and cosine carry no value
--
-- 宽域正弦余弦的界见证不携带值

-- The wide sine reads one series whatever its two bound proofs are, so
-- the same function carries the value.
--
-- 宽域正弦无论两个界见证如何都读同一条级数，故同一函数给出同一值。
sinqW-irr : (q : ℚ) (u v : 0ℚ ≤ q) (a b : q ≤ 2ℚ)
  → sinqW q u a ≈ℝ sinqW q v b
sinqW-irr q u v a b =
  altLimit-cong-eq (sinOdd q) (sinOdd q)
    (λ k → suc (cosW-mod k)) (λ k → suc (cosW-mod k))
    (sinPairW q u a) (sinPairW q v b) (λ _ → refl)

-- The same holds for the wide cosine and its coefficient series.
--
-- 宽域余弦与其系数级数亦然。
cosqW-irr : (q : ℚ) (u v : 0ℚ ≤ q) (a b : q ≤ 2ℚ)
  → cosqW q u a ≈ℝ cosqW q v b
cosqW-irr q u v a b =
  altLimit-cong-eq (cosAbs q) (cosAbs q)
    (λ k → suc (cosW-mod k)) (λ k → suc (cosW-mod k))
    (cosPairW q u a) (cosPairW q v b) (λ _ → refl)

-- Hence the wide sine of a unit-interval argument is the unit sine.
--
-- 故单位区间自变量的宽域正弦即原正弦。
sinqW-trans : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → sinqW q (<⇒≤ 0<q) (q2-of-lo2 q (unit≤lo2 q q≤1)) ≈ℝ sinq q 0<q q≤1
sinqW-trans q 0<q q≤1 =
  ≈ℝ-trans
    (sinqW-irr q (<⇒≤ 0<q) (<⇒≤ 0<q)
      (q2-of-lo2 q (unit≤lo2 q q≤1)) (unit≤2 q q≤1))
    (sinqW≈sinq q 0<q q≤1)

-- The same transfer for the wide cosine.
--
-- 宽域余弦的同型搬运。
cosqW-trans : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → cosqW q (<⇒≤ 0<q) (q2-of-lo2 q (unit≤lo2 q q≤1)) ≈ℝ cosq q (<⇒≤ 0<q) q≤1
cosqW-trans q 0<q q≤1 =
  ≈ℝ-trans
    (cosqW-irr q (<⇒≤ 0<q) (<⇒≤ 0<q)
      (q2-of-lo2 q (unit≤lo2 q q≤1)) (unit≤2 q q≤1))
    (cosqW≈cosq q (<⇒≤ 0<q) q≤1)

------------------------------------------------------------------------
-- The wide tangent
--
-- 宽域正切

-- The tangent is sine over cosine as long as the cosine stays positive,
-- which holds up to the lower endpoint of the fine bracket.
--
-- 余弦在下端点之前保持为正，故正切在该区间内即正弦除以余弦。
tanqW : (q : ℚ) (0<q : 0ℚ < q) (q≤lo2 : q ≤ q-lo2) → RealI
tanqW q 0<q q≤lo2 =
  _/ℝ_ (sinqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2))
    (cosqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2))
    (inj₁ (cosW-pos-below q (<⇒≤ 0<q) q≤lo2))

-- Multiplication by the wide cosine recovers the wide sine, by the same
-- reciprocal cancellation as in the unit interval.
--
-- 乘以宽域余弦即回到宽域正弦，倒数相消与单位区间同法。
tanqW-mul-cos : (q : ℚ) (0<q : 0ℚ < q) (q≤lo2 : q ≤ q-lo2)
  → tanqW q 0<q q≤lo2 *ℝ cosqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2)
    ≈ℝ sinqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2)
tanqW-mul-cos q 0<q q≤lo2 =
  beginℝ
    tanqW q 0<q q≤lo2 *ℝ cosqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2)
  ≈ℝ⟨ *ℝ-assoc (sinqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2))
         (recipℝ' (cosqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2))
           (inj₁ (cosW-pos-below q (<⇒≤ 0<q) q≤lo2)))
         (cosqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2)) ⟩
    sinqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2)
      *ℝ (recipℝ' (cosqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2))
            (inj₁ (cosW-pos-below q (<⇒≤ 0<q) q≤lo2))
        *ℝ cosqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2))
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
         (*ℝ-comm (recipℝ' (cosqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2))
                    (inj₁ (cosW-pos-below q (<⇒≤ 0<q) q≤lo2)))
           (cosqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2))) ⟩
    sinqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2)
      *ℝ (cosqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2)
        *ℝ recipℝ' (cosqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2))
             (inj₁ (cosW-pos-below q (<⇒≤ 0<q) q≤lo2)))
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
         (*ℝ-inverse (cosqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2))
           (inj₁ (cosW-pos-below q (<⇒≤ 0<q) q≤lo2))) ⟩
    sinqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2) *ℝ 1ℝ
  ≈ℝ⟨ *ℝ-identityʳ (sinqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2)) ⟩
    sinqW q (<⇒≤ 0<q) (q2-of-lo2 q q≤lo2) ∎ℝ

------------------------------------------------------------------------
-- Sign on the unit interval
--
-- 单位区间上的符号

-- Below the lower endpoint the wide sine and the wide cosine are both
-- positive, so their quotient is positive there as well.
--
-- 下端点之前宽域正弦与宽域余弦皆正，故其商在该处为正。
tanqW-pos : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → 0ℝ <ℝ tanqW q 0<q (unit≤lo2 q q≤1)
tanqW-pos q 0<q q≤1 =
  pos*pos
    (sinqW q (<⇒≤ 0<q) (q2-of-lo2 q (unit≤lo2 q q≤1)))
    (recipℝ (cosqW q (<⇒≤ 0<q) (q2-of-lo2 q (unit≤lo2 q q≤1)))
      (cosW-pos-below q (<⇒≤ 0<q) (unit≤lo2 q q≤1)))
    (≈-<-respʳ (≈ℝ-sym (sinqW-trans q 0<q q≤1)) (sinq-pos q 0<q q≤1))
    (recipℝ-pos (cosqW q (<⇒≤ 0<q) (q2-of-lo2 q (unit≤lo2 q q≤1)))
      (cosW-pos-below q (<⇒≤ 0<q) (unit≤lo2 q q≤1)))

-- Hence the wide tangent does not vanish there.
--
-- 故宽域正切在这些点上不为零。
tanqW-nonzero : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → ¬_ (tanqW q 0<q (unit≤lo2 q q≤1) ≈ℝ 0ℝ)
tanqW-nonzero q 0<q q≤1 t≈0 =
  <-irrefl 0ℝ (≈-<-respʳ t≈0 (tanqW-pos q 0<q q≤1))

------------------------------------------------------------------------
-- Agreement with the unit tangent
--
-- 与单位区间正切的一致性

-- Multiplying the unit tangent by the wide cosine recovers the wide sine:
-- the wide cosine equals the unit cosine, and the unit tangent cancels it.
--
-- 单位区间正切乘以宽域余弦即回到宽域正弦：宽域余弦等于单位余弦，单位正切
-- 与之相消。
tanq-mul-cosW : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → tanq q 0<q q≤1 *ℝ cosqW q (<⇒≤ 0<q) (q2-of-lo2 q (unit≤lo2 q q≤1))
    ≈ℝ sinqW q (<⇒≤ 0<q) (q2-of-lo2 q (unit≤lo2 q q≤1))
tanq-mul-cosW q 0<q q≤1 =
  beginℝ
    tanq q 0<q q≤1 *ℝ cosqW q (<⇒≤ 0<q) (q2-of-lo2 q (unit≤lo2 q q≤1))
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (cosqW-trans q 0<q q≤1) ⟩
    tanq q 0<q q≤1 *ℝ cosq q (<⇒≤ 0<q) q≤1
  ≈ℝ⟨ tanq-mul-cos q 0<q q≤1 ⟩
    sinq q 0<q q≤1
  ≈ℝ⟨ ≈ℝ-sym (sinqW-trans q 0<q q≤1) ⟩
    sinqW q (<⇒≤ 0<q) (q2-of-lo2 q (unit≤lo2 q q≤1)) ∎ℝ

-- On the unit interval the wide tangent and the unit tangent coincide. The
-- two products with the wide cosine agree, so the common factor cancels;
-- this avoids comparing the reciprocal witnesses directly, which does not
-- reduce.
--
-- 单位区间上宽域正切与原正切同一。二者与宽域余弦之积相等，故约去公共因子；
-- 这避开了直接比较倒数见证，而该比较不归约。
tanqW≈tanq : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → tanqW q 0<q (unit≤lo2 q q≤1) ≈ℝ tanq q 0<q q≤1
tanqW≈tanq q 0<q q≤1 =
  *ℝ-cancel (tanqW q 0<q (unit≤lo2 q q≤1)) (tanq q 0<q q≤1)
    (cosqW q (<⇒≤ 0<q) (q2-of-lo2 q (unit≤lo2 q q≤1)))
    (inj₁ (cosW-pos-below q (<⇒≤ 0<q) (unit≤lo2 q q≤1)))
    (≈ℝ-trans (tanqW-mul-cos q 0<q (unit≤lo2 q q≤1))
      (≈ℝ-sym (tanq-mul-cosW q 0<q q≤1)))
