------------------------------------------------------------------------
-- Bounds of the exponential near the origin
--
-- 原点附近指数的界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.ExpNear where

open import Data.Nat using (zero; suc)
open import Data.Product using (_×_; _,_; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_)
open import Relation.Binary.PropositionalEquality using (sym; subst)

open import Real using (embed; 0<embed; embed1≡1)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-assoc; +ℝ-identityˡ)
open import Real.Interval.Continuity using (0<embedℚ)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ; embedℚ-+; embedℚ-*; embedℚ-cong)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using
  (expℝ-mono; expPartialℝ-le-expℝ)
open import Real.Interval.Elementary.ExpRat using
  ( embed-nonNeg; expℝ-at-rat; expℝ-ge-two)
open import Real using (embed1≡1)
open import Real.Interval.Exp.Series using (termℝ; termℝ-suc; expPartialℝ)
open import Real.Interval.Exp.UpperBound using (expq-near-zero-one)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  ( *ℝ-comm; *ℝ-distribˡ-+; *ℝ-distribʳ-+; *ℝ-identityˡ; *ℝ-identityʳ)
open import Real.Interval.Mul.Order using (*ℝ-≤-mono; +ℝ-cong)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  ( ≈⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-cong; recipℝ-1)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using ( beginℝ≤_; _≤ℝ⟨_⟩_; _≤ℝ∎)

------------------------------------------------------------------------
-- The squeeze at a rational increment
--
-- 有理增量上的夹逼

-- For a non-negative rational increment not exceeding one, the cut at
-- that point lies between the linear prediction and its quadratic
-- correction.
-- The lower side is the second partial sum, which is `1 + q`; the upper
-- side transfers the rational bound of the partial sums from `expq` to
-- the cut through the identity at rational points.
--
-- 对不超过一的有理增量，该点处的割夹在线性预测与其二次修正之间。
-- 下侧是第二个部分和，恰为 `1 + q`；上侧借有理点处的同一性，把部分和的
-- 有理上界从 `expq` 搬到割上。
expℝ-squeeze-rat : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) →
  (embedℚ (1ℚ + q) ≤ℝ expℝ (embedℚ q) (embed-nonNeg q 0≤q))
  × (expℝ (embedℚ q) (embed-nonNeg q 0≤q)
      ≤ℝ embedℚ (1ℚ + q + (q * q)))
expℝ-squeeze-rat q 0≤q q≤1 =
  expℝ-ge-two q 0≤q
  , ≤ℝ-resp-≈ (≈ℝ-sym (expℝ-at-rat q 0≤q)) ≈ℝ-refl (expq-near-zero-one q 0≤q q≤1)

------------------------------------------------------------------------
-- The linear prediction at a real increment
--
-- 实数增量上的线性预测

-- The first increment of the series is one, so the reciprocal congruence
-- and the value at one identify its reciprocal with one.
--
-- 级数的第一个增量是一，故倒数同余与一处的值把它的倒数归一。
recip-one : recipℝ (embedℚ (embed (suc zero)))
              (0<embedℚ (embed (suc zero)) (0<embed zero)) ≈ℝ 1ℝ
recip-one =
  beginℝ
    recipℝ (embedℚ (embed (suc zero)))
      (0<embedℚ (embed (suc zero)) (0<embed zero))
      ≈ℝ⟨ recipℝ-cong (embedℚ (embed (suc zero))) 1ℝ
                      (0<embedℚ (embed (suc zero)) (0<embed zero))
                      0ℝ<ℝ1ℝ (embedℚ-cong embed1≡1) ⟩
    recipℝ 1ℝ 0ℝ<ℝ1ℝ  ≈ℝ⟨ recipℝ-1 ⟩
    1ℝ                 ∎ℝ

-- A product of one with a point, times a factor equal to one, is that
-- point.
--
-- 一与该点的乘积再乘一个等于一的因子，仍是该点。
termℝ-one-of : (x r : RealI) (r≈1 : r ≈ℝ 1ℝ)
             → (1ℝ *ℝ x) *ℝ r ≈ℝ x
termℝ-one-of x r r≈1 =
  beginℝ
    (1ℝ *ℝ x) *ℝ r  ≈ℝ⟨ *ℝ-cong {x = 1ℝ *ℝ x} {x' = x} {y = r} {y' = 1ℝ}
                                  (*ℝ-identityˡ x) r≈1 ⟩
    x *ℝ 1ℝ          ≈ℝ⟨ *ℝ-identityʳ x ⟩
    x                ∎ℝ

-- The first term of the series at a point is the point itself.
-- The unfolding of the term is taken from the step lemma rather than
-- from the definition, so that the reciprocal argument stays opaque.
--
-- 级数在某点的第一项就是该点本身。
-- 通项的展开取自步进引理而非定义，以使倒数实参保持不透明。
termℝ-one : (x : RealI) → termℝ x (suc zero) ≈ℝ x
termℝ-one x =
  subst (λ t → t ≈ℝ x) (sym (termℝ-suc x zero))
    (termℝ-one-of x (recipℝ (embedℚ (embed (suc zero)))
      (0<embedℚ (embed (suc zero)) (0<embed zero))) recip-one)

-- The second partial sum is exactly the linear prediction.
--
-- 第二个部分和恰是线性预测。
expPartialℝ-two : (x : RealI) → expPartialℝ x (suc (suc zero)) ≈ℝ 1ℝ +ℝ x
expPartialℝ-two x =
  +ℝ-cong (+ℝ-identityˡ 1ℝ) (termℝ-one x)

-- The cut at a non-negative point dominates the linear prediction, since
-- the second partial sum is a member of it.
--
-- 非负点处的割在线性预测之上，因第二个部分和是它的成员。
expℝ-ge-linear : (h : RealI) (0≤h : 0ℝ ≤ℝ h) → 1ℝ +ℝ h ≤ℝ expℝ h 0≤h
expℝ-ge-linear h 0≤h =
  beginℝ≤
    1ℝ +ℝ h                        ≤ℝ⟨ ≈⇒≤ℝ (≈ℝ-sym (expPartialℝ-two h)) ⟩
    expPartialℝ h (suc (suc zero)) ≤ℝ⟨ expPartialℝ-le-expℝ h 0≤h (suc (suc zero)) ⟩
    expℝ h 0≤h                     ≤ℝ∎

------------------------------------------------------------------------
-- The upper side at a real increment, through a rational majorant
--
-- 实数增量上的上侧：经有理上界

-- Monotonicity in the point lifts the rational bound from a point above
-- the increment down to the increment itself.
-- The gap between the two points is not settled here; folding it into a
-- tolerance proportional to the increment is the job of the budget.
--
-- 关于取点的单调性把有理界从增量上方的一点搬回增量本身。
-- 两点之间的差距不在此处结算；把它并入与增量成正比的容差是预算那一步的事。
expℝ-le-of-rat-above : (h : RealI) (0≤h : 0ℝ ≤ℝ h)
                     (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                     (h≤q : h ≤ℝ embedℚ q)
                     → expℝ h 0≤h ≤ℝ embedℚ (1ℚ + q + (q * q))
expℝ-le-of-rat-above h 0≤h q 0≤q q≤1 h≤q =
  beginℝ≤
    expℝ h 0≤h                    ≤ℝ⟨ expℝ-mono h (embedℚ q) 0≤h
                                              (embed-nonNeg q 0≤q) h≤q ⟩
    expℝ (embedℚ q) (embed-nonNeg q 0≤q)
      ≤ℝ⟨ proj₂ (expℝ-squeeze-rat q 0≤q q≤1) ⟩
    embedℚ (1ℚ + q + (q * q))  ≤ℝ∎

------------------------------------------------------------------------
-- The quadratic majorant
--
-- 二次上界

-- The rational majorant is the linear prediction at the rational point plus
-- its square, so it unfolds into real arithmetic on that point.
--
-- 有理上界由该点的线性预测与其平方组成，故可展开成该点上的实数算术。
embedℚ-near-bound :
  (q : ℚ)
  → embedℚ (1ℚ + q + (q * q))
    ≈ℝ (1ℝ +ℝ embedℚ q) +ℝ (embedℚ q *ℝ embedℚ q)
embedℚ-near-bound q =
  beginℝ
    embedℚ (1ℚ + q + (q * q))
      ≈ℝ⟨ embedℚ-+ (1ℚ + q) (q * q) ⟩
    embedℚ (1ℚ + q) +ℝ embedℚ (q * q)
      ≈ℝ⟨ +ℝ-cong (embedℚ-+ 1ℚ q) ≈ℝ-refl ⟩
    (1ℝ +ℝ embedℚ q) +ℝ embedℚ (q * q)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (embedℚ-* q q) ⟩
    (1ℝ +ℝ embedℚ q) +ℝ (embedℚ q *ℝ embedℚ q)
      ∎ℝ
