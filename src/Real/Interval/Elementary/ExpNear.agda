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

open import Real using (embed; 0<embed; 2ℚ)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-assoc; +ℝ-identityˡ)
open import Real.Interval.Continuity using (0<embedℚ)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ; embedℚ-+; embedℚ-*; embedℚ-cong)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-mono; expPartialℝ-le-expℝ)
open import Real.Interval.Elementary.ExpRat using
  ( embed-nonNeg; expℝ-at-rat; expℝ-ge-two)
open import Real.Interval.Exp.Lipschitz using (embed-1)
open import Real.Interval.Exp.Series using (termℝ; termℝ-suc; expPartialℝ)
open import Real.Interval.Exp.UpperBound using (expq-near-zero)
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
open import Real.Interval.Series.Core using (x≤x+y)
open import Real.Interval.Series.Bounds using (0≤2ℚ)

------------------------------------------------------------------------
-- The squeeze at a rational increment
--
-- 有理增量上的夹逼

-- For a non-negative rational increment not exceeding one, the cut at
-- that point lies between the linear prediction and its quadratic
-- correction
-- The lower side is the second partial sum, which is `1 + q`; the upper
-- side transfers the rational bound of the partial sums from `expq` to
-- the cut through the identity at rational points
--
-- 对不超过一的有理增量，该点处的割夹在线性预测与其二次修正之间
-- 下侧是第二个部分和，恰为 `1 + q`；上侧借有理点处的同一性，把部分和的
-- 有理上界从 `expq` 搬到割上
expℝ-squeeze-rat : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) →
  (embedℚ (1ℚ + q) ≤ℝ expℝ (embedℚ q) (embed-nonNeg q 0≤q))
  × (expℝ (embedℚ q) (embed-nonNeg q 0≤q)
      ≤ℝ embedℚ (1ℚ + q + (q * q) * 2ℚ))
expℝ-squeeze-rat q 0≤q q≤1 =
  expℝ-ge-two q 0≤q
  , ≤ℝ-resp-≈ (≈ℝ-sym (expℝ-at-rat q 0≤q)) ≈ℝ-refl (expq-near-zero q 0≤q q≤1)

------------------------------------------------------------------------
-- The linear prediction at a real increment
--
-- 实数增量上的线性预测

-- The first increment of the series is one, so the reciprocal congruence
-- and the value at one identify its reciprocal with one
--
-- 级数的第一个增量是一，故倒数同余与一处的值把它的倒数归一
recip-one : recipℝ (embedℚ (embed (suc zero)))
              (0<embedℚ (embed (suc zero)) (0<embed zero)) ≈ℝ 1ℝ
recip-one =
  beginℝ
    recipℝ (embedℚ (embed (suc zero)))
      (0<embedℚ (embed (suc zero)) (0<embed zero))
      ≈ℝ⟨ recipℝ-cong (embedℚ (embed (suc zero))) 1ℝ
                      (0<embedℚ (embed (suc zero)) (0<embed zero))
                      0ℝ<ℝ1ℝ (embedℚ-cong embed-1) ⟩
    recipℝ 1ℝ 0ℝ<ℝ1ℝ  ≈ℝ⟨ recipℝ-1 ⟩
    1ℝ                 ∎ℝ

-- A product of one with a point, times a factor equal to one, is that
-- point
--
-- 一与该点的乘积再乘一个等于一的因子，仍是该点
termℝ-one-of : (x r : RealI) (r≈1 : r ≈ℝ 1ℝ)
             → (1ℝ *ℝ x) *ℝ r ≈ℝ x
termℝ-one-of x r r≈1 =
  beginℝ
    (1ℝ *ℝ x) *ℝ r  ≈ℝ⟨ *ℝ-cong {x = 1ℝ *ℝ x} {x' = x} {y = r} {y' = 1ℝ}
                                  (*ℝ-identityˡ x) r≈1 ⟩
    x *ℝ 1ℝ          ≈ℝ⟨ *ℝ-identityʳ x ⟩
    x                ∎ℝ

-- The first term of the series at a point is the point itself
-- The unfolding of the term is taken from the step lemma rather than
-- from the definition, so that the reciprocal argument stays opaque
--
-- 级数在某点的第一项就是该点本身
-- 通项的展开取自步进引理而非定义，以使倒数实参保持不透明
termℝ-one : (x : RealI) → termℝ x (suc zero) ≈ℝ x
termℝ-one x =
  subst (λ t → t ≈ℝ x) (sym (termℝ-suc x zero))
    (termℝ-one-of x (recipℝ (embedℚ (embed (suc zero)))
      (0<embedℚ (embed (suc zero)) (0<embed zero))) recip-one)

-- The second partial sum is exactly the linear prediction
--
-- 第二个部分和恰是线性预测
expPartialℝ-two : (x : RealI) → expPartialℝ x (suc (suc zero)) ≈ℝ 1ℝ +ℝ x
expPartialℝ-two x =
  +ℝ-cong (+ℝ-identityˡ 1ℝ) (termℝ-one x)

-- The cut at a non-negative point dominates the linear prediction, since
-- the second partial sum is a member of it
--
-- 非负点处的割在线性预测之上，因第二个部分和是它的成员
expℝ-ge-linear : (h : RealI) (0≤h : 0ℝ ≤ℝ h) → 1ℝ +ℝ h ≤ℝ expℝ h 0≤h
expℝ-ge-linear h 0≤h =
  beginℝ≤
    1ℝ +ℝ h                        ≤ℝ⟨ ≈⇒≤ℝ (≈ℝ-sym (expPartialℝ-two h)) ⟩
    expPartialℝ h (suc (suc zero)) ≤ℝ⟨ expPartialℝ-le-expℝ h 0≤h (suc (suc zero)) ⟩
    expℝ h 0≤h                     ≤ℝ∎

------------------------------------------------------------------------
-- The quadratic slack at a real increment
--
-- 实数增量上的二次余量

-- A sum of two non-negative points is non-negative
--
-- 两个非负点之和非负
nonNeg-add : (h e : RealI) (0≤h : 0ℝ ≤ℝ h) (0≤e : 0ℝ ≤ℝ e)
           → 0ℝ ≤ℝ h +ℝ e
nonNeg-add h e 0≤h 0≤e =
  beginℝ≤
    0ℝ      ≤ℝ⟨ 0≤h ⟩
    h       ≤ℝ⟨ x≤x+y h e 0≤e ⟩
    h +ℝ e  ≤ℝ∎

-- A product with a factor no larger than the increment itself is bounded
-- by that increment, once the other factor does not exceed one
--
-- 一因子不超过一、另一因子不超过增量本身时，乘积由该增量所界
h*e-le : (h e : RealI) (0≤e : 0ℝ ≤ℝ e) (h≤1 : h ≤ℝ 1ℝ)
       → h *ℝ e ≤ℝ e
h*e-le h e 0≤e h≤1 =
  beginℝ≤
    h *ℝ e    ≤ℝ⟨ *ℝ-≤-mono h 1ℝ e h≤1 0≤e ⟩
    1ℝ *ℝ e   ≤ℝ⟨ ≈⇒≤ℝ (*ℝ-identityˡ e) ⟩
    e         ≤ℝ∎

e*e-le : (e : RealI) (0≤e : 0ℝ ≤ℝ e) (e≤1 : e ≤ℝ 1ℝ)
       → e *ℝ e ≤ℝ e
e*e-le e 0≤e e≤1 =
  beginℝ≤
    e *ℝ e    ≤ℝ⟨ *ℝ-≤-mono e 1ℝ e e≤1 0≤e ⟩
    1ℝ *ℝ e   ≤ℝ⟨ ≈⇒≤ℝ (*ℝ-identityˡ e) ⟩
    e         ≤ℝ∎

-- The square of a point between an increment and that increment plus a
-- small offset exceeds the square of the increment by at most three
-- offsets, as long as both keep below one
-- The two cross terms and the small square are each bounded by the
-- offset, and the offset is added three times
--
-- 夹在增量与其加一小偏移之间的点，其平方最多比增量的平方多三个偏移，
-- 前提是两者都不超过一
-- 两个交叉项与小平方各自由该偏移所界，偏移相加三次
slack-square :
  (h e q : RealI) (0≤h : 0ℝ ≤ℝ h) (0≤e : 0ℝ ≤ℝ e) (0≤q : 0ℝ ≤ℝ q)
  (h≤1 : h ≤ℝ 1ℝ) (e≤1 : e ≤ℝ 1ℝ) (q≤ : q ≤ℝ h +ℝ e)
  → q *ℝ q ≤ℝ (h *ℝ h) +ℝ (e +ℝ (e +ℝ e))
slack-square h e q 0≤h 0≤e 0≤q h≤1 e≤1 q≤ =
  let
    A : q *ℝ q ≤ℝ (h +ℝ e) *ℝ q
    A = *ℝ-≤-mono q (h +ℝ e) q q≤ 0≤q

    B : (h +ℝ e) *ℝ q ≈ℝ q *ℝ (h +ℝ e)
    B = *ℝ-comm (h +ℝ e) q

    C : q *ℝ (h +ℝ e) ≤ℝ (h +ℝ e) *ℝ (h +ℝ e)
    C = *ℝ-≤-mono q (h +ℝ e) (h +ℝ e) q≤ (nonNeg-add h e 0≤h 0≤e)

    D : (h +ℝ e) *ℝ (h +ℝ e)
        ≈ℝ ((h +ℝ e) *ℝ h) +ℝ ((h +ℝ e) *ℝ e)
    D = *ℝ-distribˡ-+ (h +ℝ e) h e

    E : ((h +ℝ e) *ℝ h) +ℝ ((h +ℝ e) *ℝ e)
        ≈ℝ ((h *ℝ h) +ℝ (e *ℝ h)) +ℝ ((h *ℝ e) +ℝ (e *ℝ e))
    E = +ℝ-cong (*ℝ-distribʳ-+ h h e) (*ℝ-distribʳ-+ e h e)

    F1a : (h *ℝ e) +ℝ (e *ℝ e) ≤ℝ e +ℝ (e *ℝ e)
    F1a = ≤ℝ-+-mono {z = e *ℝ e} (h*e-le h e 0≤e h≤1)

    F1b : e +ℝ (e *ℝ e) ≤ℝ e +ℝ e
    F1b = ≤ℝ-+-monoˡ {z = e} (e*e-le e 0≤e e≤1)

    F1c : (h *ℝ e) +ℝ (e *ℝ e) ≤ℝ e +ℝ e
    F1c =
      beginℝ≤
        (h *ℝ e) +ℝ (e *ℝ e)  ≤ℝ⟨ F1a ⟩
        e +ℝ (e *ℝ e)         ≤ℝ⟨ F1b ⟩
        e +ℝ e                ≤ℝ∎

    F1 : (e *ℝ h) +ℝ ((h *ℝ e) +ℝ (e *ℝ e)) ≤ℝ e +ℝ (e +ℝ e)
    F1 =
      beginℝ≤
        (e *ℝ h) +ℝ ((h *ℝ e) +ℝ (e *ℝ e))
          ≤ℝ⟨ ≤ℝ-+-mono {x = e *ℝ h} {y = e} {z = (h *ℝ e) +ℝ (e *ℝ e)}
                        (≤ℝ-resp-≈ (≈ℝ-sym (*ℝ-comm e h)) ≈ℝ-refl
                          (h*e-le h e 0≤e h≤1)) ⟩
        e +ℝ ((h *ℝ e) +ℝ (e *ℝ e))
          ≤ℝ⟨ ≤ℝ-+-monoˡ {x = (h *ℝ e) +ℝ (e *ℝ e)} {y = e +ℝ e} {z = e} F1c ⟩
        e +ℝ (e +ℝ e)  ≤ℝ∎

    F2 : (h *ℝ h) +ℝ ((e *ℝ h) +ℝ ((h *ℝ e) +ℝ (e *ℝ e)))
         ≤ℝ (h *ℝ h) +ℝ (e +ℝ (e +ℝ e))
    F2 = ≤ℝ-+-monoˡ {z = h *ℝ h} F1

    G : ((h *ℝ h) +ℝ (e *ℝ h)) +ℝ ((h *ℝ e) +ℝ (e *ℝ e))
        ≈ℝ (h *ℝ h) +ℝ ((e *ℝ h) +ℝ ((h *ℝ e) +ℝ (e *ℝ e)))
    G = +ℝ-assoc (h *ℝ h) (e *ℝ h) ((h *ℝ e) +ℝ (e *ℝ e))
  in
  beginℝ≤
    q *ℝ q
      ≤ℝ⟨ A ⟩
    (h +ℝ e) *ℝ q
      ≤ℝ⟨ ≈⇒≤ℝ B ⟩
    q *ℝ (h +ℝ e)
      ≤ℝ⟨ C ⟩
    (h +ℝ e) *ℝ (h +ℝ e)
      ≤ℝ⟨ ≈⇒≤ℝ D ⟩
    ((h +ℝ e) *ℝ h) +ℝ ((h +ℝ e) *ℝ e)
      ≤ℝ⟨ ≈⇒≤ℝ E ⟩
    ((h *ℝ h) +ℝ (e *ℝ h)) +ℝ ((h *ℝ e) +ℝ (e *ℝ e))
      ≤ℝ⟨ ≈⇒≤ℝ G ⟩
    (h *ℝ h) +ℝ ((e *ℝ h) +ℝ ((h *ℝ e) +ℝ (e *ℝ e)))
      ≤ℝ⟨ F2 ⟩
    (h *ℝ h) +ℝ (e +ℝ (e +ℝ e))
      ≤ℝ∎

------------------------------------------------------------------------
-- The upper side at a real increment, through a rational majorant
--
-- 实数增量上的上侧：经有理上界

-- Monotonicity in the point lifts the rational bound from a point above
-- the increment down to the increment itself
-- The gap between the two points is not settled here; folding it into a
-- tolerance proportional to the increment is the job of the budget
--
-- 关于取点的单调性把有理界从增量上方的一点搬回增量本身
-- 两点之间的差距不在此处结算；把它并入与增量成正比的容差是预算那一步的事
expℝ-le-of-rat-above : (h : RealI) (0≤h : 0ℝ ≤ℝ h)
                     (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                     (h≤q : h ≤ℝ embedℚ q)
                     → expℝ h 0≤h ≤ℝ embedℚ (1ℚ + q + (q * q) * 2ℚ)
expℝ-le-of-rat-above h 0≤h q 0≤q q≤1 h≤q =
  beginℝ≤
    expℝ h 0≤h                    ≤ℝ⟨ expℝ-mono h (embedℚ q) 0≤h
                                              (embed-nonNeg q 0≤q) h≤q ⟩
    expℝ (embedℚ q) (embed-nonNeg q 0≤q)
      ≤ℝ⟨ proj₂ (expℝ-squeeze-rat q 0≤q q≤1) ⟩
    embedℚ (1ℚ + q + (q * q) * 2ℚ)  ≤ℝ∎

------------------------------------------------------------------------
-- The budget: folding the rational bound into the slack
--
-- 预算：把有理界折进余量

-- The rational majorant is the linear prediction at the rational point
-- plus twice its square, so it unfolds into real arithmetic on that
-- point
--
-- 有理上界由该点的线性预测与其平方的两倍组成，故可展开成该点上的实数算术
embedℚ-near-bound :
  (q : ℚ)
  → embedℚ (1ℚ + q + (q * q) * 2ℚ)
    ≈ℝ (1ℝ +ℝ embedℚ q) +ℝ ((embedℚ q *ℝ embedℚ q) *ℝ embedℚ 2ℚ)
embedℚ-near-bound q =
  beginℝ
    embedℚ (1ℚ + q + (q * q) * 2ℚ)
      ≈ℝ⟨ embedℚ-+ (1ℚ + q) ((q * q) * 2ℚ) ⟩
    embedℚ (1ℚ + q) +ℝ embedℚ ((q * q) * 2ℚ)
      ≈ℝ⟨ +ℝ-cong (embedℚ-+ 1ℚ q) ≈ℝ-refl ⟩
    (1ℝ +ℝ embedℚ q) +ℝ embedℚ ((q * q) * 2ℚ)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (embedℚ-* (q * q) 2ℚ) ⟩
    (1ℝ +ℝ embedℚ q) +ℝ ((embedℚ (q * q)) *ℝ embedℚ 2ℚ)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (*ℝ-cong (embedℚ-* q q) ≈ℝ-refl) ⟩
    (1ℝ +ℝ embedℚ q) +ℝ ((embedℚ q *ℝ embedℚ q) *ℝ embedℚ 2ℚ)
      ∎ℝ

-- A point no larger than the increment plus the offset has its square
-- within three offsets of the square of the increment, and the same
-- holds after doubling and adding the linear prediction
-- Both points stay below one, so that the two cross terms and the
-- offset square are each charged to a single offset
--
-- 不超过增量加偏移的点，其平方与增量平方之差在三个偏移之内，加倍并
-- 加上线性预测后亦然
-- 两点都不超过一，故两个交叉项与偏移平方各记作一个偏移
slack-bound :
  (Q h e : RealI) (0≤Q : 0ℝ ≤ℝ Q) (Q≤ : Q ≤ℝ h +ℝ e)
  (0≤h : 0ℝ ≤ℝ h) (0≤e : 0ℝ ≤ℝ e)
  (h≤1 : h ≤ℝ 1ℝ) (e≤1 : e ≤ℝ 1ℝ)
  → (1ℝ +ℝ Q) +ℝ ((Q *ℝ Q) *ℝ embedℚ 2ℚ)
    ≤ℝ ((1ℝ +ℝ h) +ℝ e)
       +ℝ ( ((h *ℝ h) *ℝ embedℚ 2ℚ)
          +ℝ ((e +ℝ (e +ℝ e)) *ℝ embedℚ 2ℚ) )
slack-bound Q h e 0≤Q Q≤ 0≤h 0≤e h≤1 e≤1 =
  let
    E : RealI
    E = embedℚ 2ℚ

    0≤E : 0ℝ ≤ℝ E
    0≤E = embed-nonNeg 2ℚ 0≤2ℚ

    P : RealI
    P = (Q *ℝ Q) *ℝ E

    X : RealI
    X = e +ℝ (e +ℝ e)

    A : (1ℝ +ℝ Q) ≤ℝ (1ℝ +ℝ h) +ℝ e
    A =
      beginℝ≤
        1ℝ +ℝ Q         ≤ℝ⟨ ≤ℝ-+-monoˡ {x = Q} {y = h +ℝ e} {z = 1ℝ} Q≤ ⟩
        1ℝ +ℝ (h +ℝ e)  ≤ℝ⟨ ≈⇒≤ℝ (≈ℝ-sym (+ℝ-assoc 1ℝ h e)) ⟩
        (1ℝ +ℝ h) +ℝ e  ≤ℝ∎

    S : Q *ℝ Q ≤ℝ (h *ℝ h) +ℝ X
    S = slack-square h e Q 0≤h 0≤e 0≤Q h≤1 e≤1 Q≤

    B1 : P ≤ℝ ((h *ℝ h) +ℝ X) *ℝ E
    B1 = *ℝ-≤-mono (Q *ℝ Q) ((h *ℝ h) +ℝ X) E S 0≤E

    B2 : ((h *ℝ h) +ℝ X) *ℝ E ≤ℝ ((h *ℝ h) *ℝ E) +ℝ (X *ℝ E)
    B2 = ≈⇒≤ℝ (*ℝ-distribʳ-+ E (h *ℝ h) X)

    B : P ≤ℝ ((h *ℝ h) *ℝ E) +ℝ (X *ℝ E)
    B =
      beginℝ≤
        P                        ≤ℝ⟨ B1 ⟩
        ((h *ℝ h) +ℝ X) *ℝ E     ≤ℝ⟨ B2 ⟩
        ((h *ℝ h) *ℝ E) +ℝ (X *ℝ E)  ≤ℝ∎
  in
  beginℝ≤
    (1ℝ +ℝ Q) +ℝ P
      ≤ℝ⟨ ≤ℝ-+-mono {x = 1ℝ +ℝ Q} {y = (1ℝ +ℝ h) +ℝ e} {z = P} A ⟩
    ((1ℝ +ℝ h) +ℝ e) +ℝ P
      ≤ℝ⟨ ≤ℝ-+-monoˡ {x = P} {y = ((h *ℝ h) *ℝ E) +ℝ (X *ℝ E)}
                     {z = (1ℝ +ℝ h) +ℝ e} B ⟩
    ((1ℝ +ℝ h) +ℝ e) +ℝ (((h *ℝ h) *ℝ E) +ℝ (X *ℝ E))
      ≤ℝ∎
