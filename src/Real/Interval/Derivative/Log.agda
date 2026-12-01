------------------------------------------------------------------------
-- The derivative of the logarithm
--
-- 对数的导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Log where

open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Rational using (1ℚ)
import Data.Rational.Properties as ℚP

open import Real using (ε; 0<ε)
open import Real.Archimedean using (ε-≤-1)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-comm; +ℝ-assoc; +ℝ-identityˡ; +ℝ-identityʳ; negℝ-0ℝ)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Precision using (E0; E1; halve-two; k1)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Elementary.LogNear using
  (log-one-plus-squeeze; one-plus-real; one-plus-real-pos)
open import Real.Interval.Elementary.LogShift using
  (log-shift-diff; shift-pos; one-plus-lt)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Infimum using (≤ℝ-neg)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-cong; log-total-one)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-identityˡ; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using
  (*ℝ-nonNeg; *ℝ-≤-mono; +ℝ-cong; ≈-neg; ≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (<⇒≤ℝ; ≤ℝ-refl; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; <-≤ℝ-trans; ≈⇒≤ℝ)
open import Real.Interval.OrderLaws using (<-+mono; ≈-<-resp)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.RecipOrder using (recipℝ-lt-one-of)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≈ℝ⟨_⟩≤_; _≤ℝ⟨_⟩_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)

------------------------------------------------------------------------
-- The arithmetic of the tolerance
--
-- 容差的算术

-- The reciprocal of a real above one is below one, in the non-strict form
-- needed by the multiplication bound.
--
-- 大于一的实数的倒数小于一，取乘法界所需的非严格形式。
recip-below-one :
  (x : RealI) (0<x : 0ℝ <ℝ x) (1<x : 1ℝ <ℝ x) → recipℝ x 0<x ≤ℝ 1ℝ
recip-below-one x 0<x 1<x = <⇒≤ℝ (recipℝ-lt-one-of x 0<x 1<x)

-- Multiplying the increment by the reciprocal keeps it below the increment.
--
-- 增量乘以倒数后仍不超过增量。
shift-below :
  (h r : RealI) (0≤h : 0ℝ ≤ℝ h) (0≤r : 0ℝ ≤ℝ r) (r≤1 : r ≤ℝ 1ℝ) →
  h *ℝ r ≤ℝ h
shift-below h r 0≤h 0≤r r≤1 = beginℝ≤
    h *ℝ r   ≈ℝ⟨ *ℝ-comm h r ⟩≤
    r *ℝ h   ≤ℝ⟨ *ℝ-≤-mono r 1ℝ h r≤1 0≤h ⟩
    1ℝ *ℝ h  ≈ℝ⟨ *ℝ-identityˡ h ⟩≤
    h        ≤ℝ∎

-- Squaring preserves the order on non-negative points.
--
-- 平方在非负点上保序。
sq-mono :
  (a b : RealI) (0≤a : 0ℝ ≤ℝ a) (a≤b : a ≤ℝ b) → a *ℝ a ≤ℝ b *ℝ b
sq-mono a b 0≤a a≤b = beginℝ≤
    a *ℝ a  ≤ℝ⟨ *ℝ-≤-mono a b a a≤b 0≤a ⟩
    b *ℝ a  ≈ℝ⟨ *ℝ-comm b a ⟩≤
    a *ℝ b  ≤ℝ⟨ *ℝ-≤-mono a b b a≤b (≤ℝ-trans 0≤a a≤b) ⟩
    b *ℝ b  ≤ℝ∎

-- The increment's doubled square is the square of the doubled increment.
--
-- 增量平方的两倍即倍增量的平方。
sq-two :
  (h : RealI) → (h *ℝ h) +ℝ (h *ℝ h) ≈ℝ (h +ℝ h) *ℝ h
sq-two h = ≈ℝ-sym (*ℝ-distribʳ-+ h h h)

-- The doubled increment stays within the current precision: the radius is
-- one rung down, so the two halves at that rung add up to this rung's
-- tolerance.
--
-- 倍增量仍在当前精度之内：半径在下一档，故该档的两半相加即本档的容差。
double-increment :
  (k : ℕ) (h : RealI) (h<d : h <ℝ E1 k) → h +ℝ h ≤ℝ E0 k
double-increment k h h<d = beginℝ≤
    h +ℝ h
      ≤ℝ⟨ <⇒≤ℝ (≈-<-respʳ (+ℝ-comm (E1 k) h) (<-+mono h (E1 k) h h<d)) ⟩
    h +ℝ (E1 k)
      ≤ℝ⟨ <⇒≤ℝ (<-+mono h (E1 k) (E1 k) h<d) ⟩
    (E1 k) +ℝ (E1 k)
      ≈ℝ⟨ halve-two k ⟩≤
    E0 k
      ≤ℝ∎

-- Twice the square of the relative increment, charged to this precision at
-- the increment.
--
-- 相对增量平方的两倍，按增量记入本精度。
square-cost :
  (k : ℕ) (h u : RealI) (0<h : 0ℝ <ℝ h) (h<d : h <ℝ E1 k)
  (uu≤ : u *ℝ u ≤ℝ h *ℝ h) →
  (u *ℝ u) +ℝ (u *ℝ u) ≤ℝ E0 k *ℝ h
square-cost k h u 0<h h<d uu≤ = beginℝ≤
    (u *ℝ u) +ℝ (u *ℝ u)
      ≤ℝ⟨ ≤ℝ-+-mono {x = u *ℝ u} {y = h *ℝ h} {z = u *ℝ u} uu≤ ⟩
    (h *ℝ h) +ℝ (u *ℝ u)
      ≤ℝ⟨ ≤ℝ-+-monoˡ {x = u *ℝ u} {y = h *ℝ h} {z = h *ℝ h} uu≤ ⟩
    (h *ℝ h) +ℝ (h *ℝ h)
      ≈ℝ⟨ sq-two h ⟩≤
    (h +ℝ h) *ℝ h
      ≤ℝ⟨ *ℝ-≤-mono (h +ℝ h) (E0 k) h (double-increment k h h<d) (<⇒≤ℝ 0<h) ⟩
    E0 k *ℝ h
      ≤ℝ∎

-- An increment below the next rung's tolerance is below one.
--
-- 低于下一档容差的增量小于一。
increment-le-one :
  (k : ℕ) (h : RealI) (h<d : h <ℝ E1 k) → h ≤ℝ 1ℝ
increment-le-one k h h<d =
  <⇒≤ℝ (<-≤ℝ-trans h<d (embedℚ-≤ (ε (k1 k)) 1ℚ (ε-≤-1 (k1 k))))

-- The relative increment at a positive argument is below one.
--
-- 正自变量处的相对增量小于一。
relative-le-one :
  (k : ℕ) (x h : RealI) (0<x : 0ℝ <ℝ x) (1<x : 1ℝ <ℝ x)
  (0<h : 0ℝ <ℝ h) (h<d : h <ℝ E1 k) →
  h *ℝ recipℝ x 0<x ≤ℝ 1ℝ
relative-le-one k x h 0<x 1<x 0<h h<d = beginℝ≤
    h *ℝ recipℝ x 0<x
      ≤ℝ⟨ shift-below h (recipℝ x 0<x) (<⇒≤ℝ 0<h)
             (<⇒≤ℝ (recipℝ-pos x 0<x)) (recip-below-one x 0<x 1<x) ⟩
    h
      ≤ℝ⟨ increment-le-one k h h<d ⟩
    1ℝ
      ≤ℝ∎

------------------------------------------------------------------------
-- The logarithm shifted by one
--
-- 平移一后的对数

-- The reciprocal of the shifted argument; the positivity it needs is a
-- parameter, so that every point of the chain names the same witness.
--
-- 平移后自变量的倒数；所需的正是以参数形式给出，使链上每处指名同一个见证。
shift-recip : (x : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x)) → RealI
shift-recip x q = recipℝ (1ℝ +ℝ x) q

-- The increment measured against the shifted argument.
--
-- 以平移后的自变量为尺度的增量。
shift-relative : (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x)) → RealI
shift-relative x h q = h *ℝ shift-recip x q

-- The relative increment is positive.
--
-- 相对增量为正。
shift-relative-pos :
  (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x)) (0<h : 0ℝ <ℝ h) →
  0ℝ <ℝ shift-relative x h q
shift-relative-pos x h q 0<h = shift-pos (1ℝ +ℝ x) h q 0<h

-- The relative increment is the reciprocal times the increment.
--
-- 相对增量是倒数与增量之积。
shift-relative-eq :
  (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x)) →
  shift-relative x h q ≈ℝ shift-recip x q *ℝ h
shift-relative-eq x h q = ≈ℝ-sym (*ℝ-comm (shift-recip x q) h)

-- The relative increment stays below one.
--
-- 相对增量小于一。
shift-relative-le-one :
  (k : ℕ) (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x))
  (1<x₁ : 1ℝ <ℝ (1ℝ +ℝ x)) (0<h : 0ℝ <ℝ h) (h<d : h <ℝ E1 k) →
  shift-relative x h q ≤ℝ 1ℝ
shift-relative-le-one k x h q 1<x₁ 0<h h<d =
  relative-le-one k (1ℝ +ℝ x) h q 1<x₁ 0<h h<d

-- The relative increment stays below the increment.
--
-- 相对增量不超过增量。
shift-relative-le-h :
  (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x))
  (1<x₁ : 1ℝ <ℝ (1ℝ +ℝ x)) (0<h : 0ℝ <ℝ h) →
  shift-relative x h q ≤ℝ h
shift-relative-le-h x h q 1<x₁ 0<h =
  shift-below h (shift-recip x q) (<⇒≤ℝ 0<h)
    (<⇒≤ℝ (recipℝ-pos (1ℝ +ℝ x) q))
    (recip-below-one (1ℝ +ℝ x) q 1<x₁)

------------------------------------------------------------------------
-- Congruences for the residual
--
-- 残差的同余

-- Addition of one and of the increment associate.
--
-- 加一与加增量相结合。
shift-point : (x h : RealI) → ((1ℝ +ℝ x) +ℝ h) ≈ℝ (1ℝ +ℝ (x +ℝ h))
shift-point x h = +ℝ-assoc 1ℝ x h

-- The shifted argument plus the increment is positive.
--
-- 平移后的自变量加增量后为正。
shift-point-pos :
  (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x)) (0<h : 0ℝ <ℝ h) →
  0ℝ <ℝ ((1ℝ +ℝ x) +ℝ h)
shift-point-pos x h q 0<h =
  <-trans 0<h
    (≈-<-resp (+ℝ-identityˡ h)
      (<-+mono 0ℝ (1ℝ +ℝ x) h q))

-- The shifted logarithm agrees with the logarithm at the associated
-- argument; both membership proofs are parameters.
--
-- 平移对数与结合后的自变量处的对数一致；两处的成员证明皆为参数。
log-at-shift :
  (x h : RealI) (p : 0ℝ <ℝ ((1ℝ +ℝ x) +ℝ h))
  (s : 0ℝ <ℝ (1ℝ +ℝ (x +ℝ h))) →
  logℝ-total (1ℝ +ℝ (x +ℝ h)) s ≈ℝ logℝ-total ((1ℝ +ℝ x) +ℝ h) p
log-at-shift x h p s =
  ≈ℝ-sym (log-total-cong ((1ℝ +ℝ x) +ℝ h) (1ℝ +ℝ (x +ℝ h)) p s (shift-point x h))

-- The increment's difference of logarithms, read at the associated argument.
--
-- 增量处的对数差，在结合后的自变量上读出。
log-diff-shift :
  (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x))
  (p : 0ℝ <ℝ ((1ℝ +ℝ x) +ℝ h))
  (s : 0ℝ <ℝ (1ℝ +ℝ (x +ℝ h))) →
  (logℝ-total (1ℝ +ℝ (x +ℝ h)) s -ℝ logℝ-total (1ℝ +ℝ x) q)
    ≈ℝ (logℝ-total ((1ℝ +ℝ x) +ℝ h) p -ℝ logℝ-total (1ℝ +ℝ x) q)
log-diff-shift x h q p s =
  +ℝ-cong (log-at-shift x h p s) ≈ℝ-refl

-- The same difference collapses onto the logarithm of one plus the relative
-- increment.
--
-- 同一差值收拢为一加相对增量之对数。
log-pair-eq :
  (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x))
  (1<x₁ : 1ℝ <ℝ (1ℝ +ℝ x)) (0<h : 0ℝ <ℝ h)
  (p : 0ℝ <ℝ ((1ℝ +ℝ x) +ℝ h))
  (q₂ : 0ℝ <ℝ (1ℝ +ℝ (h *ℝ recipℝ (1ℝ +ℝ x) q))) →
  (logℝ-total ((1ℝ +ℝ x) +ℝ h) p -ℝ logℝ-total (1ℝ +ℝ x) q)
    ≈ℝ logℝ-total (1ℝ +ℝ (h *ℝ recipℝ (1ℝ +ℝ x) q)) q₂
log-pair-eq x h q 1<x₁ 0<h p q₂ =
  log-shift-diff (1ℝ +ℝ x) h q 1<x₁ 0<h p q₂

-- The logarithm's difference equals the logarithm of one plus the relative
-- increment.
--
-- 对数差等于一加相对增量之对数。
log-diff-eq :
  (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x))
  (1<x₁ : 1ℝ <ℝ (1ℝ +ℝ x)) (0<h : 0ℝ <ℝ h)
  (p : 0ℝ <ℝ ((1ℝ +ℝ x) +ℝ h))
  (s : 0ℝ <ℝ (1ℝ +ℝ (x +ℝ h)))
  (q₂ : 0ℝ <ℝ (1ℝ +ℝ (h *ℝ recipℝ (1ℝ +ℝ x) q))) →
  (logℝ-total (1ℝ +ℝ (x +ℝ h)) s -ℝ logℝ-total (1ℝ +ℝ x) q)
    ≈ℝ logℝ-total (1ℝ +ℝ (h *ℝ recipℝ (1ℝ +ℝ x) q)) q₂
log-diff-eq x h q 1<x₁ 0<h p s q₂ =
  ≈ℝ-trans (log-diff-shift x h q p s)
    (log-pair-eq x h q 1<x₁ 0<h p q₂)

-- The residual equals the logarithm of one plus the relative increment
-- minus that increment.
--
-- 残差等于一加相对增量之对数减去该增量。
residual-eq :
  (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x))
  (1<x₁ : 1ℝ <ℝ (1ℝ +ℝ x)) (0<h : 0ℝ <ℝ h)
  (p : 0ℝ <ℝ ((1ℝ +ℝ x) +ℝ h))
  (s : 0ℝ <ℝ (1ℝ +ℝ (x +ℝ h)))
  (q₂ : 0ℝ <ℝ (1ℝ +ℝ (h *ℝ recipℝ (1ℝ +ℝ x) q))) →
  ((logℝ-total (1ℝ +ℝ (x +ℝ h)) s -ℝ logℝ-total (1ℝ +ℝ x) q)
   -ℝ (shift-recip x q *ℝ h))
    ≈ℝ (logℝ-total (1ℝ +ℝ (h *ℝ recipℝ (1ℝ +ℝ x) q)) q₂
        -ℝ shift-relative x h q)
residual-eq x h q 1<x₁ 0<h p s q₂ =
  +ℝ-cong (log-diff-eq x h q 1<x₁ 0<h p s q₂)
    (≈-neg (≈ℝ-sym (shift-relative-eq x h q)))

------------------------------------------------------------------------
-- The two sides of the estimate
--
-- 估计的上下两侧

-- The upper side of the squeeze on the relative increment.
--
-- 相对增量上的挤压上侧。
squeeze-upper :
  (u : RealI) (0≤u : 0ℝ ≤ℝ u) (u≤1 : u ≤ℝ 1ℝ) →
  (logℝ-total (one-plus-real u) (one-plus-real-pos u 0≤u) -ℝ u) ≤ℝ 0ℝ
squeeze-upper u 0≤u u≤1 = proj₁ (log-one-plus-squeeze u 0≤u u≤1)

-- The lower side of the squeeze on the relative increment.
--
-- 相对增量上的挤压下侧。
squeeze-lower :
  (u : RealI) (0≤u : 0ℝ ≤ℝ u) (u≤1 : u ≤ℝ 1ℝ) →
  0ℝ -ℝ ((u *ℝ u) +ℝ (u *ℝ u))
    ≤ℝ (logℝ-total (one-plus-real u) (one-plus-real-pos u 0≤u) -ℝ u)
squeeze-lower u 0≤u u≤1 = proj₂ (log-one-plus-squeeze u 0≤u u≤1)

-- The logarithm at one plus the relative increment, in the shape the squeeze
-- states it; the logarithm produced by the shift law carries a different
-- membership proof, so the two are bridged by congruence rather than by
-- unfolding the cut.
--
-- 一加相对增量处的对数，按挤压所用的形态陈述；平移律产生的对数携带另一个
-- 成员证明，故二者用同余搭桥，而不展开割。
squeeze-shape :
  (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x))
  (q₂ : 0ℝ <ℝ (1ℝ +ℝ (h *ℝ recipℝ (1ℝ +ℝ x) q)))
  (0≤u : 0ℝ ≤ℝ shift-relative x h q) →
  logℝ-total (1ℝ +ℝ (h *ℝ recipℝ (1ℝ +ℝ x) q)) q₂
    ≈ℝ logℝ-total (one-plus-real (shift-relative x h q))
         (one-plus-real-pos (shift-relative x h q) 0≤u)
squeeze-shape x h q q₂ 0≤u =
  log-total-cong (1ℝ +ℝ (h *ℝ recipℝ (1ℝ +ℝ x) q))
    (one-plus-real (shift-relative x h q)) q₂
    (one-plus-real-pos (shift-relative x h q) 0≤u) ≈ℝ-refl

-- The residual is below the tolerance charged to the increment.
--
-- 残差低于按增量记入的容差。
residual-upper :
  (k : ℕ) (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x))
  (1<x₁ : 1ℝ <ℝ (1ℝ +ℝ x)) (0<h : 0ℝ <ℝ h) (h<d : h <ℝ E1 k)
  (p : 0ℝ <ℝ ((1ℝ +ℝ x) +ℝ h))
  (s : 0ℝ <ℝ (1ℝ +ℝ (x +ℝ h)))
  (0≤u : 0ℝ ≤ℝ shift-relative x h q) →
  ((logℝ-total (1ℝ +ℝ (x +ℝ h)) s -ℝ logℝ-total (1ℝ +ℝ x) q)
   -ℝ (shift-recip x q *ℝ h))
    ≤ℝ E0 k *ℝ h
residual-upper k x h q 1<x₁ 0<h h<d p s 0≤u = beginℝ≤
    ((logℝ-total (1ℝ +ℝ (x +ℝ h)) s -ℝ logℝ-total (1ℝ +ℝ x) q)
     -ℝ (shift-recip x q *ℝ h))
      ≈ℝ⟨ residual-eq x h q 1<x₁ 0<h p s
             (one-plus-real-pos (shift-relative x h q) 0≤u) ⟩≤
    (logℝ-total (1ℝ +ℝ (h *ℝ recipℝ (1ℝ +ℝ x) q))
       (one-plus-real-pos (shift-relative x h q) 0≤u)
     -ℝ shift-relative x h q)
      ≈ℝ⟨ +ℝ-cong (squeeze-shape x h q
             (one-plus-real-pos (shift-relative x h q) 0≤u) 0≤u)
             ≈ℝ-refl ⟩≤
    (logℝ-total (one-plus-real (shift-relative x h q))
       (one-plus-real-pos (shift-relative x h q) 0≤u)
     -ℝ shift-relative x h q)
      ≤ℝ⟨ squeeze-upper (shift-relative x h q) 0≤u
             (shift-relative-le-one k x h q 1<x₁ 0<h h<d) ⟩
    0ℝ
      ≤ℝ⟨ *ℝ-nonNeg (E0 k) h (embed-nonNeg (ε k) (ℚP.<⇒≤ (0<ε k))) (<⇒≤ℝ 0<h) ⟩
    E0 k *ℝ h
      ≤ℝ∎

-- The negated tolerance charged to the increment is below the residual.
--
-- 按增量记入的容差取负后低于残差。
residual-lower :
  (k : ℕ) (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x))
  (1<x₁ : 1ℝ <ℝ (1ℝ +ℝ x)) (0<h : 0ℝ <ℝ h) (h<d : h <ℝ E1 k)
  (p : 0ℝ <ℝ ((1ℝ +ℝ x) +ℝ h))
  (s : 0ℝ <ℝ (1ℝ +ℝ (x +ℝ h)))
  (0≤u : 0ℝ ≤ℝ shift-relative x h q) →
  (0ℝ -ℝ (E0 k *ℝ h))
    ≤ℝ ((logℝ-total (1ℝ +ℝ (x +ℝ h)) s -ℝ logℝ-total (1ℝ +ℝ x) q)
        -ℝ (shift-recip x q *ℝ h))
residual-lower k x h q 1<x₁ 0<h h<d p s 0≤u = beginℝ≤
    0ℝ -ℝ (E0 k *ℝ h)
      ≈ℝ⟨ +ℝ-identityˡ (negℝ (E0 k *ℝ h)) ⟩≤
    negℝ (E0 k *ℝ h)
      ≤ℝ⟨ ≤ℝ-neg (square-cost k h (shift-relative x h q) 0<h h<d
             (sq-mono (shift-relative x h q) h 0≤u
               (shift-relative-le-h x h q 1<x₁ 0<h))) ⟩
    negℝ ((shift-relative x h q *ℝ shift-relative x h q)
          +ℝ (shift-relative x h q *ℝ shift-relative x h q))
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-identityˡ
             (negℝ ((shift-relative x h q *ℝ shift-relative x h q)
                    +ℝ (shift-relative x h q *ℝ shift-relative x h q)))) ⟩≤
    0ℝ -ℝ ((shift-relative x h q *ℝ shift-relative x h q)
           +ℝ (shift-relative x h q *ℝ shift-relative x h q))
      ≤ℝ⟨ squeeze-lower (shift-relative x h q) 0≤u
             (shift-relative-le-one k x h q 1<x₁ 0<h h<d) ⟩
    (logℝ-total (one-plus-real (shift-relative x h q))
       (one-plus-real-pos (shift-relative x h q) 0≤u)
     -ℝ shift-relative x h q)
      ≈ℝ⟨ +ℝ-cong (≈ℝ-sym (squeeze-shape x h q
             (one-plus-real-pos (shift-relative x h q) 0≤u) 0≤u))
             ≈ℝ-refl ⟩≤
    (logℝ-total (1ℝ +ℝ (h *ℝ recipℝ (1ℝ +ℝ x) q))
       (one-plus-real-pos (shift-relative x h q) 0≤u)
     -ℝ shift-relative x h q)
      ≈ℝ⟨ ≈ℝ-sym (residual-eq x h q 1<x₁ 0<h p s
             (one-plus-real-pos (shift-relative x h q) 0≤u)) ⟩≤
    ((logℝ-total (1ℝ +ℝ (x +ℝ h)) s -ℝ logℝ-total (1ℝ +ℝ x) q)
     -ℝ (shift-recip x q *ℝ h))
      ≤ℝ∎

------------------------------------------------------------------------
-- The derivative certificate
--
-- 导数证书

-- The upper side of the certificate at one precision rung.
--
-- 某一精度档上证书的上侧。
log-shift-upper :
  (k : ℕ) (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x))
  (1<x₁ : 1ℝ <ℝ (1ℝ +ℝ x)) (0<h : 0ℝ <ℝ h) (h<d : h <ℝ E1 k)
  (p : 0ℝ <ℝ ((1ℝ +ℝ x) +ℝ h))
  (s : 0ℝ <ℝ (1ℝ +ℝ (x +ℝ h))) →
  ((logℝ-total (1ℝ +ℝ (x +ℝ h)) s -ℝ logℝ-total (1ℝ +ℝ x) q)
   -ℝ (shift-recip x q *ℝ h))
    ≤ℝ E0 k *ℝ h
log-shift-upper k x h q 1<x₁ 0<h h<d p s =
  residual-upper k x h q 1<x₁ 0<h h<d p s
    (<⇒≤ℝ (shift-relative-pos x h q 0<h))

-- The lower side of the certificate at one precision rung.
--
-- 某一精度档上证书的下侧。
log-shift-lower :
  (k : ℕ) (x h : RealI) (q : 0ℝ <ℝ (1ℝ +ℝ x))
  (1<x₁ : 1ℝ <ℝ (1ℝ +ℝ x)) (0<h : 0ℝ <ℝ h) (h<d : h <ℝ E1 k)
  (p : 0ℝ <ℝ ((1ℝ +ℝ x) +ℝ h))
  (s : 0ℝ <ℝ (1ℝ +ℝ (x +ℝ h))) →
  (0ℝ -ℝ (E0 k *ℝ h))
    ≤ℝ ((logℝ-total (1ℝ +ℝ (x +ℝ h)) s -ℝ logℝ-total (1ℝ +ℝ x) q)
        -ℝ (shift-recip x q *ℝ h))
log-shift-lower k x h q 1<x₁ 0<h h<d p s =
  residual-lower k x h q 1<x₁ 0<h h<d p s
    (<⇒≤ℝ (shift-relative-pos x h q 0<h))

-- The derivative of the shifted logarithm is the reciprocal of the shifted
-- argument, certified at every precision rung; the membership witness of the
-- shifted argument is built once and named identically at every site.
--
-- 平移对数的导数是平移自变量的倒数，按每一档精度给出证书；平移后自变量的
-- 成员见证只构造一次，并在每一处以同一字面出现。
log-shift-deriv :
  (x : RealI) (0<x : 0ℝ <ℝ x) →
  DerivAtʳ-dom (λ y p → logℝ-total (1ℝ +ℝ y) (one-plus-real-pos y p))
    x (<⇒≤ℝ 0<x)
    (shift-recip x (one-plus-real-pos x (<⇒≤ℝ 0<x)))
log-shift-deriv x 0<x k =
  ε (k1 k) , 0<ε (k1 k) ,
  (λ h 0<h h<d 0≤x+h →
    log-shift-upper k x h (one-plus-real-pos x (<⇒≤ℝ 0<x))
      (one-plus-lt x 0<x) 0<h h<d
      (shift-point-pos x h (one-plus-real-pos x (<⇒≤ℝ 0<x)) 0<h)
      (one-plus-real-pos (x +ℝ h) 0≤x+h)
    , log-shift-lower k x h (one-plus-real-pos x (<⇒≤ℝ 0<x))
        (one-plus-lt x 0<x) 0<h h<d
        (shift-point-pos x h (one-plus-real-pos x (<⇒≤ℝ 0<x)) 0<h)
        (one-plus-real-pos (x +ℝ h) 0≤x+h))
------------------------------------------------------------------------
-- The certificate at the vanishing argument
--
-- 零点处的证书

-- The logarithm at one, in the shape produced by the shifted argument; the
-- membership witness is a parameter, so that the value is named once on the
-- chain.
--
-- 一处的对数，取平移自变量所生成的形态；成员见证以参数给出，使该值在链上
-- 只被命名一次。
log-one-shape :
  (0≤0 : 0ℝ ≤ℝ 0ℝ) →
  logℝ-total (one-plus-real 0ℝ) (one-plus-real-pos 0ℝ 0≤0) ≈ℝ 0ℝ
log-one-shape 0≤0 =
  ≈ℝ-trans
    (log-total-cong (one-plus-real 0ℝ) 1ℝ
      (one-plus-real-pos 0ℝ 0≤0) 0ℝ<ℝ1ℝ (+ℝ-identityʳ 1ℝ))
    log-total-one

-- Dropping a subtracted zero: the zero constant vanishes from the sum.
--
-- 去掉减去的零：零常数从和中消失。
zero-drop :
  (w z : RealI) → ((w +ℝ negℝ 0ℝ) +ℝ z) ≈ℝ (w +ℝ z)
zero-drop w z =
  ≈ℝ-trans
    (+ℝ-cong (+ℝ-cong ≈ℝ-refl negℝ-0ℝ) ≈ℝ-refl)
    (≈ℝ-trans (+ℝ-assoc w 0ℝ z) (+ℝ-cong ≈ℝ-refl (+ℝ-identityˡ z)))

-- Dropping the zero constant from the logarithm at zero plus the increment.
--
-- 从零加增量处的对数上去掉零常数。
residual-zero-drop :
  (h : RealI) (0≤0h : 0ℝ ≤ℝ (0ℝ +ℝ h)) →
  ((logℝ-total (one-plus-real (0ℝ +ℝ h)) (one-plus-real-pos (0ℝ +ℝ h) 0≤0h)
    +ℝ negℝ 0ℝ)
   +ℝ negℝ (0ℝ +ℝ h))
    ≈ℝ (logℝ-total (one-plus-real (0ℝ +ℝ h)) (one-plus-real-pos (0ℝ +ℝ h) 0≤0h)
        +ℝ negℝ (0ℝ +ℝ h))
residual-zero-drop h 0≤0h =
  zero-drop
    (logℝ-total (one-plus-real (0ℝ +ℝ h)) (one-plus-real-pos (0ℝ +ℝ h) 0≤0h))
    (negℝ (0ℝ +ℝ h))

-- The increment times one is the zero plus the increment.
--
-- 增量乘一即零加该增量。
one-times-zero-plus :
  (h : RealI) → 1ℝ *ℝ h ≈ℝ (0ℝ +ℝ h)
one-times-zero-plus h = ≈ℝ-trans (*ℝ-identityˡ h) (≈ℝ-sym (+ℝ-identityˡ h))

-- The residual at the vanishing argument, in the shape the squeeze states it.
--
-- 零点处的残差，按挤压所用的形态陈述。
residual-zero-eq :
  (h : RealI) (0≤0 : 0ℝ ≤ℝ 0ℝ) (0≤0h : 0ℝ ≤ℝ (0ℝ +ℝ h)) →
  ((logℝ-total (one-plus-real (0ℝ +ℝ h)) (one-plus-real-pos (0ℝ +ℝ h) 0≤0h)
    -ℝ logℝ-total (one-plus-real 0ℝ) (one-plus-real-pos 0ℝ 0≤0))
   -ℝ (1ℝ *ℝ h))
    ≈ℝ (logℝ-total (one-plus-real (0ℝ +ℝ h)) (one-plus-real-pos (0ℝ +ℝ h) 0≤0h)
        -ℝ (0ℝ +ℝ h))
residual-zero-eq h 0≤0 0≤0h =
  ≈ℝ-trans
    (+ℝ-cong
      (+ℝ-cong ≈ℝ-refl (≈-neg (log-one-shape 0≤0)))
      (≈-neg (one-times-zero-plus h)))
    (residual-zero-drop h 0≤0h)

-- The zero plus the increment stays below one.
--
-- 零加增量仍低于一。
zero-plus-le-one :
  (k : ℕ) (h : RealI) (h<d : h <ℝ E1 k) → (0ℝ +ℝ h) ≤ℝ 1ℝ
zero-plus-le-one k h h<d =
  ≤ℝ-trans (≈⇒≤ℝ (+ℝ-identityˡ h)) (increment-le-one k h h<d)

-- The square at zero plus the increment stays below the square at the
-- increment.
--
-- 零加增量处的平方不超过增量处的平方。
zero-sq-le :
  (h : RealI) (0≤0h : 0ℝ ≤ℝ (0ℝ +ℝ h)) →
  (0ℝ +ℝ h) *ℝ (0ℝ +ℝ h) ≤ℝ h *ℝ h
zero-sq-le h 0≤0h = sq-mono (0ℝ +ℝ h) h 0≤0h (≈⇒≤ℝ (+ℝ-identityˡ h))

-- The upper side of the estimate at the vanishing argument.
--
-- 零点处估计的上侧。
residual-zero-upper :
  (k : ℕ) (h : RealI) (0≤0 : 0ℝ ≤ℝ 0ℝ) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ E1 k) (0≤0h : 0ℝ ≤ℝ (0ℝ +ℝ h)) →
  ((logℝ-total (one-plus-real (0ℝ +ℝ h)) (one-plus-real-pos (0ℝ +ℝ h) 0≤0h)
    -ℝ logℝ-total (one-plus-real 0ℝ) (one-plus-real-pos 0ℝ 0≤0))
   -ℝ (1ℝ *ℝ h))
    ≤ℝ E0 k *ℝ h
residual-zero-upper k h 0≤0 0<h h<d 0≤0h = beginℝ≤
    ((logℝ-total (one-plus-real (0ℝ +ℝ h)) (one-plus-real-pos (0ℝ +ℝ h) 0≤0h)
      -ℝ logℝ-total (one-plus-real 0ℝ) (one-plus-real-pos 0ℝ 0≤0))
     -ℝ (1ℝ *ℝ h))
      ≈ℝ⟨ residual-zero-eq h 0≤0 0≤0h ⟩≤
    (logℝ-total (one-plus-real (0ℝ +ℝ h)) (one-plus-real-pos (0ℝ +ℝ h) 0≤0h)
     -ℝ (0ℝ +ℝ h))
      ≤ℝ⟨ squeeze-upper (0ℝ +ℝ h) 0≤0h (zero-plus-le-one k h h<d) ⟩
    0ℝ
      ≤ℝ⟨ *ℝ-nonNeg (E0 k) h (embed-nonNeg (ε k) (ℚP.<⇒≤ (0<ε k))) (<⇒≤ℝ 0<h) ⟩
    E0 k *ℝ h
      ≤ℝ∎

-- The lower side of the estimate at the vanishing argument.
--
-- 零点处估计的下侧。
residual-zero-lower :
  (k : ℕ) (h : RealI) (0≤0 : 0ℝ ≤ℝ 0ℝ) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ E1 k) (0≤0h : 0ℝ ≤ℝ (0ℝ +ℝ h)) →
  0ℝ -ℝ (E0 k *ℝ h)
    ≤ℝ ((logℝ-total (one-plus-real (0ℝ +ℝ h)) (one-plus-real-pos (0ℝ +ℝ h) 0≤0h)
         -ℝ logℝ-total (one-plus-real 0ℝ) (one-plus-real-pos 0ℝ 0≤0))
        -ℝ (1ℝ *ℝ h))
residual-zero-lower k h 0≤0 0<h h<d 0≤0h = beginℝ≤
    0ℝ -ℝ (E0 k *ℝ h)
      ≈ℝ⟨ +ℝ-identityˡ (negℝ (E0 k *ℝ h)) ⟩≤
    negℝ (E0 k *ℝ h)
      ≤ℝ⟨ ≤ℝ-neg (square-cost k h (0ℝ +ℝ h) 0<h h<d (zero-sq-le h 0≤0h)) ⟩
    negℝ (((0ℝ +ℝ h) *ℝ (0ℝ +ℝ h)) +ℝ ((0ℝ +ℝ h) *ℝ (0ℝ +ℝ h)))
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-identityˡ
             (negℝ (((0ℝ +ℝ h) *ℝ (0ℝ +ℝ h))
                    +ℝ ((0ℝ +ℝ h) *ℝ (0ℝ +ℝ h))))) ⟩≤
    0ℝ -ℝ (((0ℝ +ℝ h) *ℝ (0ℝ +ℝ h)) +ℝ ((0ℝ +ℝ h) *ℝ (0ℝ +ℝ h)))
      ≤ℝ⟨ squeeze-lower (0ℝ +ℝ h) 0≤0h (zero-plus-le-one k h h<d) ⟩
    (logℝ-total (one-plus-real (0ℝ +ℝ h)) (one-plus-real-pos (0ℝ +ℝ h) 0≤0h)
     -ℝ (0ℝ +ℝ h))
      ≈ℝ⟨ ≈ℝ-sym (residual-zero-eq h 0≤0 0≤0h) ⟩≤
    ((logℝ-total (one-plus-real (0ℝ +ℝ h)) (one-plus-real-pos (0ℝ +ℝ h) 0≤0h)
      -ℝ logℝ-total (one-plus-real 0ℝ) (one-plus-real-pos 0ℝ 0≤0))
     -ℝ (1ℝ *ℝ h))
      ≤ℝ∎

-- The derivative of the shifted logarithm at the vanishing argument is one;
-- the case stands apart because the shift law needs the argument above one,
-- and that fails at zero.
--
-- 平移对数在零点处的导数是一；此情形单独成立，因为平移律要求自变量大于一，
-- 而该条件在零点失效。
log-deriv-at-zero :
  DerivAtʳ-dom (λ y p → logℝ-total (one-plus-real y) (one-plus-real-pos y p))
    0ℝ ≤ℝ-refl 1ℝ
log-deriv-at-zero k =
  ε (k1 k) , 0<ε (k1 k) ,
  (λ h 0<h h<d 0≤0h →
    residual-zero-upper k h ≤ℝ-refl 0<h h<d 0≤0h
    , residual-zero-lower k h ≤ℝ-refl 0<h h<d 0≤0h)
