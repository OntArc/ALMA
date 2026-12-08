------------------------------------------------------------------------
-- The left derivative, and the reciprocal of the exponential near one
--
-- 左导数，以及指数之倒数在壹附近的行为
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.ExpLeft where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (negℝ-negℝ; +ℝ-comm; +ℝ-assoc; +ℝ-identityˡ; x-ℝx; sub-add-cancelℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-pos)
open import Real.Interval.Elementary.ExpNeg using (expInv)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-identityˡ; *ℝ-identityʳ; *ℝ-comm; *ℝ-distribʳ-+; *ℝ-distribˡ-+)
open import Real.Interval.Mul.Order using (negℝ-*ℝ; +ℝ-cong; ≈-neg)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Identities for a difference by one
--
-- 减一的恒等式

-- A difference of a product and the product itself.
-- The right factor passes through the difference, so the two products are
-- the two summands of the product with the difference as left factor.
--
-- 乘积与自身的差：右因子穿透减法，两个乘积正是以差为左因子的乘积的两项。
brack : (x r : RealI) → r -ℝ (x *ℝ r) ≈ℝ (1ℝ -ℝ x) *ℝ r
brack x r =
  beginℝ
    r -ℝ (x *ℝ r)
      ≈ℝ⟨ +ℝ-cong (≈ℝ-sym (*ℝ-identityˡ r)) (negℝ-*ℝ x r) ⟩
    1ℝ *ℝ r +ℝ (negℝ x) *ℝ r
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribʳ-+ r 1ℝ (negℝ x)) ⟩
    (1ℝ -ℝ x) *ℝ r
  ∎ℝ

-- One minus a real is the negation of the real minus one.
-- Both sides are sums of one and a negation, and commutativity puts them
-- in the same order.
--
-- 一减去实数等于该实数减一的取负：两边都是一与某个取负之和，交换律把它们
-- 排成同一顺序。
one-shift : (x : RealI) → 1ℝ -ℝ x ≈ℝ negℝ (x -ℝ 1ℝ)
one-shift x =
  beginℝ
    1ℝ -ℝ x
      ≈ℝ⟨ +ℝ-comm 1ℝ (negℝ x) ⟩
    negℝ x +ℝ 1ℝ
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (negℝ-negℝ 1ℝ)) ⟩
    negℝ x +ℝ negℝ (negℝ 1ℝ)
      ≈ℝ⟨ ≈ℝ-sym (negℝ-+-distrib x (negℝ 1ℝ)) ⟩
    negℝ (x -ℝ 1ℝ)
  ∎ℝ

-- A positive real divided into one, minus one, is the difference by one
-- times the reciprocal.
-- The reciprocal is replaced by the product that is one, which then
-- distributes backwards.
--
-- 正实数的倒数减一，等于自身减一乘倒数。
-- 倒数先换成与之相乘为一的乘积，再把分配律反向读。
recip-sub-one :
  (x : RealI) (0<x : 0ℝ <ℝ x) →
  recipℝ x 0<x -ℝ 1ℝ ≈ℝ (1ℝ -ℝ x) *ℝ recipℝ x 0<x
recip-sub-one x 0<x =
  beginℝ
    recipℝ x 0<x -ℝ 1ℝ
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈-neg (≈ℝ-sym (*ℝ-inverse-pos x 0<x))) ⟩
    recipℝ x 0<x -ℝ (x *ℝ recipℝ x 0<x)
      ≈ℝ⟨ brack x (recipℝ x 0<x) ⟩
    (1ℝ -ℝ x) *ℝ recipℝ x 0<x
  ∎ℝ

-- The reciprocal of the exponential minus one is the negated product of
-- the exponential minus one with that reciprocal.
--
-- 指数之倒数减一，等于指数减一与该倒数之积的取负。
expInv-sub-one :
  (t : RealI) (0≤t : 0ℝ ≤ℝ t) →
  expInv t 0≤t -ℝ 1ℝ ≈ℝ
  negℝ ((expℝ t 0≤t -ℝ 1ℝ) *ℝ expInv t 0≤t)
expInv-sub-one t 0≤t =
  beginℝ
    expInv t 0≤t -ℝ 1ℝ
      ≈ℝ⟨ recip-sub-one (expℝ t 0≤t) (expℝ-pos t 0≤t) ⟩
    (1ℝ -ℝ expℝ t 0≤t) *ℝ expInv t 0≤t
      ≈ℝ⟨ *ℝ-cong (one-shift (expℝ t 0≤t)) ≈ℝ-refl ⟩
    negℝ (expℝ t 0≤t -ℝ 1ℝ) *ℝ expInv t 0≤t
      ≈ℝ⟨ ≈ℝ-sym (negℝ-*ℝ (expℝ t 0≤t -ℝ 1ℝ) (expInv t 0≤t)) ⟩
    negℝ ((expℝ t 0≤t -ℝ 1ℝ) *ℝ expInv t 0≤t)
  ∎ℝ

------------------------------------------------------------------------
-- Negation pushed through a product
--
-- 取负穿透乘积

-- A negated right factor pulls the negation out of the product.
-- Commutativity moves the negated factor to the right, where the negation
-- law for products applies, and the commutativity of the other product
-- goes under the negation.
--
-- 右因子取负时，乘积的取负被提到外面：交换律把取负的因子移到右端，乘积的
-- 取负律在那里适用，另一个乘积的交换落在取负之内。
mul-neg-swap : (a b : RealI) → a *ℝ negℝ b ≈ℝ negℝ (a *ℝ b)
mul-neg-swap a b =
  beginℝ
    a *ℝ negℝ b
      ≈ℝ⟨ *ℝ-comm a (negℝ b) ⟩
    negℝ b *ℝ a
      ≈ℝ⟨ ≈ℝ-sym (negℝ-*ℝ b a) ⟩
    negℝ (b *ℝ a)
      ≈ℝ⟨ ≈-neg (*ℝ-comm b a) ⟩
    negℝ (a *ℝ b)
  ∎ℝ

-- A product of an increment with one minus a factor, read as the
-- increment minus the product of the increment with the factor.
--
-- 增量与“一减某因子”之积，读作增量减去增量与该因子之积。
increment-split : (t Q : RealI) →
  t *ℝ (1ℝ -ℝ Q) ≈ℝ t +ℝ negℝ (t *ℝ Q)
increment-split t Q =
  beginℝ
    t *ℝ (1ℝ -ℝ Q)
      ≈ℝ⟨ *ℝ-distribˡ-+ t 1ℝ (negℝ Q) ⟩
    t *ℝ 1ℝ +ℝ t *ℝ negℝ Q
      ≈ℝ⟨ +ℝ-cong (*ℝ-identityʳ t) (mul-neg-swap t Q) ⟩
    t +ℝ negℝ (t *ℝ Q)
  ∎ℝ

-- The residual of the left increment splits into a second-order term and
-- the linear error of the right derivative.
-- The reciprocal minus one is a negated product; the difference inside
-- that product is the increment plus the right residual; multiplying out
-- and regrouping leaves the increment times one minus the reciprocal, plus
-- the negated product of the residual with the reciprocal.
--
-- 左增量的残差分成一个二阶项与右导数的线性误差。
-- 倒数减一是乘积的取负；该乘积内的差是增量与右残差之和；乘开并重新分组，
-- 剩下增量乘“一减倒数”，再加残差与倒数之积的取负。
expInv-residual-split :
  (t : RealI) (0≤t : 0ℝ ≤ℝ t) →
  ((expInv t 0≤t -ℝ 1ℝ) +ℝ t) ≈ℝ
  (t *ℝ (1ℝ -ℝ expInv t 0≤t))
    +ℝ negℝ (((expℝ t 0≤t -ℝ 1ℝ) -ℝ t) *ℝ expInv t 0≤t)
expInv-residual-split t 0≤t =
  let
    X : RealI
    X = expℝ t 0≤t

    Q : RealI
    Q = expInv t 0≤t

    s : RealI
    s = X -ℝ 1ℝ

    r : RealI
    r = s -ℝ t
  in
  beginℝ
    (Q -ℝ 1ℝ) +ℝ t
      ≈ℝ⟨ +ℝ-cong (expInv-sub-one t 0≤t) ≈ℝ-refl ⟩
    negℝ (s *ℝ Q) +ℝ t
      ≈ℝ⟨ +ℝ-comm (negℝ (s *ℝ Q)) t ⟩
    t +ℝ negℝ (s *ℝ Q)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl
             (≈-neg (*ℝ-cong (≈ℝ-sym (sub-add-cancelℝ s t)) ≈ℝ-refl)) ⟩
    t +ℝ negℝ ((r +ℝ t) *ℝ Q)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈-neg (*ℝ-cong (+ℝ-comm r t) ≈ℝ-refl)) ⟩
    t +ℝ negℝ ((t +ℝ r) *ℝ Q)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈-neg (*ℝ-distribʳ-+ Q t r)) ⟩
    t +ℝ negℝ ((t *ℝ Q) +ℝ (r *ℝ Q))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-+-distrib (t *ℝ Q) (r *ℝ Q)) ⟩
    t +ℝ (negℝ (t *ℝ Q) +ℝ negℝ (r *ℝ Q))
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc t (negℝ (t *ℝ Q)) (negℝ (r *ℝ Q))) ⟩
    (t +ℝ negℝ (t *ℝ Q)) +ℝ negℝ (r *ℝ Q)
      ≈ℝ⟨ +ℝ-cong (≈ℝ-sym (increment-split t Q)) ≈ℝ-refl ⟩
    (t *ℝ (1ℝ -ℝ Q)) +ℝ negℝ (r *ℝ Q)
  ∎ℝ
