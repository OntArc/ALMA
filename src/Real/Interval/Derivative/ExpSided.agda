------------------------------------------------------------------------
-- Derivatives of the exponential: one-sided budgets, two-sided form and composition
--
-- 指数函数的导数：单侧预算、双侧形式与复合
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.ExpSided where

open import Data.Nat using (ℕ)
open import Data.Product using (_×_; proj₁; proj₂; _,_; Σ)
open import Data.Rational.Base using (1ℚ; ℚ; 0ℚ; _≤_; _<_)
open import Data.Rational.Properties using (<⇒≤)
open import Data.Sum.Base using (inj₁; inj₂; _⊎_)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (ε-≤-1)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (negℝ-negℝ; +ℝ-comm; +ℝ-assoc; sub-add-cancelℝ; +ℝ-identityˡ)
open import Real.Interval.Derivative.BandBounds using (band-sub-nonNeg)
open import Real.Interval.Derivative.Base using
  (k3; E0; E3; p8; DerivAtˡ-dom; rat-above; scale-cap; scale-lower; scale-upper
  ; DerivAtˡ-dom-at; DerivAt-dom; incr-size; DerivAt-dom-at; deriv-two-sided
  ; DerivAtʳ-dom; lt-self-add)
open import Real.Interval.Derivative.Chain using (deriv-chain-pos)
open import Real.Interval.Derivative.Exp using
  (exp-deriv; exp-deriv-upper; exp-deriv-lower)
open import Real.Interval.Derivative.ExpGeneral using (exp-deriv-any)
open import Real.Interval.Derivative.Mul using (sub-cong)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpContinuous using (sub-pos-of-lt)
open import Real.Interval.Elementary.ExpLaws using
  (expℝ-pos; expℝ-ge-one; expℝ-cong; expℝ-zero; expℝ-bound; expℝ-strict-mono
  ; expℝ-nonNeg)
open import Real.Interval.Elementary.ExpNeg using (expInv; nonNeg-neg)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Elementary.ExpSigned using
  (negℝ-antitone; 0<-negℝ; expℝ')
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.AddMixed using (expℝ'-add)
open import Real.Interval.Exp.AddReal using (0≤add)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-identityˡ; *ℝ-identityʳ; *ℝ-comm; *ℝ-distribʳ-+; *ℝ-distribˡ-+)
open import Real.Interval.Mul.Order using
  (negℝ-*ℝ; +ℝ-cong; ≈-neg; *ℝ-nonNeg; *ℝ-≤-mono; *ℝ-neg)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-self-add; <⇒≤ℝ; ≤ℝ-refl; <-≤ℝ-trans
  ; ≤ℝ-<trans)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.RecipOrder using (recipℝ-≤-1)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤; embedℚ-reflect)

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

------------------------------------------------------------------------
-- The third-level precision against one and against the top precision
--
-- 第三层精度与壹、与顶层精度的比较

-- The third-level precision is nonnegative, so it can be multiplied away.
--
-- 第三层精度非负，可作乘法的非负因子。
E3-nonNeg : (k : ℕ) → 0ℝ ≤ℝ E3 k
E3-nonNeg k = embed-nonNeg (ε (k3 k)) (<⇒≤ (0<ε (k3 k)))

-- Three copies of the third-level precision stay below the top one, since
-- eight copies of it are the top one.
--
-- 第三层精度的三份不超过顶层精度，因为它的八份正是顶层精度。
three-E3≤E0 : (k : ℕ) → ((E3 k +ℝ E3 k) +ℝ E3 k) ≤ℝ E0 k
three-E3≤E0 k =
  ≤ℝ-trans step1
    (≤ℝ-resp-≈ {x = A +ℝ A} {x' = A +ℝ A}
      {y = (A +ℝ A) +ℝ (A +ℝ A)} {y' = E0 k}
      ≈ℝ-refl (p8 k) step2)
  where
    E : RealI
    E = E3 k

    A : RealI
    A = E +ℝ E

    0≤E : 0ℝ ≤ℝ E
    0≤E = E3-nonNeg k

    0≤A : 0ℝ ≤ℝ A
    0≤A = 0≤add E E 0≤E 0≤E

    E≤A : E ≤ℝ A
    E≤A = ≤ℝ-self-add E E 0≤E

    step1 : A +ℝ E ≤ℝ A +ℝ A
    step1 = ≤ℝ-+-monoˡ {x = E} {y = A} {z = A} E≤A

    step2 : A +ℝ A ≤ℝ (A +ℝ A) +ℝ (A +ℝ A)
    step2 = ≤ℝ-self-add (A +ℝ A) (A +ℝ A) (0≤add A A 0≤A 0≤A)

-- One copy of the third-level precision stays below the top one.
--
-- 第三层精度的一份不超过顶层精度。
E3≤E0 : (k : ℕ) → E3 k ≤ℝ E0 k
E3≤E0 k =
  beginℝ≤
    E3 k
      ≤ℝ⟨ ≤ℝ-self-add (E3 k) (E3 k) (E3-nonNeg k) ⟩
    E3 k +ℝ E3 k
      ≤ℝ⟨ ≤ℝ-self-add (E3 k +ℝ E3 k) (E3 k) (E3-nonNeg k) ⟩
    (E3 k +ℝ E3 k) +ℝ E3 k
      ≤ℝ⟨ three-E3≤E0 k ⟩
    E0 k
  ≤ℝ∎

-- The third-level precision is below one, so multiples of it cost no more
-- than the increment itself.
--
-- 第三层精度小于壹，故它的倍数不比增量本身更贵。
E3≤1 : (k : ℕ) → E3 k ≤ℝ 1ℝ
E3≤1 k = embedℚ-≤ (ε (k3 k)) 1ℚ (ε-≤-1 (k3 k))

-- The reciprocal of the exponential is positive and at most one.
-- Both are stated at a symbolic point: the positivity witness of the cut
-- has to be read off the cut itself, so it is available only while the
-- point is still a variable.
--
-- 指数之倒数正且不超过壹。
-- 两条都在符号点上陈述：割的正性见证要从割本身读出，故只有在该点仍是
-- 变量时才付得起这个价钱。
expInv-pos : (x : RealI) (0≤x : 0ℝ ≤ℝ x) → 0ℝ <ℝ expInv x 0≤x
expInv-pos x 0≤x = recipℝ-pos (expℝ x 0≤x) (expℝ-pos x 0≤x)

expInv-≤-1 : (x : RealI) (0≤x : 0ℝ ≤ℝ x) → expInv x 0≤x ≤ℝ 1ℝ
expInv-≤-1 x 0≤x = recipℝ-≤-1 (expℝ x 0≤x) (expℝ-ge-one x 0≤x)

------------------------------------------------------------------------
-- The budget at a negative increment
--
-- 负增量处的预算

module Budget (k : ℕ) (t : RealI) (0≤t : 0ℝ ≤ℝ t) (0<t : 0ℝ <ℝ t)
              (t<E : t <ℝ E3 k) where

  E : RealI
  E = E3 k

  X : RealI
  X = expℝ t 0≤t

  Q : RealI
  Q = expInv t 0≤t

  s : RealI
  s = X -ℝ 1ℝ

  r : RealI
  r = s -ℝ t

  0≤E : 0ℝ ≤ℝ E
  0≤E = E3-nonNeg k

  Et-nonNeg : 0ℝ ≤ℝ E *ℝ t
  Et-nonNeg = *ℝ-nonNeg E t 0≤E 0≤t

  0≤s : 0ℝ ≤ℝ s
  0≤s = band-sub-nonNeg 1ℝ X (expℝ-ge-one t 0≤t)

  0<Q : 0ℝ <ℝ Q
  0<Q = expInv-pos t 0≤t

  0≤Q : 0ℝ ≤ℝ Q
  0≤Q = <⇒≤ℝ 0<Q

  Q≤1 : Q ≤ℝ 1ℝ
  Q≤1 = expInv-≤-1 t 0≤t

  -- The reciprocal is at most one, so one minus it is nonnegative.
  --
  -- 倒数不超过壹，故一减它非负。
  0≤1-Q : 0ℝ ≤ℝ (1ℝ -ℝ Q)
  0≤1-Q = band-sub-nonNeg Q 1ℝ Q≤1

  -- One minus the reciprocal is the difference times the reciprocal.
  --
  -- 一减倒数等于差乘以倒数。
  1-Q≈sQ : (1ℝ -ℝ Q) ≈ℝ (s *ℝ Q)
  1-Q≈sQ =
    beginℝ
      1ℝ -ℝ Q
        ≈ℝ⟨ one-shift Q ⟩
      negℝ (Q -ℝ 1ℝ)
        ≈ℝ⟨ ≈-neg (expInv-sub-one t 0≤t) ⟩
      negℝ (negℝ (s *ℝ Q))
        ≈ℝ⟨ negℝ-negℝ (s *ℝ Q) ⟩
      s *ℝ Q
    ∎ℝ

  -- The difference times the reciprocal is at most the difference.
  --
  -- 差乘以倒数不超过差本身。
  sQ≤s : (s *ℝ Q) ≤ℝ s
  sQ≤s =
    ≤ℝ-resp-≈ (*ℝ-comm Q s) (*ℝ-identityˡ s)
      (*ℝ-≤-mono Q 1ℝ s Q≤1 0≤s)

  -- The difference is the residual plus the increment.
  --
  -- 差等于残差加增量。
  s≈rt : s ≈ℝ (r +ℝ t)
  s≈rt = ≈ℝ-sym (sub-add-cancelℝ s t)

  -- An upper bound for the residual bounds the difference by twice the
  -- increment: the tolerance is below one, so its multiple is cheaper.
  --
  -- 残差的上界把差压到增量的两倍：容差小于壹，它的倍数更便宜。
  s≤tt : (r ≤ℝ E *ℝ t) → s ≤ℝ (t +ℝ t)
  s≤tt r≤Et =
    beginℝ≤
      s
        ≈ℝ⟨ s≈rt ⟩≤
      r +ℝ t
        ≤ℝ⟨ ≤ℝ-+-mono r≤Et ⟩
      E *ℝ t +ℝ t
        ≈ℝ⟨ +ℝ-comm (E *ℝ t) t ⟩≤
      t +ℝ E *ℝ t
        ≤ℝ⟨ ≤ℝ-+-monoˡ Et≤t ⟩
      t +ℝ t
    ≤ℝ∎
    where
      Et≤t : E *ℝ t ≤ℝ t
      Et≤t =
        ≤ℝ-resp-≈ ≈ℝ-refl (*ℝ-identityˡ t)
          (*ℝ-≤-mono E 1ℝ t (E3≤1 k) 0≤t)

  1-Q≤tt : (r ≤ℝ E *ℝ t) → (1ℝ -ℝ Q) ≤ℝ (t +ℝ t)
  1-Q≤tt r≤Et =
    ≤ℝ-trans (≤ℝ-resp-≈ (≈ℝ-sym 1-Q≈sQ) ≈ℝ-refl sQ≤s) (s≤tt r≤Et)

  -- The increment times one minus the reciprocal is second order.
  --
  -- 增量乘“一减倒数”是二阶量。
  t1Q≤ttt : (r ≤ℝ E *ℝ t) →
    (t *ℝ (1ℝ -ℝ Q)) ≤ℝ (t *ℝ (t +ℝ t))
  t1Q≤ttt r≤Et =
    ≤ℝ-resp-≈ (*ℝ-comm (1ℝ -ℝ Q) t) (*ℝ-comm (t +ℝ t) t)
      (*ℝ-≤-mono (1ℝ -ℝ Q) (t +ℝ t) t (1-Q≤tt r≤Et) 0≤t)

  tt≤Et : t *ℝ t ≤ℝ E *ℝ t
  tt≤Et = *ℝ-≤-mono t E t (<⇒≤ℝ t<E) 0≤t

  tt≤EtEt : (t *ℝ (t +ℝ t)) ≤ℝ (E *ℝ t +ℝ E *ℝ t)
  tt≤EtEt =
    beginℝ≤
      t *ℝ (t +ℝ t)
        ≈ℝ⟨ *ℝ-distribˡ-+ t t t ⟩≤
      t *ℝ t +ℝ t *ℝ t
        ≤ℝ⟨ ≤ℝ-+-mono {x = t *ℝ t} {y = E *ℝ t} {z = t *ℝ t} tt≤Et ⟩
      E *ℝ t +ℝ t *ℝ t
        ≤ℝ⟨ ≤ℝ-+-monoˡ {x = t *ℝ t} {y = E *ℝ t} {z = E *ℝ t} tt≤Et ⟩
      E *ℝ t +ℝ E *ℝ t
    ≤ℝ∎

  -- The residual times the reciprocal stays below the tolerance.
  --
  -- 残差乘以倒数不超过容差。
  rQ≤Et : (r ≤ℝ E *ℝ t) → (r *ℝ Q) ≤ℝ (E *ℝ t)
  rQ≤Et r≤Et =
    ≤ℝ-trans
      (*ℝ-≤-mono r (E *ℝ t) Q r≤Et 0≤Q)
      (≤ℝ-resp-≈ (*ℝ-comm Q (E *ℝ t)) (*ℝ-identityˡ (E *ℝ t))
        (*ℝ-≤-mono Q 1ℝ (E *ℝ t) Q≤1 Et-nonNeg))

  EtQ≤Et : (E *ℝ t *ℝ Q) ≤ℝ (E *ℝ t)
  EtQ≤Et =
    ≤ℝ-resp-≈ (*ℝ-comm Q (E *ℝ t)) (*ℝ-identityˡ (E *ℝ t))
      (*ℝ-≤-mono Q 1ℝ (E *ℝ t) Q≤1 Et-nonNeg)

  -- A lower bound for the residual keeps its product with the reciprocal
  -- above the negated tolerance.
  --
  -- 残差的下界把残差与倒数之积压在容差的取负之上。
  negEt≤rQ : (negℝ (E *ℝ t) ≤ℝ r) → negℝ (E *ℝ t) ≤ℝ (r *ℝ Q)
  negEt≤rQ r≥ =
    ≤ℝ-trans
      (negℝ-antitone (E *ℝ t *ℝ Q) (E *ℝ t) EtQ≤Et)
      (≤ℝ-resp-≈ (≈ℝ-sym (negℝ-*ℝ (E *ℝ t) Q)) ≈ℝ-refl
        (*ℝ-≤-mono (negℝ (E *ℝ t)) r Q r≥ 0≤Q))

  negrQ≤Et : (negℝ (E *ℝ t) ≤ℝ r) → negℝ (r *ℝ Q) ≤ℝ (E *ℝ t)
  negrQ≤Et r≥ =
    ≤ℝ-resp-≈ ≈ℝ-refl (negℝ-negℝ (E *ℝ t))
      (negℝ-antitone (negℝ (E *ℝ t)) (r *ℝ Q) (negEt≤rQ r≥))

  -- The split residual is bounded by three tolerances.
  --
  -- 分解后的残差被三份容差界住。
  Rb≤3Et : (r ≤ℝ E *ℝ t) → (negℝ (E *ℝ t) ≤ℝ r) →
    ((t *ℝ (1ℝ -ℝ Q)) +ℝ negℝ (r *ℝ Q))
      ≤ℝ ((E *ℝ t +ℝ E *ℝ t) +ℝ E *ℝ t)
  Rb≤3Et r≤Et r≥ =
    beginℝ≤
      (t *ℝ (1ℝ -ℝ Q)) +ℝ negℝ (r *ℝ Q)
        ≤ℝ⟨ ≤ℝ-+-mono (t1Q≤ttt r≤Et) ⟩
      (t *ℝ (t +ℝ t)) +ℝ negℝ (r *ℝ Q)
        ≤ℝ⟨ ≤ℝ-+-monoˡ (negrQ≤Et r≥) ⟩
      (t *ℝ (t +ℝ t)) +ℝ E *ℝ t
        ≤ℝ⟨ ≤ℝ-+-mono tt≤EtEt ⟩
      (E *ℝ t +ℝ E *ℝ t) +ℝ E *ℝ t
    ≤ℝ∎

  three-Et≤E0t : ((E *ℝ t +ℝ E *ℝ t) +ℝ E *ℝ t) ≤ℝ (E0 k *ℝ t)
  three-Et≤E0t =
    beginℝ≤
      (E *ℝ t +ℝ E *ℝ t) +ℝ E *ℝ t
        ≈ℝ⟨ ≈ℝ-sym three-dist ⟩≤
      ((E +ℝ E) +ℝ E) *ℝ t
        ≤ℝ⟨ *ℝ-≤-mono ((E +ℝ E) +ℝ E) (E0 k) t (three-E3≤E0 k) 0≤t ⟩
      E0 k *ℝ t
    ≤ℝ∎
    where
      three-dist : ((E +ℝ E) +ℝ E) *ℝ t ≈ℝ
        (E *ℝ t +ℝ E *ℝ t) +ℝ E *ℝ t
      three-dist =
        ≈ℝ-trans (*ℝ-distribʳ-+ t (E +ℝ E) E)
          (+ℝ-cong (*ℝ-distribʳ-+ t E E) ≈ℝ-refl)

  Et≤E0t : (E *ℝ t) ≤ℝ (E0 k *ℝ t)
  Et≤E0t = *ℝ-≤-mono E (E0 k) t (E3≤E0 k) 0≤t

  -- The residual in the shape of the split is bounded from above.
  --
  -- 分解形状的残差有上界。
  residual-upper : (r ≤ℝ E *ℝ t) → (negℝ (E *ℝ t) ≤ℝ r) →
    ((Q -ℝ 1ℝ) +ℝ t) ≤ℝ (E0 k *ℝ t)
  residual-upper r≤Et r≥ =
    beginℝ≤
      (Q -ℝ 1ℝ) +ℝ t
        ≈ℝ⟨ expInv-residual-split t 0≤t ⟩≤
      (t *ℝ (1ℝ -ℝ Q)) +ℝ negℝ (r *ℝ Q)
        ≤ℝ⟨ Rb≤3Et r≤Et r≥ ⟩
      (E *ℝ t +ℝ E *ℝ t) +ℝ E *ℝ t
        ≤ℝ⟨ three-Et≤E0t ⟩
      E0 k *ℝ t
    ≤ℝ∎

  -- The residual in the shape of the split is bounded from below.
  --
  -- 分解形状的残差有下界。
  residual-lower : (r ≤ℝ E *ℝ t) → (negℝ (E *ℝ t) ≤ℝ r) →
    negℝ (E0 k *ℝ t) ≤ℝ ((Q -ℝ 1ℝ) +ℝ t)
  residual-lower r≤Et r≥ =
    beginℝ≤
      negℝ (E0 k *ℝ t)
        ≤ℝ⟨ negℝ-antitone (E *ℝ t) (E0 k *ℝ t) Et≤E0t ⟩
      negℝ (E *ℝ t)
        ≤ℝ⟨ negℝ-antitone (r *ℝ Q) (E *ℝ t) (rQ≤Et r≤Et) ⟩
      negℝ (r *ℝ Q)
        ≈ℝ⟨ ≈ℝ-sym (+ℝ-identityˡ (negℝ (r *ℝ Q))) ⟩≤
      0ℝ +ℝ negℝ (r *ℝ Q)
        ≤ℝ⟨ ≤ℝ-+-mono {x = 0ℝ} {y = t *ℝ (1ℝ -ℝ Q)} {z = negℝ (r *ℝ Q)}
              (*ℝ-nonNeg t (1ℝ -ℝ Q) 0≤t 0≤1-Q) ⟩
      t *ℝ (1ℝ -ℝ Q) +ℝ negℝ (r *ℝ Q)
        ≈ℝ⟨ ≈ℝ-sym (expInv-residual-split t 0≤t) ⟩≤
      (Q -ℝ 1ℝ) +ℝ t
    ≤ℝ∎

------------------------------------------------------------------------
-- The left derivative at the origin
--
-- 原点处的左导数

-- Below the origin the exponential is the reciprocal of the exponential of
-- the negated increment, so the left derivative is read off the right
-- derivative one halving rung deeper: the radius is the third-level
-- precision at the third level, so that the tolerance of the reciprocal
-- The residual at the deeper rung, bounded from above; the left derivative
-- is read off the right derivative one level down, and the reciprocal budget
-- covers the squared increment.
--
-- 更深一层折半处残差的上界；左导数由深一级的右导数读出，倒数预算覆盖增量的平方。
exp-left-res-upper : (k : ℕ) (t : RealI) (0≤t : 0ℝ ≤ℝ t) (0<t : 0ℝ <ℝ t)
  (t<d : t <ℝ embedℚ (ε (k3 (k3 k)))) →
  ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t) ≤ℝ (E3 k *ℝ t)
exp-left-res-upper k t 0≤t 0<t t<d =
  ≤ℝ-resp-≈ (≈ℝ-sym r≈) ≈ℝ-refl (proj₁ bounds)
  where
    0≤0t : 0ℝ ≤ℝ 0ℝ +ℝ t
    0≤0t = 0≤add 0ℝ t (≤ℝ-refl {0ℝ}) (<⇒≤ℝ 0<t)

    bounds :
      (((expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
          -ℝ (1ℝ *ℝ t)) ≤ℝ (E3 k *ℝ t))
      × ((0ℝ -ℝ (E3 k *ℝ t))
          ≤ℝ ((expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
            -ℝ (1ℝ *ℝ t)))
    bounds = proj₂ (proj₂ (exp-deriv (k3 k))) t 0<t t<d 0≤0t

    r≈ : ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t)
      ≈ℝ ((expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
        -ℝ (1ℝ *ℝ t))
    r≈ =
      sub-cong (expℝ t 0≤t -ℝ 1ℝ)
        (expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
        t (1ℝ *ℝ t)
        (sub-cong (expℝ t 0≤t) (expℝ (0ℝ +ℝ t) 0≤0t)
          1ℝ (expℝ 0ℝ (≤ℝ-refl {0ℝ}))
          (expℝ-cong t (0ℝ +ℝ t) 0≤t 0≤0t (≈ℝ-sym (+ℝ-identityˡ t)))
          (≈ℝ-sym expℝ-zero))
        (≈ℝ-sym (*ℝ-identityˡ t))

-- The residual at the deeper rung, bounded from below.
--
-- 更深一层折半处残差的下界。
exp-left-res-lower : (k : ℕ) (t : RealI) (0≤t : 0ℝ ≤ℝ t) (0<t : 0ℝ <ℝ t)
  (t<d : t <ℝ embedℚ (ε (k3 (k3 k)))) →
  negℝ (E3 k *ℝ t) ≤ℝ ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t)
exp-left-res-lower k t 0≤t 0<t t<d =
  ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym r≈)
    (≤ℝ-resp-≈ (+ℝ-identityˡ (negℝ (E3 k *ℝ t))) ≈ℝ-refl (proj₂ bounds))
  where
    0≤0t : 0ℝ ≤ℝ 0ℝ +ℝ t
    0≤0t = 0≤add 0ℝ t (≤ℝ-refl {0ℝ}) (<⇒≤ℝ 0<t)

    bounds :
      (((expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
          -ℝ (1ℝ *ℝ t)) ≤ℝ (E3 k *ℝ t))
      × ((0ℝ -ℝ (E3 k *ℝ t))
          ≤ℝ ((expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
            -ℝ (1ℝ *ℝ t)))
    bounds = proj₂ (proj₂ (exp-deriv (k3 k))) t 0<t t<d 0≤0t

    r≈ : ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t)
      ≈ℝ ((expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
        -ℝ (1ℝ *ℝ t))
    r≈ =
      sub-cong (expℝ t 0≤t -ℝ 1ℝ)
        (expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
        t (1ℝ *ℝ t)
        (sub-cong (expℝ t 0≤t) (expℝ (0ℝ +ℝ t) 0≤0t)
          1ℝ (expℝ 0ℝ (≤ℝ-refl {0ℝ}))
          (expℝ-cong t (0ℝ +ℝ t) 0≤t 0≤0t (≈ℝ-sym (+ℝ-identityˡ t)))
          (≈ℝ-sym expℝ-zero))
        (≈ℝ-sym (*ℝ-identityˡ t))

-- The residual bounds in the shape of the split give the upper side of the
-- left derivative.
--
-- 分解形状的残差界给出左导数的上侧。
residual-at-upper : (k : ℕ) (t : RealI) (0≤t : 0ℝ ≤ℝ t) (0<t : 0ℝ <ℝ t)
  (t<E : t <ℝ E3 k) →
  ( ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t) ≤ℝ (E3 k *ℝ t) ) →
  ( negℝ (E3 k *ℝ t) ≤ℝ ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t) ) →
  ((expInv t 0≤t -ℝ 1ℝ) +ℝ t) ≤ℝ (E0 k *ℝ t)
residual-at-upper k t 0≤t 0<t t<E up lo = residual-upper up lo
  where
    open Budget k t 0≤t 0<t t<E

-- The residual bounds in the shape of the split give the lower side of the
-- left derivative.
--
-- 分解形状的残差界给出左导数的下侧。
residual-at-lower : (k : ℕ) (t : RealI) (0≤t : 0ℝ ≤ℝ t) (0<t : 0ℝ <ℝ t)
  (t<E : t <ℝ E3 k) →
  ( ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t) ≤ℝ (E3 k *ℝ t) ) →
  ( negℝ (E3 k *ℝ t) ≤ℝ ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t) ) →
  negℝ (E0 k *ℝ t) ≤ℝ ((expInv t 0≤t -ℝ 1ℝ) +ℝ t)
residual-at-lower k t 0≤t 0<t t<E up lo = residual-lower up lo
  where
    open Budget k t 0≤t 0<t t<E

------------------------------------------------------------------------
-- Shifting the residual across the origin
--
-- 把残差搬过原点

-- The residual of the right derivative is the residual of the left one.
--
-- 右导数的残差正是左导数的残差。
residual-shift : (h t : RealI) (0≤t : 0ℝ ≤ℝ t) (h≈ : h ≈ℝ negℝ t) →
  ((expInv t 0≤t -ℝ 1ℝ) -ℝ (1ℝ *ℝ h)) ≈ℝ ((expInv t 0≤t -ℝ 1ℝ) +ℝ t)
residual-shift h t 0≤t h≈ =
  beginℝ
    (expInv t 0≤t -ℝ 1ℝ) -ℝ (1ℝ *ℝ h)
      ≈ℝ⟨ sub-cong (expInv t 0≤t -ℝ 1ℝ) (expInv t 0≤t -ℝ 1ℝ)
            (1ℝ *ℝ h) (negℝ t) ≈ℝ-refl (≈ℝ-trans (*ℝ-identityˡ h) h≈) ⟩
    (expInv t 0≤t -ℝ 1ℝ) -ℝ negℝ t
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-negℝ t) ⟩
    (expInv t 0≤t -ℝ 1ℝ) +ℝ t
  ∎ℝ

------------------------------------------------------------------------
-- The two sides at the origin
--
-- 原点处的两侧

-- The residual shift at the point read off a negative increment.
--
-- 负增量所读出的点上的残差平移。
residual-shift-at : (k : ℕ) (h : RealI) (h<0 : h <ℝ 0ℝ)
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 k)))) →
  ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
    ≈ℝ ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) +ℝ negℝ h)
residual-shift-at k h h<0 h>negd =
  residual-shift h (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
    (≈ℝ-sym (negℝ-negℝ h))

-- The residual bounds of the deeper rung, read from above in the shape
-- the split consumes.
--
-- 更深一层折半的残差界，取分解所读的形状，自上读出。
residual-upper-at : (k : ℕ) (h : RealI) (h<0 : h <ℝ 0ℝ)
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 k)))) →
  ( (expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) +ℝ negℝ h
      ≤ℝ embedℚ (ε k) *ℝ negℝ h )
residual-upper-at k h h<0 h>negd =
  residual-at-upper k (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
    (0<-negℝ h h<0) (<-≤ℝ-trans h>negd (E3≤E0 (k3 k)))
    (exp-left-res-upper k (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
      (0<-negℝ h h<0) h>negd)
    (exp-left-res-lower k (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
      (0<-negℝ h h<0) h>negd)

-- The same bounds read from below.
--
-- 同样两条界自下读出。
residual-lower-at : (k : ℕ) (h : RealI) (h<0 : h <ℝ 0ℝ)
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 k)))) →
  ( negℝ (embedℚ (ε k) *ℝ negℝ h)
      ≤ℝ (expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) +ℝ negℝ h )
residual-lower-at k h h<0 h>negd =
  residual-at-lower k (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
    (0<-negℝ h h<0) (<-≤ℝ-trans h>negd (E3≤E0 (k3 k)))
    (exp-left-res-upper k (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
      (0<-negℝ h h<0) h>negd)
    (exp-left-res-lower k (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
      (0<-negℝ h h<0) h>negd)

------------------------------------------------------------------------
-- The left derivative at the origin
--
-- 原点处的左导数

-- The one-sided residuals at the origin, read as differences from the
-- increment itself.
--
-- 原点处的单侧残差，写成对增量本身的差。
exp-left-upper : (k : ℕ) (h : RealI) (h<0 : h <ℝ 0ℝ)
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 k)))) →
  ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
    ≤ℝ embedℚ (ε k) *ℝ negℝ h
exp-left-upper k h h<0 h>negd =
  ≤ℝ-resp-≈ (≈ℝ-sym (residual-shift-at k h h<0 h>negd)) ≈ℝ-refl
    (residual-upper-at k h h<0 h>negd)

-- The lower bound of the exponential quotient on the negative side.
--
-- 负侧指数商的下界。
exp-left-lower : (k : ℕ) (h : RealI) (h<0 : h <ℝ 0ℝ)
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 k)))) →
  ( 0ℝ -ℝ (embedℚ (ε k) *ℝ negℝ h) )
    ≤ℝ ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
exp-left-lower k h h<0 h>negd =
  ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (residual-shift-at k h h<0 h>negd))
    (≤ℝ-resp-≈ (≈ℝ-sym (+ℝ-identityˡ (negℝ (embedℚ (ε k) *ℝ negℝ h))))
      ≈ℝ-refl (residual-lower-at k h h<0 h>negd))

-- The left derivative of the exponential at the origin is one.
--
-- 指数在原点处的左导数为壹。
exp-deriv-left : DerivAtˡ-dom
  (λ h h<0 → expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))) 1ℝ 1ℝ
exp-deriv-left k =
  ε (k3 (k3 k)) , 0<ε (k3 (k3 k)) ,
  (λ h h<0 h>negd →
    (exp-left-upper k h h<0 h>negd , exp-left-lower k h h<0 h>negd))

------------------------------------------------------------------------
-- Pulling the point out of the residual
--
-- 把点从残差中提出

-- The point is replaced by the point times one, and the product is
-- distributed over the difference.
--
-- 点先换成点乘壹，再让乘积分配到差上。
pull-first : (X Y : RealI) → (X *ℝ Y -ℝ X) ≈ℝ X *ℝ (Y -ℝ 1ℝ)
pull-first X Y =
  beginℝ
    X *ℝ Y -ℝ X
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈-neg (≈ℝ-sym (*ℝ-identityʳ X))) ⟩
    X *ℝ Y +ℝ negℝ (X *ℝ 1ℝ)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-neg X 1ℝ)) ⟩
    X *ℝ Y +ℝ X *ℝ (negℝ 1ℝ)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribˡ-+ X Y (negℝ 1ℝ)) ⟩
    X *ℝ (Y -ℝ 1ℝ)
    ∎ℝ

-- The same for the subtracted linear term: its factor moves outside.
--
-- 被减去的线性项同样处理：其因子移到外面。
pull-second : (X Y h : RealI) →
  (X *ℝ (Y -ℝ 1ℝ) -ℝ (X *ℝ h)) ≈ℝ X *ℝ ((Y -ℝ 1ℝ) -ℝ h)
pull-second X Y h =
  beginℝ
    X *ℝ (Y -ℝ 1ℝ) -ℝ (X *ℝ h)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-neg X h)) ⟩
    X *ℝ (Y -ℝ 1ℝ) +ℝ X *ℝ (negℝ h)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribˡ-+ X (Y -ℝ 1ℝ) (negℝ h)) ⟩
    X *ℝ ((Y -ℝ 1ℝ) -ℝ h)
    ∎ℝ

-- The residual at a point to the left of it is the value at the point
-- times the residual of the negative increment: the addition law for the
-- mixed sign pair splits the value, and the factor is pulled out twice.
--
-- 点在左侧的残差是该点之值乘以负增量的残差：混合符号对的加法律把值拆开，
-- 因子分两次提出。
left-point-res : (x h : RealI) (0≤x : 0ℝ ≤ℝ x) (h<0 : h <ℝ 0ℝ)
  (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
  ((expℝ (x +ℝ h) 0≤x+h -ℝ expℝ x 0≤x) -ℝ (expℝ x 0≤x *ℝ h))
    ≈ℝ expℝ x 0≤x
        *ℝ (((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ)
              -ℝ (1ℝ *ℝ h)))
left-point-res x h 0≤x h<0 0≤x+h =
  beginℝ
    (expℝ (x +ℝ h) 0≤x+h -ℝ expℝ x 0≤x) -ℝ (expℝ x 0≤x *ℝ h)
      ≈ℝ⟨ +ℝ-cong
            (+ℝ-cong
              (expℝ'-add x h (inj₁ 0≤x) (inj₂ h<0) (inj₁ 0≤x+h))
              ≈ℝ-refl)
            ≈ℝ-refl ⟩
    (expℝ x 0≤x *ℝ expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
       -ℝ expℝ x 0≤x)
      -ℝ (expℝ x 0≤x *ℝ h)
      ≈ℝ⟨ +ℝ-cong
            (pull-first (expℝ x 0≤x)
              (expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))))
            ≈ℝ-refl ⟩
    (expℝ x 0≤x
       *ℝ (expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ))
      -ℝ (expℝ x 0≤x *ℝ h)
      ≈ℝ⟨ pull-second (expℝ x 0≤x)
            (expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))) h ⟩
    expℝ x 0≤x
      *ℝ ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) -ℝ h)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (+ℝ-cong ≈ℝ-refl (≈-neg (≈ℝ-sym (*ℝ-identityˡ h)))) ⟩
    expℝ x 0≤x
      *ℝ (((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ)
            -ℝ (1ℝ *ℝ h)))
    ∎ℝ

------------------------------------------------------------------------
-- The left derivative at a point of the domain
--
-- 定义域一点处的左导数

-- The origin estimate at a shrunken level, scaled by the value at the
-- point: the point is bounded by a rational above it, the shrunken level
-- absorbs that bound, and the sign of the size is the one of a negative
-- increment.
--
-- 缩小层上的原点估计按该点之值缩放：点被其上方的一个有理数界住，缩小层吸收
-- 该界，而增量大小的符号取自负增量的符号。
left-at-level : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (k j : ℕ)
  (cap≤ : expℝ x 0≤x *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k))
  (h : RealI) (h<0 : h <ℝ 0ℝ)
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 j))))
  (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
  ( ((expℝ (x +ℝ h) 0≤x+h -ℝ expℝ x 0≤x) -ℝ (expℝ x 0≤x *ℝ h))
      ≤ℝ embedℚ (ε k) *ℝ negℝ h )
  × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ negℝ h))
      ≤ℝ ((expℝ (x +ℝ h) 0≤x+h -ℝ expℝ x 0≤x) -ℝ (expℝ x 0≤x *ℝ h)) )
left-at-level x 0≤x k j cap≤ h h<0 h>negd 0≤x+h =
  ( ≤ℝ-resp-≈
      (≈ℝ-sym
        (left-point-res x h 0≤x h<0 0≤x+h))
      ≈ℝ-refl
      (scale-upper (expℝ x 0≤x) (<⇒≤ℝ (expℝ-pos x 0≤x)) k j
        (negℝ h)
        ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
        (<⇒≤ℝ (0<-negℝ h h<0)) cap≤
        (exp-left-upper j h h<0 h>negd))
  , ≤ℝ-resp-≈ ≈ℝ-refl
      (≈ℝ-sym
        (left-point-res x h 0≤x h<0 0≤x+h))
      (scale-lower (expℝ x 0≤x) (<⇒≤ℝ (expℝ-pos x 0≤x)) k j
        (negℝ h)
        ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
        (<⇒≤ℝ (0<-negℝ h h<0)) cap≤
        (exp-left-lower j h h<0 h>negd)) )

-- The exponential has left derivative equal to its value at every point of
-- its domain.
--
-- 指数在定义域每一点的左导数等于该点的函数值。
exp-deriv-left-any : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtˡ-dom-at expℝ x 0≤x (expℝ x 0≤x)
exp-deriv-left-any x 0≤x k =
  let
    ab = rat-above x

    pa : ℚ
    pa = proj₁ ab

    x<pa : x <ℝ embedℚ pa
    x<pa = proj₂ ab

    0<pa : 0ℝ <ℝ embedℚ pa
    0<pa = ≤ℝ-<trans 0≤x x<pa

    0<paℚ : 0ℚ < pa
    0<paℚ = embedℚ-reflect 0ℚ pa 0<pa

    0≤pa : 0ℚ ≤ pa
    0≤pa = <⇒≤ 0<paℚ

    bnd : Σ ℚ (λ B → expℝ x 0≤x ≤ℝ embedℚ B)
    bnd = expℝ-bound x 0≤x pa 0≤pa (<⇒≤ℝ x<pa) (ε 0) (0<ε 0)

    B : ℚ
    B = proj₁ bnd

    X≤B : expℝ x 0≤x ≤ℝ embedℚ B
    X≤B = proj₂ bnd

    0<embedB : 0ℝ <ℝ embedℚ B
    0<embedB = <-≤ℝ-trans (expℝ-pos x 0≤x) X≤B

    0<B : 0ℚ < B
    0<B = embedℚ-reflect 0ℚ B 0<embedB

    cap : Σ ℕ (λ i → expℝ x 0≤x *ℝ embedℚ (ε i) ≤ℝ embedℚ (ε k))
    cap = scale-cap (expℝ x 0≤x) k B 0<B X≤B

    j : ℕ
    j = proj₁ cap

    cap≤ : expℝ x 0≤x *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k)
    cap≤ = proj₂ cap
  in
    ε (k3 (k3 j)) , 0<ε (k3 (k3 j)) ,
      (λ h h<0 h>negd 0≤x+h →
        left-at-level x 0≤x k j cap≤ h h<0 h>negd 0≤x+h)

------------------------------------------------------------------------
-- The signed exponential on the punctured line
--
-- 穿孔直线上的带符号指数

-- The signed exponential read on both signs of an increment: the negative
-- half is the reciprocal of the cut at the negated increment, the positive
-- half is the cut itself.
--
-- 带符号的指数按增量的两种符号读出：负半轴取取负之后割的倒数，正半轴取割本身。
expSigned : (h : RealI) → (h <ℝ 0ℝ) ⊎ (0ℝ <ℝ h) → RealI
expSigned h (inj₁ h<0) = expℝ' h (inj₂ h<0)
expSigned h (inj₂ 0<h) = expℝ' h (inj₁ (<⇒≤ℝ 0<h))

------------------------------------------------------------------------
-- The residual at a positive increment
--
-- 正增量处的残差

-- The right derivative quotes the cut at `0ℝ +ℝ h` and its two
-- distinguished points at `expℝ 0ℝ` and `1ℝ`; the comparison wants the cut
-- at `h` and both points at `1ℝ`. The cut moves by congruence and the zero
-- point by the value of the cut at zero.
--
-- 右导数把割按 `0ℝ +ℝ h` 引用，两个受注目的点按 `expℝ 0ℝ` 与 `1ℝ` 引用；比较
-- 要的是按 `h` 引用的割、两个都按 `1ℝ` 引用的点。割由同余搬动，零点由割在零处
-- 的取值搬动。
right-res-shift : (h : RealI) (0<h : 0ℝ <ℝ h)
  (0≤0h : 0ℝ ≤ℝ 0ℝ +ℝ h) →
  ((expℝ (0ℝ +ℝ h) 0≤0h -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
     -ℝ (1ℝ *ℝ h))
  ≈ℝ ((expℝ h (<⇒≤ℝ 0<h) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
right-res-shift h 0<h 0≤0h =
  sub-cong (X -ℝ Z) (Y -ℝ 1ℝ) (1ℝ *ℝ h) (1ℝ *ℝ h)
    (≈ℝ-trans
      (sub-cong X Y Z Z X≈Y ≈ℝ-refl)
      (sub-cong Y Y Z 1ℝ ≈ℝ-refl expℝ-zero))
    ≈ℝ-refl
  where
    X : RealI
    X = expℝ (0ℝ +ℝ h) 0≤0h

    Y : RealI
    Y = expℝ h (<⇒≤ℝ 0<h)

    Z : RealI
    Z = expℝ 0ℝ (≤ℝ-refl {0ℝ})

    X≈Y : X ≈ℝ Y
    X≈Y = expℝ-cong (0ℝ +ℝ h) h 0≤0h (<⇒≤ℝ 0<h) (+ℝ-identityˡ h)

------------------------------------------------------------------------
-- The right half at the tolerance of the left half
--
-- 右半轴按左半轴的容差读出

-- The right derivative is quoted one precision step up, so that its
-- radius is the deeper one used on the left; its tolerance is then the
-- third-level precision, which the two lemmas below raise to the top one.
--
-- 右导数上提一个精度引用，使其半径与左侧所用更深的那一个相同；容差此时是第三层
-- 精度，由随后两个引理抬到顶层精度。
right-upper-raw : (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ E3 (k3 k)) →
  ((expℝ h (<⇒≤ℝ 0<h) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h)) ≤ℝ E3 k *ℝ h
right-upper-raw k h 0<h h<d =
  ≤ℝ-resp-≈ (right-res-shift h 0<h 0≤0h) ≈ℝ-refl
    (exp-deriv-upper (k3 k) h 0<h h<d 0≤0h)
  where
    0≤h : 0ℝ ≤ℝ h
    0≤h = <⇒≤ℝ 0<h

    0≤0h : 0ℝ ≤ℝ 0ℝ +ℝ h
    0≤0h = ≤ℝ-self-add 0ℝ h 0≤h

-- The lower side of the right half, at the same tolerance.
--
-- 右半轴的下侧，容差相同。
right-lower-raw : (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ E3 (k3 k)) →
  (0ℝ -ℝ (E3 k *ℝ h)) ≤ℝ
  ((expℝ h (<⇒≤ℝ 0<h) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
right-lower-raw k h 0<h h<d =
  ≤ℝ-resp-≈ ≈ℝ-refl (right-res-shift h 0<h 0≤0h)
    (exp-deriv-lower (k3 k) h 0<h 0≤0h)
  where
    0≤h : 0ℝ ≤ℝ h
    0≤h = <⇒≤ℝ 0<h

    0≤0h : 0ℝ ≤ℝ 0ℝ +ℝ h
    0≤0h = ≤ℝ-self-add 0ℝ h 0≤h

------------------------------------------------------------------------
-- The right half at the top tolerance
--
-- 右半轴按顶层容差读出

-- One copy of the third-level precision lies below the top one, so the
-- upper side can be multiplied up; the lower side is the same comparison
-- read through the antitone negation.
--
-- 第三层精度的一份不超过顶层精度，故上侧可以乘上去；下侧是同一个比较经反单调的
-- 取负读出。
right-upper : (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ E3 (k3 k)) →
  ((expℝ h (<⇒≤ℝ 0<h) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h)) ≤ℝ E0 k *ℝ h
right-upper k h 0<h h<d =
  ≤ℝ-trans (right-upper-raw k h 0<h h<d)
    (*ℝ-≤-mono (E3 k) (E0 k) h (E3≤E0 k) (<⇒≤ℝ 0<h))

-- The lower bound of the exponential quotient on the positive side.
--
-- 正侧指数商的下界。
right-lower : (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ E3 (k3 k)) →
  (0ℝ -ℝ (E0 k *ℝ h)) ≤ℝ
  ((expℝ h (<⇒≤ℝ 0<h) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
right-lower k h 0<h h<d =
  ≤ℝ-trans step1 (right-lower-raw k h 0<h h<d)
  where
    ally : E3 k *ℝ h ≤ℝ E0 k *ℝ h
    ally = *ℝ-≤-mono (E3 k) (E0 k) h (E3≤E0 k) (<⇒≤ℝ 0<h)

    step1 : (0ℝ -ℝ (E0 k *ℝ h)) ≤ℝ (0ℝ -ℝ (E3 k *ℝ h))
    step1 =
      ≤ℝ-resp-≈
        (≈ℝ-sym (+ℝ-identityˡ (negℝ (E0 k *ℝ h))))
        (≈ℝ-sym (+ℝ-identityˡ (negℝ (E3 k *ℝ h))))
        (negℝ-antitone (E3 k *ℝ h) (E0 k *ℝ h) ally)

------------------------------------------------------------------------
-- The two-sided derivative at the origin
--
-- 原点处的双侧导数

-- The bounds for one signed increment: the negative half is the left
-- derivative verbatim, the positive half is the right derivative read at
-- the deeper radius and the top tolerance.
--
-- 单个带符号增量的两条界：负半轴照搬左导数，正半轴取按更深半径与顶层容差读出的
-- 右导数。
exp-two-bounds : (k : ℕ) (h : RealI)
  (h<d : h <ℝ embedℚ (ε (k3 (k3 k))))
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 k))))
  (s : (h <ℝ 0ℝ) ⊎ (0ℝ <ℝ h)) →
  ( ((expSigned h s -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
      ≤ℝ embedℚ (ε k) *ℝ incr-size h s )
  × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ incr-size h s))
      ≤ℝ ((expSigned h s -ℝ 1ℝ) -ℝ (1ℝ *ℝ h)) )
exp-two-bounds k h h<d h>negd (inj₁ h<0) =
  proj₂ (proj₂ (exp-deriv-left k)) h h<0 h>negd
exp-two-bounds k h h<d h>negd (inj₂ 0<h) =
  right-upper k h 0<h h<d , right-lower k h 0<h h<d

-- The exponential has derivative one at the origin from both sides at
-- once, with the deeper of the two radii.
--
-- 指数在原点处两侧同时以壹为导数，半径取两者中更深的那一个。
exp-deriv-two-sided : DerivAt-dom expSigned 1ℝ 1ℝ
exp-deriv-two-sided k =
  ε (k3 (k3 k)) , 0<ε (k3 (k3 k)) , exp-two-bounds k

------------------------------------------------------------------------
-- Both sides at once
--
-- 两侧一并给出

-- The right-hand reading at a point of the domain and the left-hand
-- reading at the same point are combined by the framework lemma, each side
-- keeping the radius its own estimate needs.
--
-- 定义域一点处的右导数读法与同一点的左导数读法由框架引理合成，两侧各保留自己
-- 的估计所需的半径。
exp-deriv-two-sided-any : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAt-dom-at expℝ x 0≤x (expℝ x 0≤x)
exp-deriv-two-sided-any x 0≤x =
  deriv-two-sided expℝ x 0≤x (expℝ x 0≤x)
    (exp-deriv-any x 0≤x) (exp-deriv-left-any x 0≤x)

------------------------------------------------------------------------
-- Exponential of a strictly rising inner function
--
-- 严格上升内层的指数

-- The exponential differentiated at the inner value times the inner slope.
-- The inner rise supplies the right increment the outer derivative needs,
-- and congruence of the exponential carries the outer residual onto it.
--
-- 指数在内层取值处求导，再乘以内层斜率。内层上升提供外层导数所需的右增量，
-- 指数的同余则把外层残差搬到该处。
deriv-exp-comp :
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l : RealI) (0<l : 0ℝ <ℝ l)
  (0≤g : ∀ (y : RealI) (p : 0ℝ ≤ℝ y) → 0ℝ ≤ℝ g y p)
  (rise : ∀ (h : RealI) (0<h : 0ℝ <ℝ h) (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
            0ℝ <ℝ (g (x +ℝ h) 0≤x+h -ℝ g x 0≤x)) →
  (dg : DerivAtʳ-dom g x 0≤x l) →
  DerivAtʳ-dom (λ y p → expℝ (g y p) (0≤g y p)) x 0≤x
    (expℝ (g x 0≤x) (0≤g x 0≤x) *ℝ l)
deriv-exp-comp g x 0≤x l 0<l 0≤g rise dg =
  deriv-chain-pos expℝ g x 0≤x l (expℝ (g x 0≤x) (0≤g x 0≤x))
    0<l (expℝ-pos (g x 0≤x) (0≤g x 0≤x))
    (λ y y' p q y≈ → expℝ-cong y y' p q y≈)
    0≤g rise dg (exp-deriv-any (g x 0≤x) (0≤g x 0≤x))

------------------------------------------------------------------------
-- The exponential as a nonnegative inner function
--
-- 以指数作为非负内层

-- The exponential rises strictly, so its increment is a legitimate right
-- increment for the outer derivative.
--
-- 指数严格上升，故其增量可作为外层导数所需的右增量。
exp-rise : (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (h : RealI) (0<h : 0ℝ <ℝ h) (0≤x+h : 0ℝ ≤ℝ x +ℝ h)
  → 0ℝ <ℝ (expℝ (x +ℝ h) 0≤x+h -ℝ expℝ x 0≤x)
exp-rise x 0≤x h 0<h 0≤x+h =
  sub-pos-of-lt (expℝ x 0≤x) (expℝ (x +ℝ h) 0≤x+h)
    (expℝ-strict-mono x (x +ℝ h) 0≤x 0≤x+h (lt-self-add x h 0<h))

------------------------------------------------------------------------
-- The exponential of the exponential
--
-- 指数的指数

-- The inner exponential supplies both the rising increment and the slope,
-- and the outer derivative is the exponential evaluated at the inner value.
--
-- 内层指数同时提供上升增量与斜率，外层导数则是内层取值处的指数。
deriv-exp-exp : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → expℝ (expℝ y p) (expℝ-nonNeg y p)) x 0≤x
    (expℝ (expℝ x 0≤x) (expℝ-nonNeg x 0≤x) *ℝ expℝ x 0≤x)
deriv-exp-exp x 0≤x =
  deriv-exp-comp expℝ x 0≤x (expℝ x 0≤x) (expℝ-pos x 0≤x)
    expℝ-nonNeg (exp-rise x 0≤x) (exp-deriv-any x 0≤x)
