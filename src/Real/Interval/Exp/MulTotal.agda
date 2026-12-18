------------------------------------------------------------------------
-- Multiplicativity of the total rational exponential for arbitrary signs
--
-- 全定义域有理指数函数在任意符号下的乘法性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Exp.MulTotal where

open import Data.Rational using (ℚ; 0ℚ; _≤_; _<_; _+_; _-_; -_)
open import Data.Rational.Properties using
  (≤-reflexive; <⇒≤; <-cmp; +-mono-<-≤; neg-antimono-<; +-identityˡ
  ; neg-distrib-+; +-comm)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using
 (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using
  (neg-involutive; neg-0; neg-sub; sub-shift-cancel)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-cong)
open import Real.Interval.Elementary.ExpRat using (expℝ-at-rat; embed-nonNeg)
open import Real.Interval.Embed using (embedℚ-+)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.AddReal using (0≤add; expℝ-add-real)
open import Real.Interval.Exp.Approx using (expq-pos)
open import Real.Interval.Exp.Core using (expq)
open import Real.Interval.Exp.Full using
  (expq-total; expq-total-nonNeg; expq-total-pos; expq-total-neg-pos
  ; expq-total-as-inv)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Kit using (neg-of-nonpos)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-assoc; *ℝ-comm; *ℝ-identityʳ)
open import Real.Interval.Mul.Order using (pos*pos)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.Rational using (0≤sum)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos; recipℝ-cong; recipℝ-mul)

------------------------------------------------------------------------
-- Nonnegative exponents
--
-- 非负指数

-- The total exponential turns addition of non negative rationals into multiplication.
--
-- 全域指数把非负有理数的加法化为乘法。
expq-mul-nonNeg :
  (p q : ℚ) (0≤p : 0ℚ ≤ p) (0≤q : 0ℚ ≤ q) →
  expq-total (p + q) ≈ℝ expq-total p *ℝ expq-total q
expq-mul-nonNeg p q 0≤p 0≤q =
  beginℝ
    expq-total (p + q)
      ≈ℝ⟨ expq-total-nonNeg (p + q) (0≤sum p q 0≤p 0≤q) ⟩
    expq (p + q) (0≤sum p q 0≤p 0≤q)
      ≈ℝ⟨ ≈ℝ-sym (expℝ-at-rat (p + q) (0≤sum p q 0≤p 0≤q)) ⟩
    expℝ (embedℚ (p + q)) (embed-nonNeg (p + q) (0≤sum p q 0≤p 0≤q))
      ≈ℝ⟨ expℝ-cong (embedℚ (p + q)) (embedℚ p +ℝ embedℚ q)
             (embed-nonNeg (p + q) (0≤sum p q 0≤p 0≤q))
             (0≤add (embedℚ p) (embedℚ q)
               (embed-nonNeg p 0≤p) (embed-nonNeg q 0≤q))
             (embedℚ-+ p q) ⟩
    expℝ (embedℚ p +ℝ embedℚ q)
      (0≤add (embedℚ p) (embedℚ q) (embed-nonNeg p 0≤p) (embed-nonNeg q 0≤q))
      ≈ℝ⟨ expℝ-add-real (embedℚ p) (embed-nonNeg p 0≤p)
             (embedℚ q) (embed-nonNeg q 0≤q) ⟩
    expℝ (embedℚ p) (embed-nonNeg p 0≤p)
      *ℝ expℝ (embedℚ q) (embed-nonNeg q 0≤q)
      ≈ℝ⟨ *ℝ-cong (expℝ-at-rat p 0≤p) (expℝ-at-rat q 0≤q) ⟩
    expq p 0≤p *ℝ expq q 0≤q
      ≈ℝ⟨ *ℝ-cong (≈ℝ-sym (expq-total-nonNeg p 0≤p))
             (≈ℝ-sym (expq-total-nonNeg q 0≤q)) ⟩
    expq-total p *ℝ expq-total q
      ∎ℝ

------------------------------------------------------------------------
-- Reciprocal identities
--
-- 倒数恒等式

-- The reciprocal cancels a product factor, and a negated exponent is a reciprocal.
--
-- 倒数可消去乘积中的因子，负指数对应取倒数。
mul-absorb-recip : (a b : RealI) (0<b : 0ℝ <ℝ b) →
  (a *ℝ b) *ℝ recipℝ b 0<b ≈ℝ a
mul-absorb-recip a b 0<b =
  beginℝ
    (a *ℝ b) *ℝ recipℝ b 0<b
      ≈ℝ⟨ *ℝ-assoc a b (recipℝ b 0<b) ⟩
    a *ℝ (b *ℝ recipℝ b 0<b)
      ≈ℝ⟨ *ℝ-cong {x = a} {x' = a}
             {y = b *ℝ recipℝ b 0<b} {y' = 1ℝ}
             (≈ℝ-refl {x = a}) (*ℝ-inverse-pos b 0<b) ⟩
    a *ℝ 1ℝ
      ≈ℝ⟨ *ℝ-identityʳ a ⟩
    a
      ∎ℝ

-- A negative exponent is a reciprocal: `expq-total (- m)` is the reciprocal of `expq-total m`.
--
-- 负指数即取倒数：`expq-total (- m)` 是 `expq-total m` 的倒数。
recip-of-total-neg : (m : ℚ) (0<m : 0ℚ < m) →
  expq-total (- m) ≈ℝ recipℝ (expq-total m) (expq-total-pos m)
recip-of-total-neg m 0<m =
  ≈ℝ-trans (expq-total-neg-pos m 0<m)
    (recipℝ-cong (expq m (<⇒≤ 0<m)) (expq-total m)
      (expq-pos m (<⇒≤ 0<m)) (expq-total-pos m)
      (≈ℝ-sym (expq-total-nonNeg m (<⇒≤ 0<m))))

------------------------------------------------------------------------
-- One negative exponent
--
-- 单负指数

-- Negating a shifted difference and adding back recovers the shift.
--
-- 取负平移差再加回，还原该平移量。
neg-right-gap : (p m : ℚ) → (- (p + (- m))) + p ≡ m
neg-right-gap p m =
  begin
    - (p + (- m)) + p
      ≡⟨ cong (λ z → z + p) (neg-sub p m) ⟩
    (m - p) + p
      ≡⟨ sub-shift-cancel m p ⟩
    m
  ∎

-- Splitting the exponent at `m`: the exponential of `p` is the exponential of `p - m` multiplied by the exponential of `m`.
--
-- 在 `m` 处拆开指数：`p` 的指数等于 `p - m` 的指数乘上 `m` 的指数。
expq-neg-right-split :
  (p m : ℚ) (0≤p : 0ℚ ≤ p) (0<m : 0ℚ < m) (0≤s : 0ℚ ≤ p + (- m)) →
  expq-total p ≈ℝ expq-total (p + (- m)) *ℝ expq-total m
expq-neg-right-split p m 0≤p 0<m 0≤s =
  subst (λ r → expq-total r ≈ℝ expq-total (p + (- m)) *ℝ expq-total m)
    (sub-shift-cancel p m)
    (expq-mul-nonNeg (p + (- m)) m 0≤s (<⇒≤ 0<m))

-- The product law for one negative exponent, in the case where the shifted exponent stays nonnegative.
--
-- 单个负指数的乘法律，其中平移后的指数保持非负。
expq-mul-neg-right-nonNeg :
  (p m : ℚ) (0≤p : 0ℚ ≤ p) (0<m : 0ℚ < m) (0≤s : 0ℚ ≤ p + (- m)) →
  expq-total (p + (- m)) ≈ℝ expq-total p *ℝ expq-total (- m)
expq-mul-neg-right-nonNeg p m 0≤p 0<m 0≤s =
  beginℝ
    expq-total (p + (- m))
      ≈ℝ⟨ ≈ℝ-sym (mul-absorb-recip (expq-total (p + (- m)))
             (expq-total m) (expq-total-pos m)) ⟩
    (expq-total (p + (- m)) *ℝ expq-total m)
      *ℝ recipℝ (expq-total m) (expq-total-pos m)
      ≈ℝ⟨ *ℝ-cong
             {x = expq-total (p + (- m)) *ℝ expq-total m}
             {x' = expq-total p}
             {y = recipℝ (expq-total m) (expq-total-pos m)}
             {y' = recipℝ (expq-total m) (expq-total-pos m)}
             (≈ℝ-sym (expq-neg-right-split p m 0≤p 0<m 0≤s))
             (≈ℝ-refl {x = recipℝ (expq-total m) (expq-total-pos m)}) ⟩
    expq-total p *ℝ recipℝ (expq-total m) (expq-total-pos m)
      ≈ℝ⟨ *ℝ-cong
             {x = expq-total p} {x' = expq-total p}
             {y = recipℝ (expq-total m) (expq-total-pos m)}
             {y' = expq-total (- m)}
             (≈ℝ-refl {x = expq-total p})
             (≈ℝ-sym (recip-of-total-neg m 0<m)) ⟩
    expq-total p *ℝ expq-total (- m)
      ∎ℝ

-- Moving the negative part across: `expq-total m` is the exponential of the gap multiplied by the exponential of `p`.
--
-- 把负的部分移到另一侧：`expq-total m` 是缺口的指数乘上 `p` 的指数。
expq-neg-right-move :
  (p m : ℚ) (0≤p : 0ℚ ≤ p) (0<m : 0ℚ < m) (s<0 : p + (- m) < 0ℚ) →
  expq-total m ≈ℝ expq-total (- (p + (- m))) *ℝ expq-total p
expq-neg-right-move p m 0≤p 0<m s<0 =
  subst (λ r → expq-total r ≈ℝ expq-total (- (p + (- m))) *ℝ expq-total p)
    (neg-right-gap p m)
    (expq-mul-nonNeg (- (p + (- m))) p
      (neg-of-nonpos {x = p + (- m)} (<⇒≤ s<0)) 0≤p)

-- The same move with the gap inverted, so that the exponential of `m` leads.
--
-- 同样的移法但缺口取倒数，于是 `m` 的指数居于首位。
expq-neg-right-star :
  (p m : ℚ) (0≤p : 0ℚ ≤ p) (0<m : 0ℚ < m) (s<0 : p + (- m) < 0ℚ) →
  expq-total p ≈ℝ
  expq-total m *ℝ recipℝ (expq-total (- (p + (- m))))
    (expq-total-pos (- (p + (- m))))
expq-neg-right-star p m 0≤p 0<m s<0 =
  beginℝ
    expq-total p
      ≈ℝ⟨ ≈ℝ-sym (mul-absorb-recip (expq-total p)
             (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m))))) ⟩
    (expq-total p *ℝ expq-total (- (p + (- m)))) *ℝ recipℝ (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m))))
      ≈ℝ⟨ *ℝ-cong
             (*ℝ-comm (expq-total p) (expq-total (- (p + (- m)))))
             (≈ℝ-refl {x = recipℝ (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m))))}) ⟩
    (expq-total (- (p + (- m))) *ℝ expq-total p) *ℝ recipℝ (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m))))
      ≈ℝ⟨ *ℝ-cong
             (≈ℝ-sym (expq-neg-right-move p m 0≤p 0<m s<0))
             (≈ℝ-refl {x = recipℝ (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m))))}) ⟩
    expq-total m *ℝ recipℝ (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m))))
  ∎ℝ

-- Flipping the reciprocal: multiplying by the reciprocal of `expq-total m` equals the reciprocal of the gap.
--
-- 翻转倒数：乘上 `expq-total m` 的倒数，等于缺口的倒数。
expq-neg-flip :
  (p m : ℚ) (0≤p : 0ℚ ≤ p) (0<m : 0ℚ < m) (s<0 : p + (- m) < 0ℚ) →
  expq-total p *ℝ recipℝ (expq-total m) (expq-total-pos m)
  ≈ℝ recipℝ (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m))))
expq-neg-flip p m 0≤p 0<m s<0 =
  ≈ℝ-trans
    (*ℝ-cong
      {x = expq-total p}
      {x' = expq-total m *ℝ recipℝ (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m))))}
      {y = recipℝ (expq-total m) (expq-total-pos m)}
      {y' = recipℝ (expq-total m) (expq-total-pos m)}
      (expq-neg-right-star p m 0≤p 0<m s<0)
      (≈ℝ-refl {x = recipℝ (expq-total m) (expq-total-pos m)}))
    (≈ℝ-trans
      (*ℝ-cong
        {x = expq-total m *ℝ recipℝ (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m))))}
        {x' = recipℝ (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m)))) *ℝ expq-total m}
        {y = recipℝ (expq-total m) (expq-total-pos m)}
        {y' = recipℝ (expq-total m) (expq-total-pos m)}
        (*ℝ-comm (expq-total m)
          (recipℝ (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m))))))
        (≈ℝ-refl {x = recipℝ (expq-total m) (expq-total-pos m)}))
      (mul-absorb-recip (recipℝ (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m)))))
        (expq-total m) (expq-total-pos m)))

-- The remaining case, where the shifted exponent is negative, closed through the reciprocal form.
--
-- 剩下的情形：平移后的指数为负，经倒数形式闭合。
expq-mul-neg-right-neg :
  (p m : ℚ) (0≤p : 0ℚ ≤ p) (0<m : 0ℚ < m) (s<0 : p + (- m) < 0ℚ) →
  expq-total (p + (- m)) ≈ℝ expq-total p *ℝ expq-total (- m)
expq-mul-neg-right-neg p m 0≤p 0<m s<0 =
  beginℝ
    expq-total (p + (- m))
      ≈ℝ⟨ expq-total-as-inv (p + (- m)) s<0 ⟩
    recipℝ (expq (- (p + (- m))) (neg-of-nonpos {x = p + (- m)} (<⇒≤ s<0)))
      (expq-pos (- (p + (- m))) (neg-of-nonpos {x = p + (- m)} (<⇒≤ s<0)))
      ≈ℝ⟨ recipℝ-cong
             (expq (- (p + (- m))) (neg-of-nonpos {x = p + (- m)} (<⇒≤ s<0)))
             (expq-total (- (p + (- m))))
             (expq-pos (- (p + (- m))) (neg-of-nonpos {x = p + (- m)} (<⇒≤ s<0)))
             (expq-total-pos (- (p + (- m))))
             (≈ℝ-sym (expq-total-nonNeg (- (p + (- m))) (neg-of-nonpos {x = p + (- m)} (<⇒≤ s<0)))) ⟩
    recipℝ (expq-total (- (p + (- m)))) (expq-total-pos (- (p + (- m))))
      ≈ℝ⟨ ≈ℝ-sym (expq-neg-flip p m 0≤p 0<m s<0) ⟩
    expq-total p *ℝ recipℝ (expq-total m) (expq-total-pos m)
      ≈ℝ⟨ *ℝ-cong
             {x = expq-total p} {x' = expq-total p}
             {y = recipℝ (expq-total m) (expq-total-pos m)}
             {y' = expq-total (- m)}
             (≈ℝ-refl {x = expq-total p})
             (≈ℝ-sym (recip-of-total-neg m 0<m)) ⟩
    expq-total p *ℝ expq-total (- m)
      ∎ℝ

-- The three-way case split on the sign of `p - m`, each branch discharging the one-sided law.
--
-- 按 `p - m` 的符号三分，每一支都化归到单侧定律。
expq-mul-neg-right-branch :
  (p m : ℚ) (0≤p : 0ℚ ≤ p) (0<m : 0ℚ < m) →
  Tri (0ℚ < p + (- m)) (0ℚ ≡ p + (- m)) (p + (- m) < 0ℚ) →
  expq-total (p + (- m)) ≈ℝ expq-total p *ℝ expq-total (- m)
expq-mul-neg-right-branch p m 0≤p 0<m (tri< lt _ _) =
  expq-mul-neg-right-nonNeg p m 0≤p 0<m (<⇒≤ lt)
expq-mul-neg-right-branch p m 0≤p 0<m (tri≈ _ eq _) =
  expq-mul-neg-right-nonNeg p m 0≤p 0<m (≤-reflexive eq)
expq-mul-neg-right-branch p m 0≤p 0<m (tri> _ _ gt) =
  expq-mul-neg-right-neg p m 0≤p 0<m gt

-- The product law with one negative exponent, decided by comparing `p - m` with zero.
--
-- 含一个负指数的乘法律，由 `p - m` 与零的比较定夺。
expq-mul-neg-right :
  (p m : ℚ) (0≤p : 0ℚ ≤ p) (0<m : 0ℚ < m) →
  expq-total (p + (- m)) ≈ℝ expq-total p *ℝ expq-total (- m)
expq-mul-neg-right p m 0≤p 0<m =
  expq-mul-neg-right-branch p m 0≤p 0<m (<-cmp 0ℚ (p + (- m)))

------------------------------------------------------------------------
-- Two negative exponents
--
-- 双负指数

-- A negative rational has a positive negation.
--
-- 负有理数的取负为正。
zero-lt-neg : (p : ℚ) (p<0 : p < 0ℚ) → 0ℚ < - p
zero-lt-neg p p<0 = subst (λ z → z < - p) (sym neg-0) (neg-antimono-< p<0)

-- The sum of two positive rationals is positive.
--
-- 两个正有理数之和为正。
sum-pos : (r t : ℚ) (0<r : 0ℚ < r) (0<t : 0ℚ < t) → 0ℚ < r + t
sum-pos r t 0<r 0<t =
  subst (λ z → z < r + t) (+-identityˡ 0ℚ) (+-mono-<-≤ 0<r (<⇒≤ 0<t))

-- The negated sum exponentiates to the reciprocal of the sum.
--
-- 取负的和，其指数是和的倒数。
neg-sum-inv : (r t : ℚ) (0<r : 0ℚ < r) (0<t : 0ℚ < t) →
  expq-total (- (r + t)) ≈ℝ recipℝ (expq-total (r + t)) (expq-total-pos (r + t))
neg-sum-inv r t 0<r 0<t = recip-of-total-neg (r + t) (sum-pos r t 0<r 0<t)

-- Two negative exponents: the exponential of the negated sum splits into the product of the two reciprocals.
--
-- 两个负指数：取负之和的指数拆成两个倒数之积。
neg-neg-step :
  (r t : ℚ) (0<r : 0ℚ < r) (0<t : 0ℚ < t) →
  expq-total (- (r + t)) ≈ℝ expq-total (- r) *ℝ expq-total (- t)
neg-neg-step r t 0<r 0<t =
  beginℝ
    expq-total (- (r + t))
      ≈ℝ⟨ neg-sum-inv r t 0<r 0<t ⟩
    recipℝ (expq-total (r + t)) (expq-total-pos (r + t))
      ≈ℝ⟨ recipℝ-cong (expq-total (r + t))
             (expq-total r *ℝ expq-total t)
             (expq-total-pos (r + t))
             (pos*pos (expq-total r) (expq-total t) (expq-total-pos r) (expq-total-pos t))
             (expq-mul-nonNeg r t (<⇒≤ 0<r) (<⇒≤ 0<t)) ⟩
    recipℝ (expq-total r *ℝ expq-total t)
      (pos*pos (expq-total r) (expq-total t) (expq-total-pos r) (expq-total-pos t))
      ≈ℝ⟨ recipℝ-mul (expq-total r) (expq-total t) (expq-total-pos r) (expq-total-pos t) ⟩
    recipℝ (expq-total r) (expq-total-pos r)
      *ℝ recipℝ (expq-total t) (expq-total-pos t)
      ≈ℝ⟨ *ℝ-cong (≈ℝ-sym (recip-of-total-neg r 0<r))
             (≈ℝ-sym (recip-of-total-neg t 0<t)) ⟩
    expq-total (- r) *ℝ expq-total (- t)
      ∎ℝ

-- The product law for two negative exponents, after rewriting the sum of the negations.
--
-- 两个负指数的乘法律，先把两个取负之和改写。
expq-mul-neg-neg :
  (r t : ℚ) (0<r : 0ℚ < r) (0<t : 0ℚ < t) →
  expq-total ((- r) + (- t)) ≈ℝ expq-total (- r) *ℝ expq-total (- t)
expq-mul-neg-neg r t 0<r 0<t =
  subst (λ s → expq-total s ≈ℝ expq-total (- r) *ℝ expq-total (- t))
    (neg-distrib-+ r t) (neg-neg-step r t 0<r 0<t)

------------------------------------------------------------------------
-- Assembly
--
-- 总装

-- Equal exponents give equivalent total exponentials.
--
-- 相等指数给出等价的全域指数。
expq-total-transport : (s s' : ℚ) (s'≡s : s' ≡ s) →
  expq-total s ≈ℝ expq-total s'
expq-total-transport s s' s'≡s =
  subst (λ r → expq-total r ≈ℝ expq-total s') s'≡s
    (≈ℝ-refl {x = expq-total s'})

-- The mixed case with a nonnegative first exponent, transported to the one-sided form.
--
-- 首个指数非负的混合情形，搬运到单侧形式。
expq-mul-pos-neg : (p q : ℚ) (0≤p : 0ℚ ≤ p) (q<0 : q < 0ℚ) →
  expq-total (p + q) ≈ℝ expq-total p *ℝ expq-total q
expq-mul-pos-neg p q 0≤p q<0 =
  beginℝ
    expq-total (p + q)
      ≈ℝ⟨ expq-total-transport (p + q) (p + (- (- q)))
             (cong (λ z → p + z) (neg-involutive q)) ⟩
    expq-total (p + (- (- q)))
      ≈ℝ⟨ expq-mul-neg-right p (- q) 0≤p (zero-lt-neg q q<0) ⟩
    expq-total p *ℝ expq-total (- (- q))
      ≈ℝ⟨ *ℝ-cong
             (≈ℝ-refl {x = expq-total p})
             (expq-total-transport (- (- q)) q (sym (neg-involutive q))) ⟩
    expq-total p *ℝ expq-total q
  ∎ℝ

-- The mixed case with a negative first exponent, swapped by commutativity and carried to the one-sided form.
--
-- 首个指数为负的混合情形，经交换律换序后搬运到单侧形式。
expq-mul-neg-pos : (p q : ℚ) (p<0 : p < 0ℚ) (0≤q : 0ℚ ≤ q) →
  expq-total (p + q) ≈ℝ expq-total p *ℝ expq-total q
expq-mul-neg-pos p q p<0 0≤q =
  beginℝ
    expq-total (p + q)
      ≈ℝ⟨ expq-total-transport (p + q) (q + (- (- p)))
             (trans (cong (λ z → q + z) (neg-involutive p)) (+-comm q p)) ⟩
    expq-total (q + (- (- p)))
      ≈ℝ⟨ expq-mul-neg-right q (- p) 0≤q (zero-lt-neg p p<0) ⟩
    expq-total q *ℝ expq-total (- (- p))
      ≈ℝ⟨ *ℝ-cong
             (≈ℝ-refl {x = expq-total q})
             (expq-total-transport (- (- p)) p (sym (neg-involutive p))) ⟩
    expq-total q *ℝ expq-total p
      ≈ℝ⟨ *ℝ-comm (expq-total q) (expq-total p) ⟩
    expq-total p *ℝ expq-total q
  ∎ℝ

-- Two negative exponents, transported to the law for double negative exponents.
--
-- 两个负指数，搬运到双负指数的定律。
expq-mul-neg-neg-case : (p q : ℚ) (p<0 : p < 0ℚ) (q<0 : q < 0ℚ) →
  expq-total (p + q) ≈ℝ expq-total p *ℝ expq-total q
expq-mul-neg-neg-case p q p<0 q<0 =
  beginℝ
    expq-total (p + q)
      ≈ℝ⟨ expq-total-transport (p + q) ((- (- p)) + (- (- q)))
             (cong₂ _+_ (neg-involutive p) (neg-involutive q)) ⟩
    expq-total ((- (- p)) + (- (- q)))
      ≈ℝ⟨ expq-mul-neg-neg (- p) (- q) (zero-lt-neg p p<0) (zero-lt-neg q q<0) ⟩
    expq-total (- (- p)) *ℝ expq-total (- (- q))
      ≈ℝ⟨ *ℝ-cong
             (expq-total-transport (- (- p)) p (sym (neg-involutive p)))
             (expq-total-transport (- (- q)) q (sym (neg-involutive q))) ⟩
    expq-total p *ℝ expq-total q
  ∎ℝ

-- The nine combinations of signs, each discharged by a law already proved.
--
-- 符号的九种组合，各自由已证的定律消去。
expq-mul-branch :
  (p q : ℚ) →
  Tri (0ℚ < p) (0ℚ ≡ p) (p < 0ℚ) → Tri (0ℚ < q) (0ℚ ≡ q) (q < 0ℚ) →
  expq-total (p + q) ≈ℝ expq-total p *ℝ expq-total q
expq-mul-branch p q (tri< lp _ _) (tri< lq _ _) =
  expq-mul-nonNeg p q (<⇒≤ lp) (<⇒≤ lq)
expq-mul-branch p q (tri< lp _ _) (tri≈ _ eq _) =
  expq-mul-nonNeg p q (<⇒≤ lp) (≤-reflexive eq)
expq-mul-branch p q (tri< lp _ _) (tri> _ _ gq) =
  expq-mul-pos-neg p q (<⇒≤ lp) gq
expq-mul-branch p q (tri≈ _ eq _) (tri< lq _ _) =
  expq-mul-nonNeg p q (≤-reflexive eq) (<⇒≤ lq)
expq-mul-branch p q (tri≈ _ eq _) (tri≈ _ eqq _) =
  expq-mul-nonNeg p q (≤-reflexive eq) (≤-reflexive eqq)
expq-mul-branch p q (tri≈ _ eq _) (tri> _ _ gq) =
  expq-mul-pos-neg p q (≤-reflexive eq) gq
expq-mul-branch p q (tri> _ _ gp) (tri< lq _ _) =
  expq-mul-neg-pos p q gp (<⇒≤ lq)
expq-mul-branch p q (tri> _ _ gp) (tri≈ _ eqq _) =
  expq-mul-neg-pos p q gp (≤-reflexive eqq)
expq-mul-branch p q (tri> _ _ gp) (tri> _ _ gq) =
  expq-mul-neg-neg-case p q gp gq

-- The unrestricted product law, decided by comparing each exponent with zero.
--
-- 无限定的乘法律，由两个指数各自与零比较定夺。
expq-mul-total : (p q : ℚ) →
  expq-total (p + q) ≈ℝ expq-total p *ℝ expq-total q
expq-mul-total p q = expq-mul-branch p q (<-cmp 0ℚ p) (<-cmp 0ℚ q)
