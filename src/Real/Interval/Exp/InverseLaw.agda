------------------------------------------------------------------------
-- The signed exponential against its reciprocal
--
-- 带符号指数与其倒数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Exp.InverseLaw where

open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; negℝ)
open import Real.Interval.ArithLaws using (negℝ-0ℝ; negℝ-negℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using
  (expℝ-cong; expℝ-pos; expℝ-zero)
open import Real.Interval.Elementary.ExpNeg using (nonNeg-neg)
open import Real.Interval.Elementary.ExpSigned using
  (expℝ-same; expℝ'; negℝ-antitone; 0<-negℝ)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-identityˡ)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using (≈-neg)
open import Real.Interval.Order using (_<ℝ_; <-irrefl; <-trans)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (≤ℝ-refl; <⇒≤ℝ; ≤ℝ-antisym; ≤ℝ-resp-≈)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-cong)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Two signs forcing zero
--
-- 两个符号迫使点为零

-- A point that is non-negative together with its negation is zero: the
-- negation is non-positive, so the two non-strict bounds meet.
--
-- 非负的点与其取负皆非负时为非负之零：取负即非正，两个非严格界相遇。
zero-of-both-sides :
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (0≤nx : 0ℝ ≤ℝ negℝ x) → x ≈ℝ 0ℝ
zero-of-both-sides x 0≤x 0≤nx =
  ≈ℝ-sym
    (≤ℝ-antisym 0≤x
      (≤ℝ-resp-≈ (negℝ-negℝ x) negℝ-0ℝ (negℝ-antitone 0ℝ (negℝ x) 0≤nx)))

-- Negation carries zero to zero.
--
-- 取负把零送到零。
negℝ-zero : (x : RealI) → x ≈ℝ 0ℝ → negℝ x ≈ℝ 0ℝ
negℝ-zero x x≈0 = ≈ℝ-trans (≈-neg x≈0) negℝ-0ℝ

-- The cut at a point that is zero is one, whatever witness of
-- non-negativity it is handed.
--
-- 零处的割为一，无论交给它哪个非负性见证。
expℝ-zero-of :
  (a : RealI) (0≤a : 0ℝ ≤ℝ a) → a ≈ℝ 0ℝ → expℝ a 0≤a ≈ℝ 1ℝ
expℝ-zero-of a 0≤a a≈0 =
  ≈ℝ-trans (expℝ-cong a 0ℝ 0≤a (≤ℝ-refl {0ℝ}) a≈0) expℝ-zero

------------------------------------------------------------------------
-- The cut times the reciprocal
--
-- 割与倒数之积

-- The cut at a point times the reciprocal of the cut at a point with the
-- same value is one: the reciprocal is transported across the equality of
-- cuts first, then cancelled against its own argument.
--
-- 点处的割乘以取同值之点的割的倒数等于一：先把倒数沿割的相等搬过去，再与其
-- 自身的被除数相消。
exp-mul-recip :
  (a b : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤b : 0ℝ ≤ℝ b) →
  expℝ b 0≤b ≈ℝ expℝ a 0≤a →
  expℝ a 0≤a *ℝ recipℝ (expℝ b 0≤b) (expℝ-pos b 0≤b) ≈ℝ 1ℝ
exp-mul-recip a b 0≤a 0≤b b≈a =
  ≈ℝ-trans
    (*ℝ-cong ≈ℝ-refl
      (recipℝ-cong (expℝ b 0≤b) (expℝ a 0≤a)
        (expℝ-pos b 0≤b) (expℝ-pos a 0≤a) b≈a))
    (*ℝ-inverse-pos (expℝ a 0≤a) (expℝ-pos a 0≤a))

-- The same with the two factors exchanged, where the reciprocal is
-- cancelled after commuting the product.
--
-- 同一命题，两因子交换：倒数在乘积交换之后相消。
recip-mul-exp :
  (a b : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤b : 0ℝ ≤ℝ b) →
  expℝ a 0≤a ≈ℝ expℝ b 0≤b →
  recipℝ (expℝ a 0≤a) (expℝ-pos a 0≤a) *ℝ expℝ b 0≤b ≈ℝ 1ℝ
recip-mul-exp a b 0≤a 0≤b a≈b =
  beginℝ
    recipℝ (expℝ a 0≤a) (expℝ-pos a 0≤a) *ℝ expℝ b 0≤b
      ≈ℝ⟨ *ℝ-cong
             (recipℝ-cong (expℝ a 0≤a) (expℝ b 0≤b)
               (expℝ-pos a 0≤a) (expℝ-pos b 0≤b) a≈b)
             ≈ℝ-refl ⟩
    recipℝ (expℝ b 0≤b) (expℝ-pos b 0≤b) *ℝ expℝ b 0≤b
      ≈ℝ⟨ *ℝ-comm (recipℝ (expℝ b 0≤b) (expℝ-pos b 0≤b))
             (expℝ b 0≤b) ⟩
    expℝ b 0≤b *ℝ recipℝ (expℝ b 0≤b) (expℝ-pos b 0≤b)
      ≈ℝ⟨ *ℝ-inverse-pos (expℝ b 0≤b) (expℝ-pos b 0≤b) ⟩
    1ℝ ∎ℝ

------------------------------------------------------------------------
-- The value at a point times the value at its negation
--
-- 点处的值与其取负处的值之积

-- The signed exponential at a point times the signed exponential at the
-- negation of that point is one, for every pair of sign data. The case in
-- which both the point and its negation are non-negative forces the point
-- to zero, where both values are one; the case with two negative
-- negations is contradictory; the remaining two are the two laws of the
-- reciprocal.
--
-- 点处的带符号指数乘以该点取负处的带符号指数等于一，对任意一对符号数据成立。
-- 点与其取负皆非负时，该点必为零，两处的值皆为一；两支的取负皆负时矛盾；
-- 其余两支即倒数的两条定律。
expℝ'-mul-neg :
  (x : RealI) (sx : (0ℝ ≤ℝ x) ⊎ (x <ℝ 0ℝ))
  (sn : (0ℝ ≤ℝ negℝ x) ⊎ (negℝ x <ℝ 0ℝ)) →
  expℝ' x sx *ℝ expℝ' (negℝ x) sn ≈ℝ 1ℝ
expℝ'-mul-neg x (inj₁ 0≤x) (inj₁ 0≤nx) =
  ≈ℝ-trans
    (*ℝ-cong
      (expℝ-zero-of x 0≤x (zero-of-both-sides x 0≤x 0≤nx))
      (expℝ-zero-of (negℝ x) 0≤nx
        (negℝ-zero x (zero-of-both-sides x 0≤x 0≤nx))))
    (*ℝ-identityˡ 1ℝ)
expℝ'-mul-neg x (inj₁ 0≤x) (inj₂ nx<0) =
  exp-mul-recip x (negℝ (negℝ x)) 0≤x
    (nonNeg-neg (negℝ x) (<⇒≤ℝ nx<0))
    (expℝ-cong (negℝ (negℝ x)) x
      (nonNeg-neg (negℝ x) (<⇒≤ℝ nx<0)) 0≤x (negℝ-negℝ x))
expℝ'-mul-neg x (inj₂ x<0) (inj₁ 0≤nx) =
  recip-mul-exp (negℝ x) (negℝ x)
    (nonNeg-neg x (<⇒≤ℝ x<0)) 0≤nx
    (expℝ-same (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)) 0≤nx)
expℝ'-mul-neg x (inj₂ x<0) (inj₂ nx<0) =
  ⊥-elim (<-irrefl 0ℝ (<-trans (0<-negℝ x x<0) nx<0))
