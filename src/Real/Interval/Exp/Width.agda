------------------------------------------------------------------------
-- Exp: width estimates for the total exponential
--
-- Exp：全指数的宽度估计
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Exp.Width where

open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_)
  renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-reflexive; ≤-refl; ≤-trans; <⇒≤; +-mono-≤; +-identityˡ; +-identityʳ
  ; +-inverseˡ; <-irrefl; <-≤-trans; ≤-<-trans)
open import Relation.Binary.PropositionalEquality using (refl; sym; subst; subst₂)

open import Real.Interval using (RealI; embedℚ; δ; δ-pos)
open import Real.Archimedean using (le-add-right)
open import Real.IntervalEquiv using (l; u; width)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Embed using (embedℚ-*)
open import Real.Interval.Exp.Core using (expPartial)
open import Real.Interval.Exp.Full using
  (expq-total; expq-total-mono; expq-total-zero; expq-total-pos)
open import Real.Interval.Exp.TotalLip using (expq-total-lip-shift)
open import Real.Interval.Exp.MulTotal using (expq-mul-total)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-distribˡ-+; *ℝ-identityʳ)
open import Real.Interval.Mul.Order using (+ℝ-cong; *ℝ-≤-mono)
open import Real.Interval.Node using (l-dyadic; u-dyadic)
open import Real.Interval.OrderLe using (≤ℝ-resp-≈; ≤ℝ-refl; ≤ℝ-+-monoˡ; <⇒≤ℝ)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.Rational using (plus-diff)

------------------------------------------------------------------------
-- Shift estimate at the origin
--
-- 原点的移位估计

-- The exponential increment from zero is bounded by the rational
-- radius times the Lipschitz constant.
--
-- 从零点出发的指数增量被有理半径乘 Lipschitz 常数界住。
expq-total-shift-zero :
  (h : ℚ) (0≤h : 0ℚ ≤ h) (C : ℚ)
  (bnd : (j : ℕ) → expPartial h j ≤ C)
  → expq-total h ≤ℝ 1ℝ +ℝ embedℚ (h * (1ℚ + C))
expq-total-shift-zero h 0≤h C bnd =
  subst (λ z → expq-total z ≤ℝ 1ℝ +ℝ embedℚ (h * (1ℚ + C))) (+-identityˡ h)
    (≤ℝ-resp-≈ ≈ℝ-refl (+ℝ-cong expq-total-zero ≈ℝ-refl)
      (expq-total-lip-shift 0ℚ h (≤-reflexive refl) 0≤h C (λ j → subst (λ z → expPartial z j ≤ C) (sym (+-identityˡ h)) (bnd j))))

------------------------------------------------------------------------
-- Collapsing a non-positive base
--
-- 非正底数的塌缩

-- A non-positive base can be dropped from the shift, leaving the
-- increment alone.
--
-- 非正底数可从移位中删去，只剩增量。
expq-total-drop-base :
  (p h : ℚ) (p≤0 : p ≤ 0ℚ)
  → expq-total (p + h) ≤ℝ expq-total h
expq-total-drop-base p h p≤0 =
  expq-total-mono (p + h) h
    (≤-trans (+-mono-≤ p≤0 (≤-reflexive refl)) (≤-reflexive (+-identityˡ h)))

------------------------------------------------------------------------
-- Rational embedding is non-negative
--
-- 有理嵌入非负

-- The embedding of a non-negative rational is a non-negative real. A
-- witness of the contrary would force the level radius below its own
-- negation.
--
-- 非负有理数的嵌入是非负实数。若相反的见证存在，则层半径会小于其
-- 自身的相反数。
embedℚ-nonneg : (q : ℚ) → 0ℚ ≤ q → 0ℝ ≤ℝ embedℚ q
embedℚ-nonneg q 0≤q (n , h) = <-irrefl refl (<-≤-trans h₄ h₃)
  where
  h' : δ n + q < neg (δ n) + 0ℚ
  h' = subst₂ _<_ (u-dyadic q n) (l-dyadic 0ℚ n) h

  h₁ : δ n + 0ℚ < neg (δ n) + 0ℚ
  h₁ = ≤-<-trans (+-mono-≤ (≤-refl {δ n}) 0≤q) h'

  h₂ : δ n < neg (δ n)
  h₂ = subst₂ _<_ (+-identityʳ (δ n)) (+-identityʳ (neg (δ n))) h₁

  h₃ : δ n + δ n ≤ 0ℚ
  h₃ = subst (λ z → δ n + δ n ≤ z) (+-inverseˡ (δ n))
         (+-mono-≤ (<⇒≤ h₂) (≤-refl {δ n}))

  h₄ : 0ℚ < δ n + δ n
  h₄ = <-≤-trans (δ-pos n) (le-add-right (δ n) (δ n) (<⇒≤ (δ-pos n)))

------------------------------------------------------------------------
-- Multiplicative width estimate
--
-- 乘性宽度估计

-- The increment of the total exponential is bounded by the base value
-- plus the rational radius scaled by a ceiling of the base and by the
-- multiplicative constant of the radius.
--
-- 全指数的增量被底值加上「半径乘底数上界乘半径常数」的有理量界住。
expq-total-add-lip :
  (p h y E : ℚ) (0≤y : 0ℚ ≤ y)
  (hlip : expq-total h ≤ℝ 1ℝ +ℝ embedℚ y)
  (ceil : expq-total p ≤ℝ embedℚ E)
  → expq-total (p + h) ≤ℝ expq-total p +ℝ embedℚ (E * y)
expq-total-add-lip p h y E 0≤y hlip ceil =
  ≤ℝ-trans (≤ℝ-resp-≈ (≈ℝ-sym (expq-mul-total p h)) (≈ℝ-refl) prod-le) dist-le
  where
  0≤P : 0ℝ ≤ℝ expq-total p
  0≤P = <⇒≤ℝ (expq-total-pos p)

  0≤E : 0ℝ ≤ℝ embedℚ y
  0≤E = embedℚ-nonneg y 0≤y

  prod-le : expq-total p *ℝ expq-total h ≤ℝ expq-total p *ℝ (1ℝ +ℝ embedℚ y)
  prod-le =
    ≤ℝ-resp-≈ (*ℝ-comm (expq-total h) (expq-total p))
      (*ℝ-comm (1ℝ +ℝ embedℚ y) (expq-total p))
      (*ℝ-≤-mono (expq-total h) (1ℝ +ℝ embedℚ y) (expq-total p) hlip 0≤P)

  expand : expq-total p *ℝ (1ℝ +ℝ embedℚ y)
         ≈ℝ expq-total p +ℝ expq-total p *ℝ embedℚ y
  expand = ≈ℝ-trans (*ℝ-distribˡ-+ (expq-total p) 1ℝ (embedℚ y))
             (+ℝ-cong (*ℝ-identityʳ (expq-total p)) ≈ℝ-refl)

  scaled : expq-total p *ℝ embedℚ y ≤ℝ embedℚ (E * y)
  scaled = ≤ℝ-resp-≈ (≈ℝ-refl) (≈ℝ-sym (embedℚ-* E y))
             (*ℝ-≤-mono (expq-total p) (embedℚ E) (embedℚ y) ceil 0≤E)

  dist-le : expq-total p *ℝ (1ℝ +ℝ embedℚ y)
          ≤ℝ expq-total p +ℝ embedℚ (E * y)
  dist-le = ≤ℝ-resp-≈ (≈ℝ-sym expand) (≈ℝ-refl)
              (≤ℝ-+-monoˡ {x = expq-total p *ℝ embedℚ y}
                          {y = embedℚ (E * y)}
                          {z = expq-total p} scaled)

------------------------------------------------------------------------
-- Width estimate for an interval
--
-- 区间的宽度估计

-- The total exponential at the upper endpoint is bounded by its value
-- at the lower endpoint plus the ceiling times the rational radius.
--
-- 上端点的全指数被「下端点取值加上底数上界乘有理半径」界住。
expq-total-width :
  (x : RealI) (E y : ℚ) (n : ℕ) (0≤y : 0ℚ ≤ y)
  (hlip : expq-total (width x n) ≤ℝ 1ℝ +ℝ embedℚ y)
  (ceil : expq-total (l x n) ≤ℝ embedℚ E)
  → expq-total (u x n) ≤ℝ expq-total (l x n) +ℝ embedℚ (E * y)
expq-total-width x E y n 0≤y hlip ceil =
  subst (λ z → expq-total z ≤ℝ expq-total (l x n) +ℝ embedℚ (E * y))
    (plus-diff (l x n) (u x n))
    (expq-total-add-lip (l x n) (width x n) y E 0≤y hlip ceil)
