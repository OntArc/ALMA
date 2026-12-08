------------------------------------------------------------------------
-- The power law under the left reading
--
-- 左读法下的幂律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.PowLeft where

open import Data.Nat using (ℕ; zero; suc)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_)
open import Real.Interval.Derivative.Band using (nonNeg-add)
open import Real.Interval.Derivative.ProductBand using (band-self)
open import Real.Interval.Derivative.Domain using (DerivAtˡ-dom-at)
open import Real.Interval.Derivative.LawsLeft using
  (deriv-congˡ; deriv-const-domˡ; deriv-id-domˡ)
open import Real.Interval.Derivative.MulLeft using (deriv-mul-monoˡ)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (≈ℝ-refl)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-identityʳ)
open import Real.Interval.Mul.Order using (*ℝ-nonNeg; +ℝ-cong)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ; ≤ℝ-refl)
open import Real.Interval.Pow using (_^ℝ_)

------------------------------------------------------------------------
-- The slope recursion of the power law
--
-- 幂律的斜率递归

-- The slope at the successor level is the value of the current level plus the
-- base multiplied by the slope below, the shape the product rule returns when
-- the second factor is the identity.
--
-- 后继层的斜率是当前层的值加上底数与低一层斜率之积，正是乘积律在第二个因子
-- 取恒等映射时返回的形状。
dslope : (x : RealI) → ℕ → RealI
dslope x zero = 0ℝ
dslope x (suc n) = x ^ℝ n +ℝ x *ℝ dslope x n

------------------------------------------------------------------------
-- Non-negativity of the power and of its slope
--
-- 幂与其斜率的非负性

-- A non-negative base has non-negative powers.
--
-- 非负底数的各次幂非负。
pow-nonNeg : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) → 0ℝ ≤ℝ x ^ℝ n
pow-nonNeg x 0≤x zero = <⇒≤ℝ 0ℝ<ℝ1ℝ
pow-nonNeg x 0≤x (suc n) =
  *ℝ-nonNeg (x ^ℝ n) x (pow-nonNeg x 0≤x n) 0≤x

-- The slope recursion is a sum of such products and stays non-negative with
-- the base.
--
-- 斜率递归是这样的乘积之和，随底数一同非负。
dslope-nonNeg : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) → 0ℝ ≤ℝ dslope x n
dslope-nonNeg x 0≤x zero = ≤ℝ-refl
dslope-nonNeg x 0≤x (suc n) =
  nonNeg-add (x ^ℝ n) (x *ℝ dslope x n)
    (pow-nonNeg x 0≤x n)
    (*ℝ-nonNeg x (dslope x n) 0≤x (dslope-nonNeg x 0≤x n))

------------------------------------------------------------------------
-- The power law
--
-- 幂律

-- Induction on the exponent: the zeroth power is constant one, and the step
-- feeds the identity into the product rule with the lower power as the other
-- factor; the slope the rule returns is rewritten to the recursion's shape.
--
-- 对指数归纳：零次幂为常值一，后继步把恒等映射与低一层的幂送进乘积律；
-- 乘积律返回的斜率改写为递归本身的形状。
deriv-pow-domˡ : (n : ℕ) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtˡ-dom-at (λ y p → y ^ℝ n) x 0≤x (dslope x n)
deriv-pow-domˡ zero x 0≤x = deriv-const-domˡ 1ℝ x 0≤x
deriv-pow-domˡ (suc n) x 0≤x =
  deriv-congˡ (λ y p → y ^ℝ suc n) x 0≤x
    (x ^ℝ n *ℝ 1ℝ +ℝ x *ℝ dslope x n)
    (x ^ℝ n +ℝ x *ℝ dslope x n)
    (+ℝ-cong (*ℝ-identityʳ (x ^ℝ n)) ≈ℝ-refl)
    (deriv-mul-monoˡ (λ y p → y ^ℝ n) (λ y p → y) x 0≤x
      (dslope x n) (dslope x n) 1ℝ 1ℝ
      (band-self (dslope x n) (dslope-nonNeg x 0≤x n))
      (band-self 1ℝ (<⇒≤ℝ 0ℝ<ℝ1ℝ))
      (dslope-nonNeg x 0≤x n) (<⇒≤ℝ 0ℝ<ℝ1ℝ)
      (x ^ℝ n) x (pow-nonNeg x 0≤x n) 0≤x
      (band-self (x ^ℝ n) (pow-nonNeg x 0≤x n)) (band-self x 0≤x)
      (deriv-id-domˡ x 0≤x)
      (deriv-pow-domˡ n x 0≤x))
