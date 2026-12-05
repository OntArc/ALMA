------------------------------------------------------------------------
-- Derivatives of monomials and binomials
--
-- 单项式与二项式的导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Poly where

open import Data.Nat using (ℕ; zero; suc)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-identityʳ)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Pow using
  (pslope; pslope-zero; deriv-pow-const; deriv-const-dom)
open import Real.Interval.Derivative.PowDom using (deriv-pow-pos; deriv-pow-zero)
open import Real.Interval.Derivative.Laws using
  (deriv-const-mul; deriv-const-mul-neg; deriv-sum-dom; deriv-cong
  ; deriv-fun-cong)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-zeroʳ; *ℝ-identityʳ)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ; ≤ℝ-refl)
open import Real.Interval.Pow using (_^ℝ_; ^ℝ-one)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Coefficient times the slope of a power
--
-- 系数乘以幂的斜率

-- The slope of c·x^n, with the zeroth exponent flattened to zero so that a
-- constant monomial keeps a constant slope.
--
-- c·x^n 的斜率，零次幂归约为零，使常值单项式保持常值斜率。
dslope : RealI → RealI → ℕ → RealI
dslope c x zero = 0ℝ
dslope c x (suc n) = c *ℝ pslope x n

------------------------------------------------------------------------
-- Monomials
--
-- 单项式

-- A monomial with a non-negative coefficient has the coefficient times the
-- power's slope as its derivative.
--
-- 系数非负的单项式以系数乘以幂的斜率作为导数。
deriv-monomial : (c : RealI) (0≤c : 0ℝ ≤ℝ c) (n : ℕ) (x : RealI) (0<x : 0ℝ <ℝ x) →
  DerivAtʳ-dom (λ y p → c *ℝ (y ^ℝ n)) x (<⇒≤ℝ 0<x) (dslope c x n)
deriv-monomial c 0≤c zero x 0<x =
  deriv-cong (λ y p → c *ℝ (y ^ℝ 0)) x (<⇒≤ℝ 0<x) (c *ℝ 0ℝ) 0ℝ
    (*ℝ-zeroʳ c)
    (deriv-const-mul (λ y p → y ^ℝ 0) x (<⇒≤ℝ 0<x) 0ℝ c 0≤c
      (deriv-pow-const x (<⇒≤ℝ 0<x)))
deriv-monomial c 0≤c (suc n) x 0<x =
  deriv-const-mul (λ y p → y ^ℝ suc n) x (<⇒≤ℝ 0<x) (pslope x n) c 0≤c
    (deriv-pow-pos x (<⇒≤ℝ 0<x) 0<x n)

-- The same monomial with a non-positive coefficient.
--
-- 同一单项式，系数非正。
deriv-monomial-neg : (c : RealI) (c≤0 : c ≤ℝ 0ℝ) (n : ℕ) (x : RealI)
  (0<x : 0ℝ <ℝ x) →
  DerivAtʳ-dom (λ y p → c *ℝ (y ^ℝ n)) x (<⇒≤ℝ 0<x) (dslope c x n)
deriv-monomial-neg c c≤0 zero x 0<x =
  deriv-cong (λ y p → c *ℝ (y ^ℝ 0)) x (<⇒≤ℝ 0<x) (c *ℝ 0ℝ) 0ℝ
    (*ℝ-zeroʳ c)
    (deriv-const-mul-neg (λ y p → y ^ℝ 0) x (<⇒≤ℝ 0<x) 0ℝ c c≤0
      (deriv-pow-const x (<⇒≤ℝ 0<x)))
deriv-monomial-neg c c≤0 (suc n) x 0<x =
  deriv-const-mul-neg (λ y p → y ^ℝ suc n) x (<⇒≤ℝ 0<x) (pslope x n) c c≤0
    (deriv-pow-pos x (<⇒≤ℝ 0<x) 0<x n)

-- At the origin a monomial of exponent at least two has zero slope.
--
-- 原点处指数不小于二的单项式斜率为零。
deriv-monomial-zero : (c : RealI) (0≤c : 0ℝ ≤ℝ c) (m : ℕ) →
  DerivAtʳ-dom (λ y p → c *ℝ (y ^ℝ suc (suc m))) 0ℝ ≤ℝ-refl 0ℝ
deriv-monomial-zero c 0≤c m =
  deriv-cong (λ y p → c *ℝ (y ^ℝ suc (suc m))) 0ℝ ≤ℝ-refl (c *ℝ 0ℝ) 0ℝ
    (*ℝ-zeroʳ c)
    (deriv-const-mul (λ y p → y ^ℝ suc (suc m)) 0ℝ ≤ℝ-refl 0ℝ c 0≤c
      (deriv-pow-zero m))

------------------------------------------------------------------------
-- Binomials
--
-- 二项式

-- A sum of two monomials adds the two slopes.
--
-- 两个单项式之和把两条斜率相加。
deriv-binomy : (a b : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤b : 0ℝ ≤ℝ b) (m n : ℕ)
  (x : RealI) (0<x : 0ℝ <ℝ x) →
  DerivAtʳ-dom (λ y p → a *ℝ (y ^ℝ m) +ℝ b *ℝ (y ^ℝ n)) x (<⇒≤ℝ 0<x)
    (dslope a x m +ℝ dslope b x n)
deriv-binomy a b 0≤a 0≤b m n x 0<x =
  deriv-sum-dom (λ y p → a *ℝ (y ^ℝ m)) (λ y p → b *ℝ (y ^ℝ n))
    x (<⇒≤ℝ 0<x) (dslope a x m) (dslope b x n)
    (deriv-monomial a 0≤a m x 0<x) (deriv-monomial b 0≤b n x 0<x)

------------------------------------------------------------------------
-- A worked quadratic
--
-- 二次式实例

-- The slope of the quadratic, with the constant term dropped and the
-- linear coefficient's unit factor removed.
--
-- 二次式的斜率，去掉常数项并消去一次项系数的单位因子。
quadratic-slope : (a b : RealI) (x : RealI) →
  (dslope a x 2 +ℝ dslope b x 1) +ℝ 0ℝ ≈ℝ a *ℝ pslope x 1 +ℝ b
quadratic-slope a b x =
  beginℝ
    (dslope a x 2 +ℝ dslope b x 1) +ℝ 0ℝ
      ≈ℝ⟨ +ℝ-identityʳ (dslope a x 2 +ℝ dslope b x 1) ⟩
    dslope a x 2 +ℝ dslope b x 1
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (*ℝ-cong ≈ℝ-refl (≈ℝ-sym (pslope-zero x))) ⟩
    a *ℝ pslope x 1 +ℝ b *ℝ 1ℝ
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (*ℝ-identityʳ b) ⟩
    a *ℝ pslope x 1 +ℝ b
  ∎ℝ

-- The quadratic a·x² + b·x + c with non-negative coefficients.
--
-- 系数非负的二次式 a·x² + b·x + c。
deriv-quadratic : (a b c : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤b : 0ℝ ≤ℝ b)
  (0≤c : 0ℝ ≤ℝ c) (x : RealI) (0<x : 0ℝ <ℝ x) →
  DerivAtʳ-dom (λ y p → a *ℝ (y ^ℝ 2) +ℝ b *ℝ y +ℝ c) x (<⇒≤ℝ 0<x)
    (a *ℝ pslope x 1 +ℝ b)
deriv-quadratic a b c 0≤a 0≤b 0≤c x 0<x =
  deriv-cong (λ y p → a *ℝ (y ^ℝ 2) +ℝ b *ℝ y +ℝ c) x (<⇒≤ℝ 0<x)
    ((dslope a x 2 +ℝ dslope b x 1) +ℝ 0ℝ) (a *ℝ pslope x 1 +ℝ b)
    (quadratic-slope a b x)
    (deriv-sum-dom (λ y p → a *ℝ (y ^ℝ 2) +ℝ b *ℝ y) (λ y p → c)
      x (<⇒≤ℝ 0<x) (dslope a x 2 +ℝ dslope b x 1) 0ℝ
      (deriv-fun-cong (λ y p → a *ℝ (y ^ℝ 2) +ℝ b *ℝ (y ^ℝ 1))
                      (λ y p → a *ℝ (y ^ℝ 2) +ℝ b *ℝ y) x (<⇒≤ℝ 0<x)
        (dslope a x 2 +ℝ dslope b x 1)
        (λ y p → +ℝ-cong ≈ℝ-refl (*ℝ-cong ≈ℝ-refl (^ℝ-one y)))
        (deriv-binomy a b 0≤a 0≤b 2 1 x 0<x))
      (deriv-const-dom c x (<⇒≤ℝ 0<x)))
