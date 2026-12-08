------------------------------------------------------------------------
-- Recorded derivatives with a left reading, and the two-sided reading
--
-- 带左读法的记录式导数，以及双侧读法
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.SecondLeft where

open import Data.Nat using (ℕ)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; negℝ)
open import Real.Interval.Derivative.Domain using
  (DerivAtʳ-dom; DerivAtˡ-dom-at; DerivAt-dom-at; deriv-two-sided)
open import Real.Interval.Derivative.Laws using
  (deriv-sum-dom; deriv-neg-dom; deriv-const-mul)
open import Real.Interval.Derivative.LawsLeft using
  (deriv-const-domˡ; deriv-sum-domˡ; deriv-neg-domˡ; deriv-const-mulˡ)
open import Real.Interval.Derivative.Pow using (deriv-const-dom)
open import Real.Interval.Derivative.PowLeft using (deriv-pow-domˡ; dslope)
open import Real.Interval.Derivative.Second using (DerivFun; HasDeriv)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Pow using (_^ℝ_)

------------------------------------------------------------------------
-- Recorded left derivatives
--
-- 记录式左导数

-- The left reading of a function together with its slope function. The
-- record mirrors the right reading, so the slope is available on either
-- side of the point without unpacking the certificate.
--
-- 函数连同其斜率的左读法。该记录镜像右读法，故斜率在点的任一侧都可用，
-- 无须拆开精度证书。
record HasDerivˡ (f : DerivFun) : Set where
  field
    slope : DerivFun
    derives : (y : RealI) (0≤y : 0ℝ ≤ℝ y) → DerivAtˡ-dom-at f y 0≤y (slope y 0≤y)

-- The second derivative read on the left is the left derivative of the
-- recorded slope.
--
-- 左读法的二阶导数是所记录斜率的左导数。
second-derivˡ : {f : DerivFun} (h : HasDerivˡ f) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l : RealI) → Set
second-derivˡ {f} h x 0≤x l = DerivAtˡ-dom-at (HasDerivˡ.slope h) x 0≤x l

------------------------------------------------------------------------
-- Closure of the left reading
--
-- 左读法的闭合

-- A constant map has the zero slope function on the left.
--
-- 常值映射在左侧的斜率函数恒为零。
has-deriv-constˡ : (c : RealI) → HasDerivˡ (λ y p → c)
has-deriv-constˡ c = record
  { slope = λ y p → 0ℝ
  ; derives = λ y p → deriv-const-domˡ c y p
  }

-- Left readings of summands add their slope functions.
--
-- 两个被加项的左读法把各自的斜率函数相加。
has-deriv-addˡ : {f g : DerivFun} → HasDerivˡ f → HasDerivˡ g →
  HasDerivˡ (λ y p → f y p +ℝ g y p)
has-deriv-addˡ {f} {g} hf hg = record
  { slope = λ y p → HasDerivˡ.slope hf y p +ℝ HasDerivˡ.slope hg y p
  ; derives = λ y p →
      deriv-sum-domˡ f g y p (HasDerivˡ.slope hf y p) (HasDerivˡ.slope hg y p)
        (HasDerivˡ.derives hf y p) (HasDerivˡ.derives hg y p)
  }

-- The negation of a left reading keeps the reading and negates the slope.
--
-- 左读法的取负保持读法并把斜率取负。
has-deriv-negˡ : {f : DerivFun} → HasDerivˡ f →
  HasDerivˡ (λ y p → negℝ (f y p))
has-deriv-negˡ {f} hf = record
  { slope = λ y p → negℝ (HasDerivˡ.slope hf y p)
  ; derives = λ y p →
      deriv-neg-domˡ f y p (HasDerivˡ.slope hf y p) (HasDerivˡ.derives hf y p)
  }

-- A non-negative scalar multiple keeps a left reading, scaling the slope.
--
-- 非负数乘保持左读法，斜率同比例缩放。
has-deriv-const-mulˡ : (c : RealI) (0≤c : 0ℝ ≤ℝ c) {f : DerivFun} →
  HasDerivˡ f → HasDerivˡ (λ y p → c *ℝ f y p)
has-deriv-const-mulˡ c 0≤c {f} hf = record
  { slope = λ y p → c *ℝ HasDerivˡ.slope hf y p
  ; derives = λ y p →
      deriv-const-mulˡ f y p (HasDerivˡ.slope hf y p) c 0≤c
        (HasDerivˡ.derives hf y p)
  }

-- A power has a left reading whose slope is the power recursion.
--
-- 幂有左读法，其斜率为幂的递归。
has-deriv-powˡ : (n : ℕ) → HasDerivˡ (λ y p → y ^ℝ n)
has-deriv-powˡ n = record
  { slope = λ y p → dslope y n
  ; derives = λ y p → deriv-pow-domˡ n y p
  }

------------------------------------------------------------------------
-- Recorded derivatives read on both sides
--
-- 双侧读法的记录式导数

-- Both readings of one and the same slope function: the two-sided statement
-- needs no uniqueness of the slope, only the agreement that the record
-- states outright.
--
-- 同一个斜率函数的两种读法：双侧命题不需要斜率的唯一性，只需要记录本身
-- 直接陈述的这份一致。
record HasDerivB (f : DerivFun) : Set where
  field
    slope : DerivFun
    right : (y : RealI) (0≤y : 0ℝ ≤ℝ y) → DerivAtʳ-dom f y 0≤y (slope y 0≤y)
    left : (y : RealI) (0≤y : 0ℝ ≤ℝ y) → DerivAtˡ-dom-at f y 0≤y (slope y 0≤y)

-- The two readings at a point combine into the two-sided reading, each side
-- keeping its own radius.
--
-- 同一点的两种读法合成双侧读法，两侧各保留自己的半径。
deriv-b-dom : {f : DerivFun} (h : HasDerivB f) (y : RealI)
  (0≤y : 0ℝ ≤ℝ y) → DerivAt-dom-at f y 0≤y (HasDerivB.slope h y 0≤y)
deriv-b-dom {f} h y 0≤y =
  deriv-two-sided f y 0≤y (HasDerivB.slope h y 0≤y)
    (HasDerivB.right h y 0≤y) (HasDerivB.left h y 0≤y)

-- The second derivative of a two-sided record is the two-sided derivative of
-- its slope.
--
-- 双侧记录的二阶导数是其斜率函数的双侧导数。
second-deriv-b : {f : DerivFun} (h : HasDerivB f) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l : RealI) → Set
second-deriv-b {f} h x 0≤x l = DerivAt-dom-at (HasDerivB.slope h) x 0≤x l

-- A two-sided record restricts to the right reading.
--
-- 双侧记录限制为右读法。
b-to-r : {f : DerivFun} → HasDerivB f → HasDeriv f
b-to-r {f} h = record
  { slope = HasDerivB.slope h
  ; derives = HasDerivB.right h
  }

-- A two-sided record restricts to the left reading.
--
-- 双侧记录限制为左读法。
b-to-l : {f : DerivFun} → HasDerivB f → HasDerivˡ f
b-to-l {f} h = record
  { slope = HasDerivB.slope h
  ; derives = HasDerivB.left h
  }

------------------------------------------------------------------------
-- Closure of the two-sided reading
--
-- 双侧读法的闭合

-- A constant map closes on both sides with the zero slope function.
--
-- 常值映射在两侧都以零斜率函数闭合。
has-deriv-b-const : (c : RealI) → HasDerivB (λ y p → c)
has-deriv-b-const c = record
  { slope = λ y p → 0ℝ
  ; right = λ y p → deriv-const-dom c y p
  ; left = λ y p → deriv-const-domˡ c y p
  }

-- Sums close on both sides, each side taking its own sum law.
--
-- 和在两侧闭合，每一侧取各自的加法律。
has-deriv-b-add : {f g : DerivFun} → HasDerivB f → HasDerivB g →
  HasDerivB (λ y p → f y p +ℝ g y p)
has-deriv-b-add {f} {g} hf hg = record
  { slope = λ y p → HasDerivB.slope hf y p +ℝ HasDerivB.slope hg y p
  ; right = λ y p →
      deriv-sum-dom f g y p (HasDerivB.slope hf y p) (HasDerivB.slope hg y p)
        (HasDerivB.right hf y p) (HasDerivB.right hg y p)
  ; left = λ y p →
      deriv-sum-domˡ f g y p (HasDerivB.slope hf y p) (HasDerivB.slope hg y p)
        (HasDerivB.left hf y p) (HasDerivB.left hg y p)
  }

-- Negations close on both sides, the slope changing sign.
--
-- 取负在两侧闭合，斜率变号。
has-deriv-b-neg : {f : DerivFun} → HasDerivB f →
  HasDerivB (λ y p → negℝ (f y p))
has-deriv-b-neg {f} hf = record
  { slope = λ y p → negℝ (HasDerivB.slope hf y p)
  ; right = λ y p →
      deriv-neg-dom f y p (HasDerivB.slope hf y p) (HasDerivB.right hf y p)
  ; left = λ y p →
      deriv-neg-domˡ f y p (HasDerivB.slope hf y p) (HasDerivB.left hf y p)
  }

-- Non-negative scalar multiples close on both sides, the slope scaling.
--
-- 非负数乘在两侧闭合，斜率同比例缩放。
has-deriv-b-const-mul : (c : RealI) (0≤c : 0ℝ ≤ℝ c) {f : DerivFun} →
  HasDerivB f → HasDerivB (λ y p → c *ℝ f y p)
has-deriv-b-const-mul c 0≤c {f} hf = record
  { slope = λ y p → c *ℝ HasDerivB.slope hf y p
  ; right = λ y p →
      deriv-const-mul f y p (HasDerivB.slope hf y p) c 0≤c
        (HasDerivB.right hf y p)
  ; left = λ y p →
      deriv-const-mulˡ f y p (HasDerivB.slope hf y p) c 0≤c
        (HasDerivB.left hf y p)
  }
