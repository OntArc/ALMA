------------------------------------------------------------------------
-- Second derivatives of a shifted line's reciprocal powers
--
-- 平移直线倒数之幂的二阶导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.RecipShiftSecond where

open import Data.Nat using (ℕ; suc; zero)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; negℝ; _+ℝ_)
open import Real.Interval.Derivative.Band using (band-neg; band-pre; nonNeg-add)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Laws using
  (deriv-const-mul; deriv-neg-dom; deriv-cong; deriv-fun-cong)
open import Real.Interval.Derivative.Mul using (deriv-mul-mono)
open import Real.Interval.Derivative.Pow using
  (nℝ; nℝ-nonNeg; pslope; deriv-const-dom)
open import Real.Interval.Derivative.ProductBand using (band-self)
open import Real.Interval.Derivative.Recip using (above-pos)
open import Real.Interval.Derivative.RecipShift using
  (deriv-recip-shift-pow; deriv-shift-pow; pow-shift-le; slope-nonNeg)
open import Real.Interval.Derivative.Second using
  (DerivFun; HasDeriv; second-deriv-of)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-identityʳ)
open import Real.Interval.Mul.Order using (*ℝ-nonNeg; *ℝ-neg; ≈-neg; pos*pos)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (<⇒≤ℝ; ≤ℝ-refl; ≈⇒≤ℝ)
open import Real.Interval.Pow using (_^ℝ_; ^ℝ-pos)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-mul; recipℝ-pos)

------------------------------------------------------------------------
-- The reciprocal of a shifted power
--
-- 平移幂的倒数

-- The reciprocal of the shifted power at a point, positive because the shift
-- keeps the base above a positive constant.
--
-- 平移幂在某点的倒数，因平移量使底数高于一个正常数而为正。
shift-inv-value :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) → RealI
shift-inv-value c 0<c x 0≤x n =
  recipℝ ((x +ℝ c) ^ℝ suc n)
    (above-pos (c ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
      (^ℝ-pos c 0<c (suc n)) (pow-shift-le c x 0≤x 0<c (suc n)))

-- The same reciprocal as a function on the half-line.
--
-- 同一倒数作为半轴上的函数。
shift-inv : (c : RealI) (0<c : 0ℝ <ℝ c) (n : ℕ) → DerivFun
shift-inv c 0<c n = λ y p → shift-inv-value c 0<c y p n

-- The reciprocal is non-negative.
--
-- 该倒数为非负。
shift-inv-nonNeg :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  0ℝ ≤ℝ shift-inv-value c 0<c x 0≤x n
shift-inv-nonNeg c 0<c x 0≤x n =
  <⇒≤ℝ (recipℝ-pos ((x +ℝ c) ^ℝ suc n)
    (above-pos (c ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
      (^ℝ-pos c 0<c (suc n)) (pow-shift-le c x 0≤x 0<c (suc n))))

-- The square of the reciprocal.
--
-- 该倒数的平方。
shift-inv-sq :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) → RealI
shift-inv-sq c 0<c x 0≤x n =
  shift-inv-value c 0<c x 0≤x n *ℝ shift-inv-value c 0<c x 0≤x n

-- The square of the reciprocal is non-negative.
--
-- 该倒数的平方为非负。
shift-inv-sq-nonNeg :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  0ℝ ≤ℝ shift-inv-sq c 0<c x 0≤x n
shift-inv-sq-nonNeg c 0<c x 0≤x n =
  *ℝ-nonNeg (shift-inv-value c 0<c x 0≤x n) (shift-inv-value c 0<c x 0≤x n)
    (shift-inv-nonNeg c 0<c x 0≤x n) (shift-inv-nonNeg c 0<c x 0≤x n)

-- The reciprocal's slope magnitude, the crossed slope against the square of
-- the reciprocal.
--
-- 倒数斜率的模，即交叉斜率与该倒数平方之积。
shift-inv-sq-slope :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) → RealI
shift-inv-sq-slope c 0<c x 0≤x n =
  pslope (x +ℝ c) n *ℝ shift-inv-sq c 0<c x 0≤x n

-- The slope magnitude is non-negative.
--
-- 斜率模为非负。
shift-inv-sq-slope-nonNeg :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  0ℝ ≤ℝ shift-inv-sq-slope c 0<c x 0≤x n
shift-inv-sq-slope-nonNeg c 0<c x 0≤x n =
  *ℝ-nonNeg (pslope (x +ℝ c) n) (shift-inv-sq c 0<c x 0≤x n)
    (slope-nonNeg x c 0≤x 0<c n) (shift-inv-sq-nonNeg c 0<c x 0≤x n)

------------------------------------------------------------------------
-- First derivative
--
-- 一阶导数

-- The reciprocal is differentiable, the reciprocal rule's squared reciprocal
-- rewritten into the product of two copies of the reciprocal.
--
-- 该倒数可微，倒数律给出的平方倒数被改写为该倒数两份之积。
deriv-shift-inv :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  DerivAtʳ-dom (shift-inv c 0<c n) x 0≤x
    (negℝ (shift-inv-sq-slope c 0<c x 0≤x n))
deriv-shift-inv c 0<c x 0≤x n =
  deriv-cong (shift-inv c 0<c n) x 0≤x
    (negℝ (pslope (x +ℝ c) n *ℝ
      recipℝ (((x +ℝ c) ^ℝ suc n) *ℝ ((x +ℝ c) ^ℝ suc n))
        (pos*pos ((x +ℝ c) ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
          (above-pos (c ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
            (^ℝ-pos c 0<c (suc n)) (pow-shift-le c x 0≤x 0<c (suc n)))
          (above-pos (c ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
            (^ℝ-pos c 0<c (suc n)) (pow-shift-le c x 0≤x 0<c (suc n))))))
    (negℝ (pslope (x +ℝ c) n *ℝ shift-inv-sq c 0<c x 0≤x n))
    (≈-neg (*ℝ-cong ≈ℝ-refl
      (recipℝ-mul ((x +ℝ c) ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
        (above-pos (c ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
          (^ℝ-pos c 0<c (suc n)) (pow-shift-le c x 0≤x 0<c (suc n)))
        (above-pos (c ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
          (^ℝ-pos c 0<c (suc n)) (pow-shift-le c x 0≤x 0<c (suc n))))))
    (deriv-recip-shift-pow c 0<c x 0≤x n)

------------------------------------------------------------------------
-- The square of the reciprocal
--
-- 倒数的平方

-- The slope of the squared reciprocal, one crossed term per factor.
--
-- 平方倒数的斜率，每个因子一个交叉项。
shift-inv-sq-deriv :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) → RealI
shift-inv-sq-deriv c 0<c x 0≤x n =
  shift-inv-value c 0<c x 0≤x n *ℝ negℝ (shift-inv-sq-slope c 0<c x 0≤x n)
  +ℝ shift-inv-value c 0<c x 0≤x n *ℝ negℝ (shift-inv-sq-slope c 0<c x 0≤x n)

-- The magnitude of that slope, the same crossed term without its sign.
--
-- 该斜率的模，即去掉符号的同一交叉项。
shift-inv-sq-deriv-mag :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) → RealI
shift-inv-sq-deriv-mag c 0<c x 0≤x n =
  shift-inv-value c 0<c x 0≤x n *ℝ shift-inv-sq-slope c 0<c x 0≤x n
  +ℝ shift-inv-value c 0<c x 0≤x n *ℝ shift-inv-sq-slope c 0<c x 0≤x n

-- The magnitude of the slope is non-negative.
--
-- 斜率的模为非负。
shift-inv-sq-deriv-mag-nonNeg :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  0ℝ ≤ℝ shift-inv-sq-deriv-mag c 0<c x 0≤x n
shift-inv-sq-deriv-mag-nonNeg c 0<c x 0≤x n =
  nonNeg-add
    (shift-inv-value c 0<c x 0≤x n *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
    (shift-inv-value c 0<c x 0≤x n *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
    (*ℝ-nonNeg (shift-inv-value c 0<c x 0≤x n) (shift-inv-sq-slope c 0<c x 0≤x n)
      (shift-inv-nonNeg c 0<c x 0≤x n) (shift-inv-sq-slope-nonNeg c 0<c x 0≤x n))
    (*ℝ-nonNeg (shift-inv-value c 0<c x 0≤x n) (shift-inv-sq-slope c 0<c x 0≤x n)
      (shift-inv-nonNeg c 0<c x 0≤x n) (shift-inv-sq-slope-nonNeg c 0<c x 0≤x n))

-- The slope is the negated magnitude.
--
-- 该斜率是取负后的模。
shift-inv-sq-deriv-neg :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  shift-inv-sq-deriv c 0<c x 0≤x n ≈ℝ
    negℝ (shift-inv-sq-deriv-mag c 0<c x 0≤x n)
shift-inv-sq-deriv-neg c 0<c x 0≤x n =
  ≈ℝ-trans
    (+ℝ-cong
      (*ℝ-neg (shift-inv-value c 0<c x 0≤x n) (shift-inv-sq-slope c 0<c x 0≤x n))
      (*ℝ-neg (shift-inv-value c 0<c x 0≤x n) (shift-inv-sq-slope c 0<c x 0≤x n)))
    (≈ℝ-sym (negℝ-+-distrib
      (shift-inv-value c 0<c x 0≤x n *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
      (shift-inv-value c 0<c x 0≤x n *ℝ shift-inv-sq-slope c 0<c x 0≤x n)))

-- The squared reciprocal is differentiable, the product rule reading the
-- reciprocal's slope on both factors.
--
-- 平方倒数可微，乘积律在两个因子上都读取倒数的斜率。
deriv-shift-inv-sq :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  DerivAtʳ-dom (λ y p → shift-inv-sq c 0<c y p n) x 0≤x
    (shift-inv-sq-deriv c 0<c x 0≤x n)
deriv-shift-inv-sq c 0<c x 0≤x n =
  deriv-mul-mono (shift-inv c 0<c n) (shift-inv c 0<c n) x 0≤x
    (negℝ (shift-inv-sq-slope c 0<c x 0≤x n))
    (shift-inv-sq-slope c 0<c x 0≤x n)
    (negℝ (shift-inv-sq-slope c 0<c x 0≤x n))
    (shift-inv-sq-slope c 0<c x 0≤x n)
    (band-neg (shift-inv-sq-slope c 0<c x 0≤x n)
      (shift-inv-sq-slope c 0<c x 0≤x n)
      (band-self (shift-inv-sq-slope c 0<c x 0≤x n)
        (shift-inv-sq-slope-nonNeg c 0<c x 0≤x n)))
    (band-neg (shift-inv-sq-slope c 0<c x 0≤x n)
      (shift-inv-sq-slope c 0<c x 0≤x n)
      (band-self (shift-inv-sq-slope c 0<c x 0≤x n)
        (shift-inv-sq-slope-nonNeg c 0<c x 0≤x n)))
    (shift-inv-sq-slope-nonNeg c 0<c x 0≤x n)
    (shift-inv-sq-slope-nonNeg c 0<c x 0≤x n)
    (shift-inv-value c 0<c x 0≤x n) (shift-inv-value c 0<c x 0≤x n)
    (shift-inv-nonNeg c 0<c x 0≤x n) (shift-inv-nonNeg c 0<c x 0≤x n)
    (band-self (shift-inv-value c 0<c x 0≤x n)
      (shift-inv-nonNeg c 0<c x 0≤x n))
    (band-self (shift-inv-value c 0<c x 0≤x n)
      (shift-inv-nonNeg c 0<c x 0≤x n))
    (deriv-shift-inv c 0<c x 0≤x n) (deriv-shift-inv c 0<c x 0≤x n)

------------------------------------------------------------------------
-- The slope of the shifted power
--
-- 平移幂的斜率

-- The derivative of the power-rule slope, its value falling by one order.
--
-- 幂律斜率的导数，取值降低一阶。
pslope-shift-deriv-value :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) → ℕ → RealI
pslope-shift-deriv-value c 0<c x 0≤x zero = 0ℝ
pslope-shift-deriv-value c 0<c x 0≤x (suc m) =
  nℝ (suc (suc m)) *ℝ pslope (x +ℝ c) m

-- The slope's own derivative is non-negative.
--
-- 斜率自身的导数为非负。
pslope-shift-deriv-nonNeg :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  0ℝ ≤ℝ pslope-shift-deriv-value c 0<c x 0≤x n
pslope-shift-deriv-nonNeg c 0<c x 0≤x zero = ≤ℝ-refl
pslope-shift-deriv-nonNeg c 0<c x 0≤x (suc m) =
  *ℝ-nonNeg (nℝ (suc (suc m))) (pslope (x +ℝ c) m)
    (nℝ-nonNeg (suc (suc m))) (slope-nonNeg x c 0≤x 0<c m)

-- The power-rule slope of a shifted line is differentiable, the falling
-- exponent multiplying the slope of the inner power.
--
-- 平移直线的幂律斜率可微，降阶后的指数乘以内层幂的斜率。
deriv-pslope-shift :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  DerivAtʳ-dom (λ y p → pslope (y +ℝ c) n) x 0≤x
    (pslope-shift-deriv-value c 0<c x 0≤x n)
deriv-pslope-shift c 0<c x 0≤x zero =
  deriv-fun-cong (λ y p → nℝ (suc zero)) (λ y p → pslope (y +ℝ c) zero)
    x 0≤x 0ℝ
    (λ y p → ≈ℝ-sym (*ℝ-identityʳ (nℝ (suc zero))))
    (deriv-const-dom (nℝ (suc zero)) x 0≤x)
deriv-pslope-shift c 0<c x 0≤x (suc m) =
  deriv-const-mul (λ y p → (y +ℝ c) ^ℝ suc m) x 0≤x (pslope (x +ℝ c) m)
    (nℝ (suc (suc m))) (nℝ-nonNeg (suc (suc m)))
    (deriv-shift-pow c 0<c x 0≤x m)

------------------------------------------------------------------------
-- Second derivative
--
-- 二阶导数

-- The reciprocal, together with the slope the reciprocal rule supplies.
--
-- 该倒数，连同倒数律给出的斜率。
shift-inv-has-deriv : (c : RealI) (0<c : 0ℝ <ℝ c) (n : ℕ) →
  HasDeriv (shift-inv c 0<c n)
shift-inv-has-deriv c 0<c n = record
  { slope = λ y p → negℝ (shift-inv-sq-slope c 0<c y p n)
  ; derives = λ y p → deriv-shift-inv c 0<c y p n
  }

-- The value the second derivative takes, the product rule's crossed terms with
-- the sign taken out.
--
-- 二阶导数取的值，即乘积律的交叉项并取负。
shift-second-value :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) → RealI
shift-second-value c 0<c x 0≤x n =
  negℝ (pslope (x +ℝ c) n *ℝ shift-inv-sq-deriv c 0<c x 0≤x n
         +ℝ shift-inv-sq c 0<c x 0≤x n *ℝ
            pslope-shift-deriv-value c 0<c x 0≤x n)

-- Differentiating the reciprocal a second time, the product rule reading the
-- power-rule slope against the squared reciprocal and the squared reciprocal
-- against the reciprocal's own slope.
--
-- 对倒数求第二次导数，乘积律一方面把幂律斜率与平方倒数相乘，另一方面把平方
-- 倒数与倒数自身的斜率相乘。
deriv-shift-inv-slope :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  DerivAtʳ-dom (λ y p → negℝ (shift-inv-sq-slope c 0<c y p n)) x 0≤x
    (shift-second-value c 0<c x 0≤x n)
deriv-shift-inv-slope c 0<c x 0≤x n =
  deriv-neg-dom
    (λ y p → pslope (y +ℝ c) n *ℝ shift-inv-sq c 0<c y p n)
    x 0≤x
    (pslope (x +ℝ c) n *ℝ shift-inv-sq-deriv c 0<c x 0≤x n
     +ℝ shift-inv-sq c 0<c x 0≤x n *ℝ pslope-shift-deriv-value c 0<c x 0≤x n)
    (deriv-mul-mono (λ y p → pslope (y +ℝ c) n)
      (λ y p → shift-inv-sq c 0<c y p n) x 0≤x
      (pslope-shift-deriv-value c 0<c x 0≤x n)
      (pslope-shift-deriv-value c 0<c x 0≤x n)
      (shift-inv-sq-deriv c 0<c x 0≤x n)
      (shift-inv-sq-deriv-mag c 0<c x 0≤x n)
      (band-self (pslope-shift-deriv-value c 0<c x 0≤x n)
        (pslope-shift-deriv-nonNeg c 0<c x 0≤x n))
      (band-pre (negℝ (shift-inv-sq-deriv-mag c 0<c x 0≤x n))
        (shift-inv-sq-deriv c 0<c x 0≤x n)
        (shift-inv-sq-deriv-mag c 0<c x 0≤x n)
        (≈ℝ-sym (shift-inv-sq-deriv-neg c 0<c x 0≤x n))
        (band-neg (shift-inv-sq-deriv-mag c 0<c x 0≤x n)
          (shift-inv-sq-deriv-mag c 0<c x 0≤x n)
          (band-self (shift-inv-sq-deriv-mag c 0<c x 0≤x n)
            (shift-inv-sq-deriv-mag-nonNeg c 0<c x 0≤x n))))
      (pslope-shift-deriv-nonNeg c 0<c x 0≤x n)
      (shift-inv-sq-deriv-mag-nonNeg c 0<c x 0≤x n)
      (pslope (x +ℝ c) n) (shift-inv-sq c 0<c x 0≤x n)
      (slope-nonNeg x c 0≤x 0<c n) (shift-inv-sq-nonNeg c 0<c x 0≤x n)
      (band-self (pslope (x +ℝ c) n) (slope-nonNeg x c 0≤x 0<c n))
      (band-self (shift-inv-sq c 0<c x 0≤x n) (shift-inv-sq-nonNeg c 0<c x 0≤x n))
      (deriv-shift-inv-sq c 0<c x 0≤x n)
      (deriv-pslope-shift c 0<c x 0≤x n))

-- The second derivative of the reciprocal of a shifted power, at the order the
-- exponent names.
--
-- 平移幂的倒数在指数所指阶上的二阶导数。
recip-shift-pow-second :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  second-deriv-of (shift-inv-has-deriv c 0<c n) x 0≤x
    (shift-second-value c 0<c x 0≤x n)
recip-shift-pow-second c 0<c x 0≤x n =
  deriv-shift-inv-slope c 0<c x 0≤x n
