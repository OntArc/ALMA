------------------------------------------------------------------------
-- Slope functions and the second derivative
--
-- 斜率函数与二阶导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Second where

open import Data.Nat using (ℕ; suc; zero)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-identityˡ; +ℝ-identityʳ)
open import Real.Interval.Derivative.Affine using (deriv-add-const; deriv-affine; deriv-id-dom)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Laws using
  (deriv-cong; deriv-const-mul; deriv-fun-cong; deriv-sum-dom)
open import Real.Interval.Derivative.Pow using
  (nℝ; nℝ-nonNeg; pslope; deriv-const-dom)
open import Real.Interval.Derivative.RecipShift using (deriv-shift-pow)
open import Real.Interval.Derivative.PowDom using (deriv-pow-dom)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-assoc; *ℝ-identityʳ)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Pow using (_^ℝ_; ^ℝ-one)

------------------------------------------------------------------------
-- Slope functions
--
-- 斜率函数

-- A function on the non negative domain, the shape of every differentiated object.
--
-- 非负定义域上的函数，即每个求导对象的形状。
DerivFun : Set
DerivFun = (y : RealI) → 0ℝ ≤ℝ y → RealI

-- A function together with its derivative function. The slope is recorded as
-- data rather than read off the precision certificate, so that it can be
-- differentiated again.
--
-- 函数连同它的导函数。斜率作为数据记录，不从精度证书里读取，从而可以再次求导。
record HasDeriv (f : DerivFun) : Set where
  field
    slope : DerivFun
    derives : (y : RealI) (0≤y : 0ℝ ≤ℝ y) → DerivAtʳ-dom f y 0≤y (slope y 0≤y)

-- The second derivative is the derivative of the slope function.
--
-- 二阶导数是斜率函数的导数。
second-deriv-of : {f : DerivFun} (h : HasDeriv f) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l : RealI) → Set
second-deriv-of {f} h x 0≤x l = DerivAtʳ-dom (HasDeriv.slope h) x 0≤x l

------------------------------------------------------------------------
-- Closure under sums, scalar multiples and constants
--
-- 对加法、数乘与常数的闭合

-- A constant map has the zero slope function.
--
-- 常值映射的斜率函数恒为零。
has-deriv-const : (c : RealI) → HasDeriv (λ y p → c)
has-deriv-const c = record
  { slope = λ y p → 0ℝ
  ; derives = λ y p → deriv-const-dom c y p
  }

-- Sums of recorded derivatives add their slope functions.
--
-- 记录式导数之和的斜率函数逐点相加。
has-deriv-add : {f g : DerivFun} → HasDeriv f → HasDeriv g →
  HasDeriv (λ y p → f y p +ℝ g y p)
has-deriv-add {f} {g} hf hg = record
  { slope = λ y p → HasDeriv.slope hf y p +ℝ HasDeriv.slope hg y p
  ; derives = λ y p →
      deriv-sum-dom f g y p (HasDeriv.slope hf y p) (HasDeriv.slope hg y p)
        (HasDeriv.derives hf y p) (HasDeriv.derives hg y p)
  }

-- A non-negative scalar multiple keeps a recorded derivative, scaling its
-- slope function.
--
-- 非负数乘保持记录式导数，斜率函数同比例缩放。
has-deriv-const-mul : (c : RealI) (0≤c : 0ℝ ≤ℝ c) {f : DerivFun} →
  HasDeriv f → HasDeriv (λ y p → c *ℝ f y p)
has-deriv-const-mul c 0≤c {f} hf = record
  { slope = λ y p → c *ℝ HasDeriv.slope hf y p
  ; derives = λ y p →
      deriv-const-mul f y p (HasDeriv.slope hf y p) c 0≤c
        (HasDeriv.derives hf y p)
  }

------------------------------------------------------------------------
-- Powers as recorded derivatives
--
-- 幂的记录式导数

-- A positive power is differentiable at every point of the closed half-line,
-- its slope being the power-rule slope one order down.
--
-- 正整数次幂在闭半轴每一点可微，斜率为低一阶的幂律斜率。
has-deriv-pow : (n : ℕ) → HasDeriv (λ y p → y ^ℝ suc n)
has-deriv-pow n = record
  { slope = λ y p → pslope y n
  ; derives = λ y p → deriv-pow-dom y p n
  }

-- Differentiating a power twice multiplies the two top exponents and drops
-- the power by two orders.
--
-- 对幂求两次导数，把顶端两个指数相乘并把幂降低两阶。
pow-second : (m : ℕ) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  second-deriv-of (has-deriv-pow (suc m)) x 0≤x
    (nℝ (suc (suc m)) *ℝ pslope x m)
pow-second m x 0≤x =
  deriv-const-mul (λ y p → y ^ℝ suc m) x 0≤x (pslope x m)
    (nℝ (suc (suc m))) (nℝ-nonNeg (suc (suc m))) (deriv-pow-dom x 0≤x m)

------------------------------------------------------------------------
-- Shifted powers as recorded derivatives
--
-- 平移幂的记录式导数

-- A shifted power is differentiable where the shift keeps the base positive,
-- the chain rule's unit factor absorbed into the power-rule slope.
--
-- 平移幂在平移量使底数保持为正处可微，链式法则的单位因子已并入幂律斜率。
has-deriv-shift-pow : (c : RealI) (0<c : 0ℝ <ℝ c) (n : ℕ) →
  HasDeriv (λ y p → (y +ℝ c) ^ℝ suc n)
has-deriv-shift-pow c 0<c n = record
  { slope = λ y p → pslope (y +ℝ c) n
  ; derives = λ y p → deriv-shift-pow c 0<c y p n
  }

-- The second derivative of a shifted power is the falling product of the top
-- exponents, read at the shifted point.
--
-- 平移幂的二阶导数是顶端两个指数之积，在平移点上读取。
shift-pow-second :
  (c : RealI) (0<c : 0ℝ <ℝ c) (m : ℕ) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  second-deriv-of (has-deriv-shift-pow c 0<c (suc m)) x 0≤x
    (nℝ (suc (suc m)) *ℝ pslope (x +ℝ c) m)
shift-pow-second c 0<c m x 0≤x =
  deriv-const-mul (λ y p → (y +ℝ c) ^ℝ suc m) x 0≤x (pslope (x +ℝ c) m)
    (nℝ (suc (suc m))) (nℝ-nonNeg (suc (suc m))) (deriv-shift-pow c 0<c x 0≤x m)

------------------------------------------------------------------------
-- The square on the closed half-line
--
-- 闭半轴上的平方

-- One plus one is the numeral two.
--
-- 一加一即自然数二。
two-sum : 1ℝ +ℝ 1ℝ ≈ℝ nℝ 2
two-sum = +ℝ-cong (≈ℝ-sym (+ℝ-identityˡ 1ℝ)) ≈ℝ-refl

-- The square is differentiable at every point of the half-line, the origin
-- included, as the power rule read at exponent two.
--
-- 平方在半轴每一点（含原点）可微，即指数为二的幂律。
deriv-square-dom : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → y ^ℝ 2) x 0≤x (pslope x 1)
deriv-square-dom x 0≤x = deriv-pow-dom x 0≤x 1

------------------------------------------------------------------------
-- The quadratic
--
-- 二次式

-- The quadratic without its constant term.
--
-- 不带常数项的二次式。
quad-body : (a b : RealI) → DerivFun
quad-body a b y p = a *ℝ (y ^ℝ 2) +ℝ b *ℝ y

-- The slope of the quadratic, with the constant term's zero slope dropped.
--
-- 二次式的斜率，已去掉常数项的零斜率。
quad-slope : (a b : RealI) → DerivFun
quad-slope a b y p = a *ℝ pslope y 1 +ℝ b

-- The quadratic without its constant term is differentiable on the whole
-- half-line, the square's slope carrying the leading term.
--
-- 不带常数项的二次式在整个半轴上可微，首项的斜率由平方承担。
deriv-quad-body :
  (a b : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤b : 0ℝ ≤ℝ b)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (quad-body a b) x 0≤x (quad-slope a b x 0≤x)
deriv-quad-body a b 0≤a 0≤b x 0≤x =
  deriv-cong (quad-body a b) x 0≤x
    (a *ℝ pslope x 1 +ℝ b *ℝ 1ℝ) (a *ℝ pslope x 1 +ℝ b)
    (+ℝ-cong ≈ℝ-refl (*ℝ-identityʳ b))
    (deriv-sum-dom (λ y p → a *ℝ (y ^ℝ 2)) (λ y p → b *ℝ y) x 0≤x
      (a *ℝ pslope x 1) (b *ℝ 1ℝ)
      (deriv-const-mul (λ y p → y ^ℝ 2) x 0≤x (pslope x 1) a 0≤a
        (deriv-square-dom x 0≤x))
      (deriv-const-mul (λ y p → y) x 0≤x 1ℝ b 0≤b
        (deriv-id-dom x 0≤x)))

-- The quadratic, together with the slope function recorded above.
--
-- 二次式，连同上面记录的斜率函数。
quad-has-deriv :
  (a b c : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤b : 0ℝ ≤ℝ b) →
  HasDeriv (λ y p → quad-body a b y p +ℝ c)
quad-has-deriv a b c 0≤a 0≤b = record
  { slope = quad-slope a b
  ; derives = λ y p →
      deriv-add-const (quad-body a b) y p (quad-slope a b y p) c
        (deriv-quad-body a b 0≤a 0≤b y p)
  }

-- The quadratic's slope function is the affine map whose coefficient is
-- twice the leading coefficient.
--
-- 二次式的斜率函数是一次函数，系数为首项系数的两倍。
quad-slope-affine :
  (a b : RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → (a *ℝ nℝ 2) *ℝ y +ℝ b) x 0≤x
    ((a *ℝ nℝ 2) +ℝ 0ℝ) →
  DerivAtʳ-dom (quad-slope a b) x 0≤x ((a *ℝ nℝ 2) +ℝ 0ℝ)
quad-slope-affine a b x 0≤x df =
  deriv-fun-cong
    (λ y p → (a *ℝ nℝ 2) *ℝ y +ℝ b)
    (λ y p → a *ℝ pslope y 1 +ℝ b)
    x 0≤x
    ((a *ℝ nℝ 2) +ℝ 0ℝ)
    (λ y p → +ℝ-cong
      (≈ℝ-trans (*ℝ-assoc a (nℝ 2) y)
        (*ℝ-cong ≈ℝ-refl (*ℝ-cong ≈ℝ-refl (≈ℝ-sym (^ℝ-one y)))))
      ≈ℝ-refl)
    df

-- Differentiating the quadratic twice returns twice the leading
-- coefficient, at every point of the half-line.
--
-- 对二次式求两次导数，在半轴每一点都得到首项系数的两倍。
quad-second :
  (a b c : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤b : 0ℝ ≤ℝ b)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  second-deriv-of (quad-has-deriv a b c 0≤a 0≤b) x 0≤x (a *ℝ nℝ 2)
quad-second a b c 0≤a 0≤b x 0≤x =
  deriv-cong (quad-slope a b) x 0≤x
    ((a *ℝ nℝ 2) +ℝ 0ℝ) (a *ℝ nℝ 2)
    (+ℝ-identityʳ (a *ℝ nℝ 2))
    (quad-slope-affine a b x 0≤x
      (deriv-affine (λ y p → b) x 0≤x 0ℝ (a *ℝ nℝ 2)
        (deriv-const-dom b x 0≤x)))
