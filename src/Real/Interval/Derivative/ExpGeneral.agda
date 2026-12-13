------------------------------------------------------------------------
-- The exponential at an arbitrary point of its domain
--
-- 指数在其定义域的任意点处
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.ExpGeneral where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _*_)
open import Data.Rational.Properties using (<⇒≤)

open import Real using (ε; 0<ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; +ℝ-identityˡ; +ℝ-identityʳ; negℝ-negℝ; negℝ-0ℝ)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Affine using
  (deriv-affine; deriv-add-const; deriv-id-dom; deriv-linear)
open import Real.Interval.Derivative.Laws using
  (deriv-const-mul; deriv-diff-dom; deriv-sum-dom)
open import Real.Interval.Derivative.Exp using (exp-deriv)
open import Real.Interval.Derivative.Bounds using
  (rat-above; scale-cap; scale-upper; scale-lower)
open import Real.Interval.Derivative.Local using (LipAt; deriv-lip)
open import Real.Interval.Derivative.Laws using
  (deriv-const-mul; deriv-const-mul-neg; deriv-fun-cong; deriv-cong)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using
  (expℝ-cong; expℝ-zero; expℝ-pos; expℝ-ge-one; expℝ-bound)
open import Real.Interval.Exp.AddReal using (expℝ-add-real; 0≤add)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-identityˡ; *ℝ-identityʳ; *ℝ-comm; *ℝ-assoc; *ℝ-distribˡ-+)
open import Real.Interval.Mul.Order using
  (+ℝ-cong; ≈-neg; *ℝ-neg; *ℝ-≤-mono; *ℝ-nonNeg; negℝ-*ℝ; pos*pos)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-resp-≈; <⇒≤ℝ; ≈⇒≤ℝ; <-≤ℝ-trans; ≤ℝ-<trans; ≤ℝ-refl)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect; embedℚ-≤)

------------------------------------------------------------------------
-- Points, proofs, and the shape of the residual
--
-- 点、证明，以及残差的外形

-- The membership proof of `0ℝ +ℝ h` from a positive increment.
--
-- 正向增量下 `0ℝ +ℝ h` 的成员证明。
0≤0+h : (h : RealI) (0<h : 0ℝ <ℝ h) → 0ℝ ≤ℝ 0ℝ +ℝ h
0≤0+h h 0<h = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (+ℝ-identityˡ h)) (<⇒≤ℝ 0<h)

-- The residual at a point is the point multiplied by the residual of
-- the increment
-- The moved point is first replaced through the addition law, the zero
-- point is carried along, and the factor is pulled out at the end.
--
-- 点处的残差是点与增量残差之积
-- 移动点在加法律下先被替换，零点随之搬运，因子在最后被提出。
point-res : (x h : RealI) (0≤x : 0ℝ ≤ℝ x) (0≤h : 0ℝ ≤ℝ h)
  (p : 0ℝ ≤ℝ x +ℝ h) (0≤0h : 0ℝ ≤ℝ 0ℝ +ℝ h) →
  ((expℝ (x +ℝ h) p -ℝ expℝ x 0≤x) -ℝ (expℝ x 0≤x *ℝ h))
  ≈ℝ expℝ x 0≤x
      *ℝ (((expℝ (0ℝ +ℝ h) 0≤0h -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ})) -ℝ (1ℝ *ℝ h)))
point-res x h 0≤x 0≤h p 0≤0h =
  let
    X : RealI
    X = expℝ x 0≤x

    H : RealI
    H = expℝ h 0≤h

    P : RealI
    P = expℝ (0ℝ +ℝ h) 0≤0h

    Z : RealI
    Z = expℝ 0ℝ (≤ℝ-refl {0ℝ})

    Y : RealI
    Y = expℝ (x +ℝ h) p

    Y≈XH : Y ≈ℝ X *ℝ H
    Y≈XH =
      ≈ℝ-trans
        (≈ℝ-sym (expℝ-cong (x +ℝ h) (x +ℝ h) (0≤add x h 0≤x 0≤h) p ≈ℝ-refl))
        (expℝ-add-real x 0≤x h 0≤h)

    XZ≈X : X *ℝ Z ≈ℝ X
    XZ≈X =
      ≈ℝ-trans (≈ℝ-sym (*ℝ-cong ≈ℝ-refl (≈ℝ-sym expℝ-zero)))
        (*ℝ-identityʳ X)

    X≈XZ : X ≈ℝ X *ℝ Z
    X≈XZ = ≈ℝ-sym XZ≈X

    u1 : X *ℝ H +ℝ negℝ X ≈ℝ X *ℝ H +ℝ negℝ (X *ℝ Z)
    u1 = +ℝ-cong ≈ℝ-refl (≈-neg X≈XZ)

    u2 : X *ℝ H +ℝ negℝ (X *ℝ Z) ≈ℝ X *ℝ H +ℝ X *ℝ (negℝ Z)
    u2 = +ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-neg X Z))

    u3 : X *ℝ H +ℝ X *ℝ (negℝ Z) ≈ℝ X *ℝ (H +ℝ negℝ Z)
    u3 = ≈ℝ-sym (*ℝ-distribˡ-+ X H (negℝ Z))

    outer : ((Y -ℝ X) -ℝ (X *ℝ h)) ≈ℝ ((X *ℝ H -ℝ X) -ℝ (X *ℝ h))
    outer = +ℝ-cong (+ℝ-cong Y≈XH ≈ℝ-refl) ≈ℝ-refl

    abc : ((X *ℝ H -ℝ X) -ℝ (X *ℝ h))
        ≈ℝ (X *ℝ (H -ℝ Z) -ℝ (X *ℝ h))
    abc = +ℝ-cong
            (beginℝ
              X *ℝ H +ℝ negℝ X
                ≈ℝ⟨ u1 ⟩
              X *ℝ H +ℝ negℝ (X *ℝ Z)
                ≈ℝ⟨ u2 ⟩
              X *ℝ H +ℝ X *ℝ (negℝ Z)
                ≈ℝ⟨ u3 ⟩
              X *ℝ (H +ℝ negℝ Z)
              ∎ℝ)
            ≈ℝ-refl

    v1 : X *ℝ (H -ℝ Z) +ℝ negℝ (X *ℝ h) ≈ℝ X *ℝ (H -ℝ Z) +ℝ X *ℝ (negℝ h)
    v1 = +ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-neg X h))

    v2 : X *ℝ (H -ℝ Z) +ℝ X *ℝ (negℝ h) ≈ℝ X *ℝ ((H -ℝ Z) +ℝ negℝ h)
    v2 = ≈ℝ-sym (*ℝ-distribˡ-+ X (H -ℝ Z) (negℝ h))

    v : (X *ℝ (H -ℝ Z) -ℝ (X *ℝ h)) ≈ℝ X *ℝ ((H -ℝ Z) -ℝ h)
    v = ≈ℝ-trans v1 v2

    H≈P : H ≈ℝ P
    H≈P = expℝ-cong h (0ℝ +ℝ h) 0≤h 0≤0h (≈ℝ-sym (+ℝ-identityˡ h))

    w : X *ℝ ((H -ℝ Z) -ℝ h) ≈ℝ X *ℝ ((P -ℝ Z) -ℝ h)
    w = *ℝ-cong ≈ℝ-refl (+ℝ-cong (+ℝ-cong H≈P ≈ℝ-refl) ≈ℝ-refl)

    h≈1h : h ≈ℝ 1ℝ *ℝ h
    h≈1h = ≈ℝ-sym (*ℝ-identityˡ h)

    last : X *ℝ ((P -ℝ Z) -ℝ h) ≈ℝ X *ℝ ((P -ℝ Z) -ℝ (1ℝ *ℝ h))
    last = *ℝ-cong ≈ℝ-refl (+ℝ-cong ≈ℝ-refl (≈-neg h≈1h))
  in
    beginℝ
      (Y -ℝ X) -ℝ (X *ℝ h)
        ≈ℝ⟨ outer ⟩
      (X *ℝ H -ℝ X) -ℝ (X *ℝ h)
        ≈ℝ⟨ abc ⟩
      X *ℝ (H -ℝ Z) -ℝ (X *ℝ h)
        ≈ℝ⟨ v ⟩
      X *ℝ ((H -ℝ Z) -ℝ h)
        ≈ℝ⟨ w ⟩
      X *ℝ ((P -ℝ Z) -ℝ h)
        ≈ℝ⟨ last ⟩
      X *ℝ ((P -ℝ Z) -ℝ (1ℝ *ℝ h))
      ∎ℝ

------------------------------------------------------------------------
-- The derivative at a general point
--
-- 一般点处的导数

-- The exponential is differentiable at every point of its domain,
-- with derivative equal to its value there.
--
-- 指数在定义域每一点可导，导数等于该点的函数值。
exp-deriv-any : (x : RealI) (0≤x : 0ℝ ≤ℝ x) → DerivAtʳ-dom expℝ x 0≤x (expℝ x 0≤x)
exp-deriv-any x 0≤x k =
  let
    X : RealI
    X = expℝ x 0≤x

    0≤X : 0ℝ ≤ℝ X
    0≤X = <⇒≤ℝ (expℝ-pos x 0≤x)

    ab : Σ ℚ (λ p → x <ℝ embedℚ p)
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

    bnd : Σ ℚ (λ B → X ≤ℝ embedℚ B)
    bnd = expℝ-bound x 0≤x pa 0≤pa (<⇒≤ℝ x<pa) (ε 0) (0<ε 0)

    B : ℚ
    B = proj₁ bnd

    X≤B : X ≤ℝ embedℚ B
    X≤B = proj₂ bnd

    0<embedB : 0ℝ <ℝ embedℚ B
    0<embedB = <-≤ℝ-trans (expℝ-pos x 0≤x) X≤B

    0<B : 0ℚ < B
    0<B = embedℚ-reflect 0ℚ B 0<embedB

    cap : Σ ℕ (λ j → X *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k))
    cap = scale-cap X k B 0<B X≤B

    j : ℕ
    j = proj₁ cap

    cap≤ : X *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k)
    cap≤ = proj₂ cap

    dj = exp-deriv j

    r0 : ℚ
    r0 = proj₁ dj

    0<r0 : 0ℚ < r0
    0<r0 = proj₁ (proj₂ dj)

    bd0 = proj₂ (proj₂ dj)
  in
    r0 , 0<r0 ,
      (λ h 0<h h<d 0≤x+h →
        let
          0≤h : 0ℝ ≤ℝ h
          0≤h = <⇒≤ℝ 0<h

          0≤0h : 0ℝ ≤ℝ 0ℝ +ℝ h
          0≤0h = 0≤0+h h 0<h

          orig : RealI
          orig = (expℝ (0ℝ +ℝ h) 0≤0h -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ})) -ℝ (1ℝ *ℝ h)

          bounds = bd0 h 0<h h<d 0≤0h

          shape : ((expℝ (x +ℝ h) 0≤x+h -ℝ X) -ℝ (X *ℝ h)) ≈ℝ X *ℝ orig
          shape = point-res x h 0≤x 0≤h 0≤x+h 0≤0h

          up0 : X *ℝ orig ≤ℝ embedℚ (ε k) *ℝ h
          up0 = scale-upper X 0≤X k j h orig 0≤h cap≤ (proj₁ bounds)

          up : ((expℝ (x +ℝ h) 0≤x+h -ℝ X) -ℝ (X *ℝ h)) ≤ℝ embedℚ (ε k) *ℝ h
          up = ≤ℝ-resp-≈ (≈ℝ-sym shape) ≈ℝ-refl up0

          dn0 : (0ℝ -ℝ embedℚ (ε k) *ℝ h) ≤ℝ X *ℝ orig
          dn0 = scale-lower X 0≤X k j h orig 0≤h cap≤ (proj₂ bounds)

          dn : (0ℝ -ℝ embedℚ (ε k) *ℝ h) ≤ℝ ((expℝ (x +ℝ h) 0≤x+h -ℝ X) -ℝ (X *ℝ h))
          dn = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym shape) dn0
        in
          up , dn)

------------------------------------------------------------------------
-- Constant multiples of the exponential
--
-- 指数函数的常数倍

-- Multiplying by a nonnegative constant scales the derivative.
--
-- 乘以非正常数使导数同倍缩放。
exp-deriv-mul : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (c : RealI) (0≤c : 0ℝ ≤ℝ c) →
  DerivAtʳ-dom (λ y p → c *ℝ expℝ y p) x 0≤x (c *ℝ expℝ x 0≤x)
exp-deriv-mul x 0≤x c 0≤c =
  deriv-const-mul expℝ x 0≤x (expℝ x 0≤x) c 0≤c (exp-deriv-any x 0≤x)

-- The same for a nonpositive constant.
--
-- 非正常数同样。
exp-deriv-mul-neg : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (c : RealI) (c≤0 : c ≤ℝ 0ℝ) →
  DerivAtʳ-dom (λ y p → c *ℝ expℝ y p) x 0≤x (c *ℝ expℝ x 0≤x)
exp-deriv-mul-neg x 0≤x c c≤0 =
  deriv-const-mul-neg expℝ x 0≤x (expℝ x 0≤x) c c≤0 (exp-deriv-any x 0≤x)

-- Placing the factor on the right is a pointwise commutation
-- The product is moved inside the function and the value is moved back
-- at the end.
--
-- 把因子放到右边只需逐点交换
-- 乘积先在函数内换位，末了再把导数值换回来。
exp-deriv-comm : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (c : RealI) (0≤c : 0ℝ ≤ℝ c) →
  DerivAtʳ-dom (λ y p → expℝ y p *ℝ c) x 0≤x (expℝ x 0≤x *ℝ c)
exp-deriv-comm x 0≤x c 0≤c =
  let
    fd : DerivAtʳ-dom (λ y p → expℝ y p *ℝ c) x 0≤x (c *ℝ expℝ x 0≤x)
    fd = deriv-fun-cong (λ y p → c *ℝ expℝ y p) (λ y p → expℝ y p *ℝ c)
           x 0≤x (c *ℝ expℝ x 0≤x) (λ y p → *ℝ-comm c (expℝ y p))
           (exp-deriv-mul x 0≤x c 0≤c)
  in
    deriv-cong (λ y p → expℝ y p *ℝ c) x 0≤x (c *ℝ expℝ x 0≤x)
      (expℝ x 0≤x *ℝ c) (*ℝ-comm c (expℝ x 0≤x)) fd

------------------------------------------------------------------------
-- The two-sided increment bound of the exponential
--
-- 指数增量的双侧界

-- The derivative at any point delivers a two-sided bound for the
-- increment of the exponential on a right neighbourhood.
--
-- 任意点的导数给出指数增量在右邻域上的双侧界。
exp-lip : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  Σ RealI (λ M → Σ ℚ (λ r → (0ℚ < r) × LipAt expℝ x 0≤x M r
    × (expℝ x 0≤x ≤ℝ M) × (negℝ (expℝ x 0≤x) ≤ℝ M)))
exp-lip x 0≤x =
  deriv-lip expℝ x 0≤x (expℝ x 0≤x) (exp-deriv-any x 0≤x)

------------------------------------------------------------------------
-- A constant shift of the exponential
--
-- 指数函数加常数

-- Adding a constant to the exponential keeps the derivative.
--
-- 指数加常数，导数不变。
exp-deriv-shift : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (c : RealI) →
  DerivAtʳ-dom (λ y p → expℝ y p +ℝ c) x 0≤x (expℝ x 0≤x)
exp-deriv-shift x 0≤x c =
  deriv-add-const expℝ x 0≤x (expℝ x 0≤x) c (exp-deriv-any x 0≤x)

------------------------------------------------------------------------
-- An affine change of the exponential
--
-- 指数函数的仿射变换

-- A slope times the variable plus the exponential is differentiable
-- The slope passes through unchanged, the exponential contributes its
-- own value.
--
-- 斜率乘自变量再加指数可微
-- 斜率原样通过，指数贡献自身的值。
exp-deriv-affine : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (a : RealI) →
  DerivAtʳ-dom (λ y p → (a *ℝ y) +ℝ expℝ y p) x 0≤x (a +ℝ expℝ x 0≤x)
exp-deriv-affine x 0≤x a =
  deriv-affine expℝ x 0≤x (expℝ x 0≤x) a (exp-deriv-any x 0≤x)

------------------------------------------------------------------------
-- Two affine combinations of the exponential
--
-- 指数函数的两种仿射组合

-- A scaled exponential plus a constant slope times the variable is
-- differentiable, the slope and the scaled value adding up.
--
-- 缩放后的指数加常数斜率乘自变量可微，斜率与缩放后的值相加。
exp-deriv-affine-mul : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (a b : RealI)
  (0≤b : 0ℝ ≤ℝ b) →
  DerivAtʳ-dom (λ y p → (a *ℝ y) +ℝ (b *ℝ expℝ y p)) x 0≤x
    (a +ℝ (b *ℝ expℝ x 0≤x))
exp-deriv-affine-mul x 0≤x a b 0≤b =
  deriv-affine (λ y p → b *ℝ expℝ y p) x 0≤x (b *ℝ expℝ x 0≤x) a
    (deriv-const-mul expℝ x 0≤x (expℝ x 0≤x) b 0≤b (exp-deriv-any x 0≤x))

-- The exponential minus a linear term is differentiable, the slope
-- subtracted from the value.
--
-- 指数减线性项可微，斜率从点值中减去。
exp-deriv-minus-lin : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (a : RealI) →
  DerivAtʳ-dom (λ y p → expℝ y p -ℝ (a *ℝ y)) x 0≤x
    (expℝ x 0≤x -ℝ a)
exp-deriv-minus-lin x 0≤x a =
  deriv-diff-dom expℝ (λ y p → a *ℝ y) x 0≤x (expℝ x 0≤x) a
    (exp-deriv-any x 0≤x) (deriv-linear a x 0≤x)

------------------------------------------------------------------------
-- The exponential together with the identity
--
-- 指数与恒等映射的复合

-- The exponential plus the variable is differentiable.
--
-- 指数加自变量可微。
exp-deriv-plus-id : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → y +ℝ expℝ y p) x 0≤x (1ℝ +ℝ expℝ x 0≤x)
exp-deriv-plus-id x 0≤x =
  deriv-sum-dom (λ y p → y) expℝ x 0≤x 1ℝ (expℝ x 0≤x)
    (deriv-id-dom x 0≤x) (exp-deriv-any x 0≤x)

-- The exponential minus the variable is differentiable.
--
-- 指数减自变量可微。
exp-deriv-minus-id : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → expℝ y p -ℝ y) x 0≤x (expℝ x 0≤x -ℝ 1ℝ)
exp-deriv-minus-id x 0≤x =
  deriv-diff-dom expℝ (λ y p → y) x 0≤x (expℝ x 0≤x) 1ℝ
    (exp-deriv-any x 0≤x) (deriv-id-dom x 0≤x)

-- The exponential plus the variable plus a constant is differentiable
-- The shift is layered on top of the sum.
--
-- 指数加自变量再加常数可微
-- 平移叠在和之上。
exp-deriv-plus-id-shift : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (c : RealI) →
  DerivAtʳ-dom (λ y p → (y +ℝ expℝ y p) +ℝ c) x 0≤x
    (1ℝ +ℝ expℝ x 0≤x)
exp-deriv-plus-id-shift x 0≤x c =
  deriv-add-const (λ y p → y +ℝ expℝ y p) x 0≤x (1ℝ +ℝ expℝ x 0≤x) c
    (exp-deriv-plus-id x 0≤x)
