------------------------------------------------------------------------
-- The derivative of the exponential at a scaled argument
--
-- 缩放变元处指数的导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Scale where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _*_)
open import Data.Rational.Properties using (<⇒≤)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (rat-shrink)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using (+ℝ-identityˡ)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.Derivative.Bounds using
  (mul-neg; cap-mul; rat-above; scale-cap)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Precision using (k4)
open import Real.Interval.Derivative.Exp using (exp-deriv)
open import Real.Interval.Derivative.ExpGeneral using (point-res; 0≤0+h)
open import Real.Interval.Embed using (embedℚ-*)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using
  (expℝ-cong; expℝ-pos; expℝ-bound)
open import Real.Interval.Exp.AddReal using (0≤add)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Infimum using (≤ℝ-neg)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-assoc; *ℝ-distribˡ-+)
open import Real.Interval.Mul.Order using
  (+ℝ-cong; ≈-neg; *ℝ-≤-mono; *ℝ-nonNeg; pos*pos; ≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-resp-≈; <⇒≤ℝ; ≤ℝ-<trans; <-≤ℝ-trans; ≤ℝ-refl)
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect)

------------------------------------------------------------------------
-- Positivity and three factor commutations
--
-- 非负性与三因子换位

-- A positive slope times a nonnegative point is nonnegative.
--
-- 正斜率乘非负点非负。
0≤scale : (a : RealI) (0<a : 0ℝ <ℝ a) (y : RealI)
  (0≤y : 0ℝ ≤ℝ y) → 0ℝ ≤ℝ a *ℝ y
0≤scale a 0<a y 0≤y = *ℝ-nonNeg a y (<⇒≤ℝ 0<a) 0≤y

-- Swapping the middle factor of a product to the front keeps the product.
--
-- 把乘积的中间因子换到最前，乘积不变。
mul3-comm : (X e a : RealI) → (X *ℝ e) *ℝ a ≈ℝ (X *ℝ a) *ℝ e
mul3-comm X e a =
  ≈ℝ-trans (*ℝ-assoc X e a)
    (≈ℝ-trans (*ℝ-cong ≈ℝ-refl (*ℝ-comm e a))
      (≈ℝ-sym (*ℝ-assoc X a e)))

------------------------------------------------------------------------
-- Squeezing a scaled tolerance
--
-- 压住缩放后的容差

-- A capped factor squeezes the tolerance even when the increment being
-- scaled is that of the inner function, not the outer one.
--
-- 因子被封顶时，容差仍能压住被内层增量缩放过的界。
scale-small : (X a e E h : RealI) (0≤h : 0ℝ ≤ℝ h) →
  (X *ℝ a) *ℝ e ≤ℝ E → X *ℝ (e *ℝ (a *ℝ h)) ≤ℝ E *ℝ h
scale-small X a e E h 0≤h cap =
  let
    A≈B : X *ℝ (e *ℝ (a *ℝ h)) ≈ℝ ((X *ℝ a) *ℝ e) *ℝ h
    A≈B =
      ≈ℝ-trans (≈ℝ-sym (*ℝ-assoc X e (a *ℝ h)))
        (≈ℝ-trans (≈ℝ-sym (*ℝ-assoc (X *ℝ e) a h))
          (*ℝ-cong (mul3-comm X e a) ≈ℝ-refl))
  in
    ≤ℝ-resp-≈ (≈ℝ-sym A≈B) ≈ℝ-refl
      (*ℝ-≤-mono ((X *ℝ a) *ℝ e) E h cap 0≤h)

-- The same squeeze on the lower side, with the sign turned outside.
--
-- 同一收口的下侧形式，符号翻到外面。
scale-small-lower : (X a e E h : RealI) (0≤h : 0ℝ ≤ℝ h) →
  (X *ℝ a) *ℝ e ≤ℝ E →
  (0ℝ -ℝ E *ℝ h) ≤ℝ X *ℝ (0ℝ -ℝ (e *ℝ (a *ℝ h)))
scale-small-lower X a e E h 0≤h cap =
  let
    t : RealI
    t = e *ℝ (a *ℝ h)

    small : X *ℝ t ≤ℝ E *ℝ h
    small = scale-small X a e E h 0≤h cap

    nt : RealI
    nt = negℝ t

    mid : negℝ (X *ℝ t) ≈ℝ X *ℝ (0ℝ -ℝ t)
    mid =
      ≈ℝ-trans (≈ℝ-sym (mul-neg X t))
        (*ℝ-cong ≈ℝ-refl (≈ℝ-sym (+ℝ-identityˡ nt)))
  in
    ≤ℝ-resp-≈ (≈ℝ-sym (+ℝ-identityˡ (negℝ (E *ℝ h)))) mid
      (≤ℝ-neg small)

------------------------------------------------------------------------
-- The shape of the scaled residual
--
-- 缩放残差的外形

-- The residual of the composite is the value at the inner point times
-- the residual of the inner increment.
-- The inner increment `a *ℝ h` is carried as one point, so the split of
-- the exponential happens once, at that point.
--
-- 复合的残差是内层点上的函数值乘内层增量的残差。
-- 内层增量 `a *ℝ h` 作为整点搬运，指数的分裂只在该点发生一次。
scale-shape :
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (a : RealI) (0<a : 0ℝ <ℝ a)
  (h : RealI) (0<h : 0ℝ <ℝ h) (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
  (((expℝ (a *ℝ (x +ℝ h)) (0≤scale a 0<a (x +ℝ h) 0≤x+h)
     -ℝ expℝ (a *ℝ x) (0≤scale a 0<a x 0≤x)) -ℝ
    ((expℝ (a *ℝ x) (0≤scale a 0<a x 0≤x) *ℝ a) *ℝ h))
   ≈ℝ expℝ (a *ℝ x) (0≤scale a 0<a x 0≤x)
       *ℝ ((expℝ (0ℝ +ℝ (a *ℝ h)) (0≤0+h (a *ℝ h) (pos*pos a h 0<a 0<h))
             -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ})) -ℝ (1ℝ *ℝ (a *ℝ h))))
scale-shape x 0≤x a 0<a h 0<h 0≤x+h =
  let
    U : RealI
    U = a *ℝ x

    U0 : 0ℝ ≤ℝ U
    U0 = 0≤scale a 0<a x 0≤x

    X : RealI
    X = expℝ U U0

    hp : RealI
    hp = a *ℝ h

    0<hp : 0ℝ <ℝ hp
    0<hp = pos*pos a h 0<a 0<h

    0≤hp : 0ℝ ≤ℝ hp
    0≤hp = <⇒≤ℝ 0<hp

    pAdd : 0ℝ ≤ℝ U +ℝ hp
    pAdd = 0≤add U hp U0 0≤hp

    0≤0hp : 0ℝ ≤ℝ 0ℝ +ℝ hp
    0≤0hp = 0≤0+h hp 0<hp

    A : RealI
    A = expℝ (a *ℝ (x +ℝ h)) (0≤scale a 0<a (x +ℝ h) 0≤x+h)

    congA : A ≈ℝ expℝ (U +ℝ hp) pAdd
    congA = expℝ-cong (a *ℝ (x +ℝ h)) (U +ℝ hp)
              (0≤scale a 0<a (x +ℝ h) 0≤x+h) pAdd (*ℝ-distribˡ-+ a x h)

    res≈ : ((A -ℝ X) -ℝ ((X *ℝ a) *ℝ h))
         ≈ℝ ((expℝ (U +ℝ hp) pAdd -ℝ X) -ℝ (X *ℝ hp))
    res≈ = +ℝ-cong (+ℝ-cong congA ≈ℝ-refl) (≈-neg (*ℝ-assoc X a h))

    shape0 : ((expℝ (U +ℝ hp) pAdd -ℝ X) -ℝ (X *ℝ hp))
           ≈ℝ X *ℝ ((expℝ (0ℝ +ℝ hp) 0≤0hp -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
                     -ℝ (1ℝ *ℝ hp))
    shape0 = point-res U hp U0 0≤hp pAdd 0≤0hp
  in
    ≈ℝ-trans res≈ shape0

------------------------------------------------------------------------
-- Both sides from a single shape
--
-- 由同一个外形同时得两侧

-- A single transfer of the residual gives both the upper and the lower
-- side; the residual itself enters only as a parameter.
--
-- 残差只搬运一次，上下两侧同时得到；残差本身只以参数形式进入。
scale-sides : (X a h e E r o : RealI)
  (0≤X : 0ℝ ≤ℝ X) (0≤h : 0ℝ ≤ℝ h)
  (shape : r ≈ℝ X *ℝ o)
  (ob : (o ≤ℝ e *ℝ (a *ℝ h)) × ((0ℝ -ℝ e *ℝ (a *ℝ h)) ≤ℝ o))
  (cap : (X *ℝ a) *ℝ e ≤ℝ E) →
  (r ≤ℝ E *ℝ h) × ((0ℝ -ℝ E *ℝ h) ≤ℝ r)
scale-sides X a h e E r o 0≤X 0≤h shape ob cap =
  let
    t : RealI
    t = e *ℝ (a *ℝ h)

    up1 : X *ℝ o ≤ℝ X *ℝ t
    up1 =
      ≤ℝ-resp-≈ (*ℝ-comm o X) (*ℝ-comm t X)
        (*ℝ-≤-mono o t X (proj₁ ob) 0≤X)

    up0 : X *ℝ o ≤ℝ E *ℝ h
    up0 = ≤ℝ-trans up1 (scale-small X a e E h 0≤h cap)

    up : r ≤ℝ E *ℝ h
    up = ≤ℝ-resp-≈ (≈ℝ-sym shape) ≈ℝ-refl up0

    dn0 : (0ℝ -ℝ E *ℝ h) ≤ℝ X *ℝ (0ℝ -ℝ t)
    dn0 = scale-small-lower X a e E h 0≤h cap

    dn1 : X *ℝ (0ℝ -ℝ t) ≤ℝ X *ℝ o
    dn1 =
      ≤ℝ-resp-≈ (*ℝ-comm (0ℝ -ℝ t) X) (*ℝ-comm o X)
        (*ℝ-≤-mono (0ℝ -ℝ t) o X (proj₂ ob) 0≤X)

    dn2 : (0ℝ -ℝ E *ℝ h) ≤ℝ X *ℝ o
    dn2 = ≤ℝ-trans dn0 dn1

    dn : (0ℝ -ℝ E *ℝ h) ≤ℝ r
    dn = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym shape) dn2
  in
    up , dn

------------------------------------------------------------------------
-- One increment of the scaled exponential
--
-- 缩放指数的一步增量

-- The residual, its value at zero, and the shape relating them are all
-- kept inside this single increment step, so that each of them is built
-- once.
--
-- 残差、零点处的残差以及联系二者的外形都收在这一步之内，各自只构造一次。
scale-h : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (a : RealI) (0<a : 0ℝ <ℝ a)
  (j k : ℕ)
  (h : RealI) (0<h : 0ℝ <ℝ h) (0≤x+h : 0ℝ ≤ℝ x +ℝ h)
  (hp<r0 : a *ℝ h <ℝ embedℚ (ε (k4 j)))
  (cap : (expℝ (a *ℝ x) (0≤scale a 0<a x 0≤x) *ℝ a) *ℝ embedℚ (ε j)
         ≤ℝ embedℚ (ε k)) →
  (((expℝ (a *ℝ (x +ℝ h)) (0≤scale a 0<a (x +ℝ h) 0≤x+h)
     -ℝ expℝ (a *ℝ x) (0≤scale a 0<a x 0≤x)) -ℝ
    ((expℝ (a *ℝ x) (0≤scale a 0<a x 0≤x) *ℝ a) *ℝ h)
    ≤ℝ embedℚ (ε k) *ℝ h)
   × ((0ℝ -ℝ embedℚ (ε k) *ℝ h)
      ≤ℝ ((expℝ (a *ℝ (x +ℝ h)) (0≤scale a 0<a (x +ℝ h) 0≤x+h)
            -ℝ expℝ (a *ℝ x) (0≤scale a 0<a x 0≤x)) -ℝ
          ((expℝ (a *ℝ x) (0≤scale a 0<a x 0≤x) *ℝ a) *ℝ h))))
scale-h x 0≤x a 0<a j k h 0<h 0≤x+h hp<r0 cap =
  let
    X : RealI
    X = expℝ (a *ℝ x) (0≤scale a 0<a x 0≤x)

    0≤X : 0ℝ ≤ℝ X
    0≤X = <⇒≤ℝ (expℝ-pos (a *ℝ x) (0≤scale a 0<a x 0≤x))

    hp : RealI
    hp = a *ℝ h

    0<hp : 0ℝ <ℝ hp
    0<hp = pos*pos a h 0<a 0<h

    0≤0hp : 0ℝ ≤ℝ 0ℝ +ℝ hp
    0≤0hp = 0≤0+h hp 0<hp
  in
    scale-sides X a h (embedℚ (ε j)) (embedℚ (ε k))
      ((expℝ (a *ℝ (x +ℝ h)) (0≤scale a 0<a (x +ℝ h) 0≤x+h)
        -ℝ X) -ℝ ((X *ℝ a) *ℝ h))
      ((expℝ (0ℝ +ℝ hp) 0≤0hp -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
        -ℝ (1ℝ *ℝ hp))
      0≤X (<⇒≤ℝ 0<h)
      (scale-shape x 0≤x a 0<a h 0<h 0≤x+h)
      (proj₂ (proj₂ (exp-deriv j)) hp 0<hp hp<r0 0≤0hp)
      cap

------------------------------------------------------------------------
-- The exponential of a linear inner function
--
-- 线性内层的指数

-- The slope of the composite is the value at the inner point multiplied
-- by the slope of the inner function.
-- The radius is shrunk so that the scaled increment stays inside the
-- radius of the zeroth order derivative at zero.
--
-- 复合的斜率是内层点上的函数值乘内层斜率。
-- 半径再收缩一次，使缩放后的增量落在零点处零阶导数的半径之内。
exp-deriv-scale :
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (a : RealI) (0<a : 0ℝ <ℝ a) →
  DerivAtʳ-dom (λ y p → expℝ (a *ℝ y) (0≤scale a 0<a y p)) x 0≤x
    (expℝ (a *ℝ x) (0≤scale a 0<a x 0≤x) *ℝ a)
exp-deriv-scale x 0≤x a 0<a k =
  let
    U : RealI
    U = a *ℝ x

    U0 : 0ℝ ≤ℝ U
    U0 = 0≤scale a 0<a x 0≤x

    X : RealI
    X = expℝ U U0

    0≤a : 0ℝ ≤ℝ a
    0≤a = <⇒≤ℝ 0<a

    qb : Σ ℚ (λ Q → a <ℝ embedℚ Q)
    qb = rat-above a

    q : ℚ
    q = proj₁ qb

    a<q : a <ℝ embedℚ q
    a<q = proj₂ qb

    0<q : 0ℚ < q
    0<q = embedℚ-reflect 0ℚ q (≤ℝ-<trans 0≤a a<q)

    0≤q : 0ℚ ≤ q
    0≤q = <⇒≤ 0<q

    0≤eq : 0ℝ ≤ℝ embedℚ q
    0≤eq = <⇒≤ℝ (≤ℝ-<trans 0≤a a<q)

    xb : Σ ℚ (λ P → x <ℝ embedℚ P)
    xb = rat-above x

    px : ℚ
    px = proj₁ xb

    x<px : x <ℝ embedℚ px
    x<px = proj₂ xb

    U≤pq : U ≤ℝ embedℚ (q * px)
    U≤pq = cap-mul a x q px 0≤x 0≤eq (<⇒≤ℝ a<q) (<⇒≤ℝ x<px)

    0<epx′ : 0ℝ <ℝ embedℚ px
    0<epx′ = ≤ℝ-<trans 0≤x x<px

    0<eqpx : 0ℝ <ℝ embedℚ q *ℝ embedℚ px
    0<eqpx = pos*pos (embedℚ q) (embedℚ px) (≤ℝ-<trans 0≤a a<q) 0<epx′

    0<eqpx′ : 0ℝ <ℝ embedℚ (q * px)
    0<eqpx′ = ≈-<-respʳ (≈ℝ-sym (embedℚ-* q px)) 0<eqpx

    0<qpx : 0ℚ < q * px
    0<qpx = embedℚ-reflect 0ℚ (q * px) 0<eqpx′

    0≤qpx : 0ℚ ≤ q * px
    0≤qpx = <⇒≤ 0<qpx

    bb : Σ ℚ (λ B → X ≤ℝ embedℚ B)
    bb = expℝ-bound U U0 (q * px) 0≤qpx U≤pq (ε 0) (0<ε 0)

    B : ℚ
    B = proj₁ bb

    X≤B : X ≤ℝ embedℚ B
    X≤B = proj₂ bb

    0<eB : 0ℝ <ℝ embedℚ B
    0<eB = <-≤ℝ-trans (expℝ-pos U U0) X≤B

    Xa≤Bq : X *ℝ a ≤ℝ embedℚ (B * q)
    Xa≤Bq = cap-mul X a B q 0≤a (<⇒≤ℝ 0<eB) X≤B (<⇒≤ℝ a<q)

    0<eBq : 0ℝ <ℝ embedℚ B *ℝ embedℚ q
    0<eBq = pos*pos (embedℚ B) (embedℚ q) 0<eB (≤ℝ-<trans 0≤a a<q)

    0<eBq′ : 0ℝ <ℝ embedℚ (B * q)
    0<eBq′ = ≈-<-respʳ (≈ℝ-sym (embedℚ-* B q)) 0<eBq

    0<Bq : 0ℚ < B * q
    0<Bq = embedℚ-reflect 0ℚ (B * q) 0<eBq′

    sc : Σ ℕ (λ j → (X *ℝ a) *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k))
    sc = scale-cap (X *ℝ a) k (B * q) 0<Bq Xa≤Bq

    j : ℕ
    j = proj₁ sc

    cap≤ : (X *ℝ a) *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k)
    cap≤ = proj₂ sc

    r0 : ℚ
    r0 = ε (k4 j)

    0<r0 : 0ℚ < r0
    0<r0 = 0<ε (k4 j)

    sh : Σ ℕ (λ n → ε n * q < r0)
    sh = rat-shrink q 0≤q r0 0<r0

    n : ℕ
    n = proj₁ sh

    εnq<r0 : ε n * q < r0
    εnq<r0 = proj₂ sh

    0<εn : 0ℚ < ε n
    0<εn = 0<ε n

    0<eεn : 0ℝ <ℝ embedℚ (ε n)
    0<eεn = 0<embedℚ (ε n) 0<εn

    0≤eεn : 0ℝ ≤ℝ embedℚ (ε n)
    0≤eεn = <⇒≤ℝ 0<eεn

    eεna≤eqεn : embedℚ (ε n) *ℝ a ≤ℝ embedℚ (ε n * q)
    eεna≤eqεn =
      cap-mul (embedℚ (ε n)) a (ε n) q 0≤a 0≤eεn
        (≤ℝ-refl {embedℚ (ε n)}) (<⇒≤ℝ a<q)

    a*eεn≤eqεn : a *ℝ embedℚ (ε n) ≤ℝ embedℚ (ε n * q)
    a*eεn≤eqεn =
      ≤ℝ-resp-≈ (≈ℝ-sym (*ℝ-comm a (embedℚ (ε n)))) ≈ℝ-refl eεna≤eqεn

    eqεn<r0 : embedℚ (ε n * q) <ℝ embedℚ r0
    eqεn<r0 = embedℚ-mono (ε n * q) r0 εnq<r0

    a*d<r0 : a *ℝ embedℚ (ε n) <ℝ embedℚ r0
    a*d<r0 = ≤ℝ-<trans a*eεn≤eqεn eqεn<r0
  in
    ε n , 0<εn ,
      (λ h 0<h h<d 0≤x+h →
        scale-h x 0≤x a 0<a j k h 0<h 0≤x+h
          (≤ℝ-<trans
            (≤ℝ-resp-≈ (≈ℝ-sym (*ℝ-comm a h)) (≈ℝ-sym (*ℝ-comm a (embedℚ (ε n))))
              (*ℝ-≤-mono h (embedℚ (ε n)) a (<⇒≤ℝ h<d) 0≤a))
            a*d<r0)
          cap≤)
