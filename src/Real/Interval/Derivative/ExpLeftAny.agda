------------------------------------------------------------------------
-- The left derivative of the exponential away from the origin
--
-- 指数在原点之外的左导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.ExpLeftAny where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _*_)
open import Data.Rational.Properties using (<⇒≤)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import Real using (ε; 0<ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.Derivative.Bounds using
  (rat-above; scale-cap; scale-lower; scale-upper)
open import Real.Interval.Derivative.Domain using (DerivAtˡ-dom-at)
open import Real.Interval.Derivative.ExpLeftTop using
  (exp-left-lower; exp-left-upper)
open import Real.Interval.Derivative.Precision using (k3)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-bound; expℝ-pos)
open import Real.Interval.Elementary.ExpNeg using (expInv; nonNeg-neg)
open import Real.Interval.Elementary.ExpSigned using (0<-negℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.AddMixed using (expℝ'-add)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-distribˡ-+; *ℝ-identityˡ; *ℝ-identityʳ)
open import Real.Interval.Mul.Order using (+ℝ-cong; ≈-neg; *ℝ-neg)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using
  (≤ℝ-resp-≈; <⇒≤ℝ; <-≤ℝ-trans; ≤ℝ-<trans)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect)

------------------------------------------------------------------------
-- Pulling the point out of the residual
--
-- 把点从残差中提出

-- The point is replaced by the point times one, and the product is
-- distributed over the difference.
--
-- 点先换成点乘壹，再让乘积分配到差上。
pull-first : (X Y : RealI) → (X *ℝ Y -ℝ X) ≈ℝ X *ℝ (Y -ℝ 1ℝ)
pull-first X Y =
  beginℝ
    X *ℝ Y -ℝ X
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈-neg (≈ℝ-sym (*ℝ-identityʳ X))) ⟩
    X *ℝ Y +ℝ negℝ (X *ℝ 1ℝ)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-neg X 1ℝ)) ⟩
    X *ℝ Y +ℝ X *ℝ (negℝ 1ℝ)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribˡ-+ X Y (negℝ 1ℝ)) ⟩
    X *ℝ (Y -ℝ 1ℝ)
    ∎ℝ

-- The same for the subtracted linear term: its factor moves outside.
--
-- 被减去的线性项同样处理：其因子移到外面。
pull-second : (X Y h : RealI) →
  (X *ℝ (Y -ℝ 1ℝ) -ℝ (X *ℝ h)) ≈ℝ X *ℝ ((Y -ℝ 1ℝ) -ℝ h)
pull-second X Y h =
  beginℝ
    X *ℝ (Y -ℝ 1ℝ) -ℝ (X *ℝ h)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-neg X h)) ⟩
    X *ℝ (Y -ℝ 1ℝ) +ℝ X *ℝ (negℝ h)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribˡ-+ X (Y -ℝ 1ℝ) (negℝ h)) ⟩
    X *ℝ ((Y -ℝ 1ℝ) -ℝ h)
    ∎ℝ

-- The residual at a point to the left of it is the value at the point
-- times the residual of the negative increment: the addition law for the
-- mixed sign pair splits the value, and the factor is pulled out twice.
--
-- 点在左侧的残差是该点之值乘以负增量的残差：混合符号对的加法律把值拆开，
-- 因子分两次提出。
left-point-res : (x h : RealI) (0≤x : 0ℝ ≤ℝ x) (h<0 : h <ℝ 0ℝ)
  (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
  ((expℝ (x +ℝ h) 0≤x+h -ℝ expℝ x 0≤x) -ℝ (expℝ x 0≤x *ℝ h))
    ≈ℝ expℝ x 0≤x
        *ℝ (((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ)
              -ℝ (1ℝ *ℝ h)))
left-point-res x h 0≤x h<0 0≤x+h =
  beginℝ
    (expℝ (x +ℝ h) 0≤x+h -ℝ expℝ x 0≤x) -ℝ (expℝ x 0≤x *ℝ h)
      ≈ℝ⟨ +ℝ-cong
            (+ℝ-cong
              (expℝ'-add x h (inj₁ 0≤x) (inj₂ h<0) (inj₁ 0≤x+h))
              ≈ℝ-refl)
            ≈ℝ-refl ⟩
    (expℝ x 0≤x *ℝ expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))
       -ℝ expℝ x 0≤x)
      -ℝ (expℝ x 0≤x *ℝ h)
      ≈ℝ⟨ +ℝ-cong
            (pull-first (expℝ x 0≤x)
              (expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))))
            ≈ℝ-refl ⟩
    (expℝ x 0≤x
       *ℝ (expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ))
      -ℝ (expℝ x 0≤x *ℝ h)
      ≈ℝ⟨ pull-second (expℝ x 0≤x)
            (expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0))) h ⟩
    expℝ x 0≤x
      *ℝ ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) -ℝ h)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (+ℝ-cong ≈ℝ-refl (≈-neg (≈ℝ-sym (*ℝ-identityˡ h)))) ⟩
    expℝ x 0≤x
      *ℝ (((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ)
            -ℝ (1ℝ *ℝ h)))
    ∎ℝ

------------------------------------------------------------------------
-- The left derivative at a point of the domain
--
-- 定义域一点处的左导数

-- The origin estimate at a shrunken level, scaled by the value at the
-- point: the point is bounded by a rational above it, the shrunken level
-- absorbs that bound, and the sign of the size is the one of a negative
-- increment.
--
-- 缩小层上的原点估计按该点之值缩放：点被其上方的一个有理数界住，缩小层吸收
-- 该界，而增量大小的符号取自负增量的符号。
left-at-level : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (k j : ℕ)
  (cap≤ : expℝ x 0≤x *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k))
  (h : RealI) (h<0 : h <ℝ 0ℝ)
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 j))))
  (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
  ( ((expℝ (x +ℝ h) 0≤x+h -ℝ expℝ x 0≤x) -ℝ (expℝ x 0≤x *ℝ h))
      ≤ℝ embedℚ (ε k) *ℝ negℝ h )
  × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ negℝ h))
      ≤ℝ ((expℝ (x +ℝ h) 0≤x+h -ℝ expℝ x 0≤x) -ℝ (expℝ x 0≤x *ℝ h)) )
left-at-level x 0≤x k j cap≤ h h<0 h>negd 0≤x+h =
  ( ≤ℝ-resp-≈
      (≈ℝ-sym
        (left-point-res x h 0≤x h<0 0≤x+h))
      ≈ℝ-refl
      (scale-upper (expℝ x 0≤x) (<⇒≤ℝ (expℝ-pos x 0≤x)) k j
        (negℝ h)
        ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
        (<⇒≤ℝ (0<-negℝ h h<0)) cap≤
        (exp-left-upper j h h<0 h>negd))
  , ≤ℝ-resp-≈ ≈ℝ-refl
      (≈ℝ-sym
        (left-point-res x h 0≤x h<0 0≤x+h))
      (scale-lower (expℝ x 0≤x) (<⇒≤ℝ (expℝ-pos x 0≤x)) k j
        (negℝ h)
        ((expInv (negℝ h) (nonNeg-neg h (<⇒≤ℝ h<0)) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
        (<⇒≤ℝ (0<-negℝ h h<0)) cap≤
        (exp-left-lower j h h<0 h>negd)) )

-- The exponential has left derivative equal to its value at every point of
-- its domain.
--
-- 指数在定义域每一点的左导数等于该点的函数值。
exp-deriv-left-any : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtˡ-dom-at expℝ x 0≤x (expℝ x 0≤x)
exp-deriv-left-any x 0≤x k =
  let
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

    bnd : Σ ℚ (λ B → expℝ x 0≤x ≤ℝ embedℚ B)
    bnd = expℝ-bound x 0≤x pa 0≤pa (<⇒≤ℝ x<pa) (ε 0) (0<ε 0)

    B : ℚ
    B = proj₁ bnd

    X≤B : expℝ x 0≤x ≤ℝ embedℚ B
    X≤B = proj₂ bnd

    0<embedB : 0ℝ <ℝ embedℚ B
    0<embedB = <-≤ℝ-trans (expℝ-pos x 0≤x) X≤B

    0<B : 0ℚ < B
    0<B = embedℚ-reflect 0ℚ B 0<embedB

    cap : Σ ℕ (λ i → expℝ x 0≤x *ℝ embedℚ (ε i) ≤ℝ embedℚ (ε k))
    cap = scale-cap (expℝ x 0≤x) k B 0<B X≤B

    j : ℕ
    j = proj₁ cap

    cap≤ : expℝ x 0≤x *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k)
    cap≤ = proj₂ cap
  in
    ε (k3 (k3 j)) , 0<ε (k3 (k3 j)) ,
      (λ h h<0 h>negd 0≤x+h →
        left-at-level x 0≤x k j cap≤ h h<0 h>negd 0≤x+h)
