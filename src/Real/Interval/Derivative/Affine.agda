------------------------------------------------------------------------
-- Affine changes: a constant addend and a linear term
--
-- 仿射变换：常数平移项与线性项
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Affine where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_)
open import Data.Rational.Properties using (<⇒≤)

open import Real using (ε; 0<ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; +ℝ-identityˡ; +ℝ-identityʳ; negℝ-negℝ; negℝ-0ℝ; x-ℝx)
open import Real.Interval.Derivative.Bounds using (≈⇒≤-l)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Core using (deriv-id)
open import Real.Interval.Derivative.Precision using (k1)
open import Real.Interval.Derivative.Laws using
  (BoundsAt; deriv-sum; narrow-bounds)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Infimum using (≤ℝ-neg)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-distribˡ-+)
open import Real.Interval.Mul.Order using (+ℝ-cong; *ℝ-nonNeg)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (≤ℝ-resp-≈; ≤ℝ-refl; <⇒≤ℝ)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Shifting both ends of a difference
--
-- 差分两端同时平移

-- Adding the same addend to both ends leaves the difference unchanged
--
-- 差分两端加上同一加项，差值不变
shift-cancel : (a b c : RealI) → (a +ℝ c) -ℝ (b +ℝ c) ≈ℝ (a -ℝ b)
shift-cancel a b c =
  let
    n1 : (a +ℝ c) +ℝ negℝ (b +ℝ c) ≈ℝ (a +ℝ c) +ℝ (negℝ b +ℝ negℝ c)
    n1 = +ℝ-cong ≈ℝ-refl (negℝ-+-distrib b c)

    n2 : (a +ℝ c) +ℝ (negℝ b +ℝ negℝ c) ≈ℝ (a +ℝ c) +ℝ (negℝ c +ℝ negℝ b)
    n2 = +ℝ-cong ≈ℝ-refl (+ℝ-comm (negℝ b) (negℝ c))

    n3 : (a +ℝ c) +ℝ (negℝ c +ℝ negℝ b) ≈ℝ ((a +ℝ c) +ℝ negℝ c) +ℝ negℝ b
    n3 = ≈ℝ-sym (+ℝ-assoc (a +ℝ c) (negℝ c) (negℝ b))

    n4 : ((a +ℝ c) +ℝ negℝ c) +ℝ negℝ b ≈ℝ a +ℝ negℝ b
    n4 = +ℝ-cong
           (beginℝ
             (a +ℝ c) +ℝ negℝ c
               ≈ℝ⟨ +ℝ-assoc a c (negℝ c) ⟩
             a +ℝ (c +ℝ negℝ c)
               ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (x-ℝx c) ⟩
             a +ℝ 0ℝ
               ≈ℝ⟨ +ℝ-identityʳ a ⟩
             a
             ∎ℝ)
           ≈ℝ-refl
  in
    beginℝ
      (a +ℝ c) +ℝ negℝ (b +ℝ c)
        ≈ℝ⟨ n1 ⟩
      (a +ℝ c) +ℝ (negℝ b +ℝ negℝ c)
        ≈ℝ⟨ n2 ⟩
      (a +ℝ c) +ℝ (negℝ c +ℝ negℝ b)
        ≈ℝ⟨ n3 ⟩
      ((a +ℝ c) +ℝ negℝ c) +ℝ negℝ b
        ≈ℝ⟨ n4 ⟩
      a +ℝ negℝ b
      ∎ℝ

------------------------------------------------------------------------
-- Adding a constant to the function
--
-- 函数加上常数

-- A constant addend changes neither the derivative nor the modulus
--
-- 常数加项不改导数，也不改模数
deriv-add-const :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l c : RealI) → DerivAtʳ-dom f x 0≤x l →
  DerivAtʳ-dom (λ y p → f y p +ℝ c) x 0≤x l
deriv-add-const f x 0≤x l c df k =
  ( proj₁ (df k) , proj₁ (proj₂ (df k)) ,
    λ h 0<h (h<r : h <ℝ embedℚ (proj₁ (df k))) 0≤x+h →
      let
        Δ : RealI
        Δ = f (x +ℝ h) 0≤x+h -ℝ f x 0≤x

        Δ' : RealI
        Δ' = (f (x +ℝ h) 0≤x+h +ℝ c) -ℝ (f x 0≤x +ℝ c)

        res : RealI
        res = Δ -ℝ (l *ℝ h)

        res' : RealI
        res' = Δ' -ℝ (l *ℝ h)

        sh : Δ' ≈ℝ Δ
        sh = shift-cancel (f (x +ℝ h) 0≤x+h) (f x 0≤x) c

        rs : res' ≈ℝ res
        rs = +ℝ-cong sh ≈ℝ-refl

        bp = proj₂ (proj₂ (df k)) h 0<h h<r 0≤x+h
      in
        ( ≤ℝ-resp-≈ (≈ℝ-sym rs) ≈ℝ-refl (proj₁ bp)
        , ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym rs) (proj₂ bp) ))

------------------------------------------------------------------------
-- The linear term
--
-- 线性项

-- The residual of a linear term vanishes
--
-- 线性项的残差恒为零
lin-res : (c x h : RealI) →
  ((c *ℝ (x +ℝ h) -ℝ c *ℝ x) -ℝ (c *ℝ h)) ≈ℝ 0ℝ
lin-res c x h =
  let
    a : c *ℝ (x +ℝ h) ≈ℝ (c *ℝ x) +ℝ (c *ℝ h)
    a = *ℝ-distribˡ-+ c x h

    b : ((c *ℝ x) +ℝ (c *ℝ h)) +ℝ negℝ (c *ℝ x) ≈ℝ c *ℝ h
    b =
      beginℝ
        ((c *ℝ x) +ℝ (c *ℝ h)) +ℝ negℝ (c *ℝ x)
          ≈ℝ⟨ +ℝ-cong (+ℝ-comm (c *ℝ x) (c *ℝ h)) ≈ℝ-refl ⟩
        ((c *ℝ h) +ℝ (c *ℝ x)) +ℝ negℝ (c *ℝ x)
          ≈ℝ⟨ +ℝ-assoc (c *ℝ h) (c *ℝ x) (negℝ (c *ℝ x)) ⟩
        (c *ℝ h) +ℝ ((c *ℝ x) +ℝ negℝ (c *ℝ x))
          ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (x-ℝx (c *ℝ x)) ⟩
        (c *ℝ h) +ℝ 0ℝ
          ≈ℝ⟨ +ℝ-identityʳ (c *ℝ h) ⟩
        c *ℝ h
        ∎ℝ
  in
    ≈ℝ-trans (+ℝ-cong (≈ℝ-trans (+ℝ-cong a ≈ℝ-refl) b) ≈ℝ-refl)
      (x-ℝx (c *ℝ h))

-- A linear term has its slope as derivative at every point of the domain
--
-- 线性项在定义域每点的导数都是其斜率
lin-bounds : (c x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) (r : ℚ) →
  BoundsAt (λ y p → c *ℝ y) x 0≤x c n r
lin-bounds c x 0≤x n r h 0<h h<r 0≤x+h =
      let
        res : RealI
        res = (c *ℝ (x +ℝ h) -ℝ c *ℝ x) -ℝ (c *ℝ h)

        res≈0 : res ≈ℝ 0ℝ
        res≈0 = lin-res c x h

        0≤h : 0ℝ ≤ℝ h
        0≤h = <⇒≤ℝ 0<h

        0≤εk : 0ℝ ≤ℝ embedℚ (ε n)
        0≤εk = embed-nonNeg (ε n) (<⇒≤ (0<ε n))

        0≤εkh : 0ℝ ≤ℝ embedℚ (ε n) *ℝ h
        0≤εkh = *ℝ-nonNeg (embedℚ (ε n)) h 0≤εk 0≤h

        up : res ≤ℝ embedℚ (ε n) *ℝ h
        up = ≤ℝ-trans (≈⇒≤-l res 0ℝ res≈0) 0≤εkh

        nh : RealI
        nh = negℝ (embedℚ (ε n) *ℝ h)

        zl : 0ℝ -ℝ embedℚ (ε n) *ℝ h ≈ℝ nh
        zl = +ℝ-identityˡ nh

        nh≤0 : 0ℝ -ℝ embedℚ (ε n) *ℝ h ≤ℝ 0ℝ
        nh≤0 = ≤ℝ-resp-≈ (≈ℝ-sym zl) negℝ-0ℝ
                 (≤ℝ-neg {x = 0ℝ} {y = embedℚ (ε n) *ℝ h} 0≤εkh)

        dn : 0ℝ -ℝ embedℚ (ε n) *ℝ h ≤ℝ res
        dn = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym res≈0) nh≤0
      in
        ( up , dn )

-- A linear term has its slope as derivative at every point of the domain
--
-- 线性项在定义域每点的导数都是其斜率
deriv-linear : (c x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → c *ℝ y) x 0≤x c
deriv-linear c x 0≤x k =
  ( ε 0 , 0<ε 0 ,
    λ h 0<h h<r 0≤x+h →
      lin-bounds c x 0≤x k (ε 0) h 0<h h<r 0≤x+h )

------------------------------------------------------------------------
-- Affine composition
--
-- 仿射复合

-- A linear term plus a differentiable function is differentiable
-- The linear part has no radius of its own, so the sum inherits the
-- radius of the other summand at each level
--
-- 线性项加可微函数仍可微
-- 线性项自身没有半径，故和在每层沿用另一加项的半径
deriv-affine : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf c : RealI) →
  DerivAtʳ-dom f x 0≤x lf →
  DerivAtʳ-dom (λ y p → (c *ℝ y) +ℝ f y p) x 0≤x (c +ℝ lf)
deriv-affine f x 0≤x lf c df =
  deriv-sum (λ y p → c *ℝ y) f x 0≤x c lf
    (λ k → proj₁ (df (k1 k)))
    (λ k → proj₁ (proj₂ (df (k1 k))))
    (λ k → lin-bounds c x 0≤x (k1 k) (proj₁ (df (k1 k))))
    (λ k → narrow-bounds f x 0≤x lf (k1 k) (proj₁ (df (k1 k))) df ≤ℝ-refl)

------------------------------------------------------------------------
-- The identity on the domain
--
-- 定义域上的恒等映射

-- The identity map is differentiable on the domain, with slope one
-- The residual of the two-argument form unfolds to the one of the
-- identity on the whole line, so the membership proof of the shifted
-- point is simply dropped
--
-- 恒等映射在定义域上可微，斜率为一
-- 二参数写法的残差展开后就是全直线上恒等映射的残差，故移动点的成员证明
-- 直接丢弃
deriv-id-dom : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → y) x 0≤x 1ℝ
deriv-id-dom x 0≤x k =
  ( ε k , 0<ε k ,
    λ h 0<h h<r 0≤x+h → proj₂ (proj₂ (deriv-id x k)) h 0<h h<r )
