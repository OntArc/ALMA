------------------------------------------------------------------------
-- Powers, reciprocal powers and quotients of a shifted line
--
-- 平移直线的幂、幂倒数与幂商
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.RecipShift where

open import Data.Nat using (ℕ; suc)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; negℝ; _-ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-comm; +ℝ-identityʳ)
open import Real.Interval.Derivative.Affine using
  (deriv-id-dom; deriv-add-const; shift-cancel)
open import Real.Interval.Derivative.BandBounds using
  (band-self; neg-nonPos; InBand)
open import Real.Interval.Derivative.Base using (add-sub-self; DerivAtʳ-dom)
open import Real.Interval.Derivative.Chain using (deriv-chain-pos)
open import Real.Interval.Derivative.Laws using (deriv-cong)
open import Real.Interval.Derivative.LogArith using (pos-add)
open import Real.Interval.Derivative.Mul using (le-add-ℝˡ)
open import Real.Interval.Derivative.Pow using (nℝ; nℝ-pos; pslope)
open import Real.Interval.Derivative.PowDom using (deriv-pow-pos)
open import Real.Interval.Derivative.Quotient using
  (div-fun; div-inv; div-inv-sq; deriv-div-mono)
open import Real.Interval.Derivative.Recip using
  (above-pos; band-of-le; deriv-recip-mono)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-identityʳ)
open import Real.Interval.Mul.Order using (pos*pos; ≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (<⇒≤ℝ; ≤ℝ-+-monoˡ; ≤ℝ-self-add; ≤ℝ-refl; ≤ℝ-resp-≈)
open import Real.Interval.Pow using (_^ℝ_; ^ℝ-cong; ^ℝ-mono; ^ℝ-pos)
open import Real.Interval.Recip using (recipℝ)

------------------------------------------------------------------------
-- The reciprocal of a shifted line
--
-- 平移直线的倒数

-- The reciprocal of a line shifted by a positive constant has slope minus
-- the reciprocal of the square at the point, with the unit factor of the
-- inner slope kept in place. The shift is needed because y ↦ y^{-k} has no
-- positive lower bound at the origin.
--
-- 正平移直线的倒数以该点平方的倒数取负作为斜率，内层斜率的单位因子留在原处。
-- 带平移是必要的，因为 y ↦ y^{-k} 在原点没有正下界。
deriv-recip-shift :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → recipℝ (y +ℝ c) (above-pos c (y +ℝ c) 0<c (le-add-ℝˡ y c p)))
    x 0≤x
    (negℝ (1ℝ *ℝ recipℝ ((x +ℝ c) *ℝ (x +ℝ c))
      (pos*pos (x +ℝ c) (x +ℝ c)
        (above-pos c (x +ℝ c) 0<c (le-add-ℝˡ x c 0≤x))
        (above-pos c (x +ℝ c) 0<c (le-add-ℝˡ x c 0≤x)))))
deriv-recip-shift c 0<c x 0≤x =
  deriv-recip-mono (λ y p → y +ℝ c) x 0≤x 1ℝ 1ℝ c 0<c
    (λ y p → le-add-ℝˡ y c p)
    (deriv-add-const (λ y p → y) x 0≤x 1ℝ c (deriv-id-dom x 0≤x))
    (band-of-le 1ℝ 1ℝ ≤ℝ-refl
      (≤ℝ-trans (neg-nonPos 1ℝ (<⇒≤ℝ 0ℝ<ℝ1ℝ)) (<⇒≤ℝ 0ℝ<ℝ1ℝ)))
    (<⇒≤ℝ 0ℝ<ℝ1ℝ)

------------------------------------------------------------------------
-- A shifted line and its power
--
-- 平移直线及其幂

-- The shifted line is non-negative where the variable is, and positive where
-- the shift is.
--
-- 平移直线在变元非负处非负，在平移量为正处为正。
shift-nonNeg : (y c : RealI) (0≤y : 0ℝ ≤ℝ y) (0≤c : 0ℝ ≤ℝ c) → 0ℝ ≤ℝ (y +ℝ c)
shift-nonNeg y c 0≤y 0≤c = ≤ℝ-trans 0≤y (≤ℝ-self-add y c 0≤c)

-- A non negative point shifted by a positive constant stays positive.
--
-- 非负点经正常数平移后仍为正。
shift-pos : (y c : RealI) (0≤y : 0ℝ ≤ℝ y) (0<c : 0ℝ <ℝ c) → 0ℝ <ℝ (y +ℝ c)
shift-pos y c 0≤y 0<c = ≈-<-respʳ (+ℝ-comm c y) (pos-add c y 0<c 0≤y)

-- The power of the shifted line has the power-rule slope read at the shifted
-- point, the unit factor of the inner slope being removed after the chain
-- rule.
--
-- 平移直线的幂以平移点处取幂律斜率，内层斜率的单位因子在链式法则之后消去。
deriv-shift-pow :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  DerivAtʳ-dom (λ y p → (y +ℝ c) ^ℝ suc n) x 0≤x (pslope (x +ℝ c) n)
deriv-shift-pow c 0<c x 0≤x n =
  deriv-cong (λ y p → (y +ℝ c) ^ℝ suc n) x 0≤x
    (pslope (x +ℝ c) n *ℝ 1ℝ) (pslope (x +ℝ c) n)
    (*ℝ-identityʳ (pslope (x +ℝ c) n))
    (deriv-chain-pos (λ z q → z ^ℝ suc n) (λ y p → y +ℝ c) x 0≤x 1ℝ
      (pslope (x +ℝ c) n)
      0ℝ<ℝ1ℝ
      (pos*pos (nℝ (suc n)) ((x +ℝ c) ^ℝ n) (nℝ-pos n)
        (^ℝ-pos (x +ℝ c) (shift-pos x c 0≤x 0<c) n))
      (λ y y' p q eq → ^ℝ-cong eq (suc n))
      (λ y p → shift-nonNeg y c p (<⇒≤ℝ 0<c))
      (λ h 0<h 0≤x+h →
        ≈-<-respʳ (≈ℝ-sym (≈ℝ-trans (shift-cancel (x +ℝ h) x c) (add-sub-self x h))) 0<h)
      (deriv-add-const (λ y p → y) x 0≤x 1ℝ c (deriv-id-dom x 0≤x))
      (deriv-pow-pos (x +ℝ c) (shift-nonNeg x c 0≤x (<⇒≤ℝ 0<c)) (shift-pos x c 0≤x 0<c) n))

-- A positive shift does not exceed the point it is added to, on the
-- non-negative half-line.
--
-- 在非负半直线上，正平移量不超过它被加上的点。
c≤shift : (c y : RealI) (0≤y : 0ℝ ≤ℝ y) (0<c : 0ℝ <ℝ c) → c ≤ℝ y +ℝ c
c≤shift c y 0≤y 0<c =
  ≤ℝ-resp-≈ (+ℝ-identityʳ c) (+ℝ-comm c y)
    (≤ℝ-+-monoˡ {x = 0ℝ} {y = y} {z = c} 0≤y)

-- The same domination holds power by power.
--
-- 同一支配关系逐次幂成立。
pow-shift-le : (c y : RealI) (0≤y : 0ℝ ≤ℝ y) (0<c : 0ℝ <ℝ c) (k : ℕ) →
  c ^ℝ k ≤ℝ (y +ℝ c) ^ℝ k
pow-shift-le c y 0≤y 0<c k =
  ^ℝ-mono c (y +ℝ c) (<⇒≤ℝ 0<c) (c≤shift c y 0≤y 0<c) k

-- The shifted power-rule slope is positive, hence non-negative.
--
-- 平移后的幂律斜率为正，故非负。
slope-pos : (x c : RealI) (0≤x : 0ℝ ≤ℝ x) (0<c : 0ℝ <ℝ c) (n : ℕ) →
  0ℝ <ℝ pslope (x +ℝ c) n
slope-pos x c 0≤x 0<c n =
  pos*pos (nℝ (suc n)) ((x +ℝ c) ^ℝ n) (nℝ-pos n)
    (^ℝ-pos (x +ℝ c) (shift-pos x c 0≤x 0<c) n)

-- The power slope at a shifted positive point is non negative.
--
-- 正点平移处的幂斜率非负。
slope-nonNeg : (x c : RealI) (0≤x : 0ℝ ≤ℝ x) (0<c : 0ℝ <ℝ c) (n : ℕ) →
  0ℝ ≤ℝ pslope (x +ℝ c) n
slope-nonNeg x c 0≤x 0<c n = <⇒≤ℝ (slope-pos x c 0≤x 0<c n)

-- The reciprocal of the shifted power is differentiable, the reciprocal rule
-- applied to the shifted power-rule slope.
--
-- 平移幂的倒数可微，倒数律作用在平移幂的幂律斜率上。
deriv-recip-shift-pow :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  DerivAtʳ-dom
    (λ y p → recipℝ ((y +ℝ c) ^ℝ suc n)
      (above-pos (c ^ℝ suc n) ((y +ℝ c) ^ℝ suc n)
        (^ℝ-pos c 0<c (suc n)) (pow-shift-le c y p 0<c (suc n))))
    x 0≤x
    (negℝ (pslope (x +ℝ c) n *ℝ
      recipℝ (((x +ℝ c) ^ℝ suc n) *ℝ ((x +ℝ c) ^ℝ suc n))
        (pos*pos ((x +ℝ c) ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
          (above-pos (c ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
            (^ℝ-pos c 0<c (suc n)) (pow-shift-le c x 0≤x 0<c (suc n)))
          (above-pos (c ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
            (^ℝ-pos c 0<c (suc n)) (pow-shift-le c x 0≤x 0<c (suc n))))))
deriv-recip-shift-pow c 0<c x 0≤x n =
  deriv-recip-mono (λ y p → (y +ℝ c) ^ℝ suc n) x 0≤x
    (pslope (x +ℝ c) n) (pslope (x +ℝ c) n) (c ^ℝ suc n)
    (^ℝ-pos c 0<c (suc n))
    (λ y p → pow-shift-le c y p 0<c (suc n))
    (deriv-shift-pow c 0<c x 0≤x n)
    (band-self (pslope (x +ℝ c) n) (slope-nonNeg x c 0≤x 0<c n))
    (slope-nonNeg x c 0≤x 0<c n)

------------------------------------------------------------------------
-- The quotient rule at a shifted power
--
-- 平移幂上的商律

-- Dividing a differentiable function by a positive power of a shifted line
-- keeps the quotient rule, with the power-rule slope of the denominator in
-- place of a general one.
--
-- 可微函数除以平移直线的正幂仍取商律，分母斜率换成幂律斜率。
deriv-div-shift-pow :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (c : RealI) (0<c : 0ℝ <ℝ c)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ)
  (l : RealI) (0<l : 0ℝ <ℝ l)
  (Xb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (bx : InBand (f x 0≤x) Xb)
  (df : DerivAtʳ-dom f x 0≤x l) →
  DerivAtʳ-dom
    (div-fun f (λ y p → (y +ℝ c) ^ℝ suc n)
      (c ^ℝ suc n) (^ℝ-pos c 0<c (suc n))
      (λ y p → pow-shift-le c y p 0<c (suc n)))
    x 0≤x
    ((l *ℝ div-inv ((x +ℝ c) ^ℝ suc n)
              (above-pos (c ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
                (^ℝ-pos c 0<c (suc n)) (pow-shift-le c x 0≤x 0<c (suc n))))
      -ℝ ((f x 0≤x *ℝ pslope (x +ℝ c) n) *ℝ
          div-inv-sq ((x +ℝ c) ^ℝ suc n)
            (above-pos (c ^ℝ suc n) ((x +ℝ c) ^ℝ suc n)
              (^ℝ-pos c 0<c (suc n)) (pow-shift-le c x 0≤x 0<c (suc n)))))
deriv-div-shift-pow f c 0<c x 0≤x n l 0<l Xb 0≤Xb bx df =
  deriv-div-mono f (λ y p → (y +ℝ c) ^ℝ suc n) x 0≤x
    l (pslope (x +ℝ c) n) 0<l (slope-pos x c 0≤x 0<c n)
    Xb 0≤Xb bx
    (pslope (x +ℝ c) n) (c ^ℝ suc n)
    (band-self (pslope (x +ℝ c) n) (slope-nonNeg x c 0≤x 0<c n))
    (slope-nonNeg x c 0≤x 0<c n)
    (^ℝ-pos c 0<c (suc n))
    (λ y p → pow-shift-le c y p 0<c (suc n))
    df (deriv-shift-pow c 0<c x 0≤x n)
