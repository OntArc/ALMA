------------------------------------------------------------------------
-- The reciprocal of a shifted quadratic
--
-- 平移二次式的倒数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.RecipQuad where

open import Data.Nat using (ℕ; zero; suc)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; negℝ)
open import Real.Interval.ArithLaws using (+ℝ-identityʳ; negℝ-0ℝ)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Affine using (deriv-id-dom)
open import Real.Interval.Derivative.Band using
  (InBand; band-neg; nonNeg-add; band-add; band-pre)
open import Real.Interval.Derivative.Laws using
  (deriv-cong; deriv-sum-dom; deriv-neg-dom; deriv-fun-cong; deriv-const-mul)
open import Real.Interval.Derivative.Mul using (le-add-ℝˡ; deriv-mul-mono)
open import Real.Interval.Derivative.Pow using
  (nℝ; nℝ-nonNeg; pslope; deriv-const-dom)
open import Real.Interval.Derivative.ProductBand using (band-self)
open import Real.Interval.Derivative.Recip using (above-pos; deriv-recip-mono)
open import Real.Interval.Derivative.Second using
  (DerivFun; HasDeriv; second-deriv-of; deriv-square-dom)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-zeroˡ; *ℝ-zeroʳ; *ℝ-identityʳ)
open import Real.Interval.Mul.Order using
  (pos*pos; *ℝ-nonNeg; ≈-neg; +ℝ-cong; *ℝ-neg)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ; ≤ℝ-refl)
open import Real.Interval.Pow using (_^ℝ_; ^ℝ-nonNeg; ^ℝ-one)
open import Real.Interval.RecipLaws using (recipℝ-pos; recipℝ-mul)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Recip using (recipℝ)

------------------------------------------------------------------------
-- A quadratic shifted by a positive constant
--
-- 由正数平移的二次式

-- The square plus a positive constant is bound below by that constant.
--
-- 平方加正常数被该常数从下方界住。
quad-above : (c y : RealI) (0<c : 0ℝ <ℝ c) (0≤y : 0ℝ ≤ℝ y) → c ≤ℝ y ^ℝ 2 +ℝ c
quad-above c y 0<c 0≤y = le-add-ℝˡ (y ^ℝ 2) c (^ℝ-nonNeg y 0≤y 2)

-- The square plus a positive constant is differentiable on the whole
-- half-line, the sum's constant contributing a zero slope.
--
-- 平方加正常数在整个半轴上可微，和式中的常数贡献零斜率。
deriv-quad-add :
  (c : RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → y ^ℝ 2 +ℝ c) x 0≤x (pslope x 1)
deriv-quad-add c x 0≤x =
  deriv-cong (λ y p → y ^ℝ 2 +ℝ c) x 0≤x
    (pslope x 1 +ℝ 0ℝ) (pslope x 1) (+ℝ-identityʳ (pslope x 1))
    (deriv-sum-dom (λ y p → y ^ℝ 2) (λ y p → c) x 0≤x
      (pslope x 1) 0ℝ
      (deriv-square-dom x 0≤x)
      (deriv-const-dom c x 0≤x))

-- The quadratic's slope is non-negative on the half-line.
--
-- 二次式的斜率在半轴上非负。
quad-slope-nonNeg : (x : RealI) (0≤x : 0ℝ ≤ℝ x) → 0ℝ ≤ℝ pslope x 1
quad-slope-nonNeg x 0≤x =
  *ℝ-nonNeg (nℝ 2) (x ^ℝ 1) (nℝ-nonNeg 2) (^ℝ-nonNeg x 0≤x 1)

------------------------------------------------------------------------
-- The reciprocal
--
-- 倒数

-- The shifted quadratic is positive on the half-line.
--
-- 平移二次式在半轴上为正。
quad-g-pos :
  (c x : RealI) (0<c : 0ℝ <ℝ c) (0≤x : 0ℝ ≤ℝ x) →
  0ℝ <ℝ (x ^ℝ 2 +ℝ c)
quad-g-pos c x 0<c 0≤x =
  above-pos c (x ^ℝ 2 +ℝ c) 0<c (quad-above c x 0<c 0≤x)

-- The reciprocal of the shifted quadratic.
--
-- 平移二次式的倒数。
quad-inv : (c : RealI) (0<c : 0ℝ <ℝ c) (y : RealI) (0≤y : 0ℝ ≤ℝ y) → RealI
quad-inv c 0<c y 0≤y = recipℝ (y ^ℝ 2 +ℝ c) (quad-g-pos c y 0<c 0≤y)

-- The reciprocal repeated, one more factor per index, so that the product
-- rule can read the square and the closed form the cube.
--
-- 倒数逐次重复，每增一个索引多一个因子，使乘积律读取平方、闭式读取立方。
quad-inv-pow :
  (c : RealI) (0<c : 0ℝ <ℝ c) (n : ℕ) →
  (y : RealI) (0≤y : 0ℝ ≤ℝ y) → RealI
quad-inv-pow c 0<c zero y 0≤y = quad-inv c 0<c y 0≤y
quad-inv-pow c 0<c (suc n) y 0≤y =
  quad-inv c 0<c y 0≤y *ℝ quad-inv-pow c 0<c n y 0≤y

-- The reciprocal's non-negativity and its band at a point.
--
-- 倒数在一点处的非负性与带。
quad-inv-nonNeg :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  0ℝ ≤ℝ quad-inv c 0<c x 0≤x
quad-inv-nonNeg c 0<c x 0≤x =
  <⇒≤ℝ (recipℝ-pos (x ^ℝ 2 +ℝ c) (quad-g-pos c x 0<c 0≤x))

-- The quadratic inverse lies in its own band.
--
-- 二次倒数落在自身构成的带内。
quad-inv-band :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  InBand (quad-inv c 0<c x 0≤x) (quad-inv c 0<c x 0≤x)
quad-inv-band c 0<c x 0≤x =
  band-self (quad-inv c 0<c x 0≤x) (quad-inv-nonNeg c 0<c x 0≤x)

-- The slope the reciprocal rule reads at a point, kept as a function so that
-- it can be differentiated again.
--
-- 倒数律在一点处读出的斜率，作为函数保存，以便再次求导。
quad-recip-body : (c : RealI) (0<c : 0ℝ <ℝ c) → DerivFun
quad-recip-body c 0<c y p = pslope y 1 *ℝ quad-inv-pow c 0<c 1 y p

-- The reciprocal is differentiable.  The reciprocal rule states its slope with
-- the squared denominator written out, and the product law for reciprocals
-- rewrites that reading into the square of one reciprocal; this is the only
-- place the written out denominator is read.
--
-- 倒数可微。倒数律把斜率写成展开的平方分母，倒数之积律再把它改写成一个
-- 倒数的平方；展开的平方分母只在此处读取。
deriv-quad-inv : (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (quad-inv c 0<c) x 0≤x (negℝ (quad-recip-body c 0<c x 0≤x))
deriv-quad-inv c 0<c x 0≤x =
  deriv-cong (quad-inv c 0<c) x 0≤x
    (negℝ (pslope x 1 *ℝ recipℝ ((x ^ℝ 2 +ℝ c) *ℝ (x ^ℝ 2 +ℝ c))
      (pos*pos (x ^ℝ 2 +ℝ c) (x ^ℝ 2 +ℝ c)
        (above-pos c (x ^ℝ 2 +ℝ c) 0<c (quad-above c x 0<c 0≤x))
        (above-pos c (x ^ℝ 2 +ℝ c) 0<c (quad-above c x 0<c 0≤x)))))
    (negℝ (quad-recip-body c 0<c x 0≤x))
    (≈-neg (*ℝ-cong ≈ℝ-refl
      (recipℝ-mul (x ^ℝ 2 +ℝ c) (x ^ℝ 2 +ℝ c) (above-pos c (x ^ℝ 2 +ℝ c) 0<c (quad-above c x 0<c 0≤x)) (above-pos c (x ^ℝ 2 +ℝ c) 0<c (quad-above c x 0<c 0≤x)))))
    (deriv-recip-mono (λ y p → y ^ℝ 2 +ℝ c) x 0≤x
      (pslope x 1) (pslope x 1) c 0<c
      (λ y p → quad-above c y 0<c p)
      (deriv-quad-add c x 0≤x)
      (band-self (pslope x 1) (quad-slope-nonNeg x 0≤x))
      (quad-slope-nonNeg x 0≤x))

-- The reciprocal of the shifted quadratic, recorded together with the slope
-- function that derivative supplies.
--
-- 平移二次式的倒数，连同该导数给出的斜率函数一并记录。
recip-quad-has-deriv : (c : RealI) (0<c : 0ℝ <ℝ c) →
  HasDeriv (quad-inv c 0<c)
recip-quad-has-deriv c 0<c = record
  { slope = λ y p → negℝ (quad-recip-body c 0<c y p)
  ; derives = λ y p → deriv-quad-inv c 0<c y p
  }

-- The slope's magnitude is non-negative and the slope sits in the band closed
-- by that magnitude.
--
-- 斜率之模非负，斜率落在由该模封住的带内。
quad-recip-body-nonNeg :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  0ℝ ≤ℝ quad-recip-body c 0<c x 0≤x
quad-recip-body-nonNeg c 0<c x 0≤x =
  *ℝ-nonNeg (pslope x 1) (quad-inv-pow c 0<c 1 x 0≤x)
    (quad-slope-nonNeg x 0≤x)
    (*ℝ-nonNeg (quad-inv c 0<c x 0≤x) (quad-inv c 0<c x 0≤x)
      (quad-inv-nonNeg c 0<c x 0≤x) (quad-inv-nonNeg c 0<c x 0≤x))

-- The negated quadratic reciprocal body and the body form a band.
--
-- 二次倒数体的取负与体本身构成带。
quad-recip-body-band :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  InBand (negℝ (quad-recip-body c 0<c x 0≤x)) (quad-recip-body c 0<c x 0≤x)
quad-recip-body-band c 0<c x 0≤x =
  band-neg (quad-recip-body c 0<c x 0≤x) (quad-recip-body c 0<c x 0≤x)
    (band-self (quad-recip-body c 0<c x 0≤x)
      (quad-recip-body-nonNeg c 0<c x 0≤x))

------------------------------------------------------------------------
-- The origin
--
-- 原点

-- The quadratic's slope vanishes at the origin, so the reciprocal's slope
-- does too.
--
-- 二次式的斜率在原点处为零，故倒数的斜率亦为零。
slope-at-origin-zero : (X : RealI) → pslope 0ℝ 1 *ℝ X ≈ℝ 0ℝ
slope-at-origin-zero X =
  beginℝ
    nℝ 2 *ℝ (0ℝ ^ℝ 1) *ℝ X
      ≈ℝ⟨ *ℝ-cong (*ℝ-cong ≈ℝ-refl (^ℝ-one 0ℝ)) ≈ℝ-refl ⟩
    nℝ 2 *ℝ 0ℝ *ℝ X
      ≈ℝ⟨ *ℝ-cong (*ℝ-zeroʳ (nℝ 2)) ≈ℝ-refl ⟩
    0ℝ *ℝ X
      ≈ℝ⟨ *ℝ-zeroˡ X ⟩
    0ℝ
  ∎ℝ

-- At the origin the reciprocal has slope zero.
--
-- 在原点处，倒数的斜率为零。
deriv-recip-quad-zero :
  (c : RealI) (0<c : 0ℝ <ℝ c) →
  DerivAtʳ-dom (quad-inv c 0<c) 0ℝ ≤ℝ-refl 0ℝ
deriv-recip-quad-zero c 0<c =
  deriv-cong (quad-inv c 0<c) 0ℝ ≤ℝ-refl
    (negℝ (quad-recip-body c 0<c 0ℝ ≤ℝ-refl))
    0ℝ
    (≈ℝ-trans
      (≈-neg (slope-at-origin-zero (quad-inv-pow c 0<c 1 0ℝ ≤ℝ-refl)))
      negℝ-0ℝ)
    (deriv-quad-inv c 0<c 0ℝ ≤ℝ-refl)

------------------------------------------------------------------------
-- The second derivative
--
-- 二阶导数

-- One crossed term of the squared reciprocal's slope, with the sign of the
-- reciprocal's own slope negated.
--
-- 倒数平方斜率的一个交叉项，其中倒数自身斜率的符号已取负。
quad-inv-sq-band-item :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  InBand (quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x)))
    (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
quad-inv-sq-band-item c 0<c x 0≤x =
  band-pre
    (negℝ (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x))
    (quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x)))
    (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
    (≈ℝ-sym (*ℝ-neg (quad-inv c 0<c x 0≤x) (quad-recip-body c 0<c x 0≤x)))
    (band-neg
      (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
      (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
      (band-self
        (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
        (*ℝ-nonNeg (quad-inv c 0<c x 0≤x) (quad-recip-body c 0<c x 0≤x)
          (quad-inv-nonNeg c 0<c x 0≤x)
          (quad-recip-body-nonNeg c 0<c x 0≤x))))

-- The squared reciprocal's slope sits in the band closed by the magnitude of
-- its two crossed terms, and that magnitude is non-negative.
--
-- 倒数平方的斜率落在由两个交叉项之模封住的带内，该模非负。
quad-inv-sq-band :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  InBand
    (quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x))
     +ℝ quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x)))
    (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x
     +ℝ quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
quad-inv-sq-band c 0<c x 0≤x =
  band-add
    (quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x)))
    (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
    (quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x)))
    (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
    (quad-inv-sq-band-item c 0<c x 0≤x)
    (quad-inv-sq-band-item c 0<c x 0≤x)

-- The product of the quadratic inverse with its body is non negative.
--
-- 二次倒数与其体之积非负。
quad-inv-sq-band-nonNeg :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  0ℝ ≤ℝ
    (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x
     +ℝ quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
quad-inv-sq-band-nonNeg c 0<c x 0≤x =
  nonNeg-add
    (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
    (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
    (*ℝ-nonNeg (quad-inv c 0<c x 0≤x) (quad-recip-body c 0<c x 0≤x)
      (quad-inv-nonNeg c 0<c x 0≤x) (quad-recip-body-nonNeg c 0<c x 0≤x))
    (*ℝ-nonNeg (quad-inv c 0<c x 0≤x) (quad-recip-body c 0<c x 0≤x)
      (quad-inv-nonNeg c 0<c x 0≤x) (quad-recip-body-nonNeg c 0<c x 0≤x))

-- The squared reciprocal is differentiable, the product rule reading the
-- reciprocal's slope twice.
--
-- 倒数平方可微，乘积律读取两次倒数斜率。
deriv-quad-inv-sq :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (quad-inv-pow c 0<c 1) x 0≤x
    (quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x))
     +ℝ quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x)))
deriv-quad-inv-sq c 0<c x 0≤x =
  deriv-mul-mono (quad-inv c 0<c) (quad-inv c 0<c) x 0≤x
    (negℝ (quad-recip-body c 0<c x 0≤x)) (quad-recip-body c 0<c x 0≤x)
    (negℝ (quad-recip-body c 0<c x 0≤x)) (quad-recip-body c 0<c x 0≤x)
    (quad-recip-body-band c 0<c x 0≤x) (quad-recip-body-band c 0<c x 0≤x)
    (quad-recip-body-nonNeg c 0<c x 0≤x) (quad-recip-body-nonNeg c 0<c x 0≤x)
    (quad-inv c 0<c x 0≤x) (quad-inv c 0<c x 0≤x)
    (quad-inv-nonNeg c 0<c x 0≤x) (quad-inv-nonNeg c 0<c x 0≤x)
    (quad-inv-band c 0<c x 0≤x) (quad-inv-band c 0<c x 0≤x)
    (deriv-quad-inv c 0<c x 0≤x) (deriv-quad-inv c 0<c x 0≤x)

-- The quadratic's slope is twice the identity, so twice the identity's slope
-- serves it.
--
-- 二次式的斜率是恒等映射的两倍，故两倍恒等斜率可供它使用。
deriv-pslope-one :
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → pslope y 1) x 0≤x (nℝ 2)
deriv-pslope-one x 0≤x =
  deriv-cong (λ y p → pslope y 1) x 0≤x
    (nℝ 2 *ℝ 1ℝ) (nℝ 2) (*ℝ-identityʳ (nℝ 2))
    (deriv-fun-cong (λ y p → nℝ 2 *ℝ y) (λ y p → pslope y 1) x 0≤x
      (nℝ 2 *ℝ 1ℝ)
      (λ y p → *ℝ-cong ≈ℝ-refl (≈ℝ-sym (^ℝ-one y)))
      (deriv-const-mul (λ y p → y) x 0≤x 1ℝ (nℝ 2) (nℝ-nonNeg 2)
        (deriv-id-dom x 0≤x)))

-- The reciprocal's slope function is differentiable, the product rule reading
-- the quadratic's slope and the squared reciprocal's slope.
--
-- 倒数的斜率函数可微，乘积律读取二次式的斜率与倒数平方的斜率。
deriv-quad-recip-body :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (quad-recip-body c 0<c) x 0≤x
    (pslope x 1
       *ℝ (quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x))
           +ℝ quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x)))
     +ℝ quad-inv-pow c 0<c 1 x 0≤x *ℝ nℝ 2)
deriv-quad-recip-body c 0<c x 0≤x =
  deriv-mul-mono (λ y p → pslope y 1) (quad-inv-pow c 0<c 1) x 0≤x
    (nℝ 2) (nℝ 2)
    (quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x))
     +ℝ quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x)))
    (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x
     +ℝ quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
    (band-self (nℝ 2) (nℝ-nonNeg 2)) (quad-inv-sq-band c 0<c x 0≤x)
    (nℝ-nonNeg 2) (quad-inv-sq-band-nonNeg c 0<c x 0≤x)
    (pslope x 1) (quad-inv-pow c 0<c 1 x 0≤x)
    (quad-slope-nonNeg x 0≤x)
    (*ℝ-nonNeg (quad-inv c 0<c x 0≤x) (quad-inv c 0<c x 0≤x)
      (quad-inv-nonNeg c 0<c x 0≤x) (quad-inv-nonNeg c 0<c x 0≤x))
    (band-self (pslope x 1) (quad-slope-nonNeg x 0≤x))
    (band-self (quad-inv-pow c 0<c 1 x 0≤x)
      (*ℝ-nonNeg (quad-inv c 0<c x 0≤x) (quad-inv c 0<c x 0≤x)
        (quad-inv-nonNeg c 0<c x 0≤x) (quad-inv-nonNeg c 0<c x 0≤x)))
    (deriv-quad-inv-sq c 0<c x 0≤x)
    (deriv-pslope-one x 0≤x)

-- The value the second derivative takes, named once so that the closed form
-- can read it.
--
-- 二阶导数所取的取值，只命名一次，供闭式读取。
quad-second-value :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) → RealI
quad-second-value c 0<c x 0≤x =
  negℝ (pslope x 1
         *ℝ (quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x))
             +ℝ quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x)))
       +ℝ quad-inv-pow c 0<c 1 x 0≤x *ℝ nℝ 2)

-- Differentiating the reciprocal of the shifted quadratic twice.  The
-- quadratic's slope multiplies the squared reciprocal, and the squared
-- reciprocal contributes two copies of the reciprocal's own slope; the sign
-- of the whole reading is negated once.
--
-- 对平移二次式的倒数求两次导数。二次式的斜率乘以倒数平方，倒数平方贡献
-- 两份倒数自身的斜率；整体读法只取一次负号。
recip-quad-second :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  second-deriv-of (recip-quad-has-deriv c 0<c) x 0≤x
    (quad-second-value c 0<c x 0≤x)
recip-quad-second c 0<c x 0≤x =
  deriv-neg-dom (quad-recip-body c 0<c) x 0≤x
    (pslope x 1
       *ℝ (quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x))
           +ℝ quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x)))
     +ℝ quad-inv-pow c 0<c 1 x 0≤x *ℝ nℝ 2)
    (deriv-quad-recip-body c 0<c x 0≤x)
