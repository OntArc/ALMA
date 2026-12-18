------------------------------------------------------------------------
-- The two-sided derivative of the exponential at the origin
--
-- 指数在原点处的双侧导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.ExpTwoSided where

open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import Real using (ε; 0<ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using (+ℝ-identityˡ)
open import Real.Interval.Derivative.Domain using (DerivAt-dom; incr-size)
open import Real.Interval.Derivative.Exp using (exp-deriv-upper; exp-deriv-lower)
open import Real.Interval.Derivative.ExpLeftBudget using (E3≤E0)
open import Real.Interval.Derivative.ExpLeftTop using (exp-deriv-left)
open import Real.Interval.Derivative.Mul using (sub-cong)
open import Real.Interval.Derivative.Precision using (k3; E0; E3)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-cong; expℝ-zero)
open import Real.Interval.Elementary.ExpSigned using (expℝ'; negℝ-antitone)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Order using (*ℝ-≤-mono)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (≤ℝ-refl; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-self-add)

------------------------------------------------------------------------
-- The signed exponential on the punctured line
--
-- 穿孔直线上的带符号指数

-- The signed exponential read on both signs of an increment: the negative
-- half is the reciprocal of the cut at the negated increment, the positive
-- half is the cut itself.
--
-- 带符号的指数按增量的两种符号读出：负半轴取取负之后割的倒数，正半轴取割本身。
expSigned : (h : RealI) → (h <ℝ 0ℝ) ⊎ (0ℝ <ℝ h) → RealI
expSigned h (inj₁ h<0) = expℝ' h (inj₂ h<0)
expSigned h (inj₂ 0<h) = expℝ' h (inj₁ (<⇒≤ℝ 0<h))

------------------------------------------------------------------------
-- The residual at a positive increment
--
-- 正增量处的残差

-- The right derivative quotes the cut at `0ℝ +ℝ h` and its two
-- distinguished points at `expℝ 0ℝ` and `1ℝ`; the comparison wants the cut
-- at `h` and both points at `1ℝ`. The cut moves by congruence and the zero
-- point by the value of the cut at zero.
--
-- 右导数把割按 `0ℝ +ℝ h` 引用，两个受注目的点按 `expℝ 0ℝ` 与 `1ℝ` 引用；比较
-- 要的是按 `h` 引用的割、两个都按 `1ℝ` 引用的点。割由同余搬动，零点由割在零处
-- 的取值搬动。
right-res-shift : (h : RealI) (0<h : 0ℝ <ℝ h)
  (0≤0h : 0ℝ ≤ℝ 0ℝ +ℝ h) →
  ((expℝ (0ℝ +ℝ h) 0≤0h -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
     -ℝ (1ℝ *ℝ h))
  ≈ℝ ((expℝ h (<⇒≤ℝ 0<h) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
right-res-shift h 0<h 0≤0h =
  sub-cong (X -ℝ Z) (Y -ℝ 1ℝ) (1ℝ *ℝ h) (1ℝ *ℝ h)
    (≈ℝ-trans
      (sub-cong X Y Z Z X≈Y ≈ℝ-refl)
      (sub-cong Y Y Z 1ℝ ≈ℝ-refl expℝ-zero))
    ≈ℝ-refl
  where
    X : RealI
    X = expℝ (0ℝ +ℝ h) 0≤0h

    Y : RealI
    Y = expℝ h (<⇒≤ℝ 0<h)

    Z : RealI
    Z = expℝ 0ℝ (≤ℝ-refl {0ℝ})

    X≈Y : X ≈ℝ Y
    X≈Y = expℝ-cong (0ℝ +ℝ h) h 0≤0h (<⇒≤ℝ 0<h) (+ℝ-identityˡ h)

------------------------------------------------------------------------
-- The right half at the tolerance of the left half
--
-- 右半轴按左半轴的容差读出

-- The right derivative is quoted one precision step up, so that its
-- radius is the deeper one used on the left; its tolerance is then the
-- third-level precision, which the two lemmas below raise to the top one.
--
-- 右导数上提一个精度引用，使其半径与左侧所用更深的那一个相同；容差此时是第三层
-- 精度，由随后两个引理抬到顶层精度。
right-upper-raw : (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ E3 (k3 k)) →
  ((expℝ h (<⇒≤ℝ 0<h) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h)) ≤ℝ E3 k *ℝ h
right-upper-raw k h 0<h h<d =
  ≤ℝ-resp-≈ (right-res-shift h 0<h 0≤0h) ≈ℝ-refl
    (exp-deriv-upper (k3 k) h 0<h h<d 0≤0h)
  where
    0≤h : 0ℝ ≤ℝ h
    0≤h = <⇒≤ℝ 0<h

    0≤0h : 0ℝ ≤ℝ 0ℝ +ℝ h
    0≤0h = ≤ℝ-self-add 0ℝ h 0≤h

-- The lower side of the right half, at the same tolerance.
--
-- 右半轴的下侧，容差相同。
right-lower-raw : (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ E3 (k3 k)) →
  (0ℝ -ℝ (E3 k *ℝ h)) ≤ℝ
  ((expℝ h (<⇒≤ℝ 0<h) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
right-lower-raw k h 0<h h<d =
  ≤ℝ-resp-≈ ≈ℝ-refl (right-res-shift h 0<h 0≤0h)
    (exp-deriv-lower (k3 k) h 0<h 0≤0h)
  where
    0≤h : 0ℝ ≤ℝ h
    0≤h = <⇒≤ℝ 0<h

    0≤0h : 0ℝ ≤ℝ 0ℝ +ℝ h
    0≤0h = ≤ℝ-self-add 0ℝ h 0≤h

------------------------------------------------------------------------
-- The right half at the top tolerance
--
-- 右半轴按顶层容差读出

-- One copy of the third-level precision lies below the top one, so the
-- upper side can be multiplied up; the lower side is the same comparison
-- read through the antitone negation.
--
-- 第三层精度的一份不超过顶层精度，故上侧可以乘上去；下侧是同一个比较经反单调的
-- 取负读出。
right-upper : (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ E3 (k3 k)) →
  ((expℝ h (<⇒≤ℝ 0<h) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h)) ≤ℝ E0 k *ℝ h
right-upper k h 0<h h<d =
  ≤ℝ-trans (right-upper-raw k h 0<h h<d)
    (*ℝ-≤-mono (E3 k) (E0 k) h (E3≤E0 k) (<⇒≤ℝ 0<h))

-- The lower bound of the exponential quotient on the positive side.
--
-- 正侧指数商的下界。
right-lower : (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ E3 (k3 k)) →
  (0ℝ -ℝ (E0 k *ℝ h)) ≤ℝ
  ((expℝ h (<⇒≤ℝ 0<h) -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
right-lower k h 0<h h<d =
  ≤ℝ-trans step1 (right-lower-raw k h 0<h h<d)
  where
    ally : E3 k *ℝ h ≤ℝ E0 k *ℝ h
    ally = *ℝ-≤-mono (E3 k) (E0 k) h (E3≤E0 k) (<⇒≤ℝ 0<h)

    step1 : (0ℝ -ℝ (E0 k *ℝ h)) ≤ℝ (0ℝ -ℝ (E3 k *ℝ h))
    step1 =
      ≤ℝ-resp-≈
        (≈ℝ-sym (+ℝ-identityˡ (negℝ (E0 k *ℝ h))))
        (≈ℝ-sym (+ℝ-identityˡ (negℝ (E3 k *ℝ h))))
        (negℝ-antitone (E3 k *ℝ h) (E0 k *ℝ h) ally)

------------------------------------------------------------------------
-- The two-sided derivative at the origin
--
-- 原点处的双侧导数

-- The bounds for one signed increment: the negative half is the left
-- derivative verbatim, the positive half is the right derivative read at
-- the deeper radius and the top tolerance.
--
-- 单个带符号增量的两条界：负半轴照搬左导数，正半轴取按更深半径与顶层容差读出的
-- 右导数。
exp-two-bounds : (k : ℕ) (h : RealI)
  (h<d : h <ℝ embedℚ (ε (k3 (k3 k))))
  (h>negd : negℝ h <ℝ embedℚ (ε (k3 (k3 k))))
  (s : (h <ℝ 0ℝ) ⊎ (0ℝ <ℝ h)) →
  ( ((expSigned h s -ℝ 1ℝ) -ℝ (1ℝ *ℝ h))
      ≤ℝ embedℚ (ε k) *ℝ incr-size h s )
  × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ incr-size h s))
      ≤ℝ ((expSigned h s -ℝ 1ℝ) -ℝ (1ℝ *ℝ h)) )
exp-two-bounds k h h<d h>negd (inj₁ h<0) =
  proj₂ (proj₂ (exp-deriv-left k)) h h<0 h>negd
exp-two-bounds k h h<d h>negd (inj₂ 0<h) =
  right-upper k h 0<h h<d , right-lower k h 0<h h<d

-- The exponential has derivative one at the origin from both sides at
-- once, with the deeper of the two radii.
--
-- 指数在原点处两侧同时以壹为导数，半径取两者中更深的那一个。
exp-deriv-two-sided : DerivAt-dom expSigned 1ℝ 1ℝ
exp-deriv-two-sided k =
  ε (k3 (k3 k)) , 0<ε (k3 (k3 k)) , exp-two-bounds k
