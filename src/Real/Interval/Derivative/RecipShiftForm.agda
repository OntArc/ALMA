------------------------------------------------------------------------
-- The closed form of a shifted line's reciprocal power
--
-- 平移直线倒数之幂的闭式
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.RecipShiftForm where

open import Data.Nat using (ℕ; suc; zero; _+_; _*_)
open import Data.Nat.Properties using (*-suc; +-comm)
open import Relation.Binary.PropositionalEquality using (trans)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using (+ℝ-assoc; negℝ-negℝ)
open import Real.Interval.Derivative.Laws using (deriv-cong)
open import Real.Interval.Derivative.Pow using
  (nℝ; nℝ-add; nℝ-mul; nℝ-cong; pslope)
open import Real.Interval.Derivative.Recip using (above-pos)
open import Real.Interval.Derivative.RecipShift using (pow-shift-le; shift-pos)
open import Real.Interval.Derivative.RecipShiftSecond using
  (shift-inv-value; shift-inv-sq; shift-inv-sq-slope; shift-inv-sq-deriv
  ; shift-inv-sq-deriv-mag; shift-inv-sq-deriv-neg; shift-inv-has-deriv
  ; pslope-shift-deriv-value; shift-second-value; recip-shift-pow-second)
open import Real.Interval.Derivative.Second using (HasDeriv; second-deriv-of)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-assoc; *ℝ-comm; *ℝ-identityˡ; *ℝ-identityʳ; *ℝ-zeroˡ; *ℝ-zeroʳ
  ; *ℝ-distribˡ-+; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using
  (+ℝ-cong; *ℝ-neg; negℝ-*ℝ; pos*pos; ≈-neg)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Derivative.Core using (add-sub-self)
open import Real.Interval.Pow using (_^ℝ_; ^ℝ-two; ^ℝ-suc-comm; ^ℝ-pos)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-cong; recipℝ-mul)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- The base and its reciprocal powers
--
-- 底与它的倒数幂

-- The shifted base is positive on the half-line.
--
-- 平移后的底在半轴上为正。
shift-base-pos :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  0ℝ <ℝ (x +ℝ c)
shift-base-pos c 0<c x 0≤x = shift-pos x c 0≤x 0<c

-- A power of the base is positive, with the witness the reciprocal entry of
-- the second derivative already carries.
--
-- 底的幂为正，见证取自二阶导数的倒数入口。
shift-pow-above :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (j : ℕ) →
  0ℝ <ℝ ((x +ℝ c) ^ℝ j)
shift-pow-above c 0<c x 0≤x j =
  above-pos (c ^ℝ j) ((x +ℝ c) ^ℝ j) (^ℝ-pos c 0<c j)
    (pow-shift-le c x 0≤x 0<c j)

-- The reciprocal of a power of the base.
--
-- 底的幂的倒数。
shift-pow-inv :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (j : ℕ) → RealI
shift-pow-inv c 0<c x 0≤x j =
  recipℝ ((x +ℝ c) ^ℝ j) (shift-pow-above c 0<c x 0≤x j)

-- The reciprocal of the base itself.
--
-- 底自身的倒数。
shift-recip :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) → RealI
shift-recip c 0<c x 0≤x = recipℝ (x +ℝ c) (shift-base-pos c 0<c x 0≤x)

------------------------------------------------------------------------
-- Reciprocal powers one step at a time
--
-- 逐阶推进的倒数幂

-- The reciprocal of the base squares to the reciprocal of its square.
--
-- 底的倒数平方即底平方的倒数。
recip-sq :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  shift-recip c 0<c x 0≤x *ℝ shift-recip c 0<c x 0≤x
  ≈ℝ shift-pow-inv c 0<c x 0≤x 2
recip-sq c 0<c x 0≤x =
  beginℝ
    shift-recip c 0<c x 0≤x *ℝ shift-recip c 0<c x 0≤x
      ≈ℝ⟨ ≈ℝ-sym (recipℝ-mul (x +ℝ c) (x +ℝ c)
            (shift-base-pos c 0<c x 0≤x) (shift-base-pos c 0<c x 0≤x)) ⟩
    recipℝ ((x +ℝ c) *ℝ (x +ℝ c))
      (pos*pos (x +ℝ c) (x +ℝ c)
        (shift-base-pos c 0<c x 0≤x) (shift-base-pos c 0<c x 0≤x))
      ≈ℝ⟨ recipℝ-cong ((x +ℝ c) *ℝ (x +ℝ c)) ((x +ℝ c) ^ℝ 2)
            (pos*pos (x +ℝ c) (x +ℝ c)
              (shift-base-pos c 0<c x 0≤x) (shift-base-pos c 0<c x 0≤x))
            (shift-pow-above c 0<c x 0≤x 2)
            (≈ℝ-sym (^ℝ-two (x +ℝ c))) ⟩
    recipℝ ((x +ℝ c) ^ℝ 2) (shift-pow-above c 0<c x 0≤x 2)
  ∎ℝ

-- A reciprocal power steps one order down by the reciprocal of the base.
--
-- 倒数幂降一阶即乘底的倒数。
pow-step :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (j : ℕ) →
  shift-pow-inv c 0<c x 0≤x (suc j)
  ≈ℝ shift-recip c 0<c x 0≤x *ℝ shift-pow-inv c 0<c x 0≤x j
pow-step c 0<c x 0≤x j =
  beginℝ
    recipℝ ((x +ℝ c) ^ℝ suc j) (shift-pow-above c 0<c x 0≤x (suc j))
      ≈ℝ⟨ recipℝ-cong ((x +ℝ c) ^ℝ suc j)
            ((x +ℝ c) *ℝ ((x +ℝ c) ^ℝ j))
            (shift-pow-above c 0<c x 0≤x (suc j))
            (pos*pos (x +ℝ c) ((x +ℝ c) ^ℝ j)
              (shift-base-pos c 0<c x 0≤x) (shift-pow-above c 0<c x 0≤x j))
            (^ℝ-suc-comm (x +ℝ c) j) ⟩
    recipℝ ((x +ℝ c) *ℝ ((x +ℝ c) ^ℝ j))
      (pos*pos (x +ℝ c) ((x +ℝ c) ^ℝ j)
        (shift-base-pos c 0<c x 0≤x) (shift-pow-above c 0<c x 0≤x j))
      ≈ℝ⟨ recipℝ-mul (x +ℝ c) ((x +ℝ c) ^ℝ j)
            (shift-base-pos c 0<c x 0≤x) (shift-pow-above c 0<c x 0≤x j) ⟩
    shift-recip c 0<c x 0≤x *ℝ shift-pow-inv c 0<c x 0≤x j
  ∎ℝ

-- A reciprocal power steps one order up when multiplied by the reciprocal.
--
-- 倒数幂乘底的倒数升一阶。
pow-shift-recip :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (j : ℕ) →
  shift-pow-inv c 0<c x 0≤x j *ℝ shift-recip c 0<c x 0≤x
  ≈ℝ shift-pow-inv c 0<c x 0≤x (suc j)
pow-shift-recip c 0<c x 0≤x j =
  beginℝ
    shift-pow-inv c 0<c x 0≤x j *ℝ shift-recip c 0<c x 0≤x
      ≈ℝ⟨ *ℝ-comm (shift-pow-inv c 0<c x 0≤x j)
            (shift-recip c 0<c x 0≤x) ⟩
    shift-recip c 0<c x 0≤x *ℝ shift-pow-inv c 0<c x 0≤x j
      ≈ℝ⟨ ≈ℝ-sym (pow-step c 0<c x 0≤x j) ⟩
    shift-pow-inv c 0<c x 0≤x (suc j)
  ∎ℝ

-- A power of the base times its reciprocal power is one.
--
-- 底幂乘同阶的倒数幂为一。
pow-inv-self :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (j : ℕ) →
  (x +ℝ c) ^ℝ j *ℝ shift-pow-inv c 0<c x 0≤x j ≈ℝ 1ℝ
pow-inv-self c 0<c x 0≤x j =
  *ℝ-inverse-pos ((x +ℝ c) ^ℝ j) (shift-pow-above c 0<c x 0≤x j)

-- The reciprocal power two orders down, against the base power, is the
-- reciprocal of the square.
--
-- 降两阶的倒数幂乘底幂得平方的倒数。
pow-two-drop :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (m : ℕ) →
  shift-pow-inv c 0<c x 0≤x (suc (suc m)) *ℝ (x +ℝ c) ^ℝ m
  ≈ℝ shift-pow-inv c 0<c x 0≤x 2
pow-two-drop c 0<c x 0≤x m =
  beginℝ
    shift-pow-inv c 0<c x 0≤x (suc (suc m)) *ℝ (x +ℝ c) ^ℝ m
      ≈ℝ⟨ *ℝ-cong
            (≈ℝ-trans (pow-step c 0<c x 0≤x (suc m))
              (*ℝ-cong ≈ℝ-refl (pow-step c 0<c x 0≤x m)))
            ≈ℝ-refl ⟩
    (shift-recip c 0<c x 0≤x
       *ℝ (shift-recip c 0<c x 0≤x *ℝ shift-pow-inv c 0<c x 0≤x m))
      *ℝ (x +ℝ c) ^ℝ m
      ≈ℝ⟨ *ℝ-assoc (shift-recip c 0<c x 0≤x)
            (shift-recip c 0<c x 0≤x *ℝ shift-pow-inv c 0<c x 0≤x m)
            ((x +ℝ c) ^ℝ m) ⟩
    shift-recip c 0<c x 0≤x
      *ℝ ((shift-recip c 0<c x 0≤x *ℝ shift-pow-inv c 0<c x 0≤x m)
            *ℝ (x +ℝ c) ^ℝ m)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (*ℝ-assoc (shift-recip c 0<c x 0≤x)
              (shift-pow-inv c 0<c x 0≤x m) ((x +ℝ c) ^ℝ m)) ⟩
    shift-recip c 0<c x 0≤x
      *ℝ (shift-recip c 0<c x 0≤x
            *ℝ (shift-pow-inv c 0<c x 0≤x m *ℝ (x +ℝ c) ^ℝ m))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (*ℝ-cong ≈ℝ-refl
              (*ℝ-comm (shift-pow-inv c 0<c x 0≤x m) ((x +ℝ c) ^ℝ m))) ⟩
    shift-recip c 0<c x 0≤x
      *ℝ (shift-recip c 0<c x 0≤x
            *ℝ ((x +ℝ c) ^ℝ m *ℝ shift-pow-inv c 0<c x 0≤x m))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (*ℝ-cong ≈ℝ-refl (pow-inv-self c 0<c x 0≤x m)) ⟩
    shift-recip c 0<c x 0≤x *ℝ (shift-recip c 0<c x 0≤x *ℝ 1ℝ)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-identityʳ (shift-recip c 0<c x 0≤x)) ⟩
    shift-recip c 0<c x 0≤x *ℝ shift-recip c 0<c x 0≤x
      ≈ℝ⟨ recip-sq c 0<c x 0≤x ⟩
    shift-pow-inv c 0<c x 0≤x 2
  ∎ℝ

-- A base power cancels the next reciprocal power and leaves the reciprocal.
--
-- 底幂消去高一阶的倒数幂，只剩底的倒数。
base-mul-inv :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (j : ℕ) →
  (x +ℝ c) ^ℝ j *ℝ shift-pow-inv c 0<c x 0≤x (suc j)
  ≈ℝ shift-recip c 0<c x 0≤x
base-mul-inv c 0<c x 0≤x j =
  beginℝ
    (x +ℝ c) ^ℝ j *ℝ shift-pow-inv c 0<c x 0≤x (suc j)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (pow-step c 0<c x 0≤x j) ⟩
    (x +ℝ c) ^ℝ j
      *ℝ (shift-recip c 0<c x 0≤x *ℝ shift-pow-inv c 0<c x 0≤x j)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc ((x +ℝ c) ^ℝ j)
            (shift-recip c 0<c x 0≤x) (shift-pow-inv c 0<c x 0≤x j)) ⟩
    ((x +ℝ c) ^ℝ j *ℝ shift-recip c 0<c x 0≤x)
      *ℝ shift-pow-inv c 0<c x 0≤x j
      ≈ℝ⟨ *ℝ-cong
            (*ℝ-comm ((x +ℝ c) ^ℝ j) (shift-recip c 0<c x 0≤x)) ≈ℝ-refl ⟩
    (shift-recip c 0<c x 0≤x *ℝ (x +ℝ c) ^ℝ j)
      *ℝ shift-pow-inv c 0<c x 0≤x j
      ≈ℝ⟨ *ℝ-assoc (shift-recip c 0<c x 0≤x) ((x +ℝ c) ^ℝ j)
            (shift-pow-inv c 0<c x 0≤x j) ⟩
    shift-recip c 0<c x 0≤x
      *ℝ ((x +ℝ c) ^ℝ j *ℝ shift-pow-inv c 0<c x 0≤x j)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (pow-inv-self c 0<c x 0≤x j) ⟩
    shift-recip c 0<c x 0≤x *ℝ 1ℝ
      ≈ℝ⟨ *ℝ-identityʳ (shift-recip c 0<c x 0≤x) ⟩
    shift-recip c 0<c x 0≤x
  ∎ℝ

------------------------------------------------------------------------
-- The products the closed form reads
--
-- 闭式所读的乘积

-- The slope times the reciprocal is the order times the reciprocal of the
-- base.
--
-- 斜率乘倒数是阶乘底的倒数。
slope-inv :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  pslope (x +ℝ c) n *ℝ shift-inv-value c 0<c x 0≤x n
  ≈ℝ nℝ (suc n) *ℝ shift-recip c 0<c x 0≤x
slope-inv c 0<c x 0≤x n =
  beginℝ
    pslope (x +ℝ c) n *ℝ shift-inv-value c 0<c x 0≤x n
      ≈ℝ⟨ *ℝ-assoc (nℝ (suc n)) ((x +ℝ c) ^ℝ n)
            (shift-inv-value c 0<c x 0≤x n) ⟩
    nℝ (suc n)
      *ℝ ((x +ℝ c) ^ℝ n *ℝ shift-inv-value c 0<c x 0≤x n)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (base-mul-inv c 0<c x 0≤x n) ⟩
    nℝ (suc n) *ℝ shift-recip c 0<c x 0≤x
  ∎ℝ

-- The slope magnitude is the order times the reciprocal times the reciprocal.
--
-- 斜率模是阶、底倒数与倒数之积。
mag-fold :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  shift-inv-sq-slope c 0<c x 0≤x n
  ≈ℝ nℝ (suc n)
       *ℝ (shift-recip c 0<c x 0≤x *ℝ shift-inv-value c 0<c x 0≤x n)
mag-fold c 0<c x 0≤x n =
  beginℝ
    shift-inv-sq-slope c 0<c x 0≤x n
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (pslope (x +ℝ c) n)
            (shift-inv-value c 0<c x 0≤x n)
            (shift-inv-value c 0<c x 0≤x n)) ⟩
    (pslope (x +ℝ c) n *ℝ shift-inv-value c 0<c x 0≤x n)
      *ℝ shift-inv-value c 0<c x 0≤x n
      ≈ℝ⟨ *ℝ-cong (slope-inv c 0<c x 0≤x n) ≈ℝ-refl ⟩
    (nℝ (suc n) *ℝ shift-recip c 0<c x 0≤x)
      *ℝ shift-inv-value c 0<c x 0≤x n
      ≈ℝ⟨ *ℝ-assoc (nℝ (suc n)) (shift-recip c 0<c x 0≤x)
            (shift-inv-value c 0<c x 0≤x n) ⟩
    nℝ (suc n)
      *ℝ (shift-recip c 0<c x 0≤x *ℝ shift-inv-value c 0<c x 0≤x n)
  ∎ℝ

-- The reciprocal against the slope magnitude reads the order times the
-- reciprocal of the square and the reciprocal.
--
-- 倒数与斜率模之积读出阶、平方的倒数与倒数。
recip-mag-fold :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  shift-recip c 0<c x 0≤x *ℝ shift-inv-sq-slope c 0<c x 0≤x n
  ≈ℝ nℝ (suc n)
       *ℝ (shift-inv-value c 0<c x 0≤x n *ℝ shift-pow-inv c 0<c x 0≤x 2)
recip-mag-fold c 0<c x 0≤x n =
  beginℝ
    shift-recip c 0<c x 0≤x *ℝ shift-inv-sq-slope c 0<c x 0≤x n
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (mag-fold c 0<c x 0≤x n) ⟩
    shift-recip c 0<c x 0≤x
      *ℝ (nℝ (suc n)
            *ℝ (shift-recip c 0<c x 0≤x *ℝ shift-inv-value c 0<c x 0≤x n))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (*ℝ-comm (nℝ (suc n))
              (shift-recip c 0<c x 0≤x *ℝ shift-inv-value c 0<c x 0≤x n)) ⟩
    shift-recip c 0<c x 0≤x
      *ℝ ((shift-recip c 0<c x 0≤x *ℝ shift-inv-value c 0<c x 0≤x n)
            *ℝ nℝ (suc n))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (shift-recip c 0<c x 0≤x)
            (shift-recip c 0<c x 0≤x *ℝ shift-inv-value c 0<c x 0≤x n)
            (nℝ (suc n))) ⟩
    (shift-recip c 0<c x 0≤x
       *ℝ (shift-recip c 0<c x 0≤x *ℝ shift-inv-value c 0<c x 0≤x n))
      *ℝ nℝ (suc n)
      ≈ℝ⟨ *ℝ-cong
            (≈ℝ-sym (*ℝ-assoc (shift-recip c 0<c x 0≤x)
              (shift-recip c 0<c x 0≤x)
              (shift-inv-value c 0<c x 0≤x n)))
            ≈ℝ-refl ⟩
    ((shift-recip c 0<c x 0≤x *ℝ shift-recip c 0<c x 0≤x)
       *ℝ shift-inv-value c 0<c x 0≤x n)
      *ℝ nℝ (suc n)
      ≈ℝ⟨ *ℝ-cong
            (*ℝ-cong (recip-sq c 0<c x 0≤x) ≈ℝ-refl) ≈ℝ-refl ⟩
    (shift-pow-inv c 0<c x 0≤x 2 *ℝ shift-inv-value c 0<c x 0≤x n)
      *ℝ nℝ (suc n)
      ≈ℝ⟨ *ℝ-comm (shift-pow-inv c 0<c x 0≤x 2
            *ℝ shift-inv-value c 0<c x 0≤x n) (nℝ (suc n)) ⟩
    nℝ (suc n)
      *ℝ (shift-pow-inv c 0<c x 0≤x 2 *ℝ shift-inv-value c 0<c x 0≤x n)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (*ℝ-comm (shift-pow-inv c 0<c x 0≤x 2)
              (shift-inv-value c 0<c x 0≤x n)) ⟩
    nℝ (suc n)
      *ℝ (shift-inv-value c 0<c x 0≤x n *ℝ shift-pow-inv c 0<c x 0≤x 2)
  ∎ℝ

-- The slope's product with the crossed term is the squared order times the
-- reciprocal of the square.
--
-- 斜率与交叉项之积是阶平方乘平方的倒数。
term-one :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  pslope (x +ℝ c) n
    *ℝ (shift-inv-value c 0<c x 0≤x n
          *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
  ≈ℝ (nℝ (suc n) *ℝ nℝ (suc n))
       *ℝ (shift-inv-value c 0<c x 0≤x n *ℝ shift-pow-inv c 0<c x 0≤x 2)
term-one c 0<c x 0≤x n =
  beginℝ
    pslope (x +ℝ c) n
      *ℝ (shift-inv-value c 0<c x 0≤x n
            *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (pslope (x +ℝ c) n)
            (shift-inv-value c 0<c x 0≤x n)
            (shift-inv-sq-slope c 0<c x 0≤x n)) ⟩
    (pslope (x +ℝ c) n *ℝ shift-inv-value c 0<c x 0≤x n)
      *ℝ shift-inv-sq-slope c 0<c x 0≤x n
      ≈ℝ⟨ *ℝ-cong (slope-inv c 0<c x 0≤x n) ≈ℝ-refl ⟩
    (nℝ (suc n) *ℝ shift-recip c 0<c x 0≤x)
      *ℝ shift-inv-sq-slope c 0<c x 0≤x n
      ≈ℝ⟨ *ℝ-assoc (nℝ (suc n)) (shift-recip c 0<c x 0≤x)
            (shift-inv-sq-slope c 0<c x 0≤x n) ⟩
    nℝ (suc n)
      *ℝ (shift-recip c 0<c x 0≤x *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (recip-mag-fold c 0<c x 0≤x n) ⟩
    nℝ (suc n)
      *ℝ (nℝ (suc n)
            *ℝ (shift-inv-value c 0<c x 0≤x n
                  *ℝ shift-pow-inv c 0<c x 0≤x 2))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (nℝ (suc n)) (nℝ (suc n))
            (shift-inv-value c 0<c x 0≤x n
              *ℝ shift-pow-inv c 0<c x 0≤x 2)) ⟩
    (nℝ (suc n) *ℝ nℝ (suc n))
      *ℝ (shift-inv-value c 0<c x 0≤x n *ℝ shift-pow-inv c 0<c x 0≤x 2)
  ∎ℝ

------------------------------------------------------------------------
-- The crossed term of the squared reciprocal
--
-- 平方倒数的交叉项

-- The squared reciprocal against the base power two orders down is the order
-- times the reciprocal of the square.
--
-- 平方倒数与降两阶的底幂之积是阶乘平方的倒数。
sq-slope-fold :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (m : ℕ) →
  (shift-inv-value c 0<c x 0≤x (suc m)
     *ℝ shift-inv-value c 0<c x 0≤x (suc m))
    *ℝ (nℝ (suc m) *ℝ (x +ℝ c) ^ℝ m)
  ≈ℝ nℝ (suc m)
       *ℝ (shift-inv-value c 0<c x 0≤x (suc m)
             *ℝ shift-pow-inv c 0<c x 0≤x 2)
sq-slope-fold c 0<c x 0≤x m =
  beginℝ
    (shift-inv-value c 0<c x 0≤x (suc m)
       *ℝ shift-inv-value c 0<c x 0≤x (suc m))
      *ℝ (nℝ (suc m) *ℝ (x +ℝ c) ^ℝ m)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (*ℝ-comm (nℝ (suc m)) ((x +ℝ c) ^ℝ m)) ⟩
    (shift-inv-value c 0<c x 0≤x (suc m)
       *ℝ shift-inv-value c 0<c x 0≤x (suc m))
      *ℝ ((x +ℝ c) ^ℝ m *ℝ nℝ (suc m))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (shift-inv-value c 0<c x 0≤x (suc m)
              *ℝ shift-inv-value c 0<c x 0≤x (suc m))
            ((x +ℝ c) ^ℝ m) (nℝ (suc m))) ⟩
    ((shift-inv-value c 0<c x 0≤x (suc m)
        *ℝ shift-inv-value c 0<c x 0≤x (suc m))
       *ℝ (x +ℝ c) ^ℝ m)
      *ℝ nℝ (suc m)
      ≈ℝ⟨ *ℝ-cong
            (*ℝ-assoc (shift-inv-value c 0<c x 0≤x (suc m))
              (shift-inv-value c 0<c x 0≤x (suc m))
              ((x +ℝ c) ^ℝ m))
            ≈ℝ-refl ⟩
    (shift-inv-value c 0<c x 0≤x (suc m)
       *ℝ (shift-inv-value c 0<c x 0≤x (suc m)
             *ℝ (x +ℝ c) ^ℝ m))
      *ℝ nℝ (suc m)
      ≈ℝ⟨ *ℝ-cong
            (*ℝ-cong ≈ℝ-refl (pow-two-drop c 0<c x 0≤x m)) ≈ℝ-refl ⟩
    (shift-inv-value c 0<c x 0≤x (suc m) *ℝ shift-pow-inv c 0<c x 0≤x 2)
      *ℝ nℝ (suc m)
      ≈ℝ⟨ *ℝ-comm
            (shift-inv-value c 0<c x 0≤x (suc m) *ℝ shift-pow-inv c 0<c x 0≤x 2)
            (nℝ (suc m)) ⟩
    nℝ (suc m)
      *ℝ (shift-inv-value c 0<c x 0≤x (suc m) *ℝ shift-pow-inv c 0<c x 0≤x 2)
  ∎ℝ

-- The squared reciprocal times the slope's own derivative is the order times
-- one order down, read against the reciprocal of the square.
--
-- 平方倒数乘斜率自身导数，读出阶与低一阶、以及对平方的倒数。
term-two :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  shift-inv-sq c 0<c x 0≤x n *ℝ pslope-shift-deriv-value c 0<c x 0≤x n
  ≈ℝ (nℝ (suc n) *ℝ nℝ n)
       *ℝ (shift-inv-value c 0<c x 0≤x n *ℝ shift-pow-inv c 0<c x 0≤x 2)
term-two c 0<c x 0≤x zero =
  beginℝ
    shift-inv-sq c 0<c x 0≤x zero *ℝ pslope-shift-deriv-value c 0<c x 0≤x zero
      ≈ℝ⟨ *ℝ-zeroʳ (shift-inv-sq c 0<c x 0≤x zero) ⟩
    0ℝ
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-zeroˡ
            (shift-inv-value c 0<c x 0≤x zero
              *ℝ shift-pow-inv c 0<c x 0≤x 2)) ⟩
    0ℝ *ℝ (shift-inv-value c 0<c x 0≤x zero *ℝ shift-pow-inv c 0<c x 0≤x 2)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-cong (*ℝ-zeroʳ (nℝ (suc zero))) ≈ℝ-refl) ⟩
    (nℝ (suc zero) *ℝ nℝ zero)
      *ℝ (shift-inv-value c 0<c x 0≤x zero *ℝ shift-pow-inv c 0<c x 0≤x 2)
  ∎ℝ
term-two c 0<c x 0≤x (suc m) =
  beginℝ
    shift-inv-sq c 0<c x 0≤x (suc m)
      *ℝ pslope-shift-deriv-value c 0<c x 0≤x (suc m)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (shift-inv-sq c 0<c x 0≤x (suc m))
            (nℝ (suc (suc m))) (pslope (x +ℝ c) m)) ⟩
    ((shift-inv-value c 0<c x 0≤x (suc m)
        *ℝ shift-inv-value c 0<c x 0≤x (suc m))
       *ℝ nℝ (suc (suc m)))
      *ℝ pslope (x +ℝ c) m
      ≈ℝ⟨ *ℝ-cong
            (*ℝ-comm (shift-inv-value c 0<c x 0≤x (suc m)
                *ℝ shift-inv-value c 0<c x 0≤x (suc m))
              (nℝ (suc (suc m))))
            ≈ℝ-refl ⟩
    (nℝ (suc (suc m))
       *ℝ (shift-inv-value c 0<c x 0≤x (suc m)
             *ℝ shift-inv-value c 0<c x 0≤x (suc m)))
      *ℝ pslope (x +ℝ c) m
      ≈ℝ⟨ *ℝ-assoc (nℝ (suc (suc m)))
            (shift-inv-value c 0<c x 0≤x (suc m)
              *ℝ shift-inv-value c 0<c x 0≤x (suc m))
            (pslope (x +ℝ c) m) ⟩
    nℝ (suc (suc m))
      *ℝ ((shift-inv-value c 0<c x 0≤x (suc m)
             *ℝ shift-inv-value c 0<c x 0≤x (suc m))
            *ℝ pslope (x +ℝ c) m)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (sq-slope-fold c 0<c x 0≤x m) ⟩
    nℝ (suc (suc m))
      *ℝ (nℝ (suc m)
            *ℝ (shift-inv-value c 0<c x 0≤x (suc m)
                  *ℝ shift-pow-inv c 0<c x 0≤x 2))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (nℝ (suc (suc m))) (nℝ (suc m))
            (shift-inv-value c 0<c x 0≤x (suc m)
              *ℝ shift-pow-inv c 0<c x 0≤x 2)) ⟩
    (nℝ (suc (suc m)) *ℝ nℝ (suc m))
      *ℝ (shift-inv-value c 0<c x 0≤x (suc m) *ℝ shift-pow-inv c 0<c x 0≤x 2)
  ∎ℝ

------------------------------------------------------------------------
-- The coefficient
--
-- 系数

-- Two products sharing a right factor add up to the summed coefficient times
-- that factor.
--
-- 右因子相同的两个乘积相加，即系数相加乘该因子。
factor-diff : (a b c X : RealI) →
  (a *ℝ X +ℝ b *ℝ X) -ℝ (c *ℝ X) ≈ℝ ((a +ℝ b) -ℝ c) *ℝ X
factor-diff a b c X =
  beginℝ
    (a *ℝ X +ℝ b *ℝ X) +ℝ negℝ (c *ℝ X)
      ≈ℝ⟨ +ℝ-cong (≈ℝ-sym (*ℝ-distribʳ-+ X a b)) ≈ℝ-refl ⟩
    ((a +ℝ b) *ℝ X) +ℝ negℝ (c *ℝ X)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-*ℝ c X) ⟩
    ((a +ℝ b) *ℝ X) +ℝ (negℝ c *ℝ X)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribʳ-+ X (a +ℝ b) (negℝ c)) ⟩
    ((a +ℝ b) +ℝ negℝ c) *ℝ X
  ∎ℝ

-- The order times one order up expands into the squared order plus the order.
--
-- 阶乘高一阶展开为阶平方加阶。
k-plus-one : (n : ℕ) →
  nℝ (suc n) *ℝ nℝ (suc (suc n))
  ≈ℝ nℝ (suc n) *ℝ nℝ (suc n) +ℝ nℝ (suc n)
k-plus-one n =
  beginℝ
    nℝ (suc n) *ℝ nℝ (suc (suc n))
      ≈ℝ⟨ *ℝ-distribˡ-+ (nℝ (suc n)) (nℝ (suc n)) 1ℝ ⟩
    nℝ (suc n) *ℝ nℝ (suc n) +ℝ nℝ (suc n) *ℝ 1ℝ
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (*ℝ-identityʳ (nℝ (suc n))) ⟩
    nℝ (suc n) *ℝ nℝ (suc n) +ℝ nℝ (suc n)
  ∎ℝ

-- A numeral times itself splits into the order times one order down plus the
-- numeral.
--
-- 自然数与其自身之积拆成阶乘低一阶与自然数。
sq-split :
  (n : ℕ) →
  nℝ (suc n) *ℝ nℝ (suc n) ≈ℝ nℝ (suc n) *ℝ nℝ n +ℝ nℝ (suc n)
sq-split n =
  beginℝ
    nℝ (suc n) *ℝ nℝ (suc n)
      ≈ℝ⟨ ≈ℝ-sym (nℝ-mul (suc n) (suc n)) ⟩
    nℝ (suc n * suc n)
      ≈ℝ⟨ nℝ-cong
            (trans (*-suc (suc n) n) (+-comm (suc n) (suc n * n))) ⟩
    nℝ (suc n * n + suc n)
      ≈ℝ⟨ nℝ-add (suc n * n) (suc n) ⟩
    nℝ (suc n * n) +ℝ nℝ (suc n)
      ≈ℝ⟨ +ℝ-cong (nℝ-mul (suc n) n) ≈ℝ-refl ⟩
    nℝ (suc n) *ℝ nℝ n +ℝ nℝ (suc n)
  ∎ℝ

-- The doubled squared order less the order times one order down is the order
-- times one order up.
--
-- 阶平方的两倍减去阶乘低一阶，即阶乘高一阶。
coef : (n : ℕ) →
  (nℝ (suc n) *ℝ nℝ (suc n) +ℝ nℝ (suc n) *ℝ nℝ (suc n))
  -ℝ nℝ (suc n) *ℝ nℝ n
  ≈ℝ nℝ (suc n) *ℝ nℝ (suc (suc n))
coef n =
  beginℝ
    (nℝ (suc n) *ℝ nℝ (suc n)
       +ℝ nℝ (suc n) *ℝ nℝ (suc n))
      +ℝ negℝ (nℝ (suc n) *ℝ nℝ n)
      ≈ℝ⟨ +ℝ-assoc (nℝ (suc n) *ℝ nℝ (suc n))
            (nℝ (suc n) *ℝ nℝ (suc n))
            (negℝ (nℝ (suc n) *ℝ nℝ n)) ⟩
    nℝ (suc n) *ℝ nℝ (suc n)
      +ℝ (nℝ (suc n) *ℝ nℝ (suc n)
             +ℝ negℝ (nℝ (suc n) *ℝ nℝ n))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl
            (≈ℝ-trans
              (+ℝ-cong (sq-split n) ≈ℝ-refl)
              (add-sub-self (nℝ (suc n) *ℝ nℝ n) (nℝ (suc n)))) ⟩
    nℝ (suc n) *ℝ nℝ (suc n) +ℝ nℝ (suc n)
      ≈ℝ⟨ ≈ℝ-sym (k-plus-one n) ⟩
    nℝ (suc n) *ℝ nℝ (suc (suc n))
  ∎ℝ

------------------------------------------------------------------------
-- The closed form
--
-- 闭式

-- The second derivative's value, with the product rule unrolled.
--
-- 二阶导数取的值，乘积律已经展开。
shift-value-natural :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  shift-second-value c 0<c x 0≤x n
  ≈ℝ (pslope (x +ℝ c) n
         *ℝ (shift-inv-value c 0<c x 0≤x n
               *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
         +ℝ pslope (x +ℝ c) n
               *ℝ (shift-inv-value c 0<c x 0≤x n
                     *ℝ shift-inv-sq-slope c 0<c x 0≤x n))
       -ℝ shift-inv-sq c 0<c x 0≤x n
             *ℝ pslope-shift-deriv-value c 0<c x 0≤x n
shift-value-natural c 0<c x 0≤x n =
  beginℝ
    negℝ (pslope (x +ℝ c) n *ℝ shift-inv-sq-deriv c 0<c x 0≤x n
           +ℝ shift-inv-sq c 0<c x 0≤x n
                 *ℝ pslope-shift-deriv-value c 0<c x 0≤x n)
      ≈ℝ⟨ ≈-neg
            (+ℝ-cong
              (beginℝ
                pslope (x +ℝ c) n *ℝ shift-inv-sq-deriv c 0<c x 0≤x n
                  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (shift-inv-sq-deriv-neg c 0<c x 0≤x n) ⟩
                pslope (x +ℝ c) n *ℝ negℝ (shift-inv-sq-deriv-mag c 0<c x 0≤x n)
                  ≈ℝ⟨ *ℝ-neg (pslope (x +ℝ c) n)
                        (shift-inv-sq-deriv-mag c 0<c x 0≤x n) ⟩
                negℝ (pslope (x +ℝ c) n *ℝ shift-inv-sq-deriv-mag c 0<c x 0≤x n)
                  ≈ℝ⟨ ≈-neg (*ℝ-distribˡ-+ (pslope (x +ℝ c) n)
                        (shift-inv-value c 0<c x 0≤x n
                                     *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
                        (shift-inv-value c 0<c x 0≤x n
                                     *ℝ shift-inv-sq-slope c 0<c x 0≤x n)) ⟩
                negℝ (pslope (x +ℝ c) n *ℝ (shift-inv-value c 0<c x 0≤x n
                                     *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
                     +ℝ pslope (x +ℝ c) n *ℝ (shift-inv-value c 0<c x 0≤x n
                                     *ℝ shift-inv-sq-slope c 0<c x 0≤x n))
                ∎ℝ)
              ≈ℝ-refl) ⟩
    negℝ (negℝ (pslope (x +ℝ c) n
                  *ℝ (shift-inv-value c 0<c x 0≤x n
                        *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
                +ℝ pslope (x +ℝ c) n
                     *ℝ (shift-inv-value c 0<c x 0≤x n
                           *ℝ shift-inv-sq-slope c 0<c x 0≤x n))
           +ℝ shift-inv-sq c 0<c x 0≤x n
                 *ℝ pslope-shift-deriv-value c 0<c x 0≤x n)
      ≈ℝ⟨ negℝ-+-distrib
            (negℝ (pslope (x +ℝ c) n
                    *ℝ (shift-inv-value c 0<c x 0≤x n
                          *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
                  +ℝ pslope (x +ℝ c) n
                       *ℝ (shift-inv-value c 0<c x 0≤x n
                             *ℝ shift-inv-sq-slope c 0<c x 0≤x n)))
            (shift-inv-sq c 0<c x 0≤x n
              *ℝ pslope-shift-deriv-value c 0<c x 0≤x n) ⟩
    negℝ (negℝ (pslope (x +ℝ c) n
                  *ℝ (shift-inv-value c 0<c x 0≤x n
                        *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
                +ℝ pslope (x +ℝ c) n
                     *ℝ (shift-inv-value c 0<c x 0≤x n
                           *ℝ shift-inv-sq-slope c 0<c x 0≤x n)))
      +ℝ negℝ (shift-inv-sq c 0<c x 0≤x n
                    *ℝ pslope-shift-deriv-value c 0<c x 0≤x n)
      ≈ℝ⟨ +ℝ-cong
            (negℝ-negℝ (pslope (x +ℝ c) n
              *ℝ (shift-inv-value c 0<c x 0≤x n
                    *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
              +ℝ pslope (x +ℝ c) n
                   *ℝ (shift-inv-value c 0<c x 0≤x n
                         *ℝ shift-inv-sq-slope c 0<c x 0≤x n)))
            ≈ℝ-refl ⟩
    (pslope (x +ℝ c) n
       *ℝ (shift-inv-value c 0<c x 0≤x n
             *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
     +ℝ pslope (x +ℝ c) n
           *ℝ (shift-inv-value c 0<c x 0≤x n
                 *ℝ shift-inv-sq-slope c 0<c x 0≤x n))
      +ℝ negℝ (shift-inv-sq c 0<c x 0≤x n
                    *ℝ pslope-shift-deriv-value c 0<c x 0≤x n)
  ∎ℝ

-- The closed form the second derivative is stated in: the order, one order up,
-- and the reciprocal power two orders further.
--
-- 二阶导数所用闭式：阶、高一阶与再高两阶的倒数幂。
closed-value :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) → RealI
closed-value c 0<c x 0≤x n =
  (nℝ (suc n) *ℝ nℝ (suc (suc n)))
    *ℝ shift-pow-inv c 0<c x 0≤x (suc (suc (suc n)))

-- The second derivative's value equals the closed form.
--
-- 二阶导数取的值等于该闭式。
shift-value-closed :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  shift-second-value c 0<c x 0≤x n ≈ℝ closed-value c 0<c x 0≤x n
shift-value-closed c 0<c x 0≤x n =
  beginℝ
    shift-second-value c 0<c x 0≤x n
      ≈ℝ⟨ shift-value-natural c 0<c x 0≤x n ⟩
    (pslope (x +ℝ c) n
       *ℝ (shift-inv-value c 0<c x 0≤x n
             *ℝ shift-inv-sq-slope c 0<c x 0≤x n)
     +ℝ pslope (x +ℝ c) n
           *ℝ (shift-inv-value c 0<c x 0≤x n
                 *ℝ shift-inv-sq-slope c 0<c x 0≤x n))
      -ℝ shift-inv-sq c 0<c x 0≤x n
            *ℝ pslope-shift-deriv-value c 0<c x 0≤x n
      ≈ℝ⟨ +ℝ-cong
            (+ℝ-cong (term-one c 0<c x 0≤x n)
              (term-one c 0<c x 0≤x n))
            (≈-neg (term-two c 0<c x 0≤x n)) ⟩
    ((nℝ (suc n) *ℝ nℝ (suc n))
       *ℝ (shift-inv-value c 0<c x 0≤x n
             *ℝ shift-pow-inv c 0<c x 0≤x 2)
     +ℝ (nℝ (suc n) *ℝ nℝ (suc n))
           *ℝ (shift-inv-value c 0<c x 0≤x n
                 *ℝ shift-pow-inv c 0<c x 0≤x 2))
      -ℝ (nℝ (suc n) *ℝ nℝ n)
            *ℝ (shift-inv-value c 0<c x 0≤x n
                  *ℝ shift-pow-inv c 0<c x 0≤x 2)
      ≈ℝ⟨ factor-diff (nℝ (suc n) *ℝ nℝ (suc n))
            (nℝ (suc n) *ℝ nℝ (suc n))
            (nℝ (suc n) *ℝ nℝ n)
            (shift-inv-value c 0<c x 0≤x n
              *ℝ shift-pow-inv c 0<c x 0≤x 2) ⟩
    ((nℝ (suc n) *ℝ nℝ (suc n)
        +ℝ nℝ (suc n) *ℝ nℝ (suc n))
       -ℝ nℝ (suc n) *ℝ nℝ n)
      *ℝ (shift-inv-value c 0<c x 0≤x n
            *ℝ shift-pow-inv c 0<c x 0≤x 2)
      ≈ℝ⟨ *ℝ-cong (coef n) ≈ℝ-refl ⟩
    (nℝ (suc n) *ℝ nℝ (suc (suc n)))
      *ℝ (shift-inv-value c 0<c x 0≤x n
            *ℝ shift-pow-inv c 0<c x 0≤x 2)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (*ℝ-cong ≈ℝ-refl (≈ℝ-sym (recip-sq c 0<c x 0≤x))) ⟩
    (nℝ (suc n) *ℝ nℝ (suc (suc n)))
      *ℝ (shift-inv-value c 0<c x 0≤x n
            *ℝ (shift-recip c 0<c x 0≤x *ℝ shift-recip c 0<c x 0≤x))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (≈ℝ-sym (*ℝ-assoc (shift-inv-value c 0<c x 0≤x n)
              (shift-recip c 0<c x 0≤x) (shift-recip c 0<c x 0≤x))) ⟩
    (nℝ (suc n) *ℝ nℝ (suc (suc n)))
      *ℝ ((shift-inv-value c 0<c x 0≤x n *ℝ shift-recip c 0<c x 0≤x)
            *ℝ shift-recip c 0<c x 0≤x)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (*ℝ-cong (pow-shift-recip c 0<c x 0≤x (suc n)) ≈ℝ-refl) ⟩
    (nℝ (suc n) *ℝ nℝ (suc (suc n)))
      *ℝ (shift-pow-inv c 0<c x 0≤x (suc (suc n)) *ℝ shift-recip c 0<c x 0≤x)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (pow-shift-recip c 0<c x 0≤x (suc (suc n))) ⟩
    (nℝ (suc n) *ℝ nℝ (suc (suc n)))
      *ℝ shift-pow-inv c 0<c x 0≤x (suc (suc (suc n)))
  ∎ℝ

-- The second derivative of the shifted reciprocal power takes the closed form
-- k(k+1)/(y+c)^(k+2) at every interior point.
--
-- 平移倒数幂的二阶导数在每一内点取闭式 k(k+1)/(y+c)^(k+2)。
recip-shift-pow-second-closed :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  second-deriv-of (shift-inv-has-deriv c 0<c n) x 0≤x
    (closed-value c 0<c x 0≤x n)
recip-shift-pow-second-closed c 0<c x 0≤x n =
  deriv-cong (HasDeriv.slope (shift-inv-has-deriv c 0<c n)) x 0≤x
    (shift-second-value c 0<c x 0≤x n)
    (closed-value c 0<c x 0≤x n)
    (shift-value-closed c 0<c x 0≤x n)
    (recip-shift-pow-second c 0<c x 0≤x n)
