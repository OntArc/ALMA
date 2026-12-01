------------------------------------------------------------------------
-- Shifting the argument of the logarithm
--
-- 平移对数的自变量
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.LogShift where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-comm; +ℝ-assoc; +ℝ-identityˡ; +ℝ-identityʳ; +ℝ-inverseʳ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.LogMul using (log-mul)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-cong)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-identityʳ; *ℝ-distribˡ-+)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using (+ℝ-cong; pos*pos; ≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLaws using (≈-<-resp; <-+mono)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- The algebraic shift
--
-- 代数平移

-- Adding an increment is the same as multiplying the argument by one plus
-- the increment divided by it. The increment passes through the product,
-- meets the reciprocal of the argument, and absorbs it.
--
-- 加上一个增量等于把自变量乘以一加该增量除以自变量之商。增量穿过乘积、
-- 遇到自变量的倒数并把它吸收掉。
shift-arg :
  (x h : RealI) (0<x : 0ℝ <ℝ x) →
  x +ℝ h ≈ℝ x *ℝ (1ℝ +ℝ (h *ℝ recipℝ x 0<x))
shift-arg x h 0<x =
  let
    r    = recipℝ x 0<x
    u    = h *ℝ r
    prod : x *ℝ u ≈ℝ h
    prod =
      beginℝ
        x *ℝ u                 ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc x h r) ⟩
        (x *ℝ h) *ℝ r          ≈ℝ⟨ *ℝ-cong (*ℝ-comm x h) ≈ℝ-refl ⟩
        (h *ℝ x) *ℝ r          ≈ℝ⟨ *ℝ-assoc h x r ⟩
        h *ℝ (x *ℝ r)          ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-inverse-pos x 0<x) ⟩
        h *ℝ 1ℝ                ≈ℝ⟨ *ℝ-identityʳ h ⟩
        h                      ∎ℝ
  in
  ≈ℝ-sym
    (beginℝ
      x *ℝ (1ℝ +ℝ u)           ≈ℝ⟨ *ℝ-distribˡ-+ x 1ℝ u ⟩
      (x *ℝ 1ℝ) +ℝ (x *ℝ u)    ≈ℝ⟨ +ℝ-cong (*ℝ-identityʳ x) prod ⟩
      x +ℝ h                   ∎ℝ)

-- A positive increment divided by a positive argument is positive.
--
-- 正增量除以正自变量为正。
shift-pos :
  (x h : RealI) (0<x : 0ℝ <ℝ x) (0<h : 0ℝ <ℝ h) →
  0ℝ <ℝ h *ℝ recipℝ x 0<x
shift-pos x h 0<x 0<h =
  pos*pos h (recipℝ x 0<x) 0<h (recipℝ-pos x 0<x)

-- The logarithm sees the shifted argument as the product.
--
-- 对数把平移后的自变量看作那个乘积。
log-shift-arg :
  (x h : RealI) (0<x : 0ℝ <ℝ x)
  (0<xh : 0ℝ <ℝ (x +ℝ h))
  (0<x1u : 0ℝ <ℝ (x *ℝ (1ℝ +ℝ (h *ℝ recipℝ x 0<x)))) →
  logℝ-total (x +ℝ h) 0<xh
    ≈ℝ logℝ-total (x *ℝ (1ℝ +ℝ (h *ℝ recipℝ x 0<x))) 0<x1u
log-shift-arg x h 0<x 0<xh 0<x1u =
  log-total-cong (x +ℝ h) (x *ℝ (1ℝ +ℝ (h *ℝ recipℝ x 0<x))) 0<xh 0<x1u
    (shift-arg x h 0<x)

-- One plus a positive shift is strictly above one, because the shift itself
-- is positive; the strictness is what the multiplication law of the
-- logarithm demands of both factors.
--
-- 一加正平移严格大于一，因平移本身为正；这一严格性正是对数的乘法律对两个
-- 因子的要求。
one-plus-lt : (u : RealI) (0<u : 0ℝ <ℝ u) → 1ℝ <ℝ 1ℝ +ℝ u
one-plus-lt u 0<u =
  ≈-<-respʳ (+ℝ-comm u 1ℝ)
    (≈-<-resp (+ℝ-identityˡ 1ℝ) (<-+mono 0ℝ u 1ℝ 0<u))

-- The increment of the logarithm at a shifted argument is the logarithm of
-- one plus the increment divided by the argument. The argument times that
-- factor is the shifted argument, and the multiplication law splits the
-- logarithm of the product; the logarithm of the argument cancels against
-- itself.
--
-- 平移后自变量处对数的增量，等于一加该增量除以自变量之商的对数。自变量乘以
-- 该因子即平移后的自变量，乘法律拆开乘积的对数，自变量的对数与自身相消。
log-shift-diff :
  (x h : RealI) (0<x : 0ℝ <ℝ x) (1<x : 1ℝ <ℝ x) (0<h : 0ℝ <ℝ h)
  (0<xh : 0ℝ <ℝ (x +ℝ h))
  (0<1u : 0ℝ <ℝ (1ℝ +ℝ (h *ℝ recipℝ x 0<x))) →
  logℝ-total (x +ℝ h) 0<xh -ℝ logℝ-total x 0<x
    ≈ℝ logℝ-total (1ℝ +ℝ (h *ℝ recipℝ x 0<x)) 0<1u
log-shift-diff x h 0<x 1<x 0<h 0<xh 0<1u =
  let
    r     = recipℝ x 0<x
    u     = h *ℝ r
    0<u   = shift-pos x h 0<x 0<h
    1<1u  = one-plus-lt u 0<u
    0<x1u = pos*pos x (1ℝ +ℝ u) 0<x 0<1u
    Lx    = logℝ-total x 0<x
    L1    = logℝ-total (1ℝ +ℝ u) 0<1u
  in
  beginℝ
    logℝ-total (x +ℝ h) 0<xh -ℝ Lx
      ≈ℝ⟨ +ℝ-cong (log-shift-arg x h 0<x 0<xh 0<x1u) ≈ℝ-refl ⟩
    logℝ-total (x *ℝ (1ℝ +ℝ u)) 0<x1u -ℝ Lx
      ≈ℝ⟨ +ℝ-cong (log-mul x (1ℝ +ℝ u) 0<x 1<x 0<1u 1<1u) ≈ℝ-refl ⟩
    (Lx +ℝ L1) -ℝ Lx
      ≈ℝ⟨ +ℝ-assoc Lx L1 (negℝ Lx) ⟩
    Lx +ℝ (L1 +ℝ negℝ Lx)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-comm L1 (negℝ Lx)) ⟩
    Lx +ℝ (negℝ Lx +ℝ L1)
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc Lx (negℝ Lx) L1) ⟩
    (Lx +ℝ negℝ Lx) +ℝ L1
      ≈ℝ⟨ +ℝ-cong (+ℝ-inverseʳ Lx) ≈ℝ-refl ⟩
    (0ℝ) +ℝ L1
      ≈ℝ⟨ +ℝ-identityˡ L1 ⟩
    L1
      ∎ℝ
