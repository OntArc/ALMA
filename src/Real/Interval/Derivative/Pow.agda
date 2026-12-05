------------------------------------------------------------------------
-- Slopes of powers and elementary power derivatives
--
-- 幂的斜率与初等幂的导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Pow where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
open import Data.Product using (_,_)
open import Data.Rational using (0ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Real using (ε; 0<ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_)
open import Real.Interval.ArithLaws using
  (+ℝ-identityˡ; +ℝ-identityʳ; +ℝ-comm; +ℝ-assoc; negℝ-0ℝ)
open import Real.Interval.Continuity using (embedℚ-mono)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Affine using (deriv-id-dom)
open import Real.Interval.Derivative.Laws using (deriv-cong; deriv-fun-cong)
open import Real.Interval.Derivative.Core using
  (deriv-const-upper; deriv-const-lower)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-identityˡ; *ℝ-identityʳ; *ℝ-zeroˡ; *ℝ-zeroʳ
  ; *ℝ-distribʳ-+; *ℝ-distribˡ-+)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using
  (pos*pos; *ℝ-≤-mono; +ℝ-cong; ≈-<-respʳ; ≈-neg)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-refl; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; <-≤ℝ-trans)
open import Real.Interval.Pow using
  (_^ℝ_; ^ℝ-zero; ^ℝ-one; ^ℝ-cong; ^ℝ-pos; ^ℝ-suc-comm; ^ℝ-of-zero; ^ℝ-nonNeg)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Natural numerals as interval reals
--
-- 自然数作为区间实数

-- The numeral n as a real, by iterated addition of one.
--
-- 自然数 n 作为实数，由反复加一得到。
nℝ : ℕ → RealI
nℝ zero = 0ℝ
nℝ (suc n) = nℝ n +ℝ 1ℝ

-- Every numeral is non-negative.
--
-- 每个自然数非负。
nℝ-nonNeg : (n : ℕ) → 0ℝ ≤ℝ nℝ n
nℝ-nonNeg zero = ≤ℝ-refl
nℝ-nonNeg (suc n) =
  ≤ℝ-trans (<⇒≤ℝ 0ℝ<ℝ1ℝ)
    (≤ℝ-resp-≈ (+ℝ-identityˡ 1ℝ) ≈ℝ-refl
      (≤ℝ-+-mono {x = 0ℝ} {y = nℝ n} {z = 1ℝ} (nℝ-nonNeg n)))

-- Every positive numeral is strictly positive.
--
-- 每个正整数严格为正。
nℝ-pos : (n : ℕ) → 0ℝ <ℝ nℝ (suc n)
nℝ-pos zero = ≈-<-respʳ (≈ℝ-sym (+ℝ-identityˡ 1ℝ)) 0ℝ<ℝ1ℝ
nℝ-pos (suc n) =
  <-≤ℝ-trans (nℝ-pos n)
    (≤ℝ-resp-≈ (+ℝ-identityʳ (nℝ (suc n))) ≈ℝ-refl
      (≤ℝ-+-monoˡ {x = 0ℝ} {y = 1ℝ} {z = nℝ (suc n)} (<⇒≤ℝ 0ℝ<ℝ1ℝ)))

------------------------------------------------------------------------
-- Numeral arithmetic
--
-- 自然数的算术

-- Numerals add as their indices do.
--
-- 自然数与它们的指标一样相加。
nℝ-add : (m n : ℕ) → nℝ (m + n) ≈ℝ nℝ m +ℝ nℝ n
nℝ-add zero n = ≈ℝ-sym (+ℝ-identityˡ (nℝ n))
nℝ-add (suc m) n =
  beginℝ
    nℝ (m + n) +ℝ 1ℝ
      ≈ℝ⟨ +ℝ-cong (nℝ-add m n) ≈ℝ-refl ⟩
    (nℝ m +ℝ nℝ n) +ℝ 1ℝ
      ≈ℝ⟨ +ℝ-assoc (nℝ m) (nℝ n) 1ℝ ⟩
    nℝ m +ℝ (nℝ n +ℝ 1ℝ)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-comm (nℝ n) 1ℝ) ⟩
    nℝ m +ℝ (1ℝ +ℝ nℝ n)
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc (nℝ m) 1ℝ (nℝ n)) ⟩
    (nℝ m +ℝ 1ℝ) +ℝ nℝ n
      ∎ℝ

-- Numerals multiply as their indices do.
--
-- 自然数与它们的指标一样相乘。
nℝ-mul : (m n : ℕ) → nℝ (m * n) ≈ℝ nℝ m *ℝ nℝ n
nℝ-mul zero n = ≈ℝ-sym (*ℝ-zeroˡ (nℝ n))
nℝ-mul (suc m) n =
  beginℝ
    nℝ (n + m * n)
      ≈ℝ⟨ nℝ-add n (m * n) ⟩
    nℝ n +ℝ nℝ (m * n)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (nℝ-mul m n) ⟩
    nℝ n +ℝ (nℝ m *ℝ nℝ n)
      ≈ℝ⟨ +ℝ-comm (nℝ n) (nℝ m *ℝ nℝ n) ⟩
    (nℝ m *ℝ nℝ n) +ℝ nℝ n
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-identityˡ (nℝ n))) ⟩
    (nℝ m *ℝ nℝ n) +ℝ (1ℝ *ℝ nℝ n)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribʳ-+ (nℝ n) (nℝ m) 1ℝ) ⟩
    (nℝ m +ℝ 1ℝ) *ℝ nℝ n
      ∎ℝ

-- Equal indices give equal numerals.
--
-- 指标相等则自然数相等。
nℝ-cong : {m n : ℕ} → m ≡ n → nℝ m ≈ℝ nℝ n
nℝ-cong {m} {.m} refl = ≈ℝ-refl

------------------------------------------------------------------------
-- The slope of a power
--
-- 幂的斜率

-- The candidate slope of x^n, written with the numeral in front.
--
-- x^n 的候选斜率，自然数写在前面。
pslope : RealI → ℕ → RealI
pslope x n = nℝ (suc n) *ℝ (x ^ℝ n)

-- The factor x commutes past the numeral and the inner power.
--
-- 因子 x 可以越过自然数与内层幂。
pslope-reassoc : (x : RealI) (n : ℕ) →
  x *ℝ (nℝ (suc n) *ℝ (x ^ℝ n)) ≈ℝ nℝ (suc n) *ℝ (x *ℝ (x ^ℝ n))
pslope-reassoc x n =
  beginℝ
    x *ℝ (nℝ (suc n) *ℝ (x ^ℝ n))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc x (nℝ (suc n)) (x ^ℝ n)) ⟩
    (x *ℝ nℝ (suc n)) *ℝ (x ^ℝ n)
      ≈ℝ⟨ *ℝ-cong (*ℝ-comm x (nℝ (suc n))) ≈ℝ-refl ⟩
    (nℝ (suc n) *ℝ x) *ℝ (x ^ℝ n)
      ≈ℝ⟨ *ℝ-assoc (nℝ (suc n)) x (x ^ℝ n) ⟩
    nℝ (suc n) *ℝ (x *ℝ (x ^ℝ n))
  ∎ℝ

-- One product-rule step reproduces the slope of the next power.
--
-- 乘积律的一步恰好给出下一个幂的斜率。
pslope-step : (x : RealI) (n : ℕ) →
  (x ^ℝ suc n) *ℝ 1ℝ +ℝ (x *ℝ pslope x n) ≈ℝ pslope x (suc n)
pslope-step x n =
  beginℝ
    (x ^ℝ suc n) *ℝ 1ℝ +ℝ (x *ℝ (nℝ (suc n) *ℝ (x ^ℝ n)))
      ≈ℝ⟨ +ℝ-cong (*ℝ-identityʳ (x ^ℝ suc n)) (pslope-reassoc x n) ⟩
    (x ^ℝ suc n) +ℝ (nℝ (suc n) *ℝ (x *ℝ (x ^ℝ n)))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl
            (*ℝ-cong ≈ℝ-refl (≈ℝ-sym (^ℝ-suc-comm x n))) ⟩
    (x ^ℝ suc n) +ℝ (nℝ (suc n) *ℝ (x ^ℝ suc n))
      ≈ℝ⟨ +ℝ-cong (≈ℝ-sym (*ℝ-identityˡ (x ^ℝ suc n))) ≈ℝ-refl ⟩
    (1ℝ *ℝ (x ^ℝ suc n)) +ℝ (nℝ (suc n) *ℝ (x ^ℝ suc n))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribʳ-+ (x ^ℝ suc n) 1ℝ (nℝ (suc n))) ⟩
    (1ℝ +ℝ nℝ (suc n)) *ℝ (x ^ℝ suc n)
      ≈ℝ⟨ *ℝ-cong (+ℝ-comm 1ℝ (nℝ (suc n))) ≈ℝ-refl ⟩
    (nℝ (suc n) +ℝ 1ℝ) *ℝ (x ^ℝ suc n)
  ∎ℝ

-- The zeroth slope is one, up to the numeral's unit law.
--
-- 第零个斜率与一相等，只差自然数的单位律。
pslope-zero : (x : RealI) → 1ℝ ≈ℝ pslope x 0
pslope-zero x =
  beginℝ
    1ℝ
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-identityˡ 1ℝ) ⟩
    1ℝ *ℝ 1ℝ
      ≈ℝ⟨ *ℝ-cong (≈ℝ-sym (+ℝ-identityˡ 1ℝ)) ≈ℝ-refl ⟩
    (0ℝ +ℝ 1ℝ) *ℝ 1ℝ
  ∎ℝ

------------------------------------------------------------------------
-- The derivative of the first power
--
-- 一次幂的导数

-- The first power is the identity, so its derivative is one at every
-- point of the domain, including the origin.
--
-- 一次幂就是恒等映射，故它在定义域上每一点（含原点）的导数为一。
deriv-pow-one : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → y ^ℝ 1) x 0≤x 1ℝ
deriv-pow-one x 0≤x =
  deriv-fun-cong (λ y p → y) (λ y p → y ^ℝ 1) x 0≤x 1ℝ
    (λ y p → ≈ℝ-sym (^ℝ-one y)) (deriv-id-dom x 0≤x)

------------------------------------------------------------------------
-- Constant functions and the zeroth power
--
-- 常函数与零次幂

-- The level's tolerance times a positive increment is positive.
--
-- 该层级的容差乘以正增量仍为正。
const-tol-pos : (k : ℕ) (h : RealI) → 0ℝ <ℝ h →
  0ℝ <ℝ (embedℚ (ε k) *ℝ h)
const-tol-pos k h 0<h =
  pos*pos (embedℚ (ε k)) h (embedℚ-mono 0ℚ (ε k) (0<ε k)) 0<h

-- A constant map has right derivative zero inside the domain, with the
-- level's own precision as the radius.
--
-- 常值映射在定义域内的右导数为零，半径取该层级自身的精度。
deriv-const-dom : (c x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → c) x 0≤x 0ℝ
deriv-const-dom c x 0≤x k =
  ε k , 0<ε k ,
    (λ h 0<h _ _ →
      deriv-const-upper c h (embedℚ (ε k)) (const-tol-pos k h 0<h)
        , deriv-const-lower c h (embedℚ (ε k)) (const-tol-pos k h 0<h))

-- The zeroth power is the constant one.
--
-- 零次幂就是常函数一。
deriv-pow-const : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtʳ-dom (λ y p → y ^ℝ 0) x 0≤x 0ℝ
deriv-pow-const x 0≤x =
  deriv-fun-cong (λ y p → 1ℝ) (λ y p → y ^ℝ 0) x 0≤x 0ℝ
    (λ y p → ≈ℝ-sym (^ℝ-zero y)) (deriv-const-dom 1ℝ x 0≤x)
