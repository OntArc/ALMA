------------------------------------------------------------------------
-- The power rule at positive bases, the origin split by exponent
--
-- 正底数处的幂律，原点按指数分片
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Pow where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_)
open import Data.Rational using (0ℚ; 1ℚ)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (ε-≤-1)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.ArithLaws using
  (+ℝ-identityˡ; +ℝ-identityʳ; +ℝ-comm; negℝ-0ℝ)
open import Real.Interval.Continuity using (embedℚ-mono)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Affine using (deriv-id-dom)
open import Real.Interval.Derivative.ProductBand using (band-self)
open import Real.Interval.Derivative.Mul using (deriv-mul-mono)
open import Real.Interval.Derivative.Laws using (deriv-cong; deriv-fun-cong)
open import Real.Interval.Derivative.Core using
  (deriv-const-upper; deriv-const-lower)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-identityˡ; *ℝ-identityʳ; *ℝ-zeroˡ; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using
  (pos*pos; *ℝ-≤-mono; +ℝ-cong; ≈-<-respʳ; ≈-neg)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-refl; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; <-≤ℝ-trans; sub-pos-lt)
open import Real.Interval.Pow using
  (_^ℝ_; ^ℝ-zero; ^ℝ-one; ^ℝ-cong; ^ℝ-pos; ^ℝ-suc-comm; ^ℝ-of-zero; ^ℝ-nonNeg)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)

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
-- A positive power does not exceed its small base
--
-- 小底数的正次幂不超过底数

-- For a base between zero and one, every positive power stays under the
-- base itself.
--
-- 底数介于零与一之间时，任何正整数次幂都不超过底数本身。
pow-le-self : (h : RealI) (0≤h : 0ℝ ≤ℝ h) (h≤1 : h ≤ℝ 1ℝ) (n : ℕ) →
  h ^ℝ suc n ≤ℝ h
pow-le-self h 0≤h h≤1 zero =
  ≤ℝ-resp-≈ (≈ℝ-sym (*ℝ-identityˡ h)) ≈ℝ-refl ≤ℝ-refl
pow-le-self h 0≤h h≤1 (suc n) =
  ≤ℝ-resp-≈ ≈ℝ-refl (*ℝ-identityˡ h)
    (*ℝ-≤-mono (h ^ℝ suc n) 1ℝ h
      (≤ℝ-trans (pow-le-self h 0≤h h≤1 n) h≤1) 0≤h)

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
-- The derivative of a power at a positive base
--
-- 正底数处幂的导数

-- At a positive base the product rule is available at every step, since
-- both slopes are strictly positive, so induction on the exponent closes
-- the statement.
--
-- 底数为正时乘积律在每一步都可用：两个斜率都严格为正，故对指数归纳即可
-- 收口。
deriv-pow-pos : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (0<x : 0ℝ <ℝ x) (n : ℕ) →
  DerivAtʳ-dom (λ y p → y ^ℝ suc n) x 0≤x (pslope x n)
deriv-pow-pos x 0≤x 0<x zero =
  deriv-cong (λ y p → y ^ℝ 1) x 0≤x 1ℝ (pslope x 0) (pslope-zero x)
    (deriv-pow-one x 0≤x)
deriv-pow-pos x 0≤x 0<x (suc n) =
  deriv-cong (λ y p → y ^ℝ suc (suc n)) x 0≤x
    ((x ^ℝ suc n) *ℝ 1ℝ +ℝ (x *ℝ pslope x n)) (pslope x (suc n))
    (pslope-step x n)
    (deriv-mul-mono (λ y p → y ^ℝ suc n) (λ y p → y) x 0≤x
      (pslope x n) 1ℝ
      (pos*pos (nℝ (suc n)) (x ^ℝ n) (nℝ-pos n) (^ℝ-pos x 0<x n))
      0ℝ<ℝ1ℝ
      (x ^ℝ suc n) x (^ℝ-nonNeg x 0≤x (suc n)) 0≤x
      (band-self (x ^ℝ suc n) (^ℝ-nonNeg x 0≤x (suc n))) (band-self x 0≤x)
      (deriv-id-dom x 0≤x) (deriv-pow-pos x 0≤x 0<x n))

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

------------------------------------------------------------------------
-- The derivative of a power at the origin
--
-- 原点处幂的导数

-- The residual of the power at the origin collapses to the increment's
-- own power.
--
-- 原点处幂的残差收缩为增量自身的幂。
pow-zero-res : (m : ℕ) (h : RealI) →
  (((0ℝ +ℝ h) ^ℝ suc (suc m) -ℝ (0ℝ ^ℝ suc (suc m))) -ℝ (0ℝ *ℝ h))
    ≈ℝ h ^ℝ suc (suc m)
pow-zero-res m h =
  beginℝ
    (((0ℝ +ℝ h) ^ℝ suc (suc m) -ℝ (0ℝ ^ℝ suc (suc m))) -ℝ (0ℝ *ℝ h))
      ≈ℝ⟨ +ℝ-cong
            (+ℝ-cong (^ℝ-cong (+ℝ-identityˡ h) (suc (suc m)))
                     (≈-neg (^ℝ-of-zero 0ℝ ≈ℝ-refl (suc m))))
            (≈-neg (*ℝ-zeroˡ h)) ⟩
    ((h ^ℝ suc (suc m) -ℝ 0ℝ) -ℝ 0ℝ)
      ≈ℝ⟨ +ℝ-cong (+ℝ-cong ≈ℝ-refl negℝ-0ℝ) negℝ-0ℝ ⟩
    ((h ^ℝ suc (suc m) +ℝ 0ℝ) +ℝ 0ℝ)
      ≈ℝ⟨ +ℝ-cong (+ℝ-identityʳ (h ^ℝ suc (suc m))) ≈ℝ-refl ⟩
    (h ^ℝ suc (suc m) +ℝ 0ℝ)
      ≈ℝ⟨ +ℝ-identityʳ (h ^ℝ suc (suc m)) ⟩
    h ^ℝ suc (suc m)
  ∎ℝ

-- A small increment has its own power below the tolerance times the
-- increment.
--
-- 小增量的自身幂不超过容差乘以增量。
pow-zero-upper : (m k : ℕ) (h : RealI) (0≤h : 0ℝ ≤ℝ h) (h≤1 : h ≤ℝ 1ℝ)
  (h≤E : h ≤ℝ embedℚ (ε k)) →
  h ^ℝ suc (suc m) ≤ℝ embedℚ (ε k) *ℝ h
pow-zero-upper m k h 0≤h h≤1 h≤E =
  *ℝ-≤-mono (h ^ℝ suc m) (embedℚ (ε k)) h
    (≤ℝ-trans (pow-le-self h 0≤h h≤1 m) h≤E) 0≤h

-- Both sides of the residual bound at the origin.
--
-- 原点处残差界的两侧。
pow-zero-bound : (m k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h) (h≤1 : h ≤ℝ 1ℝ)
  (h≤E : h ≤ℝ embedℚ (ε k)) →
  ((((0ℝ +ℝ h) ^ℝ suc (suc m) -ℝ (0ℝ ^ℝ suc (suc m))) -ℝ (0ℝ *ℝ h))
      ≤ℝ embedℚ (ε k) *ℝ h)
  × ((0ℝ -ℝ (embedℚ (ε k) *ℝ h))
      ≤ℝ (((0ℝ +ℝ h) ^ℝ suc (suc m) -ℝ (0ℝ ^ℝ suc (suc m))) -ℝ (0ℝ *ℝ h)))
pow-zero-bound m k h 0<h h≤1 h≤E =
  ≤ℝ-resp-≈ (≈ℝ-sym (pow-zero-res m h)) ≈ℝ-refl
    (pow-zero-upper m k h (<⇒≤ℝ 0<h) h≤1 h≤E)
  , ≤ℝ-trans
      (<⇒≤ℝ (sub-pos-lt 0ℝ (embedℚ (ε k) *ℝ h) (const-tol-pos k h 0<h)))
      (≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (pow-zero-res m h))
        (^ℝ-nonNeg h (<⇒≤ℝ 0<h) (suc (suc m))))

-- At the origin the slope vanishes, and the residual is quadratic in the
-- increment, so the level's own radius suffices. Merging this with the
-- positive-base rule is left to the caller, since the carrier does not
-- decide whether the base is zero.
--
-- 原点处斜率为零，残差对增量是二次的，故该层级自身的半径已经够用。与正底数律
-- 的合并留给调用方，因为载体不判定底数是否为零。
deriv-pow-zero : (m : ℕ) →
  DerivAtʳ-dom (λ y p → y ^ℝ suc (suc m)) 0ℝ ≤ℝ-refl 0ℝ
deriv-pow-zero m k =
  ε k , 0<ε k ,
    (λ h 0<h h<d _ →
      pow-zero-bound m k h 0<h
        (≤ℝ-trans (<⇒≤ℝ h<d) (embedℚ-≤ (ε k) 1ℚ (ε-≤-1 k)))
        (<⇒≤ℝ h<d))
