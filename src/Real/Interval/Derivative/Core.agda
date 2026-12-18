------------------------------------------------------------------------
-- Right derivatives of interval reals
--
-- 区间实数的右导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Core where

open import Data.Product using (Σ; _×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; _<_) renaming (-_ to neg)

open import Real using (ε; 0<ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (x-ℝx; negℝ-0ℝ; +ℝ-identityˡ; +ℝ-identityʳ; +ℝ-comm; +ℝ-assoc)
open import Real.Interval.Continuity using (0<embedℚ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-zeroˡ; *ℝ-identityˡ)
open import Real.Interval.Mul.Order using (≈-neg; +ℝ-cong; pos*pos)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (<⇒≤ℝ; ≈⇒≤ℝ; ≤ℝ-resp-≈; sub-pos-lt)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)

------------------------------------------------------------------------
-- The residual of the linear prediction
--
-- 线性预测的残差

-- The gap between the actual increment of `f` and the slope times the
-- increment. Every comparison about a derivative is a bound on this
-- single expression, so it gets a name of its own.
--
-- `f` 的实际增量与斜率乘增量之差。关于导数的每个比较都是对这个单一表达式
-- 的界，故给它一个名字。
deriv-error : (f : RealI → RealI) (x l h : RealI) → RealI
deriv-error f x l h = (f (x +ℝ h) -ℝ f x) -ℝ (l *ℝ h)

------------------------------------------------------------------------
-- The right derivative
--
-- 右导数

-- A slope `l` is a right derivative of `f` at `x` when, at every level
-- `k`, some positive radius `d` makes every positive increment below `d`
-- bound the residual `deriv-error f x l h` in absolute value by the
-- tolerance `ε k * h`
-- The tolerance is proportional to the increment, so the bound carries
-- the rate rather than an absolute error, which is what pins `l` down
-- Only right-hand increments occur, because the exponential of this
-- library lives on the non-negative half-line.
--
-- 斜率 `l` 是 `f` 在 `x` 处的右导数，指：对每个层级 `k`，存在正半径 `d`，
-- 使得所有小于 `d` 的正增量都把残差 `deriv-error f x l h` 的绝对值压在
-- 容差 `ε k * h` 之内
-- 容差与增量成正比，故这个界携带的是速率而不是绝对误差，正是它把 `l`
-- 唯一确定。这里只取右增量，因为本库的指数定义在非负半轴上。
DerivAtʳ : (f : RealI → RealI) (x l : RealI) → Set
DerivAtʳ f x l =
  ∀ k → Σ ℚ (λ d → (0ℚ < d) ×
    ∀ h → (0ℝ <ℝ h) → (h <ℝ embedℚ d) →
      (deriv-error f x l h ≤ℝ embedℚ (ε k) *ℝ h)
      × ((0ℝ -ℝ (embedℚ (ε k) *ℝ h)) ≤ℝ deriv-error f x l h))

------------------------------------------------------------------------
-- The error of a constant map
--
-- 常值映射的误差

-- The residual of a constant map with zero slope is zero
-- The two subtractions collapse to `0ℝ +ℝ 0ℝ` once each factor is
-- replaced by its value.
--
-- 常值映射在零斜率下的残差为零
-- 两个因子各自换成其值后，两次减法收缩为 `0ℝ +ℝ 0ℝ`。
deriv-const-err : (c h : RealI) →
  ((c -ℝ c) -ℝ (0ℝ *ℝ h)) ≈ℝ 0ℝ
deriv-const-err c h =
  beginℝ
    (c -ℝ c) -ℝ (0ℝ *ℝ h)
  ≈ℝ⟨ +ℝ-cong (x-ℝx c) (≈-neg (*ℝ-zeroˡ h)) ⟩
    0ℝ +ℝ negℝ 0ℝ
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-0ℝ) ⟩
    0ℝ +ℝ 0ℝ
  ≈ℝ⟨ +ℝ-identityˡ 0ℝ ⟩
    0ℝ
  ∎ℝ

-- The upper side of the error bound
-- The error is zero and the tolerance is non-negative, so the comparison
-- holds once the error is replaced by zero.
--
-- 误差界的上侧
-- 误差为零、容差非负，故把误差换成零后比较即成立。
deriv-const-upper : (c h E : RealI) → 0ℝ <ℝ (E *ℝ h) →
  ((c -ℝ c) -ℝ (0ℝ *ℝ h)) ≤ℝ (E *ℝ h)
deriv-const-upper c h E 0<E*h =
  beginℝ≤ ((c -ℝ c) -ℝ (0ℝ *ℝ h))
    ≈ℝ⟨ deriv-const-err c h ⟩≤
      0ℝ
    ≤ℝ⟨ <⇒≤ℝ 0<E*h ⟩
      E *ℝ h
  ≤ℝ∎

-- The lower side of the error bound
-- The negative tolerance lies strictly below `0ℝ`, and the error is
-- `0ℝ`, so the comparison survives the replacement of the right end.
--
-- 误差界的下侧
-- 负容差严格低于 `0ℝ`，而误差就是 `0ℝ`，故把右端换成误差后比较仍成立。
deriv-const-lower : (c h E : RealI) → 0ℝ <ℝ (E *ℝ h) →
  (0ℝ -ℝ (E *ℝ h)) ≤ℝ ((c -ℝ c) -ℝ (0ℝ *ℝ h))
deriv-const-lower c h E 0<E*h =
  beginℝ≤ (0ℝ -ℝ (E *ℝ h))
    ≤ℝ⟨ <⇒≤ℝ (sub-pos-lt 0ℝ (E *ℝ h) 0<E*h) ⟩
      0ℝ
    ≈ℝ⟨ ≈ℝ-sym (deriv-const-err c h) ⟩≤
      ((c -ℝ c) -ℝ (0ℝ *ℝ h))
  ≤ℝ∎

------------------------------------------------------------------------
-- Constant maps have zero right derivative
--
-- 常值映射的右导数为零

-- Every constant map has right derivative `0ℝ` at every point, at every
-- level
-- The radius is the level's own `ε k`, the product `0ℝ *ℝ h` is zero,
-- and `E *ℝ h` is the tolerance of that level scaled by the increment.
--
-- 任何常值映射在任何点、任何层级都以 `0ℝ` 为右导数
-- 半径取该层级自身的 `ε k`，积 `0ℝ *ℝ h` 为零，`E *ℝ h` 则是该层级容差
-- 按增量缩放的结果。
deriv-const : (c x : RealI) → DerivAtʳ (λ _ → c) x 0ℝ
deriv-const c x k =
  let
    E : RealI
    E = embedℚ (ε k)

    0<E : 0ℝ <ℝ E
    0<E = 0<embedℚ (ε k) (0<ε k)
  in ε k , 0<ε k ,
     λ h 0<h _ →
       let
         0<E*h : 0ℝ <ℝ (E *ℝ h)
         0<E*h = pos*pos E h 0<E 0<h
       in deriv-const-upper c h E 0<E*h
          , deriv-const-lower c h E 0<E*h

------------------------------------------------------------------------
-- The identity map has right derivative one
--
-- 恒等映射的右导数为壹

-- The increment added to the base point cancels against it, so the
-- increment of the identity map is the increment itself.
--
-- 加在基点上的增量会与之相消，故恒等映射的增量就是增量本身。
add-sub-self : (x h : RealI) → (x +ℝ h) -ℝ x ≈ℝ h
add-sub-self x h =
  beginℝ
    (x +ℝ h) -ℝ x
  ≈ℝ⟨ +ℝ-cong (+ℝ-comm x h) ≈ℝ-refl ⟩
    (h +ℝ x) +ℝ negℝ x
  ≈ℝ⟨ +ℝ-assoc h x (negℝ x) ⟩
    h +ℝ (x +ℝ negℝ x)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (x-ℝx x) ⟩
    h +ℝ 0ℝ
  ≈ℝ⟨ +ℝ-identityʳ h ⟩
    h
  ∎ℝ

-- The slope term of the identity map is also the increment, so the
-- residual is `h - h`.
--
-- 恒等映射的斜率项同样是增量，故残差为 `h - h`。
deriv-id-err : (x h : RealI) → deriv-error (λ y → y) x 1ℝ h ≈ℝ 0ℝ
deriv-id-err x h =
  beginℝ
    deriv-error (λ y → y) x 1ℝ h
  ≈ℝ⟨ +ℝ-cong (add-sub-self x h) (≈-neg (*ℝ-identityˡ h)) ⟩
    h +ℝ negℝ h
  ≈ℝ⟨ x-ℝx h ⟩
    0ℝ
  ∎ℝ

-- Hence the identity map has right derivative `1ℝ` at every point, with
-- the same level-wise radius as a constant map.
--
-- 于是恒等映射在每点都以 `1ℝ` 为右导数，半径与常值映射逐层级相同。
deriv-id : (x : RealI) → DerivAtʳ (λ y → y) x 1ℝ
deriv-id x k =
  let
    E : RealI
    E = embedℚ (ε k)

    0<E : 0ℝ <ℝ E
    0<E = 0<embedℚ (ε k) (0<ε k)
  in ε k , 0<ε k ,
     λ h 0<h _ →
       let
         0<E*h : 0ℝ <ℝ (E *ℝ h)
         0<E*h = pos*pos E h 0<E 0<h
       in ≤ℝ-trans (≈⇒≤ℝ (deriv-id-err x h)) (<⇒≤ℝ 0<E*h)
          , ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (deriv-id-err x h))
              (<⇒≤ℝ (sub-pos-lt 0ℝ (E *ℝ h) 0<E*h))
