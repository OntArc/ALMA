------------------------------------------------------------------------
-- Arithmetic lemmas shared by the two logarithm derivatives
--
-- 两个对数导数证书共用的算术引理
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.LogArith where

open import Data.Nat using (ℕ; _⊔_)
open import Data.Nat.Properties as Nat using (m≤m⊔n; m≤n⊔m)
open import Data.Rational using (1ℚ; _≤_)

open import Real using (ε)
open import Real.Archimedean using (ε-≤-1)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-comm; +ℝ-assoc; +ℝ-identityˡ; +ℝ-identityʳ; +ℝ-inverseˡ; +ℝ-inverseʳ
  ; negℝ-negℝ)
open import Real.Interval.Derivative.Bounds using (lt-self-add)
open import Real.Interval.Derivative.Precision using (E0; E1)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.LimitLaws using (ε-mono)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-distribˡ-+; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using
  (*ℝ-nonNeg; *ℝ-≤-mono; +ℝ-cong; ≈-<-respʳ; negℝ-*ℝ)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (≤ℝ-+-mono; ≤ℝ-+-monoˡ)
open import Real.Interval.OrderLaws using (<-neg; <-+mono; ≈-<-resp)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; beginℝ<_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _<ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)

------------------------------------------------------------------------
-- Arithmetic near a positive point
--
-- 正点附近的算术

-- A positive point plus a nonnegative increment stays positive.
--
-- 正点加上非负增量仍为正。
pos-add : (y x : RealI) (0<y : 0ℝ <ℝ y) (0≤x : 0ℝ ≤ℝ x) → 0ℝ <ℝ (y +ℝ x)
pos-add y x 0<y 0≤x =
  beginℝ< 0ℝ
    <ℝ⟨ 0<y ⟩≤
      y
    ≈ℝ⟨ ≈ℝ-sym (+ℝ-identityʳ y) ⟩≤
      y +ℝ 0ℝ
    ≤ℝ⟨ ≤ℝ-+-monoˡ {x = 0ℝ} {y = x} {z = y} 0≤x ⟩
      y +ℝ x
    ≤ℝ∎

-- A strictly smaller point leaves a positive gap.
--
-- 较小的点留下正的差距。
sub-pos : (x y : RealI) → x <ℝ y → 0ℝ <ℝ (y -ℝ x)
sub-pos x y x<y =
  ≈-<-respʳ (+ℝ-comm (negℝ x) y)
    (≈-<-resp (+ℝ-inverseˡ y)
      (<-+mono (negℝ y) (negℝ x) y (<-neg x y x<y)))

-- The sum of two positive points is positive.
--
-- 两个正点之和为正。
pos-sum : (a b : RealI) → 0ℝ <ℝ a → 0ℝ <ℝ b → 0ℝ <ℝ (a +ℝ b)
pos-sum a b 0<a 0<b = <-trans 0<a (lt-self-add a b 0<b)

-- A point plus the gap up to a larger one returns the larger one.
--
-- 点加上到更大点的差距，回到更大的点。
gap-add : (a c : RealI) → a +ℝ (c -ℝ a) ≈ℝ c
gap-add a c =
  beginℝ
    a +ℝ (c -ℝ a)         ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-comm c (negℝ a)) ⟩
    a +ℝ (negℝ a +ℝ c)    ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc a (negℝ a) c) ⟩
    (a +ℝ negℝ a) +ℝ c    ≈ℝ⟨ +ℝ-cong (+ℝ-inverseʳ a) ≈ℝ-refl ⟩
    0ℝ +ℝ c               ≈ℝ⟨ +ℝ-identityˡ c ⟩
    c                     ∎ℝ

-- The gap from a point up to one closes at one.
--
-- 点到一的差距把它补成一。
gap-close : (y : RealI) → y +ℝ (1ℝ -ℝ y) ≈ℝ 1ℝ
gap-close y =
  beginℝ
    y +ℝ (1ℝ -ℝ y)         ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-comm 1ℝ (negℝ y)) ⟩
    y +ℝ (negℝ y +ℝ 1ℝ)    ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc y (negℝ y) 1ℝ) ⟩
    (y +ℝ negℝ y) +ℝ 1ℝ    ≈ℝ⟨ +ℝ-cong (+ℝ-inverseʳ y) ≈ℝ-refl ⟩
    0ℝ +ℝ 1ℝ              ≈ℝ⟨ +ℝ-identityˡ 1ℝ ⟩
    1ℝ                    ∎ℝ

-- Two negated ends swap under negation.
--
-- 两个取负的端点互换。
neg-diff : (x y : RealI) → negℝ x +ℝ negℝ (negℝ y) ≈ℝ (y -ℝ x)
neg-diff x y =
  beginℝ
    negℝ x +ℝ negℝ (negℝ y)  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-negℝ y) ⟩
    negℝ x +ℝ y              ≈ℝ⟨ +ℝ-comm (negℝ x) y ⟩
    y +ℝ negℝ x              ∎ℝ

-- A difference distributes over a right factor.
--
-- 差在右因子上分配。
diff-mul : (u v z : RealI) → (u -ℝ v) *ℝ z ≈ℝ (u *ℝ z -ℝ v *ℝ z)
diff-mul u v z =
  beginℝ
    (u -ℝ v) *ℝ z              ≈ℝ⟨ *ℝ-distribʳ-+ z u (negℝ v) ⟩
    u *ℝ z +ℝ negℝ v *ℝ z      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (negℝ-*ℝ v z)) ⟩
    u *ℝ z +ℝ negℝ (v *ℝ z)    ∎ℝ

-- One plus a point, minus one, returns the point.
--
-- 一加点再去一，回到该点。
one-add-cancel : (x : RealI) → (1ℝ +ℝ x) -ℝ 1ℝ ≈ℝ x
one-add-cancel x =
  beginℝ
    (1ℝ +ℝ x) -ℝ 1ℝ        ≈ℝ⟨ +ℝ-cong (+ℝ-comm 1ℝ x) ≈ℝ-refl ⟩
    (x +ℝ 1ℝ) -ℝ 1ℝ        ≈ℝ⟨ +ℝ-assoc x 1ℝ (negℝ 1ℝ) ⟩
    x +ℝ (1ℝ +ℝ negℝ 1ℝ)   ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-inverseʳ 1ℝ) ⟩
    x +ℝ 0ℝ                ≈ℝ⟨ +ℝ-identityʳ x ⟩
    x                      ∎ℝ

------------------------------------------------------------------------
-- Arithmetic of the estimate
--
-- 估计的算术

-- Negation is subtraction from zero.
--
-- 取负即从零相减。
neg-is-zero-sub : (x : RealI) → negℝ x ≈ℝ (0ℝ -ℝ x)
neg-is-zero-sub x = ≈ℝ-sym (+ℝ-identityˡ (negℝ x))

-- The square of a product nests into the product of the two squares.
--
-- 乘积的平方嵌套为两个平方的乘积。
nest-mul : (h c : RealI) →
  (h *ℝ c) *ℝ (h *ℝ c) ≈ℝ h *ℝ (h *ℝ (c *ℝ c))
nest-mul h c =
  beginℝ
    (h *ℝ c) *ℝ (h *ℝ c)     ≈ℝ⟨ *ℝ-assoc h c (h *ℝ c) ⟩
    h *ℝ (c *ℝ (h *ℝ c))     ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm c (h *ℝ c)) ⟩
    h *ℝ ((h *ℝ c) *ℝ c)     ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-assoc h c c) ⟩
    h *ℝ (h *ℝ (c *ℝ c))     ∎ℝ

-- An increment below the squared level's tolerance keeps the squared
-- reciprocal inside the next precision.
--
-- 增量低于平方层级容差时，倒数平方留在下一级精度内。
square-gate : (k : ℕ) (h c : RealI) (j : ℕ)
  (0≤c : 0ℝ ≤ℝ c)
  (h≤ : h ≤ℝ embedℚ (ε j))
  (capA : (c *ℝ c) *ℝ embedℚ (ε j) ≤ℝ E1 k) →
  h *ℝ (c *ℝ c) ≤ℝ E1 k
square-gate k h c j 0≤c h≤ capA =
  beginℝ≤
    h *ℝ (c *ℝ c)
      ≤ℝ⟨ *ℝ-≤-mono h (embedℚ (ε j)) (c *ℝ c) h≤
            (*ℝ-nonNeg c c 0≤c 0≤c) ⟩
    embedℚ (ε j) *ℝ (c *ℝ c)
      ≈ℝ⟨ *ℝ-comm (embedℚ (ε j)) (c *ℝ c) ⟩≤
    (c *ℝ c) *ℝ embedℚ (ε j)
      ≤ℝ⟨ capA ⟩
    E1 k
  ≤ℝ∎

-- An increment below the leading level's tolerance keeps the relative
-- increment below one.
--
-- 增量低于首要层级容差时，相对增量在一之下。
u-le-one : (y h : RealI) (j : ℕ) (0<y : 0ℝ <ℝ y) (0≤c : 0ℝ ≤ℝ recipℝ y 0<y)
  (h≤ : h ≤ℝ embedℚ (ε j))
  (capB : recipℝ y 0<y *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε 0)) →
  h *ℝ recipℝ y 0<y ≤ℝ 1ℝ
u-le-one y h j 0<y 0≤c h≤ capB =
  beginℝ≤
    h *ℝ recipℝ y 0<y
      ≤ℝ⟨ *ℝ-≤-mono h (embedℚ (ε j)) (recipℝ y 0<y) h≤ 0≤c ⟩
    embedℚ (ε j) *ℝ recipℝ y 0<y
      ≈ℝ⟨ *ℝ-comm (embedℚ (ε j)) (recipℝ y 0<y) ⟩≤
    recipℝ y 0<y *ℝ embedℚ (ε j)
      ≤ℝ⟨ capB ⟩
    embedℚ (ε 0)
      ≤ℝ⟨ embedℚ-≤ (ε 0) 1ℚ (ε-≤-1 0) ⟩
    1ℝ
  ≤ℝ∎

-- The squared relative increment stays inside the next precision at the
-- increment once the square is gated.
--
-- 平方被闸住后，相对增量平方留在增量处的下一级精度内。
rel-square : (k : ℕ) (h u c : RealI) (u≈ : u ≈ℝ (h *ℝ c))
  (0≤h : 0ℝ ≤ℝ h) (sqgate : h *ℝ (c *ℝ c) ≤ℝ E1 k) →
  u *ℝ u ≤ℝ h *ℝ E1 k
rel-square k h u c u≈ 0≤h sqgate =
  beginℝ≤
    u *ℝ u
      ≈ℝ⟨ *ℝ-cong u≈ u≈ ⟩≤
    (h *ℝ c) *ℝ (h *ℝ c)
      ≈ℝ⟨ nest-mul h c ⟩≤
    h *ℝ (h *ℝ (c *ℝ c))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-comm (c *ℝ c) h)) ⟩≤
    h *ℝ ((c *ℝ c) *ℝ h)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc h (c *ℝ c) h) ⟩≤
    (h *ℝ (c *ℝ c)) *ℝ h
      ≤ℝ⟨ *ℝ-≤-mono (h *ℝ (c *ℝ c)) (E1 k) h sqgate 0≤h ⟩
    E1 k *ℝ h
      ≈ℝ⟨ *ℝ-comm (E1 k) h ⟩≤
    h *ℝ E1 k
  ≤ℝ∎

------------------------------------------------------------------------
-- Precision monotonicity in the level
--
-- 精度关于层级的单调性

-- The left branch of a maximum sits below it.
--
-- 最大值左分支在其下。
ε-maxˡ : (a b : ℕ) → ε (a ⊔ b) ≤ ε a
ε-maxˡ a b = ε-mono (Nat.m≤m⊔n a b)

-- The right branch of a maximum sits below it.
--
-- 最大值右分支在其下。
ε-maxʳ : (a b : ℕ) → ε (a ⊔ b) ≤ ε b
ε-maxʳ a b = ε-mono (Nat.m≤n⊔m a b)
