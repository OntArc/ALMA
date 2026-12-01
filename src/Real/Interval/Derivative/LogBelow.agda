------------------------------------------------------------------------
-- The derivative of the logarithm below one
--
-- 一时之下对数的导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.LogBelow where

open import Data.Nat using (ℕ; suc; zero; _+_; _*_; _⊔_)
open import Data.Nat.Properties as Nat using (m≤m⊔n; m≤n⊔m)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _*_)
import Data.Rational.Properties as ℚP

open import Real using (ε; 0<ε)
open import Real.Archimedean using (ε-≤-1; ε-archimedean)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-comm; +ℝ-assoc; +ℝ-identityˡ; +ℝ-identityʳ; +ℝ-inverseˡ; +ℝ-inverseʳ; negℝ-negℝ)
open import Real.Interval.DensityArch using (dense)
open import Real.Interval.Derivative.Bounds using (lt-self-add; rat-above; scale-cap)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Log using (squeeze-upper; squeeze-lower)
open import Real.Interval.Derivative.Precision using (E0; E1; halve-two; k1)
open import Real.Interval.Elementary.LogNear using (one-plus-real; one-plus-real-pos)
open import Real.Interval.Elementary.LogShift using (log-shift-diff; one-plus-lt)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ; embedℚ-*)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Infimum using (≤ℝ-neg)
open import Real.Interval.LimitLaws using (ε-mono)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-cong)
open import Real.Interval.Log.Recip using (log-inv)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-identityʳ; *ℝ-distribˡ-+; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using
  (*ℝ-nonNeg; *ℝ-≤-mono; +ℝ-cong; ≈-<-respʳ; ≈-neg; negℝ-*ℝ; pos*pos)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-resp-≈; ≤ℝ-refl; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; <-≤ℝ-trans; ≤ℝ-<trans; ≈⇒≤ℝ; <⇒≤ℝ)
open import Real.Interval.OrderLaws using (<-neg; <-+mono; ≈-<-resp)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using
  (recipℝ-pos; recipℝ-invol; recipℝ-cong; recipℝ-1)
open import Real.Interval.RecipOrder using (recipℝ-strict-antitone-of; inv-right)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤; embedℚ-reflect)

------------------------------------------------------------------------
-- Arithmetic near a positive point
--
-- 正点附近的算术

-- A positive point plus a nonnegative increment stays positive.
--
-- 正点加上非负增量仍为正。
pos-add : (y x : RealI) (0<y : 0ℝ <ℝ y) (0≤x : 0ℝ ≤ℝ x) → 0ℝ <ℝ (y +ℝ x)
pos-add y x 0<y 0≤x =
  <-≤ℝ-trans 0<y
    (≤ℝ-trans (≈⇒≤ℝ (≈ℝ-sym (+ℝ-identityʳ y)))
      (≤ℝ-+-monoˡ {x = 0ℝ} {y = x} {z = y} 0≤x))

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
-- The two sides of the estimate
--
-- 估计的上下两侧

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

-- An increment below the gap up to one keeps the shifted point below
-- one.
--
-- 低于到一之差距的增量使平移后的点仍在一之下。
shift-below-one : (y h : RealI) (y<1 : y <ℝ 1ℝ)
  (h<gap : h <ℝ (1ℝ -ℝ y)) →
  y +ℝ h <ℝ 1ℝ
shift-below-one y h y<1 h<gap =
  ≈-<-respʳ (≈ℝ-trans (+ℝ-comm (1ℝ -ℝ y) y) (gap-close y))
    (≈-<-resp (+ℝ-comm h y) (<-+mono h (1ℝ -ℝ y) y h<gap))

-- The reciprocal of the shifted point exceeds one.
--
-- 平移后的点的倒数超过一。
one-lt-moved : (y h : RealI) (0<y : 0ℝ <ℝ y) (p : 0ℝ <ℝ (y +ℝ h))
  (yh<1 : y +ℝ h <ℝ 1ℝ) →
  1ℝ <ℝ recipℝ (y +ℝ h) p
one-lt-moved y h 0<y p yh<1 =
  ≈-<-resp (recipℝ-1)
    (recipℝ-strict-antitone-of (y +ℝ h) 1ℝ p 0ℝ<ℝ1ℝ yh<1)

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

-- Twice the squared relative increment is charged to this precision at
-- the increment.
--
-- 相对增量平方的两倍按增量记入本精度。
sq-cost : (k : ℕ) (h u : RealI) (0≤h : 0ℝ ≤ℝ h)
  (uu≤ : u *ℝ u ≤ℝ h *ℝ E1 k) →
  (u *ℝ u) +ℝ (u *ℝ u) ≤ℝ E0 k *ℝ h
sq-cost k h u 0≤h uu≤ =
  beginℝ≤
    (u *ℝ u) +ℝ (u *ℝ u)
      ≤ℝ⟨ ≤ℝ-+-mono {x = u *ℝ u} {y = h *ℝ E1 k} {z = u *ℝ u} uu≤ ⟩
    (h *ℝ E1 k) +ℝ (u *ℝ u)
      ≤ℝ⟨ ≤ℝ-+-monoˡ {x = u *ℝ u} {y = h *ℝ E1 k} {z = h *ℝ E1 k} uu≤ ⟩
    (h *ℝ E1 k) +ℝ (h *ℝ E1 k)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribˡ-+ h (E1 k) (E1 k)) ⟩≤
    h *ℝ (E1 k +ℝ E1 k)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (halve-two k) ⟩≤
    h *ℝ E0 k
      ≈ℝ⟨ *ℝ-comm h (E0 k) ⟩≤
    E0 k *ℝ h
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

------------------------------------------------------------------------
-- The point and its reciprocal
--
-- 点与其倒数

module _ (y : RealI) (0<y : 0ℝ <ℝ y) (y<1 : y <ℝ 1ℝ) where

  -- The shifted point is positive.
  --
  -- 平移后的点为正。
  shift-pos : (x : RealI) (0≤x : 0ℝ ≤ℝ x) → 0ℝ <ℝ (y +ℝ x)
  shift-pos x 0≤x = pos-add y x 0<y 0≤x

  -- The gap between the two reciprocals, measured against the moved one,
  -- is the relative increment.
  --
  -- 两个倒数之差对移动后的倒数取比，等于相对增量。
  rel-gap :
    (h : RealI) (0<h : 0ℝ <ℝ h) (p : 0ℝ <ℝ (y +ℝ h)) →
    (recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p)
      *ℝ recipℝ (recipℝ (y +ℝ h) p) (recipℝ-pos (y +ℝ h) p)
      ≈ℝ h *ℝ recipℝ y 0<y
  rel-gap h 0<h p =
    beginℝ
      (recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p)
        *ℝ recipℝ (recipℝ (y +ℝ h) p) (recipℝ-pos (y +ℝ h) p)
        ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (recipℝ-invol (y +ℝ h) p) ⟩
      (recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p) *ℝ (y +ℝ h)
        ≈ℝ⟨ diff-mul (recipℝ y 0<y) (recipℝ (y +ℝ h) p) (y +ℝ h) ⟩
      recipℝ y 0<y *ℝ (y +ℝ h) -ℝ recipℝ (y +ℝ h) p *ℝ (y +ℝ h)
        ≈ℝ⟨ +ℝ-cong (*ℝ-distribˡ-+ (recipℝ y 0<y) y h)
                    (≈-neg (inv-right (y +ℝ h) p)) ⟩
      (recipℝ y 0<y *ℝ y +ℝ recipℝ y 0<y *ℝ h) -ℝ 1ℝ
        ≈ℝ⟨ +ℝ-cong (+ℝ-cong (inv-right y 0<y) ≈ℝ-refl) ≈ℝ-refl ⟩
      (1ℝ +ℝ recipℝ y 0<y *ℝ h) -ℝ 1ℝ
        ≈ℝ⟨ one-add-cancel (recipℝ y 0<y *ℝ h) ⟩
      recipℝ y 0<y *ℝ h
        ≈ℝ⟨ *ℝ-comm (recipℝ y 0<y) h ⟩
      h *ℝ recipℝ y 0<y
        ∎ℝ

  -- The moved point lies to the left of the starting point.
  --
  -- 移动后的点位于起点左侧。
  move-below : (h : RealI) (0<h : 0ℝ <ℝ h) (p : 0ℝ <ℝ (y +ℝ h)) →
    recipℝ (y +ℝ h) p <ℝ recipℝ y 0<y
  move-below h 0<h p =
    recipℝ-strict-antitone-of y (y +ℝ h) 0<y p (lt-self-add y h 0<h)

  -- The gap between the two reciprocals is positive.
  --
  -- 两个倒数之差为正。
  gap-pos : (h : RealI) (0<h : 0ℝ <ℝ h) (p : 0ℝ <ℝ (y +ℝ h)) →
    0ℝ <ℝ (recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p)
  gap-pos h 0<h p =
    sub-pos (recipℝ (y +ℝ h) p) (recipℝ y 0<y) (move-below h 0<h p)

  -- The moved point plus the gap stays positive.
  --
  -- 移动后的点加上差距仍为正。
  move-pos : (h : RealI) (0<h : 0ℝ <ℝ h) (p : 0ℝ <ℝ (y +ℝ h)) →
    0ℝ <ℝ (recipℝ (y +ℝ h) p +ℝ (recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p))
  move-pos h 0<h p =
    pos-sum (recipℝ (y +ℝ h) p) (recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p)
      (recipℝ-pos (y +ℝ h) p) (gap-pos h 0<h p)

  -- One plus the relative increment is positive.
  --
  -- 一加相对增量为正。
  advance-pos : (h : RealI) (0<h : 0ℝ <ℝ h) (p : 0ℝ <ℝ (y +ℝ h)) →
    0ℝ <ℝ (1ℝ +ℝ ((recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p)
      *ℝ recipℝ (recipℝ (y +ℝ h) p) (recipℝ-pos (y +ℝ h) p)))
  advance-pos h 0<h p =
    <-trans 0ℝ<ℝ1ℝ
      (one-plus-lt ((recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p)
        *ℝ recipℝ (recipℝ (y +ℝ h) p) (recipℝ-pos (y +ℝ h) p))
        (pos*pos (recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p)
          (recipℝ (recipℝ (y +ℝ h) p) (recipℝ-pos (y +ℝ h) p))
          (gap-pos h 0<h p)
          (recipℝ-pos (recipℝ (y +ℝ h) p) (recipℝ-pos (y +ℝ h) p))))

  -- The increment of the logarithm is the logarithm of one plus the
  -- relative increment.
  --
  -- 对数的增量等于一加相对增量之商的对数。
  log-inc :
    (h u : RealI) (0<h : 0ℝ <ℝ h) (p : 0ℝ <ℝ (y +ℝ h))
    (1<a : 1ℝ <ℝ recipℝ (y +ℝ h) p)
    (0≤u : 0ℝ ≤ℝ u)
    (u≈ : u ≈ℝ (h *ℝ recipℝ y 0<y))
    (q : 0ℝ <ℝ one-plus-real u) →
    (logℝ-total (y +ℝ h) p -ℝ logℝ-total y 0<y) -ℝ u
      ≈ℝ logℝ-total (one-plus-real u) q -ℝ u
  log-inc h u 0<h p 1<a 0≤u u≈ q =
    beginℝ
      (logℝ-total (y +ℝ h) p -ℝ logℝ-total y 0<y) -ℝ u
        ≈ℝ⟨ +ℝ-cong
              (+ℝ-cong (≈ℝ-sym (log-inv (y +ℝ h) p))
                       (≈-neg (≈ℝ-sym (log-inv y 0<y))))
              ≈ℝ-refl ⟩
      (negℝ (logℝ-total (recipℝ (y +ℝ h) p) (recipℝ-pos (y +ℝ h) p))
        +ℝ negℝ (negℝ (logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y)))) -ℝ u
        ≈ℝ⟨ +ℝ-cong
              (neg-diff (logℝ-total (recipℝ (y +ℝ h) p) (recipℝ-pos (y +ℝ h) p))
                        (logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y)))
              ≈ℝ-refl ⟩
      (logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y)
        -ℝ logℝ-total (recipℝ (y +ℝ h) p) (recipℝ-pos (y +ℝ h) p)) -ℝ u
        ≈ℝ⟨ +ℝ-cong
              (+ℝ-cong
                (≈ℝ-sym
                  (log-total-cong
                    (recipℝ (y +ℝ h) p +ℝ (recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p))
                    (recipℝ y 0<y)
                    (move-pos h 0<h p)
                    (recipℝ-pos y 0<y)
                    (gap-add (recipℝ (y +ℝ h) p) (recipℝ y 0<y))))
                ≈ℝ-refl)
              ≈ℝ-refl ⟩
      (logℝ-total
        (recipℝ (y +ℝ h) p +ℝ (recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p))
        (move-pos h 0<h p)
        -ℝ logℝ-total (recipℝ (y +ℝ h) p) (recipℝ-pos (y +ℝ h) p)) -ℝ u
        ≈ℝ⟨ +ℝ-cong
              (log-shift-diff (recipℝ (y +ℝ h) p)
                              (recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p)
                              (recipℝ-pos (y +ℝ h) p)
                              1<a
                              (gap-pos h 0<h p)
                              (move-pos h 0<h p)
                              (advance-pos h 0<h p))
              ≈ℝ-refl ⟩
      (logℝ-total
        (1ℝ +ℝ ((recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p)
          *ℝ recipℝ (recipℝ (y +ℝ h) p) (recipℝ-pos (y +ℝ h) p)))
        (advance-pos h 0<h p)
        -ℝ u)
        ≈ℝ⟨ +ℝ-cong
              (log-total-cong
                (1ℝ +ℝ ((recipℝ y 0<y -ℝ recipℝ (y +ℝ h) p)
                  *ℝ recipℝ (recipℝ (y +ℝ h) p) (recipℝ-pos (y +ℝ h) p)))
                (one-plus-real u)
                (advance-pos h 0<h p)
                q
                (+ℝ-cong ≈ℝ-refl (≈ℝ-trans (rel-gap h 0<h p) (≈ℝ-sym u≈))))
              ≈ℝ-refl ⟩
      (logℝ-total (one-plus-real u) q -ℝ u)
        ∎ℝ

  -- A rational strictly above the reciprocal.
  --
  -- 倒数之上严格更大的有理数。
  ceil-of : ℚ
  ceil-of = proj₁ (rat-above (recipℝ y 0<y))

  above-ceil : recipℝ y 0<y <ℝ embedℚ ceil-of
  above-ceil = proj₂ (rat-above (recipℝ y 0<y))

  pos-ceil : 0ℚ < ceil-of
  pos-ceil =
    embedℚ-reflect 0ℚ ceil-of (<-trans (recipℝ-pos y 0<y) above-ceil)

  -- A rational strictly above the square of the reciprocal.
  --
  -- 倒数平方之上严格更大的有理数。
  sq-ceil : ℚ
  sq-ceil = proj₁ (rat-above (recipℝ y 0<y *ℝ recipℝ y 0<y))

  sq-above : recipℝ y 0<y *ℝ recipℝ y 0<y <ℝ embedℚ sq-ceil
  sq-above = proj₂ (rat-above (recipℝ y 0<y *ℝ recipℝ y 0<y))

  pos-sq-ceil : 0ℚ < sq-ceil
  pos-sq-ceil =
    embedℚ-reflect 0ℚ sq-ceil
      (<-trans (pos*pos (recipℝ y 0<y) (recipℝ y 0<y)
                  (recipℝ-pos y 0<y) (recipℝ-pos y 0<y))
        sq-above)

  -- The level at which the squared reciprocal is absorbed at the next
  -- precision.
  --
  -- 倒数平方在下一级精度处被吸收的层级。
  sq-level : (k : ℕ) → ℕ
  sq-level k =
    proj₁ (scale-cap (recipℝ y 0<y *ℝ recipℝ y 0<y) (k1 k) sq-ceil
      pos-sq-ceil (<⇒≤ℝ sq-above))

  sq-cap : (k : ℕ) →
    (recipℝ y 0<y *ℝ recipℝ y 0<y) *ℝ embedℚ (ε (sq-level k)) ≤ℝ E1 k
  sq-cap k =
    proj₂ (scale-cap (recipℝ y 0<y *ℝ recipℝ y 0<y) (k1 k) sq-ceil
      pos-sq-ceil (<⇒≤ℝ sq-above))

  -- The level at which the reciprocal itself is absorbed by the leading
  -- precision.
  --
  -- 倒数本身被首要精度吸收的层级。
  one-level : ℕ
  one-level =
    proj₁ (scale-cap (recipℝ y 0<y) 0 ceil-of pos-ceil (<⇒≤ℝ above-ceil))

  one-cap : recipℝ y 0<y *ℝ embedℚ (ε one-level) ≤ℝ embedℚ (ε 0)
  one-cap =
    proj₂ (scale-cap (recipℝ y 0<y) 0 ceil-of pos-ceil (<⇒≤ℝ above-ceil))

  -- A rational gap below the distance from the point up to one.
  --
  -- 点与一之间距离之下的有理差距。
  gap-level : ℚ
  gap-level = proj₁ (dense (sub-pos y 1ℝ y<1))

  pos-gap-level : 0ℚ < gap-level
  pos-gap-level = embedℚ-reflect 0ℚ gap-level (proj₁ (proj₂ (dense (sub-pos y 1ℝ y<1))))

  below-gap-level : embedℚ gap-level <ℝ (1ℝ -ℝ y)
  below-gap-level = proj₂ (proj₂ (dense (sub-pos y 1ℝ y<1)))

  -- The level at which the gap up to one is cleared.
  --
  -- 到一之差距被跨过的层级。
  gap-eps-level : ℕ
  gap-eps-level = proj₁ (ε-archimedean gap-level pos-gap-level)

  gap-eps-below : ε gap-eps-level < gap-level
  gap-eps-below = proj₂ (ε-archimedean gap-level pos-gap-level)

  -- The stacked level of the three constraints.
  --
  -- 三个约束叠加后的层级。
  level : (k : ℕ) → ℕ
  level k = (one-level ⊔ sq-level k) ⊔ gap-eps-level

  -- The radius at one rung, below all three thresholds.
  --
  -- 一档处的半径，低于三个阈值。
  below-radius : (k : ℕ) → ℚ
  below-radius k = ε (level k)

  below-radius-pos : (k : ℕ) → 0ℚ < below-radius k
  below-radius-pos k = 0<ε (level k)

  -- The radius is below the leading level.
  --
  -- 半径低于首要层级。
  below-radius-le-one : (k : ℕ) → below-radius k ≤ ε one-level
  below-radius-le-one k =
    ℚP.≤-trans (ε-maxˡ (one-level ⊔ sq-level k) gap-eps-level)
      (ε-maxˡ one-level (sq-level k))

  -- The radius is below the squared level.
  --
  -- 半径低于平方层级。
  below-radius-le-sq : (k : ℕ) → below-radius k ≤ ε (sq-level k)
  below-radius-le-sq k =
    ℚP.≤-trans (ε-maxˡ (one-level ⊔ sq-level k) gap-eps-level)
      (ε-maxʳ one-level (sq-level k))

  -- The radius is below the level of the gap.
  --
  -- 半径低于差距的层级。
  below-radius-le-gap : (k : ℕ) → below-radius k ≤ ε gap-eps-level
  below-radius-le-gap k = ε-maxʳ (one-level ⊔ sq-level k) gap-eps-level

  -- The radius stays inside the gap up to one.
  --
  -- 半径留在到一之差距以内。
  below-radius-lt-gap : (k : ℕ) → embedℚ (below-radius k) <ℝ (1ℝ -ℝ y)
  below-radius-lt-gap k =
    ≤ℝ-<trans (embedℚ-≤ (below-radius k) (ε gap-eps-level) (below-radius-le-gap k))
      (≤ℝ-<trans (embedℚ-≤ (ε gap-eps-level) gap-level (ℚP.<⇒≤ gap-eps-below))
        below-gap-level)

  -- An increment below the radius is below the squared level's tolerance.
  --
  -- 低于半径的增量低于平方层级的容差。
  h-le-sq : (h : RealI) (k : ℕ)
    (h<d : h <ℝ embedℚ (below-radius k)) →
    h ≤ℝ embedℚ (ε (sq-level k))
  h-le-sq h k h<d =
    <⇒≤ℝ (<-≤ℝ-trans h<d
      (embedℚ-≤ (below-radius k) (ε (sq-level k)) (below-radius-le-sq k)))

  -- An increment below the radius is below the leading level's tolerance.
  --
  -- 低于半径的增量低于首要层级的容差。
  h-le-one : (h : RealI) (k : ℕ)
    (h<d : h <ℝ embedℚ (below-radius k)) →
    h ≤ℝ embedℚ (ε one-level)
  h-le-one h k h<d =
    <⇒≤ℝ (<-≤ℝ-trans h<d
      (embedℚ-≤ (below-radius k) (ε one-level) (below-radius-le-one k)))

  -- An increment below the radius lies inside the gap up to one.
  --
  -- 低于半径的增量落在到一之差距以内。
  h-lt-gap : (h : RealI) (k : ℕ)
    (h<d : h <ℝ embedℚ (below-radius k)) →
    h <ℝ (1ℝ -ℝ y)
  h-lt-gap h k h<d = <-trans h<d (below-radius-lt-gap k)

  -- The shifted point stays below one.
  --
  -- 平移后的点仍在一之下。
  shift-at-below : (h : RealI) (k : ℕ)
    (h<d : h <ℝ embedℚ (below-radius k)) →
    y +ℝ h <ℝ 1ℝ
  shift-at-below h k h<d = shift-below-one y h y<1 (h-lt-gap h k h<d)

  -- The reciprocal of the shifted point exceeds one.
  --
  -- 平移后的点的倒数超过一。
  move-above-one : (h : RealI) (k : ℕ) (0≤h : 0ℝ ≤ℝ h)
    (h<d : h <ℝ embedℚ (below-radius k)) →
    1ℝ <ℝ recipℝ (y +ℝ h) (shift-pos h 0≤h)
  move-above-one h k 0≤h h<d =
    one-lt-moved y h 0<y (shift-pos h 0≤h) (shift-at-below h k h<d)

  -- The slope times the increment is nonnegative.
  --
  -- 斜率与增量之积为非负。
  u-nonNeg : (h : RealI) (0<h : 0ℝ <ℝ h) →
    0ℝ ≤ℝ (recipℝ y 0<y *ℝ h)
  u-nonNeg h 0<h =
    *ℝ-nonNeg (recipℝ y 0<y) h (<⇒≤ℝ (recipℝ-pos y 0<y)) (<⇒≤ℝ 0<h)

  -- The relative increment is below one.
  --
  -- 相对增量在一之下。
  u-cap : (h : RealI) (k : ℕ)
    (h<d : h <ℝ embedℚ (below-radius k)) →
    h *ℝ recipℝ y 0<y ≤ℝ 1ℝ
  u-cap h k h<d =
    u-le-one y h one-level 0<y (<⇒≤ℝ (recipℝ-pos y 0<y))
      (h-le-one h k h<d) one-cap

  -- The squared relative increment is charged to the next precision at
  -- the increment.
  --
  -- 相对增量的平方按增量记入下一级精度。
  sq-charge : (h : RealI) (k : ℕ) (0≤h : 0ℝ ≤ℝ h)
    (h<d : h <ℝ embedℚ (below-radius k)) →
    (h *ℝ recipℝ y 0<y) *ℝ (h *ℝ recipℝ y 0<y) ≤ℝ h *ℝ E1 k
  sq-charge h k 0≤h h<d =
    rel-square k h (h *ℝ recipℝ y 0<y) (recipℝ y 0<y) ≈ℝ-refl 0≤h
      (square-gate k h (recipℝ y 0<y) (sq-level k)
        (<⇒≤ℝ (recipℝ-pos y 0<y)) (h-le-sq h k h<d) (sq-cap k))

  -- Zero plus an increment carries the same logarithm as the increment
  -- itself, and arguing at zero leaves only its own logarithm.
  --
  -- 零加增量与增量本身承载同一个对数，而在零处论证只剩它自己的对数。
  residual-shift : (h : RealI) (0≤h : 0ℝ ≤ℝ h)
    (0≤0+h : 0ℝ ≤ℝ (0ℝ +ℝ h)) →
    ((logℝ-total (y +ℝ (0ℝ +ℝ h)) (shift-pos (0ℝ +ℝ h) 0≤0+h)
       -ℝ logℝ-total (y +ℝ 0ℝ) (shift-pos 0ℝ (≤ℝ-refl {0ℝ})))
      -ℝ (recipℝ y 0<y *ℝ h))
      ≈ℝ
    ((logℝ-total (y +ℝ h) (shift-pos h 0≤h) -ℝ logℝ-total y 0<y)
      -ℝ (recipℝ y 0<y *ℝ h))
  residual-shift h 0≤h 0≤0+h =
    +ℝ-cong
      (+ℝ-cong
        (log-total-cong (y +ℝ (0ℝ +ℝ h)) (y +ℝ h)
          (shift-pos (0ℝ +ℝ h) 0≤0+h) (shift-pos h 0≤h)
          (+ℝ-cong ≈ℝ-refl (+ℝ-identityˡ h)))
        (≈-neg
          (log-total-cong (y +ℝ 0ℝ) y
            (shift-pos 0ℝ (≤ℝ-refl {0ℝ})) 0<y (+ℝ-identityʳ y))))
      ≈ℝ-refl

  -- The upper side of the estimate.
  --
  -- 估计的上侧。
  upper : (k : ℕ) (h u : RealI) (0<h : 0ℝ <ℝ h) (0≤h : 0ℝ ≤ℝ h)
    (h<d : h <ℝ embedℚ (below-radius k))
    (0≤u : 0ℝ ≤ℝ u) (u≈ : u ≈ℝ (h *ℝ recipℝ y 0<y))
    (u≤1 : u ≤ℝ 1ℝ) →
    ((logℝ-total (y +ℝ h) (shift-pos h 0≤h) -ℝ logℝ-total y 0<y) -ℝ u)
    ≤ℝ E0 k *ℝ h
  upper k h u 0<h 0≤h h<d 0≤u u≈ u≤1 =
    beginℝ≤
      ((logℝ-total (y +ℝ h) (shift-pos h 0≤h) -ℝ logℝ-total y 0<y) -ℝ u)
        ≈ℝ⟨ log-inc h u 0<h (shift-pos h 0≤h)
                (move-above-one h k 0≤h h<d) 0≤u u≈
                (one-plus-real-pos u 0≤u) ⟩≤
      logℝ-total (one-plus-real u) (one-plus-real-pos u 0≤u) -ℝ u
        ≤ℝ⟨ squeeze-upper u 0≤u u≤1 ⟩
      0ℝ
        ≤ℝ⟨ *ℝ-nonNeg (E0 k) h
              (embed-nonNeg (ε k) (ℚP.<⇒≤ (0<ε k))) (<⇒≤ℝ 0<h) ⟩
      E0 k *ℝ h
    ≤ℝ∎

  -- The lower side of the estimate.
  --
  -- 估计的下侧。
  lower : (k : ℕ) (h u : RealI) (0<h : 0ℝ <ℝ h) (0≤h : 0ℝ ≤ℝ h)
    (h<d : h <ℝ embedℚ (below-radius k))
    (0≤u : 0ℝ ≤ℝ u) (u≈ : u ≈ℝ (h *ℝ recipℝ y 0<y))
    (u≤1 : u ≤ℝ 1ℝ) (uu≤ : u *ℝ u ≤ℝ h *ℝ E1 k) →
    (0ℝ -ℝ (E0 k *ℝ h))
    ≤ℝ
    ((logℝ-total (y +ℝ h) (shift-pos h 0≤h) -ℝ logℝ-total y 0<y) -ℝ u)
  lower k h u 0<h 0≤h h<d 0≤u u≈ u≤1 uu≤ =
    beginℝ≤
      0ℝ -ℝ (E0 k *ℝ h)
        ≈ℝ⟨ ≈ℝ-sym (neg-is-zero-sub (E0 k *ℝ h)) ⟩≤
      negℝ (E0 k *ℝ h)
        ≤ℝ⟨ ≤ℝ-neg (sq-cost k h u 0≤h uu≤) ⟩
      negℝ ((u *ℝ u) +ℝ (u *ℝ u))
        ≈ℝ⟨ neg-is-zero-sub ((u *ℝ u) +ℝ (u *ℝ u)) ⟩≤
      0ℝ -ℝ ((u *ℝ u) +ℝ (u *ℝ u))
        ≤ℝ⟨ squeeze-lower u 0≤u u≤1 ⟩
      logℝ-total (one-plus-real u) (one-plus-real-pos u 0≤u) -ℝ u
        ≈ℝ⟨ ≈ℝ-sym (log-inc h u 0<h (shift-pos h 0≤h)
                (move-above-one h k 0≤h h<d) 0≤u u≈
                (one-plus-real-pos u 0≤u)) ⟩≤
      ((logℝ-total (y +ℝ h) (shift-pos h 0≤h) -ℝ logℝ-total y 0<y) -ℝ u)
    ≤ℝ∎

  -- The upper side of the estimate at the concrete slope.
  --
  -- 具体斜率处估计的上侧。
  upper-at : (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h) (0≤h : 0ℝ ≤ℝ h)
    (h<d : h <ℝ embedℚ (below-radius k)) →
    ((logℝ-total (y +ℝ h) (shift-pos h 0≤h) -ℝ logℝ-total y 0<y)
      -ℝ (recipℝ y 0<y *ℝ h))
    ≤ℝ E0 k *ℝ h
  upper-at k h 0<h 0≤h h<d =
    upper k h (recipℝ y 0<y *ℝ h) 0<h 0≤h h<d
      (u-nonNeg h 0<h)
      (*ℝ-comm (recipℝ y 0<y) h)
      (≤ℝ-resp-≈ (≈ℝ-sym (*ℝ-comm (recipℝ y 0<y) h)) ≈ℝ-refl (u-cap h k h<d))

  -- The lower side of the estimate at the concrete slope.
  --
  -- 具体斜率处估计的下侧。
  lower-at : (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h) (0≤h : 0ℝ ≤ℝ h)
    (h<d : h <ℝ embedℚ (below-radius k)) →
    (0ℝ -ℝ (E0 k *ℝ h))
    ≤ℝ
    ((logℝ-total (y +ℝ h) (shift-pos h 0≤h) -ℝ logℝ-total y 0<y)
      -ℝ (recipℝ y 0<y *ℝ h))
  lower-at k h 0<h 0≤h h<d =
    lower k h (recipℝ y 0<y *ℝ h) 0<h 0≤h h<d
      (u-nonNeg h 0<h)
      (*ℝ-comm (recipℝ y 0<y) h)
      (≤ℝ-resp-≈ (≈ℝ-sym (*ℝ-comm (recipℝ y 0<y) h)) ≈ℝ-refl (u-cap h k h<d))
      (≤ℝ-resp-≈ (≈ℝ-sym (*ℝ-cong (*ℝ-comm (recipℝ y 0<y) h)
                     (*ℝ-comm (recipℝ y 0<y) h)))
        ≈ℝ-refl (sq-charge h k 0≤h h<d))

  -- The logarithm is differentiable at a positive point below one, with
  -- the reciprocal as its slope.
  --
  -- 对数在正数且小于一的点上可导，斜率为其倒数。
  log-deriv-below-one :
    DerivAtʳ-dom (λ x p → logℝ-total (y +ℝ x) (shift-pos x p))
      0ℝ (≤ℝ-refl {0ℝ}) (recipℝ y 0<y)
  log-deriv-below-one k =
    below-radius k
      , below-radius-pos k
      , (λ h 0<h h<d 0≤0+h →
          ≤ℝ-trans
            (≈⇒≤ℝ (residual-shift h (<⇒≤ℝ 0<h) 0≤0+h))
            (upper-at k h 0<h (<⇒≤ℝ 0<h) h<d)
          , ≤ℝ-trans
              (lower-at k h 0<h (<⇒≤ℝ 0<h) h<d)
              (≈⇒≤ℝ (≈ℝ-sym (residual-shift h (<⇒≤ℝ 0<h) 0≤0+h)))
          )
