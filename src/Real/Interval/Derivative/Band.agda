------------------------------------------------------------------------
-- Band algebra: negation, addition, scaling, and products
--
-- 带的代数：取负、加法、数乘与乘积
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Band where

open import Data.Product using (_×_; _,_; proj₁; proj₂)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; -ℝ-zeroˡ; +ℝ-identityˡ; +ℝ-identityʳ; +ℝ-inverseʳ
  ; negℝ-negℝ; sub-add-cancelℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-distribˡ-+; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using
  (+ℝ-cong; *ℝ-neg; *ℝ-≤-mono; *ℝ-nonNeg; ≈-neg; negℝ-*ℝ; ≈-<-respʳ)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLaws using (<-+mono)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-neg; ≤ℝ-refl; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-<trans; ≤ℝ-+-mono; ≤ℝ-+-monoˡ)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Bands
--
-- 带

-- A value together with a nonnegative radius it cannot exceed either
-- way, which is the one-sided form of a magnitude bound.
--
-- 一个值连同它两侧都越不过的非负半径，即幅界的一侧形式。
InBand : (u U : RealI) → Set
InBand u U = (u ≤ℝ U) × (0ℝ -ℝ U ≤ℝ u)

------------------------------------------------------------------------
-- Elementary shapes
--
-- 基本形状

-- A nonnegated sum is nonnegative.
--
-- 非负之和非负。
nonNeg-add : (a b : RealI) → 0ℝ ≤ℝ a → 0ℝ ≤ℝ b → 0ℝ ≤ℝ (a +ℝ b)
nonNeg-add a b 0≤a 0≤b =
  ≤ℝ-trans left step
  where
    left : 0ℝ ≤ℝ 0ℝ +ℝ b
    left = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (+ℝ-identityˡ b)) 0≤b

    step : 0ℝ +ℝ b ≤ℝ a +ℝ b
    step = ≤ℝ-+-mono {x = 0ℝ} {y = a} {z = b} 0≤a

-- Halving a nonnegated double stays nonnegative, so the value itself is
-- nonnegative: were it negative, adding it to itself keeps it negative.
--
-- 非负的二倍折半仍非负，故值本身非负：若它为负，把它与自身相加仍为负。
double-nonNeg : (w : RealI) → 0ℝ ≤ℝ (w +ℝ w) → 0ℝ ≤ℝ w
double-nonNeg w 0≤2w w<0 =
  0≤2w (≤ℝ-<trans (<⇒≤ℝ t3) w<0)
  where
    t1 : w +ℝ w <ℝ 0ℝ +ℝ w
    t1 = <-+mono w 0ℝ w w<0

    t2 : 0ℝ +ℝ w ≈ℝ w
    t2 = +ℝ-identityˡ w

    t3 : w +ℝ w <ℝ w
    t3 = ≈-<-respʳ t2 t1

-- Exchange of the middle pair of a four-term sum.
--
-- 四项之和里交换中间两项。
swap-mid : (a b c d : RealI) →
  (a +ℝ b) +ℝ (c +ℝ d) ≈ℝ (a +ℝ c) +ℝ (b +ℝ d)
swap-mid a b c d =
  let
    s1 : (a +ℝ b) +ℝ (c +ℝ d) ≈ℝ a +ℝ (b +ℝ (c +ℝ d))
    s1 = +ℝ-assoc a b (c +ℝ d)

    s2 : a +ℝ (b +ℝ (c +ℝ d)) ≈ℝ a +ℝ ((b +ℝ c) +ℝ d)
    s2 = +ℝ-cong ≈ℝ-refl (≈ℝ-sym (+ℝ-assoc b c d))

    s3 : a +ℝ ((b +ℝ c) +ℝ d) ≈ℝ a +ℝ ((c +ℝ b) +ℝ d)
    s3 = +ℝ-cong ≈ℝ-refl (+ℝ-cong (+ℝ-comm b c) ≈ℝ-refl)

    s4 : a +ℝ ((c +ℝ b) +ℝ d) ≈ℝ a +ℝ (c +ℝ (b +ℝ d))
    s4 = +ℝ-cong ≈ℝ-refl (+ℝ-assoc c b d)

    s5 : a +ℝ (c +ℝ (b +ℝ d)) ≈ℝ (a +ℝ c) +ℝ (b +ℝ d)
    s5 = ≈ℝ-sym (+ℝ-assoc a c (b +ℝ d))
  in
    beginℝ
      (a +ℝ b) +ℝ (c +ℝ d)
        ≈ℝ⟨ s1 ⟩
      a +ℝ (b +ℝ (c +ℝ d))
        ≈ℝ⟨ s2 ⟩
      a +ℝ ((b +ℝ c) +ℝ d)
        ≈ℝ⟨ s3 ⟩
      a +ℝ ((c +ℝ b) +ℝ d)
        ≈ℝ⟨ s4 ⟩
      a +ℝ (c +ℝ (b +ℝ d))
        ≈ℝ⟨ s5 ⟩
      (a +ℝ c) +ℝ (b +ℝ d)
      ∎ℝ

------------------------------------------------------------------------
-- Nonnegativity inside a band
--
-- 带内的非负性

-- The upper end plus the value is nonnegative.
--
-- 上端加取值非负。
band-sum-nonNeg : (u U : RealI) → 0ℝ ≤ℝ U → InBand u U → 0ℝ ≤ℝ (U +ℝ u)
band-sum-nonNeg u U 0≤U (u≤U , 0-U≤u) =
  ≤ℝ-resp-≈ (+ℝ-inverseʳ U) ≈ℝ-refl step
  where
    lower : negℝ U ≤ℝ u
    lower = ≤ℝ-resp-≈ (-ℝ-zeroˡ U) ≈ℝ-refl 0-U≤u

    step : U +ℝ negℝ U ≤ℝ U +ℝ u
    step = ≤ℝ-+-monoˡ lower

-- The upper end minus the value is nonnegative.
--
-- 上端减取值非负。
band-sub-nonNeg : (v V : RealI) → v ≤ℝ V → 0ℝ ≤ℝ (V -ℝ v)
band-sub-nonNeg v V v≤V =
  ≤ℝ-resp-≈ (+ℝ-inverseʳ v) ≈ℝ-refl step
  where
    step : v +ℝ negℝ v ≤ℝ V +ℝ negℝ v
    step = ≤ℝ-+-mono v≤V

------------------------------------------------------------------------
-- The crossed identity
--
-- 交叉恒等式

-- Splitting both factors apart leaves only a reordering of four terms.
--
-- 把两个因子各拆成两半后，只剩四项的重新排列。
i-cong : (A B x y : RealI) →
  (A +ℝ B) *ℝ x +ℝ (A -ℝ B) *ℝ y
    ≈ℝ A *ℝ (x +ℝ y) +ℝ B *ℝ (x -ℝ y)
i-cong A B x y =
  let
    lx : (A +ℝ B) *ℝ x ≈ℝ A *ℝ x +ℝ B *ℝ x
    lx = *ℝ-distribʳ-+ x A B

    ry : (A -ℝ B) *ℝ y ≈ℝ A *ℝ y +ℝ negℝ (B *ℝ y)
    ry = ≈ℝ-trans (*ℝ-distribʳ-+ y A (negℝ B))
           (+ℝ-cong ≈ℝ-refl (≈ℝ-sym (negℝ-*ℝ B y)))

    mid : (A *ℝ x +ℝ B *ℝ x) +ℝ (A *ℝ y +ℝ negℝ (B *ℝ y))
        ≈ℝ (A *ℝ x +ℝ A *ℝ y) +ℝ (B *ℝ x +ℝ negℝ (B *ℝ y))
    mid = swap-mid (A *ℝ x) (B *ℝ x) (A *ℝ y) (negℝ (B *ℝ y))

    tail : B *ℝ (x -ℝ y) ≈ℝ B *ℝ x +ℝ negℝ (B *ℝ y)
    tail = ≈ℝ-trans (*ℝ-distribˡ-+ B x (negℝ y))
             (+ℝ-cong ≈ℝ-refl (*ℝ-neg B y))

    fin : (A *ℝ x +ℝ A *ℝ y) +ℝ (B *ℝ x +ℝ negℝ (B *ℝ y))
        ≈ℝ A *ℝ (x +ℝ y) +ℝ B *ℝ (x -ℝ y)
    fin = +ℝ-cong (≈ℝ-sym (*ℝ-distribˡ-+ A x y)) (≈ℝ-sym tail)
  in
    beginℝ
      (A +ℝ B) *ℝ x +ℝ (A -ℝ B) *ℝ y
        ≈ℝ⟨ +ℝ-cong lx ≈ℝ-refl ⟩
      (A *ℝ x +ℝ B *ℝ x) +ℝ (A -ℝ B) *ℝ y
        ≈ℝ⟨ +ℝ-cong ≈ℝ-refl ry ⟩
      (A *ℝ x +ℝ B *ℝ x) +ℝ (A *ℝ y +ℝ negℝ (B *ℝ y))
        ≈ℝ⟨ mid ⟩
      (A *ℝ x +ℝ A *ℝ y) +ℝ (B *ℝ x +ℝ negℝ (B *ℝ y))
        ≈ℝ⟨ fin ⟩
      A *ℝ (x +ℝ y) +ℝ B *ℝ (x -ℝ y)
      ∎ℝ

-- Adding the two sides of a split difference collapses each side.
--
-- 把差的两种写法相加，每一侧都塌成同一个值。
i-drop-add : (C D : RealI) → (C -ℝ D) +ℝ (C +ℝ D) ≈ℝ C +ℝ C
i-drop-add C D =
  let
    s1 : (C -ℝ D) +ℝ (C +ℝ D) ≈ℝ (C +ℝ D) +ℝ (C -ℝ D)
    s1 = +ℝ-comm (C -ℝ D) (C +ℝ D)

    s2 : (C +ℝ D) +ℝ (C -ℝ D) ≈ℝ C +ℝ (D +ℝ (C -ℝ D))
    s2 = +ℝ-assoc C D (C -ℝ D)

    s3 : C +ℝ (D +ℝ (C -ℝ D)) ≈ℝ C +ℝ ((C -ℝ D) +ℝ D)
    s3 = +ℝ-cong ≈ℝ-refl (+ℝ-comm D (C -ℝ D))

    s4 : C +ℝ ((C -ℝ D) +ℝ D) ≈ℝ C +ℝ C
    s4 = +ℝ-cong ≈ℝ-refl (sub-add-cancelℝ C D)
  in
    beginℝ
      (C -ℝ D) +ℝ (C +ℝ D)
        ≈ℝ⟨ s1 ⟩
      (C +ℝ D) +ℝ (C -ℝ D)
        ≈ℝ⟨ s2 ⟩
      C +ℝ (D +ℝ (C -ℝ D))
        ≈ℝ⟨ s3 ⟩
      C +ℝ ((C -ℝ D) +ℝ D)
        ≈ℝ⟨ s4 ⟩
      C +ℝ C
      ∎ℝ

-- Subtracting the two sides of a split difference collapses to the
-- negated doubled difference.
--
-- 把差的两种写法相减，塌成取负的二倍差。
i-drop-sub : (C D : RealI) →
  (C -ℝ D) -ℝ (C +ℝ D) ≈ℝ 0ℝ -ℝ (D +ℝ D)
i-drop-sub C D =
  let
    s1 : (C -ℝ D) -ℝ (C +ℝ D) ≈ℝ (C -ℝ D) +ℝ (negℝ C +ℝ negℝ D)
    s1 = +ℝ-cong ≈ℝ-refl (negℝ-+-distrib C D)

    s2 : (C -ℝ D) +ℝ (negℝ C +ℝ negℝ D)
       ≈ℝ (C +ℝ negℝ C) +ℝ (negℝ D +ℝ negℝ D)
    s2 = swap-mid C (negℝ D) (negℝ C) (negℝ D)

    s3 : (C +ℝ negℝ C) +ℝ (negℝ D +ℝ negℝ D)
       ≈ℝ 0ℝ +ℝ (negℝ D +ℝ negℝ D)
    s3 = +ℝ-cong (+ℝ-inverseʳ C) ≈ℝ-refl

    s4 : 0ℝ +ℝ (negℝ D +ℝ negℝ D) ≈ℝ negℝ D +ℝ negℝ D
    s4 = +ℝ-identityˡ (negℝ D +ℝ negℝ D)

    s5 : negℝ D +ℝ negℝ D ≈ℝ negℝ (D +ℝ D)
    s5 = ≈ℝ-sym (negℝ-+-distrib D D)

    s6 : negℝ (D +ℝ D) ≈ℝ 0ℝ -ℝ (D +ℝ D)
    s6 = ≈ℝ-sym (-ℝ-zeroˡ (D +ℝ D))
  in
    beginℝ
      (C -ℝ D) -ℝ (C +ℝ D)
        ≈ℝ⟨ s1 ⟩
      (C -ℝ D) +ℝ (negℝ C +ℝ negℝ D)
        ≈ℝ⟨ s2 ⟩
      (C +ℝ negℝ C) +ℝ (negℝ D +ℝ negℝ D)
        ≈ℝ⟨ s3 ⟩
      0ℝ +ℝ (negℝ D +ℝ negℝ D)
        ≈ℝ⟨ s4 ⟩
      negℝ D +ℝ negℝ D
        ≈ℝ⟨ s5 ⟩
      negℝ (D +ℝ D)
        ≈ℝ⟨ s6 ⟩
      0ℝ -ℝ (D +ℝ D)
      ∎ℝ

-- The end game: the factored form collapses into two copies of the same
-- difference.
--
-- 收尾：分解后的形状塌成同一个差的两份。
i-shape : (A C B D : RealI) →
  A *ℝ (C +ℝ C) +ℝ B *ℝ (0ℝ -ℝ (D +ℝ D))
    ≈ℝ (A *ℝ C -ℝ B *ℝ D) +ℝ (A *ℝ C -ℝ B *ℝ D)
i-shape A C B D =
  let
    s1 : A *ℝ (C +ℝ C) +ℝ B *ℝ (0ℝ -ℝ (D +ℝ D))
       ≈ℝ (A *ℝ C +ℝ A *ℝ C) +ℝ B *ℝ (0ℝ -ℝ (D +ℝ D))
    s1 = +ℝ-cong (*ℝ-distribˡ-+ A C C) ≈ℝ-refl

    s2 : (A *ℝ C +ℝ A *ℝ C) +ℝ B *ℝ (0ℝ -ℝ (D +ℝ D))
       ≈ℝ (A *ℝ C +ℝ A *ℝ C) +ℝ B *ℝ (negℝ (D +ℝ D))
    s2 = +ℝ-cong ≈ℝ-refl (*ℝ-cong ≈ℝ-refl (-ℝ-zeroˡ (D +ℝ D)))

    s3 : (A *ℝ C +ℝ A *ℝ C) +ℝ B *ℝ (negℝ (D +ℝ D))
       ≈ℝ (A *ℝ C +ℝ A *ℝ C) +ℝ negℝ (B *ℝ (D +ℝ D))
    s3 = +ℝ-cong ≈ℝ-refl (*ℝ-neg B (D +ℝ D))

    s4 : (A *ℝ C +ℝ A *ℝ C) +ℝ negℝ (B *ℝ (D +ℝ D))
       ≈ℝ (A *ℝ C +ℝ A *ℝ C) +ℝ negℝ (B *ℝ D +ℝ B *ℝ D)
    s4 = +ℝ-cong ≈ℝ-refl (≈-neg (*ℝ-distribˡ-+ B D D))

    s5 : (A *ℝ C +ℝ A *ℝ C) +ℝ negℝ (B *ℝ D +ℝ B *ℝ D)
       ≈ℝ (A *ℝ C +ℝ A *ℝ C) +ℝ (negℝ (B *ℝ D) +ℝ negℝ (B *ℝ D))
    s5 = +ℝ-cong ≈ℝ-refl (negℝ-+-distrib (B *ℝ D) (B *ℝ D))

    s6 : (A *ℝ C +ℝ A *ℝ C) +ℝ (negℝ (B *ℝ D) +ℝ negℝ (B *ℝ D))
       ≈ℝ (A *ℝ C +ℝ negℝ (B *ℝ D)) +ℝ (A *ℝ C +ℝ negℝ (B *ℝ D))
    s6 = swap-mid (A *ℝ C) (A *ℝ C) (negℝ (B *ℝ D)) (negℝ (B *ℝ D))
  in
    beginℝ
      A *ℝ (C +ℝ C) +ℝ B *ℝ (0ℝ -ℝ (D +ℝ D))
        ≈ℝ⟨ s1 ⟩
      (A *ℝ C +ℝ A *ℝ C) +ℝ B *ℝ (0ℝ -ℝ (D +ℝ D))
        ≈ℝ⟨ s2 ⟩
      (A *ℝ C +ℝ A *ℝ C) +ℝ B *ℝ (negℝ (D +ℝ D))
        ≈ℝ⟨ s3 ⟩
      (A *ℝ C +ℝ A *ℝ C) +ℝ negℝ (B *ℝ (D +ℝ D))
        ≈ℝ⟨ s4 ⟩
      (A *ℝ C +ℝ A *ℝ C) +ℝ negℝ (B *ℝ D +ℝ B *ℝ D)
        ≈ℝ⟨ s5 ⟩
      (A *ℝ C +ℝ A *ℝ C) +ℝ (negℝ (B *ℝ D) +ℝ negℝ (B *ℝ D))
        ≈ℝ⟨ s6 ⟩
      (A *ℝ C +ℝ negℝ (B *ℝ D)) +ℝ (A *ℝ C +ℝ negℝ (B *ℝ D))
      ∎ℝ

-- The crossed pairing equals twice the difference of the two products.
--
-- 交叉配对等于两个乘积之差的二倍。
band-cross :
  (A B C D : RealI) →
  (A +ℝ B) *ℝ (C -ℝ D) +ℝ (A -ℝ B) *ℝ (C +ℝ D)
    ≈ℝ (A *ℝ C -ℝ B *ℝ D) +ℝ (A *ℝ C -ℝ B *ℝ D)
band-cross A B C D =
  let
    s1 : (A +ℝ B) *ℝ (C -ℝ D) +ℝ (A -ℝ B) *ℝ (C +ℝ D)
       ≈ℝ A *ℝ ((C -ℝ D) +ℝ (C +ℝ D))
         +ℝ B *ℝ ((C -ℝ D) -ℝ (C +ℝ D))
    s1 = i-cong A B (C -ℝ D) (C +ℝ D)

    s2 : A *ℝ ((C -ℝ D) +ℝ (C +ℝ D))
         +ℝ B *ℝ ((C -ℝ D) -ℝ (C +ℝ D))
       ≈ℝ A *ℝ (C +ℝ C) +ℝ B *ℝ (0ℝ -ℝ (D +ℝ D))
    s2 = +ℝ-cong (*ℝ-cong ≈ℝ-refl (i-drop-add C D))
                 (*ℝ-cong ≈ℝ-refl (i-drop-sub C D))
  in
    beginℝ
      (A +ℝ B) *ℝ (C -ℝ D) +ℝ (A -ℝ B) *ℝ (C +ℝ D)
        ≈ℝ⟨ s1 ⟩
      A *ℝ ((C -ℝ D) +ℝ (C +ℝ D)) +ℝ B *ℝ ((C -ℝ D) -ℝ (C +ℝ D))
        ≈ℝ⟨ s2 ⟩
      A *ℝ (C +ℝ C) +ℝ B *ℝ (0ℝ -ℝ (D +ℝ D))
        ≈ℝ⟨ i-shape A C B D ⟩
      (A *ℝ C -ℝ B *ℝ D) +ℝ (A *ℝ C -ℝ B *ℝ D)
      ∎ℝ

------------------------------------------------------------------------
-- Negation
--
-- 取负

-- A band is symmetric, so negating the value keeps the radius.
--
-- 带是对称的，故把取值取负后半径不变。
band-neg : (u U : RealI) → InBand u U → InBand (negℝ u) U
band-neg u U (u≤U , 0-U≤u) = upper , lower
  where
    lowerU : negℝ U ≤ℝ u
    lowerU = ≤ℝ-resp-≈ (-ℝ-zeroˡ U) ≈ℝ-refl 0-U≤u

    upper : negℝ u ≤ℝ U
    upper = ≤ℝ-resp-≈ ≈ℝ-refl (negℝ-negℝ U)
              (≤ℝ-neg {x = negℝ U} {y = u} lowerU)

    lower : 0ℝ -ℝ U ≤ℝ negℝ u
    lower = ≤ℝ-resp-≈ (≈ℝ-sym (-ℝ-zeroˡ U)) ≈ℝ-refl
              (≤ℝ-neg {x = u} {y = U} u≤U)

------------------------------------------------------------------------
-- Addition
--
-- 加法

-- Radii add up.
--
-- 半径相加。
band-add : (u U v V : RealI) → InBand u U → InBand v V →
  InBand (u +ℝ v) (U +ℝ V)
band-add u U v V (u≤U , 0-U≤u) (v≤V , 0-V≤v) = upper , lower
  where
    upperR : U +ℝ v ≤ℝ U +ℝ V
    upperR = ≤ℝ-resp-≈ (+ℝ-comm v U) (+ℝ-comm V U)
               (≤ℝ-+-mono {x = v} {y = V} {z = U} v≤V)

    upper : u +ℝ v ≤ℝ U +ℝ V
    upper = ≤ℝ-trans
              (≤ℝ-+-mono {x = u} {y = U} {z = v} u≤U) upperR

    lowerU : negℝ U ≤ℝ u
    lowerU = ≤ℝ-resp-≈ (-ℝ-zeroˡ U) ≈ℝ-refl 0-U≤u

    lowerV : negℝ V ≤ℝ v
    lowerV = ≤ℝ-resp-≈ (-ℝ-zeroˡ V) ≈ℝ-refl 0-V≤v

    b1 : negℝ U +ℝ negℝ V ≤ℝ u +ℝ negℝ V
    b1 = ≤ℝ-+-mono {x = negℝ U} {y = u} {z = negℝ V} lowerU

    b2 : u +ℝ negℝ V ≤ℝ u +ℝ v
    b2 = ≤ℝ-+-monoˡ {x = negℝ V} {y = v} {z = u} lowerV

    b3 : negℝ U +ℝ negℝ V ≤ℝ u +ℝ v
    b3 = ≤ℝ-trans b1 b2

    split : 0ℝ -ℝ (U +ℝ V) ≈ℝ negℝ U +ℝ negℝ V
    split = ≈ℝ-trans (-ℝ-zeroˡ (U +ℝ V)) (negℝ-+-distrib U V)

    lower : 0ℝ -ℝ (U +ℝ V) ≤ℝ u +ℝ v
    lower = ≤ℝ-resp-≈ (≈ℝ-sym split) ≈ℝ-refl b3

------------------------------------------------------------------------
-- Weakening the radius
--
-- 放宽半径

-- A larger radius still covers the value.
--
-- 更大的半径仍覆盖该值。
band-weaken : (u U U' : RealI) → U ≤ℝ U' → InBand u U → InBand u U'
band-weaken u U U' U≤U' (u≤U , 0-U≤u) = upper , lower
  where
    upper : u ≤ℝ U'
    upper = ≤ℝ-trans u≤U U≤U'

    lower1 : 0ℝ -ℝ U' ≤ℝ 0ℝ -ℝ U
    lower1 = ≤ℝ-resp-≈ (≈ℝ-sym (-ℝ-zeroˡ U')) (≈ℝ-sym (-ℝ-zeroˡ U))
               (≤ℝ-neg {x = U} {y = U'} U≤U')

    lower : 0ℝ -ℝ U' ≤ℝ u
    lower = ≤ℝ-trans lower1 0-U≤u

------------------------------------------------------------------------
-- Scaling
--
-- 数乘

-- A nonnegative factor scales both the value and the radius.
--
-- 非负因子同时缩放取值与半径。
band-scale : (c u U : RealI) → 0ℝ ≤ℝ c → InBand u U →
  InBand (c *ℝ u) (c *ℝ U)
band-scale c u U 0≤c (u≤U , 0-U≤u) = upper , lower
  where
    upperR : u *ℝ c ≤ℝ U *ℝ c
    upperR = *ℝ-≤-mono u U c u≤U 0≤c

    upper : c *ℝ u ≤ℝ c *ℝ U
    upper = ≤ℝ-resp-≈ (*ℝ-comm u c) (*ℝ-comm U c) upperR

    s1 : c *ℝ (0ℝ -ℝ U) ≈ℝ c *ℝ (negℝ U)
    s1 = *ℝ-cong ≈ℝ-refl (-ℝ-zeroˡ U)

    s2 : c *ℝ (negℝ U) ≈ℝ negℝ (c *ℝ U)
    s2 = *ℝ-neg c U

    s3 : negℝ (c *ℝ U) ≈ℝ 0ℝ -ℝ (c *ℝ U)
    s3 = ≈ℝ-sym (-ℝ-zeroˡ (c *ℝ U))

    shape : c *ℝ (0ℝ -ℝ U) ≈ℝ 0ℝ -ℝ (c *ℝ U)
    shape =
      beginℝ
        c *ℝ (0ℝ -ℝ U)
          ≈ℝ⟨ s1 ⟩
        c *ℝ (negℝ U)
          ≈ℝ⟨ s2 ⟩
        negℝ (c *ℝ U)
          ≈ℝ⟨ s3 ⟩
        0ℝ -ℝ (c *ℝ U)
        ∎ℝ

    lowerR : (0ℝ -ℝ U) *ℝ c ≤ℝ u *ℝ c
    lowerR = *ℝ-≤-mono (0ℝ -ℝ U) u c 0-U≤u 0≤c

    lower0 : c *ℝ (0ℝ -ℝ U) ≤ℝ c *ℝ u
    lower0 = ≤ℝ-resp-≈ (*ℝ-comm (0ℝ -ℝ U) c) (*ℝ-comm u c) lowerR

    lower : 0ℝ -ℝ (c *ℝ U) ≤ℝ c *ℝ u
    lower = ≤ℝ-resp-≈ shape ≈ℝ-refl lower0

------------------------------------------------------------------------
-- Difference
--
-- 差

-- The difference of two banded values lies in the band of the sum of the bounds.
--
-- 两个带内值之差落在界之和的带内。
band-diff : (u U v V : RealI) → InBand u U → InBand v V →
  InBand (u -ℝ v) (U +ℝ V)
band-diff u U v V bu bv = band-add u U (negℝ v) V bu (band-neg v V bv)

------------------------------------------------------------------------
-- Replacing the value
--
-- 替换取值

-- Replacing the value inside a band without moving its radius.
--
-- 在不改动半径的前提下替换带内的值。
band-pre : (u u' U : RealI) → u ≈ℝ u' → InBand u U → InBand u' U
band-pre u u' U u≈ (u≤U , lower) =
  ≤ℝ-resp-≈ u≈ ≈ℝ-refl u≤U , ≤ℝ-resp-≈ ≈ℝ-refl u≈ lower

------------------------------------------------------------------------
-- Products
--
-- 乘积

-- The crossed pairing has nonnegative factors exactly under the two
-- bands, so twice the gap to the product of the radii is nonnegative.
--
-- 在两个带之下交叉配对的两个因子恰非负，故到半径之积的差二倍非负。
band-mul-upper :
  (u U v V : RealI) → 0ℝ ≤ℝ U → 0ℝ ≤ℝ V →
  InBand u U → InBand v V → u *ℝ v ≤ℝ U *ℝ V
band-mul-upper u U v V 0≤U 0≤V (u≤U , 0-U≤u) (v≤V , 0-V≤v) =
  let
    P1 : RealI
    P1 = (U +ℝ u) *ℝ (V -ℝ v)

    P2 : RealI
    P2 = (U -ℝ u) *ℝ (V +ℝ v)

    0≤P1 : 0ℝ ≤ℝ P1
    0≤P1 = *ℝ-nonNeg (U +ℝ u) (V -ℝ v)
             (band-sum-nonNeg u U 0≤U (u≤U , 0-U≤u))
             (band-sub-nonNeg v V v≤V)

    0≤P2 : 0ℝ ≤ℝ P2
    0≤P2 = *ℝ-nonNeg (U -ℝ u) (V +ℝ v)
             (band-sub-nonNeg u U u≤U)
             (band-sum-nonNeg v V 0≤V (v≤V , 0-V≤v))

    0≤sum : 0ℝ ≤ℝ (P1 +ℝ P2)
    0≤sum = nonNeg-add P1 P2 0≤P1 0≤P2

    w : RealI
    w = U *ℝ V -ℝ u *ℝ v

    cross : P1 +ℝ P2 ≈ℝ w +ℝ w
    cross = band-cross U u V v

    0≤w : 0ℝ ≤ℝ w
    0≤w = double-nonNeg w (≤ℝ-resp-≈ ≈ℝ-refl cross 0≤sum)

    add : 0ℝ +ℝ (u *ℝ v) ≤ℝ w +ℝ (u *ℝ v)
    add = ≤ℝ-+-mono {x = 0ℝ} {y = w} {z = u *ℝ v} 0≤w

    left : 0ℝ +ℝ (u *ℝ v) ≈ℝ u *ℝ v
    left = +ℝ-identityˡ (u *ℝ v)

    right : w +ℝ (u *ℝ v) ≈ℝ U *ℝ V
    right = sub-add-cancelℝ (U *ℝ V) (u *ℝ v)
  in
    ≤ℝ-resp-≈ left right add

-- Negating one factor turns the upper bound into the lower one.
--
-- 把一个因子取负，上界就变成下界。
band-mul-lower :
  (u U v V : RealI) → 0ℝ ≤ℝ U → 0ℝ ≤ℝ V →
  InBand u U → InBand v V → 0ℝ -ℝ (U *ℝ V) ≤ℝ u *ℝ v
band-mul-lower u U v V 0≤U 0≤V bu bv =
  let
    up : (negℝ u) *ℝ v ≤ℝ U *ℝ V
    up = band-mul-upper (negℝ u) U v V 0≤U 0≤V (band-neg u U bu) bv

    s1 : negℝ (u *ℝ v) ≤ℝ U *ℝ V
    s1 = ≤ℝ-resp-≈ (≈ℝ-sym (negℝ-*ℝ u v)) ≈ℝ-refl up

    s2 : negℝ (U *ℝ V) ≤ℝ u *ℝ v
    s2 = ≤ℝ-resp-≈ ≈ℝ-refl (negℝ-negℝ (u *ℝ v))
           (≤ℝ-neg {x = negℝ (u *ℝ v)} {y = U *ℝ V} s1)
  in
    ≤ℝ-resp-≈ (≈ℝ-sym (-ℝ-zeroˡ (U *ℝ V))) ≈ℝ-refl s2

-- Bands are closed under multiplying the nonnegative side.
--
-- 非负一侧下，带区间对乘法封闭。
band-mul : (u U v V : RealI) → 0ℝ ≤ℝ U → 0ℝ ≤ℝ V →
  InBand u U → InBand v V → InBand (u *ℝ v) (U *ℝ V)
band-mul u U v V 0≤U 0≤V bu bv =
  band-mul-upper u U v V 0≤U 0≤V bu bv
    , band-mul-lower u U v V 0≤U 0≤V bu bv
