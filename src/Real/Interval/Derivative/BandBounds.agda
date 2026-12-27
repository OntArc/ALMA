------------------------------------------------------------------------
-- Bounds on products: the band calculus and its residual estimates
--
-- 乘积的带估计：带代数与乘积残差
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.BandBounds where

open import Data.Product using (_×_; _,_)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ; 1ℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; -ℝ-zeroˡ; +ℝ-identityˡ; +ℝ-inverseʳ; negℝ-negℝ
  ; sub-add-cancelℝ; negℝ-0ℝ)
open import Real.Interval.Derivative.Base using (≈⇒≤-l; swap-mid)
open import Real.Interval.Derivative.Product using (mul3-shift; mul4-shuffle)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-distribˡ-+; *ℝ-distribʳ-+; *ℝ-assoc; *ℝ-identityˡ)
open import Real.Interval.Mul.Order using
  (+ℝ-cong; *ℝ-neg; *ℝ-≤-mono; *ℝ-nonNeg; ≈-neg; negℝ-*ℝ; ≈-<-respʳ)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLaws using (<-+mono)
open import Real.Interval.OrderLe using
  (≤ℝ-neg; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-<trans; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-refl)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using (beginℝ≤_; _≤ℝ⟨_⟩_; _≤ℝ∎)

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

------------------------------------------------------------------------
-- Negation, zero, and self-bands
--
-- 取负、零与自身带

-- A negation of a nonnegative value is nonpositive.
--
-- 非负值取负后非正。
neg-nonPos : (w : RealI) → 0ℝ ≤ℝ w → negℝ w ≤ℝ 0ℝ
neg-nonPos w 0≤w = ≤ℝ-resp-≈ ≈ℝ-refl negℝ-0ℝ
                     (≤ℝ-neg {x = 0ℝ} {y = w} 0≤w)

-- A nonnegative value lies inside the band of its own size.
--
-- 非负值落在以自身为半径的带内。
band-self : (w : RealI) → 0ℝ ≤ℝ w → InBand w w
band-self w 0≤w = ≤ℝ-refl , lower
  where
    lower : 0ℝ -ℝ w ≤ℝ w
    lower = beginℝ≤
              0ℝ -ℝ w ≤ℝ⟨ ≈⇒≤-l (0ℝ -ℝ w) (negℝ w) (-ℝ-zeroˡ w) ⟩
              negℝ w ≤ℝ⟨ neg-nonPos w 0≤w ⟩
              0ℝ ≤ℝ⟨ 0≤w ⟩
              w ≤ℝ∎

-- An increment at most one has its square inside the band of itself.
--
-- 不超过一的增量，其平方落在以自身为半径的带内。
band-square : (h : RealI) → 0ℝ ≤ℝ h → h ≤ℝ 1ℝ → InBand (h *ℝ h) h
band-square h 0≤h h≤1 = upper , lower
  where
    upper1 : h *ℝ h ≤ℝ 1ℝ *ℝ h
    upper1 = *ℝ-≤-mono h 1ℝ h h≤1 0≤h

    upper2 : 1ℝ *ℝ h ≈ℝ h
    upper2 = *ℝ-identityˡ h

    upper : h *ℝ h ≤ℝ h
    upper = ≤ℝ-trans upper1 (≈⇒≤-l (1ℝ *ℝ h) h upper2)

    lower : 0ℝ -ℝ h ≤ℝ h *ℝ h
    lower = beginℝ≤
              0ℝ -ℝ h ≤ℝ⟨ ≈⇒≤-l (0ℝ -ℝ h) (negℝ h) (-ℝ-zeroˡ h) ⟩
              negℝ h ≤ℝ⟨ neg-nonPos h 0≤h ⟩
              0ℝ ≤ℝ⟨ *ℝ-nonNeg h h 0≤h 0≤h ⟩
              h *ℝ h ≤ℝ∎

-- A nonnegative factor multiplies an order on the left.
--
-- 非负因子从左乘一个序关系。
mul-le-l : (c x y : RealI) → x ≤ℝ y → 0ℝ ≤ℝ c → c *ℝ x ≤ℝ c *ℝ y
mul-le-l c x y x≤y 0≤c =
  ≤ℝ-resp-≈ {x = x *ℝ c} {x' = c *ℝ x} {y = y *ℝ c} {y' = c *ℝ y}
    (*ℝ-comm x c) (*ℝ-comm y c)
    (*ℝ-≤-mono x y c x≤y 0≤c)

------------------------------------------------------------------------
-- Shuffles of three and four factors
--
-- 三个与四个因子的重排

-- The same shuffle inside a squared increment.
--
-- 平方增量内部的同一种重排。
mul3-square : (c h : RealI) → (c *ℝ h) *ℝ h ≈ℝ c *ℝ (h *ℝ h)
mul3-square c h = *ℝ-assoc c h h

------------------------------------------------------------------------
-- The six terms and their radii
--
-- 六项与其半径

-- Each of the six terms of the product residual lies in a band whose
-- radius is a coefficient times the increment: the two crossed increments
-- and the two residual products are first bounded by a squared increment
-- and then reduced with `h ≤ 1`.
-- The two slopes enter only through their bands, so the estimate covers
-- negative slopes as well.
--
-- 乘积残差的六项各自落在半径为“系数乘增量”的带内：两个交叉增量与两个残差
-- 乘积先用平方增量界住，再用 `h ≤ 1` 收缩。
-- 两个斜率只通过各自的带进入，故该估计对负斜率同样有效。
prod-band :
  (X Y Xb Yb l L m M h ef eg Ef Eg : RealI) →
  0ℝ ≤ℝ L → 0ℝ ≤ℝ M → 0ℝ ≤ℝ Xb → 0ℝ ≤ℝ Yb →
  0ℝ ≤ℝ h → 0ℝ ≤ℝ Ef → 0ℝ ≤ℝ Eg →
  InBand X Xb → InBand Y Yb →
  InBand ef (Ef *ℝ h) → InBand eg (Eg *ℝ h) →
  InBand l L → InBand m M →
  InBand
    ((X *ℝ eg +ℝ ef *ℝ Y)
      +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
          +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)))
    (((Xb *ℝ Eg) *ℝ h +ℝ (Ef *ℝ Yb) *ℝ h)
      +ℝ (((L *ℝ M) *ℝ (h *ℝ h) +ℝ (L *ℝ Eg) *ℝ (h *ℝ h))
          +ℝ ((Ef *ℝ M) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h))))
prod-band X Y Xb Yb l L m M h ef eg Ef Eg
         0≤L 0≤M 0≤Xb 0≤Yb 0≤h 0≤Ef 0≤Eg bx by bef beg bl bm = total
  where
    0≤LM : 0ℝ ≤ℝ L *ℝ M
    0≤LM = *ℝ-nonNeg L M 0≤L 0≤M

    0≤Lh : 0ℝ ≤ℝ L *ℝ h
    0≤Lh = *ℝ-nonNeg L h 0≤L 0≤h

    0≤Efh : 0ℝ ≤ℝ Ef *ℝ h
    0≤Efh = *ℝ-nonNeg Ef h 0≤Ef 0≤h

    0≤Egh : 0ℝ ≤ℝ Eg *ℝ h
    0≤Egh = *ℝ-nonNeg Eg h 0≤Eg 0≤h

    0≤hh : 0ℝ ≤ℝ h *ℝ h
    0≤hh = *ℝ-nonNeg h h 0≤h 0≤h

    -- The increment part of the product of the slopes.
    --
    -- 两个斜率之积中的增量项。
    t1 : InBand ((l *ℝ m) *ℝ (h *ℝ h)) ((L *ℝ M) *ℝ (h *ℝ h))
    t1 = band-mul (l *ℝ m) (L *ℝ M) (h *ℝ h) (h *ℝ h) 0≤LM 0≤hh
           (band-mul l L m M 0≤L 0≤M bl bm)
           (band-self (h *ℝ h) 0≤hh)

    -- One slope carried by the increment.
    --
    -- 乘上增量的一侧斜率。
    blh : InBand (l *ℝ h) (L *ℝ h)
    blh = band-mul l L h h 0≤L 0≤h bl (band-self h 0≤h)

    -- The crossed slope-and-residual term.
    --
    -- 斜率与残差交叉的一项。
    t2-raw : InBand ((l *ℝ h) *ℝ eg) ((L *ℝ h) *ℝ (Eg *ℝ h))
    t2-raw = band-mul (l *ℝ h) (L *ℝ h) eg (Eg *ℝ h)
               0≤Lh 0≤Egh blh beg

    t2-le : (L *ℝ h) *ℝ (Eg *ℝ h) ≈ℝ (L *ℝ Eg) *ℝ (h *ℝ h)
    t2-le = mul4-shuffle L Eg h

    t2 : InBand ((l *ℝ h) *ℝ eg) ((L *ℝ Eg) *ℝ (h *ℝ h))
    t2 = band-weaken ((l *ℝ h) *ℝ eg) ((L *ℝ h) *ℝ (Eg *ℝ h))
           ((L *ℝ Eg) *ℝ (h *ℝ h))
           (≈⇒≤-l ((L *ℝ h) *ℝ (Eg *ℝ h))
             ((L *ℝ Eg) *ℝ (h *ℝ h)) t2-le)
           t2-raw

    -- The residual against the other value.
    --
    -- 残差乘另一侧取值。
    t3-raw : InBand (ef *ℝ Y) ((Ef *ℝ h) *ℝ Yb)
    t3-raw = band-mul ef (Ef *ℝ h) Y Yb 0≤Efh 0≤Yb bef by

    t3-le : (Ef *ℝ h) *ℝ Yb ≈ℝ (Ef *ℝ Yb) *ℝ h
    t3-le = mul3-shift Ef h Yb

    t3 : InBand (ef *ℝ Y) ((Ef *ℝ Yb) *ℝ h)
    t3 = band-weaken (ef *ℝ Y) ((Ef *ℝ h) *ℝ Yb) ((Ef *ℝ Yb) *ℝ h)
           (≈⇒≤-l ((Ef *ℝ h) *ℝ Yb) ((Ef *ℝ Yb) *ℝ h) t3-le)
           t3-raw

    -- The residual against the other slope, carrying the increment.
    --
    -- 残差乘另一侧斜率，再乘增量。
    t4-raw : InBand ((ef *ℝ m) *ℝ h) (((Ef *ℝ h) *ℝ M) *ℝ h)
    t4-raw = band-mul (ef *ℝ m) ((Ef *ℝ h) *ℝ M) h h
               (*ℝ-nonNeg (Ef *ℝ h) M 0≤Efh 0≤M) 0≤h
               (band-mul ef (Ef *ℝ h) m M 0≤Efh 0≤M bef bm)
               (band-self h 0≤h)

    t4-sq : ((Ef *ℝ h) *ℝ M) *ℝ h ≈ℝ (Ef *ℝ M) *ℝ (h *ℝ h)
    t4-sq = ≈ℝ-trans (*ℝ-cong (mul3-shift Ef h M) ≈ℝ-refl)
             (*ℝ-assoc (Ef *ℝ M) h h)

    t4 : InBand ((ef *ℝ m) *ℝ h) ((Ef *ℝ M) *ℝ (h *ℝ h))
    t4 = band-weaken ((ef *ℝ m) *ℝ h) (((Ef *ℝ h) *ℝ M) *ℝ h)
           ((Ef *ℝ M) *ℝ (h *ℝ h))
           (≈⇒≤-l (((Ef *ℝ h) *ℝ M) *ℝ h)
             ((Ef *ℝ M) *ℝ (h *ℝ h)) t4-sq)
           t4-raw

    -- The product of the two residuals.
    --
    -- 两个残差之积。
    t5-raw : InBand (ef *ℝ eg) ((Ef *ℝ h) *ℝ (Eg *ℝ h))
    t5-raw = band-mul ef (Ef *ℝ h) eg (Eg *ℝ h) 0≤Efh 0≤Egh bef beg

    t5-sq : (Ef *ℝ h) *ℝ (Eg *ℝ h) ≈ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h)
    t5-sq = mul4-shuffle Ef Eg h

    t5 : InBand (ef *ℝ eg) ((Ef *ℝ Eg) *ℝ (h *ℝ h))
    t5 = band-weaken (ef *ℝ eg) ((Ef *ℝ h) *ℝ (Eg *ℝ h))
           ((Ef *ℝ Eg) *ℝ (h *ℝ h))
           (≈⇒≤-l ((Ef *ℝ h) *ℝ (Eg *ℝ h))
             ((Ef *ℝ Eg) *ℝ (h *ℝ h)) t5-sq)
           t5-raw

    -- The value against the other residual.
    --
    -- 取值乘另一侧残差。
    t6-raw : InBand (X *ℝ eg) (Xb *ℝ (Eg *ℝ h))
    t6-raw = band-mul X Xb eg (Eg *ℝ h) 0≤Xb 0≤Egh bx beg

    t6-le : Xb *ℝ (Eg *ℝ h) ≈ℝ (Xb *ℝ Eg) *ℝ h
    t6-le = ≈ℝ-sym (*ℝ-assoc Xb Eg h)

    t6 : InBand (X *ℝ eg) ((Xb *ℝ Eg) *ℝ h)
    t6 = band-weaken (X *ℝ eg) (Xb *ℝ (Eg *ℝ h)) ((Xb *ℝ Eg) *ℝ h)
           (≈⇒≤-l (Xb *ℝ (Eg *ℝ h)) ((Xb *ℝ Eg) *ℝ h) t6-le)
           t6-raw

    -- Assembling the six bands into the tree of the residual.
    --
    -- 把六条带拼成残差的树。
    pair6 : InBand (X *ℝ eg +ℝ ef *ℝ Y)
                    ((Xb *ℝ Eg) *ℝ h +ℝ (Ef *ℝ Yb) *ℝ h)
    pair6 = band-add (X *ℝ eg) ((Xb *ℝ Eg) *ℝ h) (ef *ℝ Y)
              ((Ef *ℝ Yb) *ℝ h) t6 t3

    pair12 : InBand ((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                     ((L *ℝ M) *ℝ (h *ℝ h) +ℝ (L *ℝ Eg) *ℝ (h *ℝ h))
    pair12 = band-add ((l *ℝ m) *ℝ (h *ℝ h)) ((L *ℝ M) *ℝ (h *ℝ h))
               ((l *ℝ h) *ℝ eg) ((L *ℝ Eg) *ℝ (h *ℝ h)) t1 t2

    pair45 : InBand ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)
                     ((Ef *ℝ M) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h))
    pair45 = band-add ((ef *ℝ m) *ℝ h) ((Ef *ℝ M) *ℝ (h *ℝ h))
               (ef *ℝ eg) ((Ef *ℝ Eg) *ℝ (h *ℝ h)) t4 t5

    inner : InBand
              (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))
              (((L *ℝ M) *ℝ (h *ℝ h) +ℝ (L *ℝ Eg) *ℝ (h *ℝ h))
                +ℝ ((Ef *ℝ M) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h)))
    inner = band-add
              ((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
              ((L *ℝ M) *ℝ (h *ℝ h) +ℝ (L *ℝ Eg) *ℝ (h *ℝ h))
              ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)
              ((Ef *ℝ M) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h))
              pair12 pair45

    total : InBand
              ((X *ℝ eg +ℝ ef *ℝ Y)
                +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                    +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)))
              (((Xb *ℝ Eg) *ℝ h +ℝ (Ef *ℝ Yb) *ℝ h)
                +ℝ (((L *ℝ M) *ℝ (h *ℝ h) +ℝ (L *ℝ Eg) *ℝ (h *ℝ h))
                    +ℝ ((Ef *ℝ M) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h))))
    total = band-add
              (X *ℝ eg +ℝ ef *ℝ Y)
              ((Xb *ℝ Eg) *ℝ h +ℝ (Ef *ℝ Yb) *ℝ h)
              (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))
              (((L *ℝ M) *ℝ (h *ℝ h) +ℝ (L *ℝ Eg) *ℝ (h *ℝ h))
                +ℝ ((Ef *ℝ M) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h)))
              pair6 inner

------------------------------------------------------------------------
-- Bands are blind to the sign of the value
--
-- 带对取值的符号无感

-- A band around zero contains a value exactly when it contains its
-- negation, since both sides of the band are compared with the same
-- radius.
--
-- 以零为中心的带含一个值当且仅当含其取负，因为带的两侧都与同一半径比较。
band-negˡ : (x r : RealI) → InBand x r → InBand (negℝ x) r
band-negˡ x r (x≤r , low) = upper , lower
  where
    low' : negℝ r ≤ℝ x
    low' = ≤ℝ-resp-≈ (-ℝ-zeroˡ r) ≈ℝ-refl low

    upper : negℝ x ≤ℝ r
    upper =
      ≤ℝ-resp-≈ ≈ℝ-refl (negℝ-negℝ r)
        (≤ℝ-neg {x = negℝ r} {y = x} low')

    upper' : negℝ r ≤ℝ negℝ x
    upper' = ≤ℝ-neg {x = x} {y = r} x≤r

    lower : 0ℝ -ℝ r ≤ℝ negℝ x
    lower = ≤ℝ-resp-≈ (≈ℝ-sym (-ℝ-zeroˡ r)) ≈ℝ-refl upper'

------------------------------------------------------------------------
-- Sign bookkeeping between the two readings
--
-- 两种读法之间的符号记账

-- The increment and its negation have the same square.
--
-- 增量与其取负有相同的平方。
neg-square-size : (h u : RealI) → h ≈ℝ negℝ u → h *ℝ h ≈ℝ u *ℝ u
neg-square-size h u h≈ =
  ≈ℝ-trans
    (*ℝ-cong h≈ h≈)
    (beginℝ
      (negℝ u) *ℝ (negℝ u)
        ≈ℝ⟨ ≈ℝ-sym (negℝ-*ℝ u (negℝ u)) ⟩
      negℝ (u *ℝ negℝ u)
        ≈ℝ⟨ ≈-neg (*ℝ-neg u u) ⟩
      negℝ (negℝ (u *ℝ u))
        ≈ℝ⟨ negℝ-negℝ (u *ℝ u) ⟩
      u *ℝ u
      ∎ℝ)

-- Two slopes multiplied by the negated increment carry the sign of the
-- product of the two negated slopes.
--
-- 两个斜率乘上取负的增量，带的是两个取负斜率之积的符号。
neg-slope-pair : (l m : RealI) → l *ℝ m ≈ℝ (negℝ l) *ℝ (negℝ m)
neg-slope-pair l m =
  ≈ℝ-sym
    (beginℝ
      (negℝ l) *ℝ (negℝ m)
        ≈ℝ⟨ ≈ℝ-sym (negℝ-*ℝ l (negℝ m)) ⟩
      negℝ (l *ℝ negℝ m)
        ≈ℝ⟨ ≈-neg (*ℝ-neg l m) ⟩
      negℝ (negℝ (l *ℝ m))
        ≈ℝ⟨ negℝ-negℝ (l *ℝ m) ⟩
      l *ℝ m
      ∎ℝ)

-- A slope carried by the negated increment equals the negated slope
-- carried by the increment.
--
-- 斜率乘取负的增量等于取负的斜率乘增量。
neg-slope-shift : (l h u : RealI) → h ≈ℝ negℝ u → l *ℝ h ≈ℝ (negℝ l) *ℝ u
neg-slope-shift l h u h≈ =
  beginℝ
    l *ℝ h
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl h≈ ⟩
    l *ℝ negℝ u
      ≈ℝ⟨ *ℝ-neg l u ⟩
    negℝ (l *ℝ u)
      ≈ℝ⟨ negℝ-*ℝ l u ⟩
    (negℝ l) *ℝ u
    ∎ℝ

-- A residual multiplied by the slope and then by the negated increment
-- equals the same product read with the negated slope.
--
-- 残差先乘斜率再乘取负的增量，等于用取负的斜率读出的同一乘积。
neg-res-shift :
  (ef m h u : RealI) → h ≈ℝ negℝ u →
  (ef *ℝ m) *ℝ h ≈ℝ (ef *ℝ (negℝ m)) *ℝ u
neg-res-shift ef m h u h≈ =
  beginℝ
    (ef *ℝ m) *ℝ h
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl h≈ ⟩
    (ef *ℝ m) *ℝ negℝ u
      ≈ℝ⟨ *ℝ-neg (ef *ℝ m) u ⟩
    negℝ ((ef *ℝ m) *ℝ u)
      ≈ℝ⟨ negℝ-*ℝ (ef *ℝ m) u ⟩
    (negℝ (ef *ℝ m)) *ℝ u
      ≈ℝ⟨ *ℝ-cong (≈ℝ-sym (*ℝ-neg ef m)) ≈ℝ-refl ⟩
    (ef *ℝ negℝ m) *ℝ u
    ∎ℝ

------------------------------------------------------------------------
-- The six-term band at a negative increment
--
-- 负增量下的六项带

-- The residual tree of the product rule, read at a negative increment,
-- lies in the band computed at the size of that increment: the three
-- linear terms flip their sign, the square of the increment and the
-- product of the two slopes do not. The engine of the positive reading is
-- applied to the two negated slopes, and the four sign identities carry
-- the result back to the residual as it stands.
--
-- 乘积律的残差树在负增量处读出，落在按该增量大小算出的带内：三个线性项换号，
-- 增量的平方与两个斜率之积不换号。正读法的引擎作用于两个取负的斜率，四条
-- 符号恒等式把结果搬回原样的残差。
prod-bandˡ :
  (X Y Xb Yb l L m M h u ef eg Ef Eg : RealI) →
  0ℝ ≤ℝ L → 0ℝ ≤ℝ M → 0ℝ ≤ℝ Xb → 0ℝ ≤ℝ Yb →
  0ℝ ≤ℝ u → 0ℝ ≤ℝ Ef → 0ℝ ≤ℝ Eg →
  h ≈ℝ negℝ u →
  InBand X Xb → InBand Y Yb →
  InBand ef (Ef *ℝ u) → InBand eg (Eg *ℝ u) →
  InBand l L → InBand m M →
  InBand
    ((X *ℝ eg +ℝ ef *ℝ Y)
      +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
          +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)))
    (((Xb *ℝ Eg) *ℝ u +ℝ (Ef *ℝ Yb) *ℝ u)
      +ℝ (((L *ℝ M) *ℝ (u *ℝ u) +ℝ (L *ℝ Eg) *ℝ (u *ℝ u))
          +ℝ ((Ef *ℝ M) *ℝ (u *ℝ u) +ℝ (Ef *ℝ Eg) *ℝ (u *ℝ u))))
prod-bandˡ X Y Xb Yb l L m M h u ef eg Ef Eg
           0≤L 0≤M 0≤Xb 0≤Yb 0≤u 0≤Ef 0≤Eg h≈
           bx by bef beg bl bm =
  band-pre sxE sxL bt (≈ℝ-sym bridge) engine
  where
    sxL : RealI
    sxL = (X *ℝ eg +ℝ ef *ℝ Y)
            +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))

    sxE : RealI
    sxE = (X *ℝ eg +ℝ ef *ℝ Y)
            +ℝ ((((negℝ l) *ℝ (negℝ m)) *ℝ (u *ℝ u)
                  +ℝ ((negℝ l) *ℝ u) *ℝ eg)
                +ℝ ((ef *ℝ (negℝ m)) *ℝ u +ℝ ef *ℝ eg))

    bt : RealI
    bt = ((Xb *ℝ Eg) *ℝ u +ℝ (Ef *ℝ Yb) *ℝ u)
           +ℝ (((L *ℝ M) *ℝ (u *ℝ u) +ℝ (L *ℝ Eg) *ℝ (u *ℝ u))
               +ℝ ((Ef *ℝ M) *ℝ (u *ℝ u) +ℝ (Ef *ℝ Eg) *ℝ (u *ℝ u)))

    e1 : (l *ℝ m) *ℝ (h *ℝ h) ≈ℝ ((negℝ l) *ℝ (negℝ m)) *ℝ (u *ℝ u)
    e1 = *ℝ-cong (neg-slope-pair l m) (neg-square-size h u h≈)

    e2 : (l *ℝ h) *ℝ eg ≈ℝ ((negℝ l) *ℝ u) *ℝ eg
    e2 = *ℝ-cong (neg-slope-shift l h u h≈) ≈ℝ-refl

    e3 : (ef *ℝ m) *ℝ h ≈ℝ (ef *ℝ (negℝ m)) *ℝ u
    e3 = neg-res-shift ef m h u h≈

    bridge : sxL ≈ℝ sxE
    bridge =
      +ℝ-cong ≈ℝ-refl
        (+ℝ-cong (+ℝ-cong e1 e2) (+ℝ-cong e3 ≈ℝ-refl))

    engine : InBand sxE bt
    engine =
      prod-band X Y Xb Yb (negℝ l) L (negℝ m) M u ef eg Ef Eg
        0≤L 0≤M 0≤Xb 0≤Yb 0≤u 0≤Ef 0≤Eg
        bx by bef beg (band-negˡ l L bl) (band-negˡ m M bm)
