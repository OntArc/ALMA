------------------------------------------------------------------------
-- Multiplicativity of the exponential across the sign split
--
-- 指数跨符号分界的乘性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Exp.AddMixed where

open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; negℝ; _+ℝ_)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; +ℝ-identityˡ; +ℝ-inverseʳ; negℝ-negℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-cong; expℝ-pos)
open import Real.Interval.Elementary.ExpNeg using (expInv; nonNeg-neg)
open import Real.Interval.Elementary.ExpSigned using
  (0<-negℝ; expℝ'; expℝ'-add-nonneg; expℝ'-add-neg; expInv-same; expℝ-same
  ; sum-neg)
open import Real.Interval.Exp.AddReal using (0≤add; expℝ-add-real)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-assoc; *ℝ-comm; *ℝ-identityʳ)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using (+ℝ-cong; pos*pos)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ; <⇒¬≤ℝ; ≤ℝ-resp-≈)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-cong; recipℝ-mul)
open import Real.Interval.Reasoning.Equiv

------------------------------------------------------------------------
-- Cancelling a positive factor on the right
--
-- 消去右侧的正因子

-- A product equal to C determines A once the positive right factor is
-- multiplied away by its reciprocal.
--
-- 乘积等于 C 时，用右因子的倒数乘回去就定出了 A。
cancel-right :
  (A B C : RealI) (0<B : 0ℝ <ℝ B) →
  A *ℝ B ≈ℝ C → A ≈ℝ C *ℝ recipℝ B 0<B
cancel-right A B C 0<B h =
  beginℝ
    A
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-identityʳ A) ⟩
    A *ℝ 1ℝ
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-inverse-pos B 0<B)) ⟩
    A *ℝ (B *ℝ recipℝ B 0<B)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc A B (recipℝ B 0<B)) ⟩
    (A *ℝ B) *ℝ recipℝ B 0<B
      ≈ℝ⟨ *ℝ-cong h ≈ℝ-refl ⟩
    C *ℝ recipℝ B 0<B
  ∎ℝ

------------------------------------------------------------------------
-- Cancelling an added summand
--
-- 消去一个相加项

-- Adding y and then removing x leaves y.
--
-- 先加 y 再去掉 x，剩下 y。
sum-cancel : (x y : RealI) → (x +ℝ y) +ℝ negℝ x ≈ℝ y
sum-cancel x y =
  beginℝ
    (x +ℝ y) +ℝ negℝ x
      ≈ℝ⟨ +ℝ-assoc x y (negℝ x) ⟩
    x +ℝ (y +ℝ negℝ x)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-comm y (negℝ x)) ⟩
    x +ℝ (negℝ x +ℝ y)
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc x (negℝ x) y) ⟩
    (x +ℝ negℝ x) +ℝ y
      ≈ℝ⟨ +ℝ-cong (+ℝ-inverseʳ x) ≈ℝ-refl ⟩
    0ℝ +ℝ y
      ≈ℝ⟨ +ℝ-identityˡ y ⟩
    y
  ∎ℝ

-- The negation of a sum plus its second summand is the negation of the
-- first summand.
--
-- 和的相反数再加上第二个加数，等于第一个加数的相反数。
neg-sum-cancel : (x y : RealI) → negℝ (x +ℝ y) +ℝ y ≈ℝ negℝ x
neg-sum-cancel x y =
  beginℝ
    negℝ (x +ℝ y) +ℝ y
      ≈ℝ⟨ +ℝ-cong (negℝ-+-distrib x y) ≈ℝ-refl ⟩
    (negℝ x +ℝ negℝ y) +ℝ y
      ≈ℝ⟨ +ℝ-cong (+ℝ-comm (negℝ x) (negℝ y)) ≈ℝ-refl ⟩
    (negℝ y +ℝ negℝ x) +ℝ y
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (negℝ-negℝ y)) ⟩
    (negℝ y +ℝ negℝ x) +ℝ negℝ (negℝ y)
      ≈ℝ⟨ sum-cancel (negℝ y) (negℝ x) ⟩
    negℝ x
  ∎ℝ

-- The negation of a sum only depends on the summands through their sum.
--
-- 和的相反数只通过两加数之和依赖于它们。
neg-sum-comm : (x y : RealI) → negℝ (x +ℝ y) ≈ℝ negℝ (y +ℝ x)
neg-sum-comm x y =
  beginℝ
    negℝ (x +ℝ y)
      ≈ℝ⟨ negℝ-+-distrib x y ⟩
    negℝ x +ℝ negℝ y
      ≈ℝ⟨ +ℝ-comm (negℝ x) (negℝ y) ⟩
    negℝ y +ℝ negℝ x
      ≈ℝ⟨ ≈ℝ-sym (negℝ-+-distrib y x) ⟩
    negℝ (y +ℝ x)
  ∎ℝ

------------------------------------------------------------------------
-- One negative and one non-negative argument, non-negative sum
--
-- 一负一非负，和非负

-- The product step: the sum with the negated argument cancels back.
--
-- 乘积一步：与相反数相加后抵消回去。
prod-step :
  (x y : RealI) (0≤nx : 0ℝ ≤ℝ negℝ x)
  (0≤s : 0ℝ ≤ℝ (x +ℝ y)) (0≤y : 0ℝ ≤ℝ y) →
  expℝ (x +ℝ y) 0≤s *ℝ expℝ (negℝ x) 0≤nx ≈ℝ expℝ y 0≤y
prod-step x y 0≤nx 0≤s 0≤y =
  beginℝ
    expℝ (x +ℝ y) 0≤s *ℝ expℝ (negℝ x) 0≤nx
      ≈ℝ⟨ ≈ℝ-sym (expℝ-add-real (x +ℝ y) 0≤s (negℝ x) 0≤nx) ⟩
    expℝ ((x +ℝ y) +ℝ negℝ x) (0≤add (x +ℝ y) (negℝ x) 0≤s 0≤nx)
      ≈ℝ⟨ expℝ-cong ((x +ℝ y) +ℝ negℝ x) y
             (0≤add (x +ℝ y) (negℝ x) 0≤s 0≤nx) 0≤y (sum-cancel x y) ⟩
    expℝ y 0≤y
  ∎ℝ

-- Multiplying by the value at the negated argument inverts the reciprocal.
--
-- 乘以相反数处的值即消去那个倒数。
add-mixed-neg-pos :
  (x y : RealI) (0≤nx : 0ℝ ≤ℝ negℝ x)
  (0≤s : 0ℝ ≤ℝ (x +ℝ y)) (0≤y : 0ℝ ≤ℝ y) →
  expℝ (x +ℝ y) 0≤s
  ≈ℝ expInv (negℝ x) 0≤nx *ℝ expℝ y 0≤y
add-mixed-neg-pos x y 0≤nx 0≤s 0≤y =
  ≈ℝ-trans
    (cancel-right (expℝ (x +ℝ y) 0≤s) (expℝ (negℝ x) 0≤nx)
      (expℝ y 0≤y) (expℝ-pos (negℝ x) 0≤nx)
      (prod-step x y 0≤nx 0≤s 0≤y))
    (*ℝ-comm (expℝ y 0≤y)
      (recipℝ (expℝ (negℝ x) 0≤nx) (expℝ-pos (negℝ x) 0≤nx)))

------------------------------------------------------------------------
-- One negative and one non-negative argument, negative sum
--
-- 一负一非负，和为负

-- The value at the negated sum times the second value is the value at the
-- negated first argument, both arguments of the sum being non-negative.
--
-- 相反和处的值与第二个值之积等于相反首自变量处的值：和的两个自变量都非负。
neg-sum-step :
  (x y : RealI) (0≤nx : 0ℝ ≤ℝ negℝ x)
  (0≤y : 0ℝ ≤ℝ y) (0≤ns : 0ℝ ≤ℝ negℝ (x +ℝ y)) →
  expℝ (negℝ (x +ℝ y)) 0≤ns *ℝ expℝ y 0≤y ≈ℝ expℝ (negℝ x) 0≤nx
neg-sum-step x y 0≤nx 0≤y 0≤ns =
  beginℝ
    expℝ (negℝ (x +ℝ y)) 0≤ns *ℝ expℝ y 0≤y
      ≈ℝ⟨ ≈ℝ-sym (expℝ-add-real (negℝ (x +ℝ y)) 0≤ns y 0≤y) ⟩
    expℝ (negℝ (x +ℝ y) +ℝ y)
      (0≤add (negℝ (x +ℝ y)) y 0≤ns 0≤y)
      ≈ℝ⟨ expℝ-cong (negℝ (x +ℝ y) +ℝ y) (negℝ x)
             (0≤add (negℝ (x +ℝ y)) y 0≤ns 0≤y) 0≤nx
             (neg-sum-cancel x y) ⟩
    expℝ (negℝ x) 0≤nx
  ∎ℝ

-- Taking reciprocals turns the product step into the value at the negated
-- first argument times the second value.
--
-- 取倒数把乘积一步变成相反首自变量处的值乘第二个值。
recip-step :
  (A Y B' : RealI) (0<A : 0ℝ <ℝ A) (0<Y : 0ℝ <ℝ Y)
  (0<B' : 0ℝ <ℝ B') → A *ℝ Y ≈ℝ B' →
  recipℝ B' 0<B' *ℝ Y ≈ℝ recipℝ A 0<A
recip-step A Y B' 0<A 0<Y 0<B' h =
  beginℝ
    recipℝ B' 0<B' *ℝ Y
      ≈ℝ⟨ *ℝ-cong
             (≈ℝ-trans
               (recipℝ-cong B' (A *ℝ Y) 0<B' (pos*pos A Y 0<A 0<Y) (≈ℝ-sym h))
               (recipℝ-mul A Y 0<A 0<Y)) ≈ℝ-refl ⟩
    (recipℝ A 0<A *ℝ recipℝ Y 0<Y) *ℝ Y
      ≈ℝ⟨ *ℝ-assoc (recipℝ A 0<A) (recipℝ Y 0<Y) Y ⟩
    recipℝ A 0<A *ℝ (recipℝ Y 0<Y *ℝ Y)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
             (≈ℝ-trans (*ℝ-comm (recipℝ Y 0<Y) Y)
               (*ℝ-inverse-pos Y 0<Y)) ⟩
    recipℝ A 0<A *ℝ 1ℝ
      ≈ℝ⟨ *ℝ-identityʳ (recipℝ A 0<A) ⟩
    recipℝ A 0<A
  ∎ℝ

-- The mixed case with negative sum: the exponential of the sum is the
-- reciprocal of the value at the negated sum.
--
-- 和为负的混合情形：和处的指数是相反和处值的倒数。
add-mixed-neg-pos-neg :
  (x y : RealI) (0≤nx : 0ℝ ≤ℝ negℝ x)
  (0≤y : 0ℝ ≤ℝ y) (0≤ns : 0ℝ ≤ℝ negℝ (x +ℝ y)) →
  expInv (negℝ (x +ℝ y)) 0≤ns
  ≈ℝ expInv (negℝ x) 0≤nx *ℝ expℝ y 0≤y
add-mixed-neg-pos-neg x y 0≤nx 0≤y 0≤ns =
  ≈ℝ-sym (recip-step (expℝ (negℝ (x +ℝ y)) 0≤ns) (expℝ y 0≤y)
    (expℝ (negℝ x) 0≤nx)
    (expℝ-pos (negℝ (x +ℝ y)) 0≤ns) (expℝ-pos y 0≤y)
    (expℝ-pos (negℝ x) 0≤nx)
    (neg-sum-step x y 0≤nx 0≤y 0≤ns))

------------------------------------------------------------------------
-- One non-negative and one negative argument
--
-- 一非负一负

-- The first mirrored case: the sum is non-negative, and the two factors
-- are exchanged.
--
-- 第一个镜像情形：和非负，两个因子互换。
add-mixed-pos-neg :
  (x y : RealI) (0≤x : 0ℝ ≤ℝ x) (0≤ny : 0ℝ ≤ℝ negℝ y)
  (0≤s : 0ℝ ≤ℝ (x +ℝ y)) (0≤s' : 0ℝ ≤ℝ (y +ℝ x)) →
  expℝ (x +ℝ y) 0≤s
  ≈ℝ expℝ x 0≤x *ℝ expInv (negℝ y) 0≤ny
add-mixed-pos-neg x y 0≤x 0≤ny 0≤s 0≤s' =
  beginℝ
    expℝ (x +ℝ y) 0≤s
      ≈ℝ⟨ expℝ-cong (x +ℝ y) (y +ℝ x) 0≤s 0≤s' (+ℝ-comm x y) ⟩
    expℝ (y +ℝ x) 0≤s'
      ≈ℝ⟨ add-mixed-neg-pos y x 0≤ny 0≤s' 0≤x ⟩
    expInv (negℝ y) 0≤ny *ℝ expℝ x 0≤x
      ≈ℝ⟨ *ℝ-comm (expInv (negℝ y) 0≤ny) (expℝ x 0≤x) ⟩
    expℝ x 0≤x *ℝ expInv (negℝ y) 0≤ny
  ∎ℝ

-- The second mirrored case: the sum is negative, and the reciprocals are
-- exchanged.
--
-- 第二个镜像情形：和为负，两个倒数互换。
add-mixed-pos-neg-neg :
  (x y : RealI) (0≤x : 0ℝ ≤ℝ x) (0≤ny : 0ℝ ≤ℝ negℝ y)
  (0≤ns : 0ℝ ≤ℝ negℝ (x +ℝ y)) (0≤ns' : 0ℝ ≤ℝ negℝ (y +ℝ x)) →
  expInv (negℝ (x +ℝ y)) 0≤ns
  ≈ℝ expℝ x 0≤x *ℝ expInv (negℝ y) 0≤ny
add-mixed-pos-neg-neg x y 0≤x 0≤ny 0≤ns 0≤ns' =
  beginℝ
    expInv (negℝ (x +ℝ y)) 0≤ns
      ≈ℝ⟨ recipℝ-cong (expℝ (negℝ (x +ℝ y)) 0≤ns)
             (expℝ (negℝ (y +ℝ x)) 0≤ns')
             (expℝ-pos (negℝ (x +ℝ y)) 0≤ns)
             (expℝ-pos (negℝ (y +ℝ x)) 0≤ns')
             (expℝ-cong (negℝ (x +ℝ y)) (negℝ (y +ℝ x)) 0≤ns 0≤ns'
               (neg-sum-comm x y)) ⟩
    expInv (negℝ (y +ℝ x)) 0≤ns'
      ≈ℝ⟨ add-mixed-neg-pos-neg y x 0≤ny 0≤x 0≤ns' ⟩
    expInv (negℝ y) 0≤ny *ℝ expℝ x 0≤x
      ≈ℝ⟨ *ℝ-comm (expInv (negℝ y) 0≤ny) (expℝ x 0≤x) ⟩
    expℝ x 0≤x *ℝ expInv (negℝ y) 0≤ny
  ∎ℝ

------------------------------------------------------------------------
-- The addition law on the whole line
--
-- 全直线上的加法律

-- Multiplicativity of the exponential for the four sign combinations the
-- two arguments can take. The two combinations whose sum has the opposite
-- sign to what the combination forces are excluded by the sign data.
--
-- 指数对两自变量的四种符号组合乘性成立：组合强制出的和符号与实际所给相反的两
-- 种由符号数据排除。
expℝ'-add :
  (x y : RealI) (sx : (0ℝ ≤ℝ x) ⊎ (x <ℝ 0ℝ))
  (sy : (0ℝ ≤ℝ y) ⊎ (y <ℝ 0ℝ))
  (s : (0ℝ ≤ℝ (x +ℝ y)) ⊎ ((x +ℝ y) <ℝ 0ℝ)) →
  expℝ' (x +ℝ y) s ≈ℝ expℝ' x sx *ℝ expℝ' y sy
expℝ'-add x y (inj₁ 0≤x) (inj₁ 0≤y) (inj₁ 0≤s) =
  ≈ℝ-trans (expℝ-same (x +ℝ y) 0≤s (0≤add x y 0≤x 0≤y))
    (expℝ'-add-nonneg x y 0≤x 0≤y)
expℝ'-add x y (inj₁ 0≤x) (inj₁ 0≤y) (inj₂ s<0) =
  ⊥-elim ((<⇒¬≤ℝ s<0) (0≤add x y 0≤x 0≤y))
expℝ'-add x y (inj₁ 0≤x) (inj₂ y<0) (inj₁ 0≤s) =
  add-mixed-pos-neg x y 0≤x (nonNeg-neg y (<⇒≤ℝ y<0)) 0≤s
    (≤ℝ-resp-≈ ≈ℝ-refl (+ℝ-comm x y) 0≤s)
expℝ'-add x y (inj₁ 0≤x) (inj₂ y<0) (inj₂ s<0) =
  add-mixed-pos-neg-neg x y 0≤x (nonNeg-neg y (<⇒≤ℝ y<0))
    (nonNeg-neg (x +ℝ y) (<⇒≤ℝ s<0))
    (≤ℝ-resp-≈ ≈ℝ-refl (neg-sum-comm x y)
      (nonNeg-neg (x +ℝ y) (<⇒≤ℝ s<0)))
expℝ'-add x y (inj₂ x<0) (inj₁ 0≤y) (inj₁ 0≤s) =
  add-mixed-neg-pos x y (nonNeg-neg x (<⇒≤ℝ x<0)) 0≤s 0≤y
expℝ'-add x y (inj₂ x<0) (inj₁ 0≤y) (inj₂ s<0) =
  add-mixed-neg-pos-neg x y (nonNeg-neg x (<⇒≤ℝ x<0)) 0≤y
    (nonNeg-neg (x +ℝ y) (<⇒≤ℝ s<0))
expℝ'-add x y (inj₂ x<0) (inj₂ y<0) (inj₁ 0≤s) =
  ⊥-elim ((<⇒¬≤ℝ (sum-neg x y x<0 y<0)) 0≤s)
expℝ'-add x y (inj₂ x<0) (inj₂ y<0) (inj₂ s<0) =
  ≈ℝ-trans
    (expInv-same (negℝ (x +ℝ y))
      (nonNeg-neg (x +ℝ y) (<⇒≤ℝ s<0))
      (nonNeg-neg (x +ℝ y) (<⇒≤ℝ (sum-neg x y x<0 y<0))))
    (expℝ'-add-neg x y x<0 y<0)
