------------------------------------------------------------------------
-- The derivative of the square root
--
-- 平方根的导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Sqrt where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _*_; _<_; _≤_; positive; NonZero)
open import Data.Rational.Base using (1/_; _-_)
open import Data.Rational.Properties as ℚP using
  (<⇒≤; ≤-refl; *-zeroˡ; *-comm; *-inverseˡ; +-comm; pos⇒nonZero; 1/pos⇒pos
  ; positive⁻¹; pos*pos⇒pos)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (rat-shrink)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-comm; +ℝ-assoc; +ℝ-identityˡ; +ℝ-identityʳ; +ℝ-inverseʳ; negℝ-negℝ
  ; sub-add-cancelℝ) renaming (-ℝ-anti to neg-swap)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.DensityArch using (dense)
open import Real.Interval.Derivative.Affine using (shift-cancel)
open import Real.Interval.Derivative.Core using (add-sub-self)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.LogArith using (pos-add; pos-sum; diff-mul)
open import Real.Interval.Derivative.Mul using (sub-cong)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Embed using (embedℚ-*; embedℚ-cong)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-identityˡ; *ℝ-identityʳ; *ℝ-distribˡ-+; *ℝ-zeroʳ)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Uniqueness using (inverse-unique)
open import Real.Interval.Mul.Order using
  (*ℝ-nonNeg; *ℝ-≤-mono; ≈-neg; ≈-<-respʳ; pos*pos; +ℝ-cong; *ℝ-neg)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-neg; <⇒≤ℝ; ≤ℝ-refl; ≤ℝ-antisym; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-self-add)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLaws using (≈-<-resp)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.RecipOrder using (inv-right; recipℝ-antitone-of)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≈ℝ⟨_⟩≤_; _≤ℝ⟨_⟩_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (sq-widen; embedℚ-reflect; embedℚ-≤)
open import Real.Interval.Sqrt.Core using
  (sqrtℝ; sqrt-upper; sqrt-least; sqrt-nonNeg)
open import Real.Interval.Sqrt.Laws using (sqrt-mono; sqrt-pos; sqrt-square)

------------------------------------------------------------------------
-- Differences with ordered ends
--
-- 端点有序时之差

-- Peeling the survival step: the difference, with its subtrahend added
-- back, still stays below that subtrahend.
--
-- 拆出存活步：差加回减数后仍不超过该减数。
subtract-le : (x y : RealI) → x ≤ℝ y → (x -ℝ y) +ℝ y ≤ℝ y
subtract-le x y x≤y = ≤ℝ-resp-≈ (≈ℝ-sym (sub-add-cancelℝ x y)) ≈ℝ-refl x≤y

-- A difference taken against the order is nonpositive.
--
-- 与序相抵的差为非正。
sub-nonPos : (x y : RealI) → x ≤ℝ y → x -ℝ y ≤ℝ 0ℝ
sub-nonPos x y x≤y =
  ≤ℝ-resp-≈
    (beginℝ
       ((x -ℝ y) +ℝ y) +ℝ negℝ y
         ≈ℝ⟨ +ℝ-assoc (x -ℝ y) y (negℝ y) ⟩
       (x -ℝ y) +ℝ (y +ℝ negℝ y)
         ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-inverseʳ y) ⟩
       (x -ℝ y) +ℝ 0ℝ
         ≈ℝ⟨ +ℝ-identityʳ (x -ℝ y) ⟩
       x -ℝ y
         ∎ℝ)
    (+ℝ-inverseʳ y)
    (≤ℝ-+-mono {z = negℝ y} (subtract-le x y x≤y))

------------------------------------------------------------------------
-- The difference of two reciprocals
--
-- 两个倒数之差

-- Each reciprocal is first rewritten against the other's factor, so that
-- both products share `recipℝ a 0<a *ℝ recipℝ b 0<b` and `diff-mul` applies.
--
-- 两个倒数先各自乘回对方的因数，使两项共含
-- `recipℝ a 0<a *ℝ recipℝ b 0<b`，从而可用 `diff-mul` 提出公因子。
recip-formˡ :
  (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) →
  recipℝ a 0<a ≈ℝ (recipℝ a 0<a *ℝ recipℝ b 0<b) *ℝ b
recip-formˡ a b 0<a 0<b =
  beginℝ
    recipℝ a 0<a
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-identityʳ (recipℝ a 0<a)) ⟩
    recipℝ a 0<a *ℝ 1ℝ
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (inv-right b 0<b)) ⟩
    recipℝ a 0<a *ℝ (recipℝ b 0<b *ℝ b)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (recipℝ a 0<a) (recipℝ b 0<b) b) ⟩
    (recipℝ a 0<a *ℝ recipℝ b 0<b) *ℝ b
      ∎ℝ

-- The second reciprocal rewritten against the shared product and `a`,
-- the mirror of `recip-formˡ`.
--
-- 第二个倒数按共享乘积与 `a` 重写，是 `recip-formˡ` 的镜像。
recip-formʳ :
  (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) →
  recipℝ b 0<b ≈ℝ (recipℝ a 0<a *ℝ recipℝ b 0<b) *ℝ a
recip-formʳ a b 0<a 0<b =
  beginℝ
    recipℝ b 0<b
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-identityʳ (recipℝ b 0<b)) ⟩
    recipℝ b 0<b *ℝ 1ℝ
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (inv-right a 0<a)) ⟩
    recipℝ b 0<b *ℝ (recipℝ a 0<a *ℝ a)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (recipℝ b 0<b) (recipℝ a 0<a) a) ⟩
    (recipℝ b 0<b *ℝ recipℝ a 0<a) *ℝ a
      ≈ℝ⟨ *ℝ-cong (*ℝ-comm (recipℝ b 0<b) (recipℝ a 0<a)) ≈ℝ-refl ⟩
    (recipℝ a 0<a *ℝ recipℝ b 0<b) *ℝ a
      ∎ℝ

-- The difference of two reciprocals factors through the shared product
-- and the difference of the operands.
--
-- 两个倒数之差经共享乘积与两个操作数之差提出。
recip-diff :
  (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) →
  recipℝ a 0<a -ℝ recipℝ b 0<b
    ≈ℝ (recipℝ a 0<a *ℝ recipℝ b 0<b) *ℝ (b -ℝ a)
recip-diff a b 0<a 0<b =
  beginℝ
    recipℝ a 0<a -ℝ recipℝ b 0<b
      ≈ℝ⟨ sub-cong (recipℝ a 0<a)
            ((recipℝ a 0<a *ℝ recipℝ b 0<b) *ℝ b)
            (recipℝ b 0<b)
            ((recipℝ a 0<a *ℝ recipℝ b 0<b) *ℝ a)
            (recip-formˡ a b 0<a 0<b) (recip-formʳ a b 0<a 0<b) ⟩
    (recipℝ a 0<a *ℝ recipℝ b 0<b) *ℝ b
      -ℝ (recipℝ a 0<a *ℝ recipℝ b 0<b) *ℝ a
      ≈ℝ⟨ sub-cong ((recipℝ a 0<a *ℝ recipℝ b 0<b) *ℝ b)
            (b *ℝ (recipℝ a 0<a *ℝ recipℝ b 0<b))
            ((recipℝ a 0<a *ℝ recipℝ b 0<b) *ℝ a)
            (a *ℝ (recipℝ a 0<a *ℝ recipℝ b 0<b))
            (*ℝ-comm (recipℝ a 0<a *ℝ recipℝ b 0<b) b)
            (*ℝ-comm (recipℝ a 0<a *ℝ recipℝ b 0<b) a) ⟩
    b *ℝ (recipℝ a 0<a *ℝ recipℝ b 0<b)
      -ℝ a *ℝ (recipℝ a 0<a *ℝ recipℝ b 0<b)
      ≈ℝ⟨ ≈ℝ-sym (diff-mul b a (recipℝ a 0<a *ℝ recipℝ b 0<b)) ⟩
    (b -ℝ a) *ℝ (recipℝ a 0<a *ℝ recipℝ b 0<b)
      ≈ℝ⟨ *ℝ-comm (b -ℝ a) (recipℝ a 0<a *ℝ recipℝ b 0<b) ⟩
    (recipℝ a 0<a *ℝ recipℝ b 0<b) *ℝ (b -ℝ a)
      ∎ℝ

------------------------------------------------------------------------
-- Multiplying a fixed factor on the left preserves the order
--
-- 左乘固定因子保持序

mul-monoˡ-≤ : (x y z : RealI) → x ≤ℝ y → 0ℝ ≤ℝ z → z *ℝ x ≤ℝ z *ℝ y
mul-monoˡ-≤ x y z x≤y 0≤z =
  ≤ℝ-resp-≈ (≈ℝ-sym (*ℝ-comm z x)) (≈ℝ-sym (*ℝ-comm z y))
    (*ℝ-≤-mono x y z x≤y 0≤z)

------------------------------------------------------------------------
-- The product of three rationals under the embedding
--
-- 三个有理数之积的嵌入

-- The embedding of a triple product is the product of the embeddings.
--
-- 三重积的嵌入等于三个嵌入之积。
embedℚ-mul3 : (p q r : ℚ)
            → embedℚ (p * (q * r)) ≈ℝ embedℚ p *ℝ (embedℚ q *ℝ embedℚ r)
embedℚ-mul3 p q r =
  beginℝ
    embedℚ (p * (q * r))
      ≈ℝ⟨ embedℚ-* p (q * r) ⟩
    embedℚ p *ℝ embedℚ (q * r)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (embedℚ-* q r) ⟩
    embedℚ p *ℝ (embedℚ q *ℝ embedℚ r)
      ∎ℝ

------------------------------------------------------------------------
-- Differences of products
--
-- 乘积之差

-- Multiplication distributes over a difference.
--
-- 乘法对差分配。
mul-diff : (z x w : RealI) → z *ℝ (x -ℝ w) ≈ℝ z *ℝ x -ℝ z *ℝ w
mul-diff z x w =
  beginℝ
    z *ℝ (x -ℝ w)
      ≈ℝ⟨ *ℝ-distribˡ-+ z x (negℝ w) ⟩
    z *ℝ x +ℝ z *ℝ negℝ w
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (*ℝ-neg z w) ⟩
    z *ℝ x +ℝ negℝ (z *ℝ w)
      ∎ℝ

------------------------------------------------------------------------
-- Rotating the middle factor of a triple product
--
-- 三元乘积中间因子的轮换

-- Three factors may be reordered inside the product.
--
-- 三个因子可在积内换序。
mul-three-comm : (a b c : RealI) → (a *ℝ b) *ℝ c ≈ℝ a *ℝ (c *ℝ b)
mul-three-comm a b c =
  beginℝ
    (a *ℝ b) *ℝ c
      ≈ℝ⟨ *ℝ-assoc a b c ⟩
    a *ℝ (b *ℝ c)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm b c) ⟩
    a *ℝ (c *ℝ b)
      ∎ℝ

------------------------------------------------------------------------
-- Congruence of the square root
--
-- 平方根的同余

-- Each direction uses only `sqrt-least` and `sqrt-upper`, so the membership
-- predicate never has to mention the positivity witness.
--
-- 每个方向只用 `sqrt-least` 与 `sqrt-upper`，成员谓词因此无需提及正性证据。
sqrt-cong-fwd : (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) → a ≈ℝ b
              → sqrtℝ a 0<a ≤ℝ sqrtℝ b 0<b
sqrt-cong-fwd a b 0<a 0<b a≈b =
  sqrt-least a 0<a (sqrtℝ b 0<b)
    (λ x (0≤x , xx<a) → sqrt-upper b 0<b x (0≤x , ≈-<-respʳ a≈b xx<a))

-- Equal operands order their square roots the same way, backwards side.
--
-- 相等的操作数给出同序的平方根，反向一侧。
sqrt-cong-bwd : (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) → a ≈ℝ b
              → sqrtℝ b 0<b ≤ℝ sqrtℝ a 0<a
sqrt-cong-bwd a b 0<a 0<b a≈b =
  sqrt-cong-fwd b a 0<b 0<a (≈ℝ-sym a≈b)

-- The square root respects equality of positive operands.
--
-- 平方根尊重正操作数之间的相等。
sqrt-cong : (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) → a ≈ℝ b
          → sqrtℝ a 0<a ≈ℝ sqrtℝ b 0<b
sqrt-cong a b 0<a 0<b a≈b = ≤ℝ-antisym
  (sqrt-cong-fwd a b 0<a 0<b a≈b)
  (sqrt-cong-bwd a b 0<a 0<b a≈b)

------------------------------------------------------------------------
-- A rational square strictly below the point
--
-- 严格位于该点下方的有理平方

-- Density yields a rational inside the point; widening the square twice
-- shrinks it while its square stays below that rational.
--
-- 稠密性给出点内的有理数；两次向下展宽把它换小，其平方仍低于该有理数。
floor-probe : (y : RealI) (0<y : 0ℝ <ℝ y)
            → Σ ℚ (λ q → (0ℝ <ℝ embedℚ q) × (embedℚ q <ℝ y))
floor-probe y 0<y = dense {x = 0ℝ} {y = y} 0<y

-- The rational that the density probe places below `y`.
--
-- 稠密性探针放在 `y` 下方的那个有理数。
floor-q : (y : RealI) (0<y : 0ℝ <ℝ y) → ℚ
floor-q y 0<y = proj₁ (floor-probe y 0<y)

-- The probe rational is positive.
--
-- 该探针有理数为正。
floor-0<q : (y : RealI) (0<y : 0ℝ <ℝ y) → 0ℚ < floor-q y 0<y
floor-0<q y 0<y =
  embedℚ-reflect 0ℚ (floor-q y 0<y)
    (proj₁ (proj₂ (floor-probe y 0<y)))

-- The probe rational stays below `y`.
--
-- 该探针有理数位于 `y` 之下。
floor-q<y : (y : RealI) (0<y : 0ℝ <ℝ y)
         → embedℚ (floor-q y 0<y) <ℝ y
floor-q<y y 0<y = proj₂ (proj₂ (floor-probe y 0<y))

-- A rational square strictly below the probe rational exists.
--
-- 存在严格位于该探针有理数下方的有理平方。
floor-wid : (y : RealI) (0<y : 0ℝ <ℝ y)
          → Σ ℚ (λ r → (0ℚ < r) × (r * r < floor-q y 0<y))
floor-wid y 0<y =
  sq-widen 0ℚ (floor-q y 0<y) (≤-refl {0ℚ})
    (subst (λ z → z < floor-q y 0<y) (sym (*-zeroˡ 0ℚ)) (floor-0<q y 0<y))

-- The rational whose square sits below the probe rational.
--
-- 其平方位于探针有理数下方的那个有理数。
floor-r : (y : RealI) (0<y : 0ℝ <ℝ y) → ℚ
floor-r y 0<y = proj₁ (floor-wid y 0<y)

-- The square-root witness is positive.
--
-- 平方根见证为正。
floor-0<r : (y : RealI) (0<y : 0ℝ <ℝ y) → 0ℚ < floor-r y 0<y
floor-0<r y 0<y = proj₁ (proj₂ (floor-wid y 0<y))

-- The witness squares below the probe rational.
--
-- 该见证的平方低于探针有理数。
floor-rr<q : (y : RealI) (0<y : 0ℝ <ℝ y)
           → floor-r y 0<y * floor-r y 0<y < floor-q y 0<y
floor-rr<q y 0<y = proj₂ (proj₂ (floor-wid y 0<y))

-- Every positive real dominates a rational square, the bracket that the
-- square root consumes.
--
-- 每个正实数都压住某个有理平方，即平方根所消费的括号。
floor : (y : RealI) (0<y : 0ℝ <ℝ y)
      → Σ ℚ (λ r → (0ℚ < r) × (embedℚ r *ℝ embedℚ r <ℝ y))
floor y 0<y =
  floor-r y 0<y , floor-0<r y 0<y ,
  ≈-<-resp (embedℚ-* (floor-r y 0<y) (floor-r y 0<y))
    (<-trans (embedℚ-mono (floor-r y 0<y * floor-r y 0<y) (floor-q y 0<y)
      (floor-rr<q y 0<y)) (floor-q<y y 0<y))

------------------------------------------------------------------------
-- The derivative at a positive point
--
-- 正点处的导数

module SqrtDeriv (y : RealI) (0<y : 0ℝ <ℝ y) where

  ----------------------------------------------------------------------
  -- The point, its root, and the increments
  --
  -- 该点、其根与增量

  s : RealI
  s = sqrtℝ y 0<y

  0<s : 0ℝ <ℝ s
  0<s = sqrt-pos y 0<y

  0≤s : 0ℝ ≤ℝ s
  0≤s = sqrt-nonNeg y 0<y

  ss≈y : s *ℝ s ≈ℝ y
  ss≈y = sqrt-square y 0<y

  -- The candidate limit is the reciprocal of the doubled root, that is `1/(2√y)`
  --
  -- 候选极限是两根之和的倒数，即 `1/(2√y)`
  l : RealI
  l = recipℝ (s +ℝ s) (pos-sum s s 0<s 0<s)

  0<l : 0ℝ <ℝ l
  0<l = recipℝ-pos (s +ℝ s) (pos-sum s s 0<s 0<s)

  0≤l : 0ℝ ≤ℝ l
  0≤l = <⇒≤ℝ 0<l

  s' : (h : RealI) (0<h : 0ℝ <ℝ h) → RealI
  s' h 0<h = sqrtℝ (y +ℝ h) (pos-add y h 0<y (<⇒≤ℝ 0<h))

  s's≈ : (h : RealI) (0<h : 0ℝ <ℝ h) → s' h 0<h *ℝ s' h 0<h ≈ℝ (y +ℝ h)
  s's≈ h 0<h = sqrt-square (y +ℝ h) (pos-add y h 0<y (<⇒≤ℝ 0<h))

  twos' : (h : RealI) (0<h : 0ℝ <ℝ h) → RealI
  twos' h 0<h = s' h 0<h +ℝ s

  0<twos' : (h : RealI) (0<h : 0ℝ <ℝ h) → 0ℝ <ℝ twos' h 0<h
  0<twos' h 0<h =
    pos-sum (s' h 0<h) s
      (sqrt-pos (y +ℝ h) (pos-add y h 0<y (<⇒≤ℝ 0<h))) 0<s

  r' : (h : RealI) (0<h : 0ℝ <ℝ h) → RealI
  r' h 0<h = recipℝ (twos' h 0<h) (0<twos' h 0<h)

  0<r' : (h : RealI) (0<h : 0ℝ <ℝ h) → 0ℝ <ℝ r' h 0<h
  0<r' h 0<h = recipℝ-pos (twos' h 0<h) (0<twos' h 0<h)

  0≤r' : (h : RealI) (0<h : 0ℝ <ℝ h) → 0ℝ ≤ℝ r' h 0<h
  0≤r' h 0<h = <⇒≤ℝ (0<r' h 0<h)

  ----------------------------------------------------------------------
  -- The rational lower bound and its constants
  --
  -- 有理下界及其常数

  r : ℚ
  r = proj₁ (floor y 0<y)

  0<r : 0ℚ < r
  0<r = proj₁ (proj₂ (floor y 0<y))

  rr<y : embedℚ r *ℝ embedℚ r <ℝ y
  rr<y = proj₂ (proj₂ (floor y 0<y))

  er : RealI
  er = embedℚ r

  0<er : 0ℝ <ℝ er
  0<er = 0<embedℚ r 0<r

  0≤er : 0ℝ ≤ℝ er
  0≤er = <⇒≤ℝ 0<er

  er≤s : er ≤ℝ s
  er≤s = sqrt-upper y 0<y er (0≤er , rr<y)

  s≤twos : s ≤ℝ (s +ℝ s)
  s≤twos = ≤ℝ-self-add s s 0≤s

  er≤twos : er ≤ℝ (s +ℝ s)
  er≤twos = ≤ℝ-trans er≤s s≤twos

  nzr : NonZero r
  nzr = pos⇒nonZero r {{positive 0<r}}

  cc : ℚ
  cc = 1/_ r {{nzr}}

  0<cc : 0ℚ < cc
  0<cc = positive⁻¹ cc {{1/pos⇒pos r {{positive 0<r}}}}

  0≤cc : 0ℚ ≤ cc
  0≤cc = <⇒≤ 0<cc

  cc3 : ℚ
  cc3 = cc * (cc * cc)

  0<cc3 : 0ℚ < cc3
  0<cc3 = positive⁻¹ cc3
    {{pos*pos⇒pos cc {{positive 0<cc}} (cc * cc)
      {{pos*pos⇒pos cc {{positive 0<cc}} cc {{positive 0<cc}}}}}}

  0≤cc3 : 0ℚ ≤ cc3
  0≤cc3 = <⇒≤ 0<cc3

  ec : RealI
  ec = embedℚ cc

  0<ec : 0ℝ <ℝ ec
  0<ec = 0<embedℚ cc 0<cc

  0≤ec : 0ℝ ≤ℝ ec
  0≤ec = <⇒≤ℝ 0<ec

  ec3 : RealI
  ec3 = ec *ℝ (ec *ℝ ec)

  0≤ec3 : 0ℝ ≤ℝ ec3
  0≤ec3 = *ℝ-nonNeg ec (ec *ℝ ec) 0≤ec (*ℝ-nonNeg ec ec 0≤ec 0≤ec)

  ----------------------------------------------------------------------
  -- The rational bound as a reciprocal
  --
  -- 有理界作为倒数

  rp : RealI
  rp = recipℝ er 0<er

  ec*r : ec *ℝ er ≈ℝ 1ℝ
  ec*r = ≈ℝ-trans (≈ℝ-sym (embedℚ-* cc r))
    (embedℚ-cong (*-inverseˡ r {{nzr}}))

  rp*er : rp *ℝ er ≈ℝ 1ℝ
  rp*er = ≈ℝ-trans (*ℝ-comm rp er) (*ℝ-inverse-pos er 0<er)

  er*rp : er *ℝ rp ≈ℝ 1ℝ
  er*rp = ≈ℝ-trans (*ℝ-comm er rp) rp*er

  -- Quoting `embedℚ-recip` here is not an option: its statement carries the
  -- reciprocal witness as `0<embedℚ r 0<r`, and aligning that with the goal
  -- `ec ≈ℝ rp` normalizes the `_≈ℝ_` record type at the concrete point,
  -- which costs 7.3 GB. Written in the lemma's own shape the same quote takes
  -- seconds, so the reusable form of the argument is the uniqueness step.
  --
  -- 此处不宜直引 `embedℚ-recip`：其语句把倒数见证写成 `0<embedℚ r 0<r`，
  -- 与目标 `ec ≈ℝ rp` 对齐会逼检查器在具体点处归一化 `_≈ℝ_` 的 record 类型，
  -- 代价 7.3 GB；把目标写成该引理自己的形状，同一次引用只需数秒。
  -- 故论证的可复用形态取逆唯一性。
  ec≈recip : ec ≈ℝ rp
  ec≈recip = inverse-unique ec rp er ec*r er*rp

  l≤recip : l ≤ℝ recipℝ er 0<er
  l≤recip = recipℝ-antitone-of er (s +ℝ s) 0<er
    (pos-sum s s 0<s 0<s) er≤twos

  l≤ec : l ≤ℝ ec
  l≤ec = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym ec≈recip) l≤recip

  ----------------------------------------------------------------------
  -- The increment and the stretched sum
  --
  -- 增量与拉伸和

  s≤s' : (h : RealI) (0<h : 0ℝ <ℝ h) → s ≤ℝ s' h 0<h
  s≤s' h 0<h = sqrt-mono y (y +ℝ h) 0<y
    (pos-add y h 0<y (<⇒≤ℝ 0<h))
    (≤ℝ-self-add y h (<⇒≤ℝ 0<h))

  twos≤twos' : (h : RealI) (0<h : 0ℝ <ℝ h) → (s +ℝ s) ≤ℝ twos' h 0<h
  twos≤twos' h 0<h = ≤ℝ-+-mono {z = s} (s≤s' h 0<h)

  r'≤l : (h : RealI) (0<h : 0ℝ <ℝ h) → r' h 0<h ≤ℝ l
  r'≤l h 0<h =
    recipℝ-antitone-of (s +ℝ s) (twos' h 0<h)
      (pos-sum s s 0<s 0<s) (0<twos' h 0<h) (twos≤twos' h 0<h)

  r'≤ec : (h : RealI) (0<h : 0ℝ <ℝ h) → r' h 0<h ≤ℝ ec
  r'≤ec h 0<h = ≤ℝ-trans (r'≤l h 0<h) l≤ec

  ----------------------------------------------------------------------
  -- The residual algebra
  --
  -- 残差代数

  sqrt-diff-mul :
    (h : RealI) (0<h : 0ℝ <ℝ h) →
    (s' h 0<h -ℝ s) *ℝ (s' h 0<h +ℝ s) ≈ℝ h
  sqrt-diff-mul h 0<h =
    beginℝ
      (s' h 0<h -ℝ s) *ℝ (s' h 0<h +ℝ s)
        ≈ℝ⟨ diff-mul (s' h 0<h) s (s' h 0<h +ℝ s) ⟩
      s' h 0<h *ℝ (s' h 0<h +ℝ s) -ℝ s *ℝ (s' h 0<h +ℝ s)
        ≈ℝ⟨ sub-cong _ _ _ _
              (*ℝ-distribˡ-+ (s' h 0<h) (s' h 0<h) s)
              (*ℝ-distribˡ-+ s (s' h 0<h) s) ⟩
      (s' h 0<h *ℝ s' h 0<h +ℝ s' h 0<h *ℝ s)
        -ℝ (s *ℝ s' h 0<h +ℝ s *ℝ s)
        ≈ℝ⟨ sub-cong _ _ _ _
              (+ℝ-cong (s's≈ h 0<h) ≈ℝ-refl)
              (+ℝ-cong (*ℝ-comm s (s' h 0<h)) ss≈y) ⟩
      ((y +ℝ h) +ℝ s' h 0<h *ℝ s) -ℝ (s' h 0<h *ℝ s +ℝ y)
        ≈ℝ⟨ ≈ℝ-trans
          (+ℝ-cong ≈ℝ-refl (≈-neg (+ℝ-comm (s' h 0<h *ℝ s) y)))
          (shift-cancel (y +ℝ h) y (s' h 0<h *ℝ s)) ⟩
      (y +ℝ h) -ℝ y
        ≈ℝ⟨ add-sub-self y h ⟩
      h
        ∎ℝ

  diff-form : (h : RealI) (0<h : 0ℝ <ℝ h) → s' h 0<h -ℝ s ≈ℝ h *ℝ r' h 0<h
  diff-form h 0<h =
    beginℝ
      s' h 0<h -ℝ s
        ≈ℝ⟨ ≈ℝ-sym (*ℝ-identityʳ (s' h 0<h -ℝ s)) ⟩
      (s' h 0<h -ℝ s) *ℝ 1ℝ
        ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
              (≈ℝ-sym (inv-right (twos' h 0<h) (0<twos' h 0<h))) ⟩
      (s' h 0<h -ℝ s) *ℝ (r' h 0<h *ℝ twos' h 0<h)
        ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm (r' h 0<h) (twos' h 0<h)) ⟩
      (s' h 0<h -ℝ s) *ℝ (twos' h 0<h *ℝ r' h 0<h)
        ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (s' h 0<h -ℝ s) (twos' h 0<h) (r' h 0<h)) ⟩
      ((s' h 0<h -ℝ s) *ℝ twos' h 0<h) *ℝ r' h 0<h
        ≈ℝ⟨ *ℝ-cong (sqrt-diff-mul h 0<h) ≈ℝ-refl ⟩
      h *ℝ r' h 0<h
        ∎ℝ

  twos-diff : (h : RealI) (0<h : 0ℝ <ℝ h) → twos' h 0<h -ℝ (s +ℝ s) ≈ℝ h *ℝ r' h 0<h
  twos-diff h 0<h =
    beginℝ
      twos' h 0<h -ℝ (s +ℝ s)
        ≈ℝ⟨ shift-cancel (s' h 0<h) s s ⟩
      s' h 0<h -ℝ s
        ≈ℝ⟨ diff-form h 0<h ⟩
      h *ℝ r' h 0<h
        ∎ℝ

  l-diff :
    (h : RealI) (0<h : 0ℝ <ℝ h) →
    l -ℝ r' h 0<h ≈ℝ h *ℝ (l *ℝ (r' h 0<h *ℝ r' h 0<h))
  l-diff h 0<h =
    beginℝ
      l -ℝ r' h 0<h
        ≈ℝ⟨ recip-diff (s +ℝ s) (twos' h 0<h)
              (pos-sum s s 0<s 0<s) (0<twos' h 0<h) ⟩
      (l *ℝ r' h 0<h) *ℝ (twos' h 0<h -ℝ (s +ℝ s))
        ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (twos-diff h 0<h) ⟩
      (l *ℝ r' h 0<h) *ℝ (h *ℝ r' h 0<h)
        ≈ℝ⟨ *ℝ-comm (l *ℝ r' h 0<h) (h *ℝ r' h 0<h) ⟩
      (h *ℝ r' h 0<h) *ℝ (l *ℝ r' h 0<h)
        ≈ℝ⟨ *ℝ-assoc h (r' h 0<h) (l *ℝ r' h 0<h) ⟩
      h *ℝ (r' h 0<h *ℝ (l *ℝ r' h 0<h))
        ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
              (beginℝ
                 r' h 0<h *ℝ (l *ℝ r' h 0<h)
                   ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (r' h 0<h) l (r' h 0<h)) ⟩
                 (r' h 0<h *ℝ l) *ℝ r' h 0<h
                   ≈ℝ⟨ *ℝ-cong (*ℝ-comm (r' h 0<h) l) ≈ℝ-refl ⟩
                 (l *ℝ r' h 0<h) *ℝ r' h 0<h
                   ≈ℝ⟨ *ℝ-assoc l (r' h 0<h) (r' h 0<h) ⟩
                 l *ℝ (r' h 0<h *ℝ r' h 0<h)
                   ∎ℝ) ⟩
      h *ℝ (l *ℝ (r' h 0<h *ℝ r' h 0<h))
        ∎ℝ

  res-form :
    (h : RealI) (0<h : 0ℝ <ℝ h) →
    (s' h 0<h -ℝ s) -ℝ l *ℝ h ≈ℝ h *ℝ (r' h 0<h -ℝ l)
  res-form h 0<h =
    beginℝ
      (s' h 0<h -ℝ s) -ℝ l *ℝ h
        ≈ℝ⟨ sub-cong _ _ _ _ (diff-form h 0<h) (*ℝ-comm l h) ⟩
      h *ℝ r' h 0<h -ℝ h *ℝ l
        ≈ℝ⟨ ≈ℝ-sym (mul-diff h (r' h 0<h) l) ⟩
      h *ℝ (r' h 0<h -ℝ l)
        ∎ℝ

  res-neg :
    (h : RealI) (0<h : 0ℝ <ℝ h) →
    (s' h 0<h -ℝ s) -ℝ l *ℝ h
      ≈ℝ negℝ (h *ℝ (h *ℝ (l *ℝ (r' h 0<h *ℝ r' h 0<h))))
  res-neg h 0<h =
    beginℝ
      (s' h 0<h -ℝ s) -ℝ l *ℝ h
        ≈ℝ⟨ res-form h 0<h ⟩
      h *ℝ (r' h 0<h -ℝ l)
        ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (neg-swap (r' h 0<h) l) ⟩
      h *ℝ negℝ (l -ℝ r' h 0<h)
        ≈ℝ⟨ *ℝ-neg h (l -ℝ r' h 0<h) ⟩
      negℝ (h *ℝ (l -ℝ r' h 0<h))
        ≈ℝ⟨ ≈-neg (*ℝ-cong ≈ℝ-refl (l-diff h 0<h)) ⟩
      negℝ (h *ℝ (h *ℝ (l *ℝ (r' h 0<h *ℝ r' h 0<h))))
        ∎ℝ

  ----------------------------------------------------------------------
  -- The quadratic bound on the reciprocal difference
  --
  -- 倒数差的二次界

  r'r'≤ec2 :
    (h : RealI) (0<h : 0ℝ <ℝ h) → r' h 0<h *ℝ r' h 0<h ≤ℝ ec *ℝ ec
  r'r'≤ec2 h 0<h =
    beginℝ≤
      r' h 0<h *ℝ r' h 0<h
        ≤ℝ⟨ *ℝ-≤-mono (r' h 0<h) ec (r' h 0<h) (r'≤ec h 0<h) (0≤r' h 0<h) ⟩
      ec *ℝ r' h 0<h
        ≈ℝ⟨ *ℝ-comm ec (r' h 0<h) ⟩≤
      r' h 0<h *ℝ ec
        ≤ℝ⟨ *ℝ-≤-mono (r' h 0<h) ec ec (r'≤ec h 0<h) 0≤ec ⟩
      ec *ℝ ec
        ≤ℝ∎

  P-le : (h : RealI) (0<h : 0ℝ <ℝ h)
       → l *ℝ (r' h 0<h *ℝ r' h 0<h) ≤ℝ ec3
  P-le h 0<h =
    beginℝ≤
      l *ℝ (r' h 0<h *ℝ r' h 0<h)
        ≤ℝ⟨ mul-monoˡ-≤ (r' h 0<h *ℝ r' h 0<h) (ec *ℝ ec) l
              (r'r'≤ec2 h 0<h) 0≤l ⟩
      l *ℝ (ec *ℝ ec)
        ≤ℝ⟨ *ℝ-≤-mono l ec (ec *ℝ ec) l≤ec
              (*ℝ-nonNeg ec ec 0≤ec 0≤ec) ⟩
      ec *ℝ (ec *ℝ ec)
        ≤ℝ∎

  ----------------------------------------------------------------------
  -- The rational gate
  --
  -- 有理闸门

  shrink : (k : ℕ) → Σ ℕ (λ j → ε j * cc3 < ε k)
  shrink k = rat-shrink cc3 0≤cc3 (ε k) (0<ε k)

  d : (k : ℕ) → ℚ
  d k = ε (proj₁ (shrink k))

  0<d : (k : ℕ) → 0ℚ < d k
  0<d k = 0<ε (proj₁ (shrink k))

  rat-gate : (k : ℕ) → d k * cc3 < ε k
  rat-gate k = proj₂ (shrink k)

  cap : (k : ℕ) (h : RealI) → h ≤ℝ embedℚ (d k) → h *ℝ ec3 ≤ℝ embedℚ (ε k)
  cap k h h≤ =
    beginℝ≤
      h *ℝ ec3
        ≤ℝ⟨ *ℝ-≤-mono h (embedℚ (d k)) ec3 h≤ 0≤ec3 ⟩
      embedℚ (d k) *ℝ ec3
        ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (embedℚ-mul3 cc cc cc)) ⟩≤
      embedℚ (d k) *ℝ embedℚ cc3
        ≈ℝ⟨ ≈ℝ-sym (embedℚ-* (d k) cc3) ⟩≤
      embedℚ (d k * cc3)
        ≤ℝ⟨ embedℚ-≤ (d k * cc3) (ε k) (<⇒≤ (rat-gate k)) ⟩
      embedℚ (ε k)
        ≤ℝ∎

  hP-le :
    (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h) → h <ℝ embedℚ (d k)
    → h *ℝ (l *ℝ (r' h 0<h *ℝ r' h 0<h)) ≤ℝ embedℚ (ε k)
  hP-le k h 0<h h<d =
    beginℝ≤
      h *ℝ (l *ℝ (r' h 0<h *ℝ r' h 0<h))
        ≤ℝ⟨ mul-monoˡ-≤ (l *ℝ (r' h 0<h *ℝ r' h 0<h)) ec3 h
              (P-le h 0<h) (<⇒≤ℝ 0<h) ⟩
      h *ℝ ec3
        ≤ℝ⟨ cap k h (<⇒≤ℝ h<d) ⟩
      embedℚ (ε k)
        ≤ℝ∎

  hhP-le :
    (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h) → h <ℝ embedℚ (d k)
    → h *ℝ (h *ℝ (l *ℝ (r' h 0<h *ℝ r' h 0<h)))
        ≤ℝ embedℚ (ε k) *ℝ h
  hhP-le k h 0<h h<d =
    beginℝ≤
      h *ℝ (h *ℝ (l *ℝ (r' h 0<h *ℝ r' h 0<h)))
        ≈ℝ⟨ ≈ℝ-sym (mul-three-comm h (l *ℝ (r' h 0<h *ℝ r' h 0<h)) h) ⟩≤
      (h *ℝ (l *ℝ (r' h 0<h *ℝ r' h 0<h))) *ℝ h
        ≤ℝ⟨ *ℝ-≤-mono (h *ℝ (l *ℝ (r' h 0<h *ℝ r' h 0<h))) (embedℚ (ε k))
              h (hP-le k h 0<h h<d) (<⇒≤ℝ 0<h) ⟩
      embedℚ (ε k) *ℝ h
        ≤ℝ∎

  ----------------------------------------------------------------------
  -- The two sides of the residual bound
  --
  -- 残差界的两侧

  res≤0 : (h : RealI) (0<h : 0ℝ <ℝ h)
        → (s' h 0<h -ℝ s) -ℝ l *ℝ h ≤ℝ 0ℝ
  res≤0 h 0<h =
    beginℝ≤
      (s' h 0<h -ℝ s) -ℝ l *ℝ h
        ≈ℝ⟨ res-form h 0<h ⟩≤
      h *ℝ (r' h 0<h -ℝ l)
        ≤ℝ⟨ mul-monoˡ-≤ (r' h 0<h -ℝ l) 0ℝ h
              (sub-nonPos (r' h 0<h) l (r'≤l h 0<h)) (<⇒≤ℝ 0<h) ⟩
      h *ℝ 0ℝ
        ≈ℝ⟨ *ℝ-zeroʳ h ⟩≤
      0ℝ
        ≤ℝ∎

  upper :
    (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h) → h <ℝ embedℚ (d k)
    → (s' h 0<h -ℝ s) -ℝ l *ℝ h ≤ℝ embedℚ (ε k) *ℝ h
  upper k h 0<h h<d =
    beginℝ≤
      (s' h 0<h -ℝ s) -ℝ l *ℝ h
        ≤ℝ⟨ res≤0 h 0<h ⟩
      0ℝ
        ≤ℝ⟨ *ℝ-nonNeg (embedℚ (ε k)) h
              (embed-nonNeg (ε k) (<⇒≤ (0<ε k))) (<⇒≤ℝ 0<h) ⟩
      embedℚ (ε k) *ℝ h
        ≤ℝ∎

  lower :
    (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h) → h <ℝ embedℚ (d k)
    → 0ℝ -ℝ (embedℚ (ε k) *ℝ h) ≤ℝ (s' h 0<h -ℝ s) -ℝ l *ℝ h
  lower k h 0<h h<d =
    beginℝ≤
      0ℝ -ℝ (embedℚ (ε k) *ℝ h)
        ≈ℝ⟨ +ℝ-identityˡ (negℝ (embedℚ (ε k) *ℝ h)) ⟩≤
      negℝ (embedℚ (ε k) *ℝ h)
        ≤ℝ⟨ ≤ℝ-neg (hhP-le k h 0<h h<d) ⟩
      negℝ (h *ℝ (h *ℝ (l *ℝ (r' h 0<h *ℝ r' h 0<h))))
        ≈ℝ⟨ ≈ℝ-sym (res-neg h 0<h) ⟩≤
      (s' h 0<h -ℝ s) -ℝ l *ℝ h
        ≤ℝ∎

  ----------------------------------------------------------------------
  -- The residual at the vanishing point
  --
  -- 消失点处的残差

  res-cong :
    (h : RealI) (0<h : 0ℝ <ℝ h) (0≤0h : 0ℝ ≤ℝ (0ℝ +ℝ h)) →
    ((sqrtℝ (y +ℝ (0ℝ +ℝ h)) (pos-add y (0ℝ +ℝ h) 0<y 0≤0h)
      -ℝ sqrtℝ (y +ℝ 0ℝ) (pos-add y 0ℝ 0<y ≤ℝ-refl))
     -ℝ (l *ℝ h))
      ≈ℝ (s' h 0<h -ℝ s) -ℝ l *ℝ h
  res-cong h 0<h 0≤0h =
    beginℝ
      ((sqrtℝ (y +ℝ (0ℝ +ℝ h)) (pos-add y (0ℝ +ℝ h) 0<y 0≤0h)
        -ℝ sqrtℝ (y +ℝ 0ℝ) (pos-add y 0ℝ 0<y ≤ℝ-refl)) -ℝ (l *ℝ h))
        ≈ℝ⟨ +ℝ-cong
              (sub-cong _ _ _ _
                (sqrt-cong (y +ℝ (0ℝ +ℝ h)) (y +ℝ h)
                  (pos-add y (0ℝ +ℝ h) 0<y 0≤0h) (pos-add y h 0<y (<⇒≤ℝ 0<h))
                  (+ℝ-cong ≈ℝ-refl (+ℝ-identityˡ h)))
                (sqrt-cong (y +ℝ 0ℝ) y (pos-add y 0ℝ 0<y ≤ℝ-refl) 0<y
                  (+ℝ-identityʳ y)))
              ≈ℝ-refl ⟩
      ((s' h 0<h -ℝ s) -ℝ (l *ℝ h))
        ∎ℝ

  ----------------------------------------------------------------------
  -- The derivative certificate
  --
  -- 导数证书

  deriv : DerivAtʳ-dom (λ t p → sqrtℝ (y +ℝ t) (pos-add y t 0<y p)) 0ℝ ≤ℝ-refl l
  deriv k = d k , 0<d k ,
    λ h 0<h h<d 0≤0h →
      ( ≤ℝ-resp-≈ (≈ℝ-sym (res-cong h 0<h 0≤0h)) ≈ℝ-refl
          (upper k h 0<h h<d) )
      , ( ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (res-cong h 0<h 0≤0h))
          (lower k h 0<h h<d) )

------------------------------------------------------------------------
-- The square root differentiated at the zero of its shift
--
-- 平方根在其平移零点处的导数

-- The derivative of the square root at a positive point is the reciprocal of twice the root.
--
-- 平方根在正点的导数为两倍根值的倒数。
deriv-sqrt :
  (y : RealI) (0<y : 0ℝ <ℝ y) →
  DerivAtʳ-dom (λ t p → sqrtℝ (y +ℝ t) (pos-add y t 0<y p)) 0ℝ ≤ℝ-refl
    (recipℝ (SqrtDeriv.s y 0<y +ℝ SqrtDeriv.s y 0<y)
      (pos-sum (SqrtDeriv.s y 0<y) (SqrtDeriv.s y 0<y)
        (SqrtDeriv.0<s y 0<y) (SqrtDeriv.0<s y 0<y)))
deriv-sqrt y 0<y = SqrtDeriv.deriv y 0<y
