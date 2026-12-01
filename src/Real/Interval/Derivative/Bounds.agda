------------------------------------------------------------------------
-- Generic order and product tools for bounds and their scaling
--
-- 界的通用序与积工具，及其缩放
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Bounds where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _*_; _⊔_)
open import Data.Rational.Properties using
  (<⇒≤; p≤p⊔q; ⊔-comm; <-cmp; ≤-refl; ≤-reflexive)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (subst; sym; _≡_)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (rat-shrink)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using (+ℝ-identityˡ; +ℝ-comm)
open import Real.Interval.DensityArch using (dense)
open import Real.Interval.Embed using (embedℚ-*; 0ℝ<ℝ1ℝ)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Infimum using (≤ℝ-neg)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-assoc; *ℝ-identityˡ)
open import Real.Interval.Mul.Order using (≈-neg; ≈-<-respʳ; *ℝ-≤-mono; negℝ-*ℝ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLaws using (<-+mono; ≈-<-resp)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-resp-≈; <⇒≤ℝ; <-≤ℝ-trans; ≤ℝ-<trans; ≤ℝ-refl)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect; embedℚ-≤)

------------------------------------------------------------------------
-- Order facts
--
-- 序事实

-- A point lies strictly below itself plus a positive increment
--
-- 点严格低于自身加上正增量
lt-self-add : (x y : RealI) → 0ℝ <ℝ y → x <ℝ x +ℝ y
lt-self-add x y 0<y =
  ≈-<-respʳ (+ℝ-comm y x) (≈-<-resp (+ℝ-identityˡ x) (<-+mono 0ℝ y x 0<y))

-- A rational strictly above any point
--
-- 任意点之上严格更大的有理数
rat-above : (c : RealI) → Σ ℚ (λ C → c <ℝ embedℚ C)
rat-above c =
  let
    c<c+1 : c <ℝ c +ℝ 1ℝ
    c<c+1 = lt-self-add c 1ℝ 0ℝ<ℝ1ℝ

    w : Σ ℚ (λ q → (c <ℝ embedℚ q) × (embedℚ q <ℝ c +ℝ 1ℝ))
    w = dense c<c+1
  in
    proj₁ w , proj₁ (proj₂ w)

------------------------------------------------------------------------
-- Products and transport
--
-- 积与搬运

-- A negated factor passes through the product
--
-- 被取负的因子穿过乘积
mul-neg : (x y : RealI) → x *ℝ (negℝ y) ≈ℝ negℝ (x *ℝ y)
mul-neg x y =
  ≈ℝ-trans (*ℝ-comm x (negℝ y))
    (≈ℝ-trans (≈ℝ-sym (negℝ-*ℝ y x)) (≈-neg (≈ℝ-sym (*ℝ-comm x y))))

-- Transport a bound in either direction with an equality
--
-- 在等价的两端搬运界
≈⇒≤-l : (a b : RealI) → a ≈ℝ b → a ≤ℝ b
≈⇒≤-l a b a≈b = ≤ℝ-resp-≈ (≈ℝ-sym a≈b) ≈ℝ-refl (≤ℝ-refl {b})

≈⇒≤-r : (a b : RealI) → a ≈ℝ b → b ≤ℝ a
≈⇒≤-r a b a≈b = ≤ℝ-resp-≈ a≈b ≈ℝ-refl (≤ℝ-refl {a})

------------------------------------------------------------------------
-- A tolerance level that absorbs the factor
--
-- 吸收该因子的容差层

-- For a factor bounded above by a rational, some level makes the scaled
-- tolerance fit the target tolerance
--
-- 因子被有理数从上界定，则某一层使缩放后的容差落入目标容差
scale-cap : (c : RealI) (k : ℕ) (C : ℚ) (0<C : 0ℚ < C)
  (c≤C : c ≤ℝ embedℚ C) →
  Σ ℕ (λ j → c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k))
scale-cap c k C 0<C c≤C =
  let
    0≤C : 0ℚ ≤ C
    0≤C = <⇒≤ 0<C

    shrink : Σ ℕ (λ j → ε j * C < ε k)
    shrink = rat-shrink C 0≤C (ε k) (0<ε k)

    j : ℕ
    j = proj₁ shrink

    epsC : ε j * C < ε k
    epsC = proj₂ shrink

    0≤εj : 0ℚ ≤ ε j
    0≤εj = <⇒≤ (0<ε j)

    epsj-nn : 0ℝ ≤ℝ embedℚ (ε j)
    epsj-nn = embed-nonNeg (ε j) 0≤εj

    c2 : c *ℝ embedℚ (ε j) ≤ℝ embedℚ C *ℝ embedℚ (ε j)
    c2 = *ℝ-≤-mono c (embedℚ C) (embedℚ (ε j)) c≤C epsj-nn

    c2' : embedℚ C *ℝ embedℚ (ε j) ≈ℝ embedℚ (ε j) *ℝ embedℚ C
    c2' = *ℝ-comm (embedℚ C) (embedℚ (ε j))

    c3 : embedℚ (ε j) *ℝ embedℚ C ≈ℝ embedℚ (ε j * C)
    c3 = ≈ℝ-sym (embedℚ-* (ε j) C)

    c4 : embedℚ (ε j * C) ≤ℝ embedℚ (ε k)
    c4 = embedℚ-≤ (ε j * C) (ε k) (<⇒≤ epsC)

    chain : c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k)
    chain =
      beginℝ≤
        ( c *ℝ embedℚ (ε j)
        ≤ℝ⟨ c2 ⟩
          embedℚ C *ℝ embedℚ (ε j)
        ≈ℝ⟨ c2' ⟩≤
          embedℚ (ε j) *ℝ embedℚ C
        ≈ℝ⟨ c3 ⟩≤
          embedℚ (ε j * C)
        ≤ℝ⟨ c4 ⟩
          embedℚ (ε k)
        ≤ℝ∎
        )
  in
  j , chain

------------------------------------------------------------------------
-- Scaling the two sides of a certified bound
--
-- 缩放已认证界的两侧

-- A certified bound on one side is scaled by a nonnegative factor
--
-- 一侧的界被非负因子放大
scale-upper : (c : RealI) (0≤c : 0ℝ ≤ℝ c) (k j : ℕ) (h orig : RealI)
  (0≤h : 0ℝ ≤ℝ h) →
  c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k) →
  orig ≤ℝ embedℚ (ε j) *ℝ h →
  c *ℝ orig ≤ℝ embedℚ (ε k) *ℝ h
scale-upper c 0≤c k j h orig 0≤h cap b =
  let
    s0 : c *ℝ orig ≈ℝ orig *ℝ c
    s0 = *ℝ-comm c orig

    s1 : orig *ℝ c ≤ℝ (embedℚ (ε j) *ℝ h) *ℝ c
    s1 = *ℝ-≤-mono orig (embedℚ (ε j) *ℝ h) c b 0≤c

    s2 : (embedℚ (ε j) *ℝ h) *ℝ c ≈ℝ c *ℝ (embedℚ (ε j) *ℝ h)
    s2 = *ℝ-comm (embedℚ (ε j) *ℝ h) c

    s3 : c *ℝ (embedℚ (ε j) *ℝ h) ≈ℝ (c *ℝ embedℚ (ε j)) *ℝ h
    s3 = ≈ℝ-sym (*ℝ-assoc c (embedℚ (ε j)) h)

    s4 : (c *ℝ embedℚ (ε j)) *ℝ h ≤ℝ embedℚ (ε k) *ℝ h
    s4 = *ℝ-≤-mono (c *ℝ embedℚ (ε j)) (embedℚ (ε k)) h cap 0≤h
  in
  beginℝ≤ c *ℝ orig
    ≈ℝ⟨ s0 ⟩≤
      orig *ℝ c
    ≤ℝ⟨ s1 ⟩
      (embedℚ (ε j) *ℝ h) *ℝ c
    ≈ℝ⟨ s2 ⟩≤
      c *ℝ (embedℚ (ε j) *ℝ h)
    ≈ℝ⟨ s3 ⟩≤
      (c *ℝ embedℚ (ε j)) *ℝ h
    ≤ℝ⟨ s4 ⟩
      embedℚ (ε k) *ℝ h
  ≤ℝ∎

-- The same for the negated side
--
-- 被取负的一侧同样
scale-lower : (c : RealI) (0≤c : 0ℝ ≤ℝ c) (k j : ℕ) (h orig : RealI)
  (0≤h : 0ℝ ≤ℝ h) →
  c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k) →
  (0ℝ -ℝ embedℚ (ε j) *ℝ h) ≤ℝ orig →
  (0ℝ -ℝ embedℚ (ε k) *ℝ h) ≤ℝ c *ℝ orig
scale-lower c 0≤c k j h orig 0≤h cap b =
  let
    q1 : (0ℝ -ℝ embedℚ (ε k) *ℝ h) ≈ℝ negℝ (embedℚ (ε k) *ℝ h)
    q1 = +ℝ-identityˡ (negℝ (embedℚ (ε k) *ℝ h))

    q2 : negℝ (embedℚ (ε k) *ℝ h) ≈ℝ negℝ (embedℚ (ε k)) *ℝ h
    q2 = negℝ-*ℝ (embedℚ (ε k)) h

    r1 : (0ℝ -ℝ embedℚ (ε k) *ℝ h) ≈ℝ negℝ (embedℚ (ε k)) *ℝ h
    r1 = ≈ℝ-trans q1 q2

    ncap : negℝ (embedℚ (ε k)) ≤ℝ negℝ (c *ℝ embedℚ (ε j))
    ncap = ≤ℝ-neg cap

    mid : negℝ (embedℚ (ε k)) *ℝ h ≤ℝ negℝ (c *ℝ embedℚ (ε j)) *ℝ h
    mid = *ℝ-≤-mono (negℝ (embedℚ (ε k))) (negℝ (c *ℝ embedℚ (ε j))) h ncap 0≤h

    q3 : negℝ (c *ℝ embedℚ (ε j)) *ℝ h ≈ℝ negℝ ((c *ℝ embedℚ (ε j)) *ℝ h)
    q3 = ≈ℝ-sym (negℝ-*ℝ (c *ℝ embedℚ (ε j)) h)

    q4 : negℝ ((c *ℝ embedℚ (ε j)) *ℝ h) ≈ℝ negℝ (c *ℝ (embedℚ (ε j) *ℝ h))
    q4 = ≈-neg (*ℝ-assoc c (embedℚ (ε j)) h)

    q5 : negℝ (c *ℝ (embedℚ (ε j) *ℝ h)) ≈ℝ c *ℝ negℝ (embedℚ (ε j) *ℝ h)
    q5 = ≈ℝ-sym (mul-neg c (embedℚ (ε j) *ℝ h))

    q6 : c *ℝ negℝ (embedℚ (ε j) *ℝ h) ≈ℝ c *ℝ (0ℝ -ℝ embedℚ (ε j) *ℝ h)
    q6 = *ℝ-cong ≈ℝ-refl (≈ℝ-sym (+ℝ-identityˡ (negℝ (embedℚ (ε j) *ℝ h))))

    r3 : negℝ (c *ℝ embedℚ (ε j)) *ℝ h ≈ℝ c *ℝ (0ℝ -ℝ embedℚ (ε j) *ℝ h)
    r3 = ≈ℝ-trans q3 (≈ℝ-trans q4 (≈ℝ-trans q5 q6))

    m0 : c *ℝ (0ℝ -ℝ embedℚ (ε j) *ℝ h) ≈ℝ (0ℝ -ℝ embedℚ (ε j) *ℝ h) *ℝ c
    m0 = ≈ℝ-sym (*ℝ-comm (0ℝ -ℝ embedℚ (ε j) *ℝ h) c)

    m1 : (0ℝ -ℝ embedℚ (ε j) *ℝ h) *ℝ c ≤ℝ orig *ℝ c
    m1 = *ℝ-≤-mono (0ℝ -ℝ embedℚ (ε j) *ℝ h) orig c b 0≤c

    m2 : orig *ℝ c ≈ℝ c *ℝ orig
    m2 = *ℝ-comm orig c
  in
  beginℝ≤ (0ℝ -ℝ embedℚ (ε k) *ℝ h)
    ≈ℝ⟨ r1 ⟩≤
      negℝ (embedℚ (ε k)) *ℝ h
    ≤ℝ⟨ mid ⟩
      negℝ (c *ℝ embedℚ (ε j)) *ℝ h
    ≈ℝ⟨ r3 ⟩≤
      c *ℝ (0ℝ -ℝ embedℚ (ε j) *ℝ h)
    ≈ℝ⟨ m0 ⟩≤
      (0ℝ -ℝ embedℚ (ε j) *ℝ h) *ℝ c
    ≤ℝ⟨ m1 ⟩
      orig *ℝ c
    ≈ℝ⟨ m2 ⟩≤
      c *ℝ orig
  ≤ℝ∎

------------------------------------------------------------------------
-- A rational ceiling of a point and its negation
--
-- 点与其相反数的共同有理上界

-- Every point and its negation lie below one common rational, obtained
-- as the maximum of the two separate ceilings
--
-- 点与其相反数同处一个有理数之下，取两个上界的有理最大值
rat-ceil : (c : RealI) → Σ ℚ (λ C → (c <ℝ embedℚ C) × (negℝ c <ℝ embedℚ C))
rat-ceil c =
  let
    a = rat-above c
    C1 = proj₁ a
    c<C1 = proj₂ a

    b = rat-above (negℝ c)
    C2 = proj₁ b
    nc<C2 = proj₂ b

    C : ℚ
    C = C1 ⊔ C2

    C1≤C : C1 ≤ C
    C1≤C = p≤p⊔q C1 C2

    C2≤C : C2 ≤ C
    C2≤C = subst (λ t → C2 ≤ t) (sym (⊔-comm C1 C2)) (p≤p⊔q C2 C1)
  in
    C , <-≤ℝ-trans c<C1 (embedℚ-≤ C1 C C1≤C)
      , <-≤ℝ-trans nc<C2 (embedℚ-≤ C2 C C2≤C)

------------------------------------------------------------------------
-- The rational minimum
--
-- 有理数的最小值

-- The smaller of two positive rationals, with both of its comparisons
-- The trichotomy decides which of the two is taken, so no case can
-- leave the radius undecided
--
-- 两个正有理数中较小者，连同它与二者的大小关系
-- 三分法决定取哪一个，因此不留下未定的半径
rat-min-of : (p q : ℚ) (0<p : 0ℚ < p) (0<q : 0ℚ < q) →
  Tri (p < q) (p ≡ q) (q < p) →
  Σ ℚ (λ d → ((0ℚ < d) × (d ≤ p)) × (d ≤ q))
rat-min-of p q 0<p 0<q (tri< p<q _ _) =
  (p , ((0<p , ≤-refl {p}) , <⇒≤ p<q))
rat-min-of p q 0<p 0<q (tri≈ _ p≡q _) =
  (p , ((0<p , ≤-refl {p}) , subst (λ t → p ≤ t) p≡q ≤-refl))
rat-min-of p q 0<p 0<q (tri> _ _ q<p) =
  (q , ((0<q , <⇒≤ q<p) , ≤-refl {q}))

rat-min : (p q : ℚ) → 0ℚ < p → 0ℚ < q →
  Σ ℚ (λ d → ((0ℚ < d) × (d ≤ p)) × (d ≤ q))
rat-min p q 0<p 0<q = rat-min-of p q 0<p 0<q (<-cmp p q)


------------------------------------------------------------------------
-- Capping a product by an embedded product
--
-- 用嵌入的乘积封顶一个乘积

-- Two factors capped by two embedded rationals have a product capped
-- by the embedded product
-- The second factor is the one multiplied on the right, so only the
-- right cap needs a nonnegativity side condition
--
-- 两个因子分别被两个嵌入有理数封顶时，其乘积被嵌入的乘积封顶
-- 第二个因子是右侧的被乘量，故只有右侧的封顶需要非负前提
cap-mul : (u v : RealI) (r s : ℚ) → 0ℝ ≤ℝ v → 0ℝ ≤ℝ embedℚ r →
  u ≤ℝ embedℚ r → v ≤ℝ embedℚ s → u *ℝ v ≤ℝ embedℚ (r * s)
cap-mul u v r s 0≤v 0≤r u≤r v≤s =
  let
    a1 : u *ℝ v ≤ℝ embedℚ r *ℝ v
    a1 = *ℝ-≤-mono u (embedℚ r) v u≤r 0≤v

    a2 : v *ℝ embedℚ r ≤ℝ embedℚ s *ℝ embedℚ r
    a2 = *ℝ-≤-mono v (embedℚ s) (embedℚ r) v≤s 0≤r
  in
  beginℝ≤ u *ℝ v
    ≤ℝ⟨ a1 ⟩
      embedℚ r *ℝ v
    ≈ℝ⟨ *ℝ-comm (embedℚ r) v ⟩≤
      v *ℝ embedℚ r
    ≤ℝ⟨ a2 ⟩
      embedℚ s *ℝ embedℚ r
    ≈ℝ⟨ *ℝ-comm (embedℚ s) (embedℚ r) ⟩≤
      embedℚ r *ℝ embedℚ s
    ≈ℝ⟨ ≈ℝ-sym (embedℚ-* r s) ⟩≤
      embedℚ (r * s)
  ≤ℝ∎
