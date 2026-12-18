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
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-assoc; *ℝ-identityˡ)
open import Real.Interval.Mul.Order using
  (≈-neg; ≈-<-respʳ; *ℝ-≤-mono; negℝ-*ℝ; *ℝ-neg)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLaws using (<-+mono; ≈-<-resp)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-neg; ≤ℝ-resp-≈; <⇒≤ℝ; <-≤ℝ-trans; ≤ℝ-<trans; ≤ℝ-refl)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect; embedℚ-≤)

------------------------------------------------------------------------
-- Order facts
--
-- 序事实

-- A point lies strictly below itself plus a positive increment.
--
-- 点严格低于自身加上正增量。
lt-self-add : (x y : RealI) → 0ℝ <ℝ y → x <ℝ x +ℝ y
lt-self-add x y 0<y =
  ≈-<-respʳ (+ℝ-comm y x) (≈-<-resp (+ℝ-identityˡ x) (<-+mono 0ℝ y x 0<y))

-- The ceiling of a point, read off the densified witness.
--
-- 从稠密化得到的见证读出点的有理上界。
rat-above-of : (c : RealI)
               (w : Σ ℚ (λ q → (c <ℝ embedℚ q) × (embedℚ q <ℝ c +ℝ 1ℝ)))
             → Σ ℚ (λ C → c <ℝ embedℚ C)
rat-above-of c (q , c<q , _) = q , c<q

-- A rational strictly above any point.
--
-- 任意点之上严格更大的有理数。
rat-above : (c : RealI) → Σ ℚ (λ C → c <ℝ embedℚ C)
rat-above c = rat-above-of c (dense (lt-self-add c 1ℝ 0ℝ<ℝ1ℝ))

------------------------------------------------------------------------
-- Products and transport
--
-- 积与搬运

-- A difference whose subtrahend is a product is the negated product.
--
-- 减数为乘积的差就是取负后的乘积。
sub-product : (x y : RealI) → (0ℝ -ℝ x *ℝ y) ≈ℝ negℝ x *ℝ y
sub-product x y =
  ≈ℝ-trans (+ℝ-identityˡ (negℝ (x *ℝ y))) (negℝ-*ℝ x y)

-- Pulling a factor out of a negated product, in the direction the lower
-- scaling needs.
--
-- 按下侧缩放所需的方向，把因子从取负的乘积中提出来。
neg-pull : (c d h : RealI) → negℝ (c *ℝ d) *ℝ h ≈ℝ c *ℝ (0ℝ -ℝ d *ℝ h)
neg-pull c d h =
  beginℝ
    negℝ (c *ℝ d) *ℝ h
      ≈ℝ⟨ ≈ℝ-sym (negℝ-*ℝ (c *ℝ d) h) ⟩
    negℝ (c *ℝ d *ℝ h)
      ≈ℝ⟨ ≈-neg (*ℝ-assoc c d h) ⟩
    negℝ (c *ℝ (d *ℝ h))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-neg c (d *ℝ h)) ⟩
    c *ℝ negℝ (d *ℝ h)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (+ℝ-identityˡ (negℝ (d *ℝ h)))) ⟩
    c *ℝ (0ℝ -ℝ d *ℝ h)
  ∎ℝ

-- Transport a bound in either direction with an equality.
--
-- 在等价的两端搬运界。
≈⇒≤-l : (a b : RealI) → a ≈ℝ b → a ≤ℝ b
≈⇒≤-l a b a≈b = ≤ℝ-resp-≈ (≈ℝ-sym a≈b) ≈ℝ-refl (≤ℝ-refl {b})

------------------------------------------------------------------------
-- A tolerance level that absorbs the factor
--
-- 吸收该因子的容差层

-- For a factor bounded above by a rational, some level makes the scaled
-- tolerance fit the target tolerance.
--
-- 因子被有理数从上界定，则某一层使缩放后的容差落入目标容差。
scale-cap : (c : RealI) (k : ℕ) (C : ℚ) (0<C : 0ℚ < C)
  (c≤C : c ≤ℝ embedℚ C) →
  Σ ℕ (λ j → c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k))

-- Once the shrunken level is fixed, the scaled tolerance sits below the
-- target tolerance, so the level search and the comparison are checked apart.
--
-- 缩小后的层一旦固定，缩放后的容差就落在目标容差之下，因此层的搜索与比较
-- 分开检查。
scale-cap-chain : (c : RealI) (k : ℕ) (C : ℚ) (j : ℕ)
                → 0ℚ < C → c ≤ℝ embedℚ C → ε j * C < ε k
                → c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k)
scale-cap-chain c k C j 0<C c≤C epsC =
  beginℝ≤ c *ℝ embedℚ (ε j)
    ≤ℝ⟨ *ℝ-≤-mono c (embedℚ C) (embedℚ (ε j)) c≤C
                  (embed-nonNeg (ε j) (<⇒≤ (0<ε j))) ⟩
      embedℚ C *ℝ embedℚ (ε j)
    ≈ℝ⟨ *ℝ-comm (embedℚ C) (embedℚ (ε j)) ⟩≤
      embedℚ (ε j) *ℝ embedℚ C
    ≈ℝ⟨ ≈ℝ-sym (embedℚ-* (ε j) C) ⟩≤
      embedℚ (ε j * C)
    ≤ℝ⟨ embedℚ-≤ (ε j * C) (ε k) (<⇒≤ epsC) ⟩
      embedℚ (ε k)
  ≤ℝ∎

-- The level search of the scaled tolerance, read off the shrinking witness.
--
-- 从收缩见证读出缩放容差的层。
scale-cap-at : (c : RealI) (k : ℕ) (C : ℚ) → 0ℚ < C → c ≤ℝ embedℚ C
             → (p : Σ ℕ (λ j → ε j * C < ε k))
             → Σ ℕ (λ j → c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k))
scale-cap-at c k C 0<C c≤C (j , epsC) = j , scale-cap-chain c k C j 0<C c≤C epsC

scale-cap c k C 0<C c≤C =
  scale-cap-at c k C 0<C c≤C (rat-shrink C (<⇒≤ 0<C) (ε k) (0<ε k))

------------------------------------------------------------------------
-- Scaling the two sides of a certified bound
--
-- 缩放已认证界的两侧

-- A certified bound on one side is scaled by a nonnegative factor.
--
-- 一侧的界被非负因子放大。
scale-upper : (c : RealI) (0≤c : 0ℝ ≤ℝ c) (k j : ℕ) (h orig : RealI)
  (0≤h : 0ℝ ≤ℝ h) →
  c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k) →
  orig ≤ℝ embedℚ (ε j) *ℝ h →
  c *ℝ orig ≤ℝ embedℚ (ε k) *ℝ h
scale-upper c 0≤c k j h orig 0≤h cap b =
  beginℝ≤ c *ℝ orig
    ≈ℝ⟨ *ℝ-comm c orig ⟩≤
      orig *ℝ c
    ≤ℝ⟨ *ℝ-≤-mono orig (embedℚ (ε j) *ℝ h) c b 0≤c ⟩
      (embedℚ (ε j) *ℝ h) *ℝ c
    ≈ℝ⟨ *ℝ-comm (embedℚ (ε j) *ℝ h) c ⟩≤
      c *ℝ (embedℚ (ε j) *ℝ h)
    ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc c (embedℚ (ε j)) h) ⟩≤
      (c *ℝ embedℚ (ε j)) *ℝ h
    ≤ℝ⟨ *ℝ-≤-mono (c *ℝ embedℚ (ε j)) (embedℚ (ε k)) h cap 0≤h ⟩
      embedℚ (ε k) *ℝ h
  ≤ℝ∎

-- The same for the negated side.
--
-- 被取负的一侧同样。
scale-lower : (c : RealI) (0≤c : 0ℝ ≤ℝ c) (k j : ℕ) (h orig : RealI)
  (0≤h : 0ℝ ≤ℝ h) →
  c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k) →
  (0ℝ -ℝ embedℚ (ε j) *ℝ h) ≤ℝ orig →
  (0ℝ -ℝ embedℚ (ε k) *ℝ h) ≤ℝ c *ℝ orig
scale-lower c 0≤c k j h orig 0≤h cap b =
  beginℝ≤ (0ℝ -ℝ embedℚ (ε k) *ℝ h)
    ≈ℝ⟨ sub-product (embedℚ (ε k)) h ⟩≤
      negℝ (embedℚ (ε k)) *ℝ h
    ≤ℝ⟨ *ℝ-≤-mono (negℝ (embedℚ (ε k))) (negℝ (c *ℝ embedℚ (ε j))) h
                  (≤ℝ-neg cap) 0≤h ⟩
      negℝ (c *ℝ embedℚ (ε j)) *ℝ h
    ≈ℝ⟨ neg-pull c (embedℚ (ε j)) h ⟩≤
      c *ℝ (0ℝ -ℝ embedℚ (ε j) *ℝ h)
    ≈ℝ⟨ ≈ℝ-sym (*ℝ-comm (0ℝ -ℝ embedℚ (ε j) *ℝ h) c) ⟩≤
      (0ℝ -ℝ embedℚ (ε j) *ℝ h) *ℝ c
    ≤ℝ⟨ *ℝ-≤-mono (0ℝ -ℝ embedℚ (ε j) *ℝ h) orig c b 0≤c ⟩
      orig *ℝ c
    ≈ℝ⟨ *ℝ-comm orig c ⟩≤
      c *ℝ orig
  ≤ℝ∎

------------------------------------------------------------------------
-- A rational ceiling of a point and its negation
--
-- 点与其相反数的共同有理上界

-- Every point and its negation lie below one common rational, obtained
-- as the maximum of the two separate ceilings.
--
-- 点与其相反数同处一个有理数之下，取两个上界的有理最大值。
rat-ceil-of : (c : RealI) (a : Σ ℚ (λ C1 → c <ℝ embedℚ C1))
              (b : Σ ℚ (λ C2 → negℝ c <ℝ embedℚ C2))
            → Σ ℚ (λ C → (c <ℝ embedℚ C) × (negℝ c <ℝ embedℚ C))
rat-ceil-of c (C1 , c<C1) (C2 , nc<C2) =
  C1 ⊔ C2
  , <-≤ℝ-trans c<C1 (embedℚ-≤ C1 (C1 ⊔ C2) (p≤p⊔q C1 C2))
  , <-≤ℝ-trans nc<C2
      (embedℚ-≤ C2 (C1 ⊔ C2)
        (subst (λ t → C2 ≤ t) (sym (⊔-comm C1 C2)) (p≤p⊔q C2 C1)))

-- Every interval admits a rational bound above it and above its negation.
--
-- 每个区间都存在有理界，同时界住其自身与其取负。
rat-ceil : (c : RealI) → Σ ℚ (λ C → (c <ℝ embedℚ C) × (negℝ c <ℝ embedℚ C))
rat-ceil c = rat-ceil-of c (rat-above c) (rat-above (negℝ c))

------------------------------------------------------------------------
-- The rational minimum
--
-- 有理数的最小值

-- The smaller of two positive rationals, with both of its comparisons.
-- The trichotomy decides which of the two is taken, so no case can
-- leave the radius undecided.
--
-- 两个正有理数中较小者，连同它与二者的大小关系。
-- 三分法决定取哪一个，因此不留下未定的半径。
rat-min-of : (p q : ℚ) (0<p : 0ℚ < p) (0<q : 0ℚ < q) →
  Tri (p < q) (p ≡ q) (q < p) →
  Σ ℚ (λ d → ((0ℚ < d) × (d ≤ p)) × (d ≤ q))
rat-min-of p q 0<p 0<q (tri< p<q _ _) =
  (p , ((0<p , ≤-refl {p}) , <⇒≤ p<q))
rat-min-of p q 0<p 0<q (tri≈ _ p≡q _) =
  (p , ((0<p , ≤-refl {p}) , subst (λ t → p ≤ t) p≡q ≤-refl))
rat-min-of p q 0<p 0<q (tri> _ _ q<p) =
  (q , ((0<q , <⇒≤ q<p) , ≤-refl {q}))

-- Two positive rationals have a common positive lower bound.
--
-- 两个正有理数存在共同正下界。
rat-min : (p q : ℚ) → 0ℚ < p → 0ℚ < q →
  Σ ℚ (λ d → ((0ℚ < d) × (d ≤ p)) × (d ≤ q))
rat-min p q 0<p 0<q = rat-min-of p q 0<p 0<q (<-cmp p q)

------------------------------------------------------------------------
-- Capping a product by an embedded product
--
-- 用嵌入的乘积封顶一个乘积

-- Two factors capped by two embedded rationals have a product capped
-- by the embedded product.
-- The second factor is the one multiplied on the right, so only the
-- right cap needs a nonnegativity side condition.
--
-- 两个因子分别被两个嵌入有理数封顶时，其乘积被嵌入的乘积封顶。
-- 第二个因子是右侧的被乘量，故只有右侧的封顶需要非负前提。
cap-mul : (u v : RealI) (r s : ℚ) → 0ℝ ≤ℝ v → 0ℝ ≤ℝ embedℚ r →
  u ≤ℝ embedℚ r → v ≤ℝ embedℚ s → u *ℝ v ≤ℝ embedℚ (r * s)
cap-mul u v r s 0≤v 0≤r u≤r v≤s =
  beginℝ≤ u *ℝ v
    ≤ℝ⟨ *ℝ-≤-mono u (embedℚ r) v u≤r 0≤v ⟩
      embedℚ r *ℝ v
    ≈ℝ⟨ *ℝ-comm (embedℚ r) v ⟩≤
      v *ℝ embedℚ r
    ≤ℝ⟨ *ℝ-≤-mono v (embedℚ s) (embedℚ r) v≤s 0≤r ⟩
      embedℚ s *ℝ embedℚ r
    ≈ℝ⟨ *ℝ-comm (embedℚ s) (embedℚ r) ⟩≤
      embedℚ r *ℝ embedℚ s
    ≈ℝ⟨ ≈ℝ-sym (embedℚ-* r s) ⟩≤
      embedℚ (r * s)
  ≤ℝ∎
