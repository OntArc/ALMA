------------------------------------------------------------------------
-- Non-strict order laws for _≤ℝ_
--
-- 非严格序 _≤ℝ_ 的定律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.OrderLe where

open import Data.Empty using (⊥-elim)
open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; _<_; ∣_∣)
  renaming (-_ to neg)
open import Data.Rational.Properties as RatP using
  (≤-refl; ≤-reflexive; +-mono-≤; +-assoc; +-comm; +-identityˡ; ≮⇒≥; +-identityʳ
  ; +-inverseˡ; +-inverseʳ; *-distribʳ-+; neg-antimono-≤; neg-distrib-+
  ; ∣p∣≡p∨∣p∣≡-p)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive)
open import Real.IntervalEquiv using
  (l; u; centre; width; width-n; centre-l; centre-u; recipPow2)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; negℝ; _-ℝ_)
open import Real.Interval.ArithLaws using
  (+ℝ-comm; +ℝ-identityʳ; negℝ-0ℝ; negℝ-negℝ)
open import Real.Interval.DensityArch using (dense)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Kit using (≈ℝ-of-rec; ≈ℝ-of-eq)
open import Real.Interval.Mul using (sub-monoˡ)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.Node using (0≤width-n; centre-add; centre-neg)
open import Real.Interval.Order using (_<ℝ_; <-irrefl; <-trans; <-cotrans)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLaws using (≈-<-resp; <-sub; <-+mono; <-neg)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect)

------------------------------------------------------------------------
-- Rational arithmetic helpers
--
-- 有理数算术辅助

-- Bilateral subtraction monotonicity.
--
-- 双边减法单调性。
sub-mono : {a a' b b' : ℚ} → a ≤ a' → b' ≤ b → a - b ≤ a' - b'
sub-mono {a} {a'} {b} {b'} p q = begin≤
  a - b
    ≤⟨ sub-monoˡ p ⟩
  a' - b
    ≤⟨ +-mono-≤ (≤-refl {a'}) (neg-antimono-≤ q) ⟩
  a' - b'
  ≤∎

-- Reassociation of a two-step difference.
--
-- 两步差重新结合。
reassoc : (a b c : ℚ) → (a - b) + (b - c) ≡ a - c
reassoc a b c =
  begin
    (a - b) + (b - c)
      ≡⟨ +-assoc a (neg b) (b - c) ⟩
    a + (neg b + (b - c))
      ≡⟨ cong (a +_) (sym (+-assoc (neg b) b (neg c))) ⟩
    a + ((neg b + b) + neg c)
      ≡⟨ cong (a +_) (cong (_+ neg c) (+-inverseˡ b)) ⟩
    a + (0ℚ + neg c)
      ≡⟨ cong (a +_) (+-identityˡ (neg c)) ⟩
    a - c
  ∎

-- Negation flips a difference.
--
-- 取负翻转差值。
neg-diff-flip : (a b : ℚ) → neg (a - b) ≡ b - a
neg-diff-flip a b =
  begin
    neg (a - b)
      ≡⟨ neg-distrib-+ a (neg b) ⟩
    neg a + neg (neg b)
      ≡⟨ cong (neg a +_) (neg-involutive b) ⟩
    neg a + b
      ≡⟨ +-comm (neg a) b ⟩
    b + neg a
      ≡⟨⟩
    b - a
  ∎

------------------------------------------------------------------------
-- Basic laws of _≤ℝ_
--
-- _≤ℝ_ 的基本定律

-- Reflexivity.
--
-- 自反性。
≤ℝ-refl : {x : RealI} → x ≤ℝ x
≤ℝ-refl {x} = <-irrefl x

-- Strict order embeds into non-strict order.
--
-- 严格序嵌入非严格序。
<⇒≤ℝ : {x y : RealI} → x <ℝ y → x ≤ℝ y
<⇒≤ℝ {x} x<y y<x = <-irrefl x (<-trans x<y y<x)

-- Equality embeds into non-strict order.
--
-- 相等嵌入非严格序。
≈⇒≤ℝ : {x y : RealI} → x ≈ℝ y → x ≤ℝ y
≈⇒≤ℝ {x} {y} x≈y y<x =
  <-irrefl x (≈-<-resp (≈ℝ-sym x≈y) y<x)

-- Strict order excludes the reverse non-strict order.
--
-- 严格序排除反向的非严格序。
<⇒¬≤ℝ : {x y : RealI} → x <ℝ y → ¬ (y ≤ℝ x)
<⇒¬≤ℝ x<y y≤x = y≤x x<y

------------------------------------------------------------------------
-- Antisymmetry
--
-- 反对称性

-- A non-strict order lifts to the layer endpoints: the lower endpoint of
-- the smaller real lies below the upper endpoint of the larger one.
--
-- 非严格序提升到层端点：较小实数的下端点不超过较大实数的上端点。
≤ℝ→l≤u : {x y : RealI} → x ≤ℝ y → ∀ n → l x n ≤ u y n
≤ℝ→l≤u {y = y} x≤y n = ≮⇒≥ (λ hyp → x≤y (n , hyp))

module AntisymAux (x y : RealI)
  (x≤y : x ≤ℝ y) (y≤x : y ≤ℝ x) where

  gap1 : ∀ n → l x n ≤ u y n
  gap1 n = ≤ℝ→l≤u x≤y n

  gap2 : ∀ n → l y n ≤ u x n
  gap2 n = ≤ℝ→l≤u y≤x n

  -- Forward centre difference bound.
  --
  -- 正向中心差界。
  cx-cy≤ : ∀ n → centre x n - centre y n ≤ width x n + width y n
  cx-cy≤ n =
    begin≤
      centre x n - centre y n
        ≤⟨ sub-mono (centre-u x n) (centre-l y n) ⟩
      u x n - l y n
        ≤⟨ ≤-reflexive (sym (reassoc (u x n) (l x n) (l y n))) ⟩
      (u x n - l x n) + (l x n - l y n)
        ≤⟨ +-mono-≤
              (≤-reflexive (refl {x = u x n - l x n}))
              (sub-monoˡ {a = l x n} {b = u y n} {c = l y n} (gap1 n)) ⟩
      (u x n - l x n) + (u y n - l y n)
        ≤⟨ ≤-reflexive (refl {x = (u x n - l x n) + (u y n - l y n)}) ⟩
      width x n + width y n
    ≤∎

  -- Backward centre difference bound.
  --
  -- 反向中心差界。
  cy-cx≤ : ∀ n → centre y n - centre x n ≤ width y n + width x n
  cy-cx≤ n =
    begin≤
      centre y n - centre x n
        ≤⟨ sub-mono (centre-u y n) (centre-l x n) ⟩
      u y n - l x n
        ≤⟨ ≤-reflexive (sym (reassoc (u y n) (l y n) (l x n))) ⟩
      (u y n - l y n) + (l y n - l x n)
        ≤⟨ +-mono-≤
              (≤-reflexive (refl {x = u y n - l y n}))
              (sub-monoˡ {a = l y n} {b = u x n} {c = l x n} (gap2 n)) ⟩
      (u y n - l y n) + (u x n - l x n)
        ≤⟨ ≤-reflexive (refl {x = (u y n - l y n) + (u x n - l x n)}) ⟩
      width y n + width x n
    ≤∎

  -- Absolute centre difference bound.
  --
  -- 中心差的绝对值界。
  abs≤ : ∀ n → ∣ centre x n - centre y n ∣ ≤ width x n + width y n
  abs≤ n with ∣p∣≡p∨∣p∣≡-p (centre x n - centre y n)
  ... | inj₁ eq = begin≤
        ∣ centre x n - centre y n ∣
          ≤⟨ ≤-reflexive eq ⟩
        centre x n - centre y n
          ≤⟨ cx-cy≤ n ⟩
        width x n + width y n
        ≤∎
  ... | inj₂ eq = begin≤
        ∣ centre x n - centre y n ∣
          ≤⟨ ≤-reflexive eq ⟩
        neg (centre x n - centre y n)
          ≤⟨ ≤-reflexive (neg-diff-flip (centre x n) (centre y n)) ⟩
        centre y n - centre x n
          ≤⟨ cy-cx≤ n ⟩
        width y n + width x n
          ≤⟨ ≤-reflexive (+-comm (width y n) (width x n)) ⟩
        width x n + width y n
        ≤∎

  C : ℚ
  C = width x 0 + width y 0

  -- Nonnegativity of the geometric constant.
  --
  -- 几何常数的非负性。
  0≤C : 0ℚ ≤ C
  0≤C = begin≤
    0ℚ
      ≤⟨ +-mono-≤ (0≤width-n x 0) (0≤width-n y 0) ⟩
    width x 0 + width y 0
    ≤∎

  -- Geometric bound on the width sum.
  --
  -- 宽度和的几何界。
  geo≤ : ∀ n → width x n + width y n ≤ C * recipPow2 n
  geo≤ n =
    begin≤
      width x n + width y n
        ≤⟨ +-mono-≤ (width-n x n) (width-n y n) ⟩
      (width x 0 * recipPow2 n) + (width y 0 * recipPow2 n)
        ≤⟨ ≤-reflexive (sym (*-distribʳ-+ (recipPow2 n) (width x 0) (width y 0))) ⟩
      C * recipPow2 n
    ≤∎

  -- Combine the absolute bound with the geometric bound.
  --
  -- 绝对值界与几何界的合成。
  body : ∀ n →
    ∣ centre x n - centre y n ∣ ≤ C * recipPow2 n
  body n = begin≤
    ∣ centre x n - centre y n ∣
      ≤⟨ abs≤ n ⟩
    width x n + width y n
      ≤⟨ geo≤ n ⟩
    C * recipPow2 n
    ≤∎

-- Antisymmetry.
--
-- 反对称性。
≤ℝ-antisym : {x y : RealI} → x ≤ℝ y → y ≤ℝ x → x ≈ℝ y
≤ℝ-antisym {x} {y} x≤y y≤x =
  ≈ℝ-of-rec x y (AntisymAux.C x y x≤y y≤x)
               (AntisymAux.0≤C x y x≤y y≤x)
               (AntisymAux.body x y x≤y y≤x)

------------------------------------------------------------------------
-- Equality versus non-strict order
--
-- 相等与非严格序的关系

-- Equality gives both non-strict orders.
--
-- 相等同时给出双向的非严格序。
≈⇒≤ℝ∧ : {x y : RealI} → x ≈ℝ y → (x ≤ℝ y) × (y ≤ℝ x)
≈⇒≤ℝ∧ x≈y = ≈⇒≤ℝ x≈y , ≈⇒≤ℝ (≈ℝ-sym x≈y)

-- Replacement of _≤ℝ_ under _≈ℝ_.
--
-- _≤ℝ_ 在 _≈ℝ_ 下的替换律。
≤ℝ-resp-≈ : {x x' y y' : RealI} →
  x ≈ℝ x' → y ≈ℝ y' → x ≤ℝ y → x' ≤ℝ y'
≤ℝ-resp-≈ {x} {x'} {y} {y'} x≈x' y≈y' x≤y y'<x' =
  x≤y (≈-<-respʳ (≈ℝ-sym x≈x')
        (≈-<-resp (≈ℝ-sym y≈y') y'<x'))

------------------------------------------------------------------------
-- Negation versus non-strict order
--
-- 取负与非严格序

≤ℝ-neg : {x y : RealI} → x ≤ℝ y → negℝ y ≤ℝ negℝ x
≤ℝ-neg {x} {y} x≤y negx<negy =
  x≤y (≈-<-respʳ (negℝ-negℝ x)
        (≈-<-resp (negℝ-negℝ y) (<-neg (negℝ x) (negℝ y) negx<negy)))

------------------------------------------------------------------------
-- Coupling of strict and non-strict order
--
-- 严格序与非严格序的耦合

-- Strict-then-non-strict transitivity.
--
-- 严格序后接非严格序的复合传递性。
<-≤ℝ-trans : {x y z : RealI} → x <ℝ y → y ≤ℝ z → x <ℝ z
<-≤ℝ-trans {x} {y} {z} x<y y≤z
  with <-cotrans x<y
...  | inj₁ x<z = x<z
...  | inj₂ z<y = ⊥-elim (y≤z z<y)

-- Non-strict-then-strict transitivity.
--
-- 非严格序后接严格序的复合传递性。
≤ℝ-<trans : {x y z : RealI} → x ≤ℝ y → y <ℝ z → x <ℝ z
≤ℝ-<trans {x} {y} {z} x≤y y<z
  with <-cotrans y<z
...  | inj₁ y<x = ⊥-elim (x≤y y<x)
...  | inj₂ x<z = x<z

------------------------------------------------------------------------
-- Additive monotonicity of _≤ℝ_
--
-- _≤ℝ_ 的加法单调性

-- Adding then subtracting the same term is the identity.
--
-- 加后再减同一项等于恒等。
+-cancelʳ : (a b : RealI) → (a +ℝ b) -ℝ b ≈ℝ a
+-cancelʳ a b = ≈ℝ-of-eq ((a +ℝ b) -ℝ b) a λ n →
  begin
    centre ((a +ℝ b) -ℝ b) n
      ≡⟨ centre-add (a +ℝ b) (negℝ b) n ⟩
    centre (a +ℝ b) n + centre (negℝ b) n
      ≡⟨ cong₂ _+_ (centre-add a b n) (centre-neg b n) ⟩
    (centre a n + centre b n) + neg (centre b n)
      ≡⟨ +-assoc (centre a n) (centre b n) (neg (centre b n)) ⟩
    centre a n + (centre b n + neg (centre b n))
      ≡⟨ cong (centre a n +_) (+-inverseʳ (centre b n)) ⟩
    centre a n + 0ℚ
      ≡⟨ +-identityʳ (centre a n) ⟩
    centre a n
  ∎

-- Strict order is reflected by adding a common term.
--
-- 加上同一项后严格序可反向。
<-+mono-reflect : {x y z : RealI} → y +ℝ z <ℝ x +ℝ z → y <ℝ x
<-+mono-reflect {x} {y} {z} h =
  ≈-<-respʳ (+-cancelʳ x z)
    (≈-<-resp (+-cancelʳ y z) (<-sub (y +ℝ z) (x +ℝ z) z h))

-- Additive monotonicity.
--
-- 加法单调性。
≤ℝ-+-mono : {x y z : RealI} → x ≤ℝ y → x +ℝ z ≤ℝ y +ℝ z
≤ℝ-+-mono {x} {y} {z} x≤y y+z<x+z =
  x≤y (<-+mono-reflect {x} {y} {z} y+z<x+z)

-- Left-additive monotonicity. The repository only had the right-additive
-- law above, so commutativity moves the fixed addend to the right, the law
-- applies, and commutativity moves it back.
--
-- 左加单调。仓里只有上面的右加版本，故先用交换律把固定加数挪到右边、
-- 用定律、再用交换律挪回来。
≤ℝ-+-monoˡ : {x y z : RealI} → x ≤ℝ y → z +ℝ x ≤ℝ z +ℝ y
≤ℝ-+-monoˡ {x} {y} {z} x≤y =
  ≤ℝ-resp-≈ (+ℝ-comm x z) (+ℝ-comm y z)
    (≤ℝ-+-mono {x} {y} {z} x≤y)

-- A point lies below itself plus a nonnegative term. The derivative and
-- series subtrees both use it, so it sits with the additive laws.
--
-- 点不超过自身加上非负量。导数与级数两个子树都要用，故放在加法定律旁。
≤ℝ-self-add : (x y : RealI) → 0ℝ ≤ℝ y → x ≤ℝ x +ℝ y
≤ℝ-self-add x y 0≤y =
  ≤ℝ-resp-≈ (≈ℝ-trans (+ℝ-comm 0ℝ x) (+ℝ-identityʳ x)) (+ℝ-comm y x)
    (≤ℝ-+-mono {x = 0ℝ} {y = y} {z = x} 0≤y)

------------------------------------------------------------------------
-- Shrinking by a positive quantity
--
-- 减去一个正量

-- Subtracting a positive `d` from `x` stays strictly below `x`: the
-- negativity of `negℝ d` is added on the right of `x < x`, and the two
-- ends are then brought back to the shapes `x - d` and `x`.
--
-- 从 `x` 减去正量 `d` 仍严格低于 `x`：把 `negℝ d` 的负性加到 `x < x`
-- 的右侧，再把两端摆回 `x - d` 与 `x` 的形状。
sub-pos-lt : (x d : RealI) → 0ℝ <ℝ d → x -ℝ d <ℝ x
sub-pos-lt x d 0<d =
  ≈-<-resp (+ℝ-comm (negℝ d) x)
    (≈-<-respʳ (≈ℝ-trans (+ℝ-comm 0ℝ x) (+ℝ-identityʳ x))
      (<-+mono (negℝ d) 0ℝ x
        (≈-<-respʳ negℝ-0ℝ (<-neg 0ℝ d 0<d))))

------------------------------------------------------------------------
-- The rational cut of the non-strict order
--
-- 非严格序的有理割

-- To place `x` below `y` it suffices to place it below every rational that
-- lies above `y`: a rational squeezed between `y` and `x` would contradict
-- one of those bounds.
--
-- 要证 `x` 在 `y` 之下，只需证它在 `y` 之上的每个有理数之下：夹在 `y`
-- 与 `x` 之间的有理数会与其中一条界冲突。
≤-of-rat-above :
  (x y : RealI) (h : (q : ℚ) → y <ℝ embedℚ q → x ≤ℝ embedℚ q)
  → x ≤ℝ y
≤-of-rat-above x y h y<x =
  let
    q , (y<q , q<x) = dense {x = y} {y = x} y<x
  in
  h q y<q q<x

-- To place the smaller side under the larger one it suffices to place every
-- rational below the larger side under the smaller one: a rational squeezed
-- between the two would contradict one of those bounds.
--
-- 要证较小的一侧在较大的一侧之下，只需把较大一侧之下的每个有理数放到较小
-- 一侧之下：夹在两侧之间的有理数会与其中一条界冲突。
≤-of-rat-below :
  (x y : RealI) (h : (q : ℚ) → embedℚ q <ℝ y → embedℚ q ≤ℝ x)
  → y ≤ℝ x
≤-of-rat-below x y h x<y =
  let
    q , (x<q , q<y) = dense {x = x} {y = y} x<y
  in
  h q q<y x<q

-- To place `x` below `y` it suffices to place every non-negative rational
-- below `y` under `x`: density supplies a rational squeezed between `x` and
-- `y`, and it is non-negative because `x` already is.
--
-- 要证 `x` 在 `y` 之下，只需把 `y` 之下的每个非负有理数放到 `x` 之下：
-- 稠密性给出夹在 `x` 与 `y` 之间的有理数，它非负，因 `x` 本身非负。
≤-of-rat-below-pos :
  (x y : RealI) (0≤x : 0ℝ ≤ℝ x)
  (h : (q : ℚ) → 0ℚ ≤ q → embedℚ q <ℝ y → embedℚ q ≤ℝ x)
  → y ≤ℝ x
≤-of-rat-below-pos x y 0≤x h x<y =
  let
    q , (x<q , q<y) = dense {x = x} {y = y} x<y
    0<q : 0ℚ < q
    0<q = embedℚ-reflect 0ℚ q
            (≤ℝ-<trans {x = 0ℝ} {y = x} {z = embedℚ q} 0≤x x<q)
  in
  h q (RatP.<⇒≤ 0<q) q<y x<q
