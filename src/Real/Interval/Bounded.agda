------------------------------------------------------------------------
-- Boundedness of rational intervals
--
-- 有理区间的有界性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Bounded where

open import Data.Nat using (ℕ; z≤n)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; ∣_∣; _≤_; -_)
open import Data.Rational.Properties using
  (+-mono-≤; +-identityˡ; +-identityʳ; +-comm; ≤-refl; ≤-trans; ≤-reflexive
  ; 0≤∣p∣; ∣p∣≡p∨∣p∣≡-p; neg-antimono-≤; module ≤-Reasoning)
open ≤-Reasoning
open import Data.Product using (Σ; _,_; _×_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym)

open import Base.RationalRing using (0≤1)
open import Real.IntervalEquiv using (l; u)
open import Real.Interval using (RealI)
open import Real.Interval.Order using (l-mono'; u-mono')
open import Real.Interval.Rational using (r≤|r|; -r≤|r|)

------------------------------------------------------------------------
-- Numerical constants and monotonicity helpers
--
-- 数值常量与单调性辅助引理

m≤m+nℚ : ∀ m n → 0ℚ ≤ n → m ≤ m + n
m≤m+nℚ m n 0≤n = begin
  m
    ≤⟨ ≤-reflexive (sym (+-identityʳ m)) ⟩
  m + 0ℚ
    ≤⟨ +-mono-≤ (≤-refl {m}) 0≤n ⟩
  m + n
  ∎

------------------------------------------------------------------------
-- The uniform bound is the sum of both absolute root endpoints plus one.
--
-- 一致界为两个根端点绝对值之和再加一。

-- The magnitude bound of an interval, one more than the sum of the absolute ends.
--
-- 区间的幅度界，取两端绝对值之和加一。
bound : (x : RealI) → ℚ
bound x = ∣ RealI.l x ∣ + ∣ RealI.u x ∣ + 1ℚ

0≤A+B : (x : RealI) → 0ℚ ≤ ∣ RealI.l x ∣ + ∣ RealI.u x ∣
0≤A+B x = begin
  0ℚ
    ≤⟨ ≤-reflexive (sym (+-identityˡ 0ℚ)) ⟩
  0ℚ + 0ℚ
    ≤⟨ +-mono-≤ (0≤∣p∣ (RealI.l x)) (0≤∣p∣ (RealI.u x)) ⟩
  ∣ RealI.l x ∣ + ∣ RealI.u x ∣
  ∎

-- The endpoint sum adds one to reach the bound.
--
-- 端点绝对值之和再加一即为界。
A+B≤bound : (x : RealI) →
  ∣ RealI.l x ∣ + ∣ RealI.u x ∣ ≤ bound x
A+B≤bound x = begin
  ∣ RealI.l x ∣ + ∣ RealI.u x ∣
    ≤⟨ ≤-reflexive (sym (+-identityʳ (∣ RealI.l x ∣ + ∣ RealI.u x ∣))) ⟩
  (∣ RealI.l x ∣ + ∣ RealI.u x ∣) + 0ℚ
    ≤⟨ +-mono-≤ (≤-refl {∣ RealI.l x ∣ + ∣ RealI.u x ∣}) 0≤1 ⟩
  (∣ RealI.l x ∣ + ∣ RealI.u x ∣) + 1ℚ
  ∎

0≤bound : (x : RealI) → 0ℚ ≤ bound x
0≤bound x = begin
  0ℚ
    ≤⟨ 0≤A+B x ⟩
  ∣ RealI.l x ∣ + ∣ RealI.u x ∣
    ≤⟨ A+B≤bound x ⟩
  bound x
  ∎

------------------------------------------------------------------------
-- Monotonicity of the endpoints at level 0
--
-- 端点在 0 层的单调性

-- Each absolute endpoint sits below the bound, since the sum of both
-- absolute endpoints plus one exceeds either of them.
--
-- 每个端点的绝对值都落在界之下，因为两绝对值之和加一超过其中任一个。
abs-l≤bound : (x : RealI) → ∣ RealI.l x ∣ ≤ bound x
abs-l≤bound x =
  ≤-trans (m≤m+nℚ (∣ RealI.l x ∣) (∣ RealI.u x ∣) (0≤∣p∣ (RealI.u x)))
    (A+B≤bound x)

-- The right endpoint is dominated by the other summand plus one.
--
-- 右端点被另一加项加一控制。
abs-u≤bound : (x : RealI) → ∣ RealI.u x ∣ ≤ bound x
abs-u≤bound x = begin
  ∣ RealI.u x ∣
    ≤⟨ m≤m+nℚ (∣ RealI.u x ∣) (∣ RealI.l x ∣) (0≤∣p∣ (RealI.l x)) ⟩
  ∣ RealI.u x ∣ + ∣ RealI.l x ∣
    ≤⟨ ≤-reflexive (+-comm (∣ RealI.u x ∣) (∣ RealI.l x ∣)) ⟩
  ∣ RealI.l x ∣ + ∣ RealI.u x ∣
    ≤⟨ A+B≤bound x ⟩
  bound x
  ∎

-- The bound dominates both endpoints, which turns any endpoint estimate
-- into a domain estimate for the cosine series.
--
-- 界控制两个端点，于是任何端点估计都可转成余弦级数的域估计。
l≤bound : (x : RealI) → RealI.l x ≤ bound x
l≤bound x = ≤-trans (r≤|r| (RealI.l x)) (abs-l≤bound x)

-- Hence the right endpoint itself stays below the bound.
--
-- 于是右端点本身也落在界之下。
u≤bound : (x : RealI) → RealI.u x ≤ bound x
u≤bound x = ≤-trans (r≤|r| (RealI.u x)) (abs-u≤bound x)

-- The left endpoint increases along the nesting, so its root is minimal.
--
-- 左端点沿嵌套递增，故其根端点为最小。
l0≤ln : (x : RealI) (n : ℕ) → l x 0 ≤ l x n
l0≤ln x n = l-mono' x {n = 0} {m = n} z≤n

-- The right endpoint decreases along the nesting, so its root is maximal.
--
-- 右端点沿嵌套递减，故其根端点为最大。
un≤u0 : (x : RealI) (n : ℕ) → u x n ≤ u x 0
un≤u0 x n = u-mono' x {n = 0} {m = n} z≤n

------------------------------------------------------------------------
-- The two sign cases of the membership bound
--
-- 成员界的两符号情形

a≤ux0 : (x : RealI) (n : ℕ) (a : ℚ) → a ≤ u x n → a ≤ u x 0
a≤ux0 x n a a≤uxn = ≤-trans a≤uxn (un≤u0 x n)

-- An element bounded by the right endpoint stays below the endpoint sum.
--
-- 被右端点界住的元素不超过端点绝对值之和。
a≤A+B : (x : RealI) (a : ℚ) → a ≤ u x 0 →
  a ≤ ∣ RealI.l x ∣ + ∣ RealI.u x ∣
a≤A+B x a a≤ux0 = begin
  a
    ≤⟨ a≤ux0 ⟩
  u x 0
    ≤⟨ r≤|r| (RealI.u x) ⟩
  ∣ RealI.u x ∣
    ≤⟨ m≤m+nℚ ∣ RealI.u x ∣ ∣ RealI.l x ∣ (0≤∣p∣ (RealI.l x)) ⟩
  ∣ RealI.u x ∣ + ∣ RealI.l x ∣
    ≤⟨ ≤-reflexive (+-comm ∣ RealI.u x ∣ ∣ RealI.l x ∣) ⟩
  ∣ RealI.l x ∣ + ∣ RealI.u x ∣
  ∎

-- The root left endpoint is below any element dominating a nested left one.
--
-- 根左端点不超过任何控制嵌套左端点的元素。
l0≤a : (x : RealI) (n : ℕ) (a : ℚ) → l x n ≤ a → l x 0 ≤ a
l0≤a x n a lxn≤a = ≤-trans (l0≤ln x n) lxn≤a

-a≤A+B : (x : RealI) (a : ℚ) → l x 0 ≤ a →
  - a ≤ ∣ RealI.l x ∣ + ∣ RealI.u x ∣
-a≤A+B x a l0≤a = begin
  - a
    ≤⟨ neg-antimono-≤ l0≤a ⟩
  - (l x 0)
    ≤⟨ -r≤|r| (RealI.l x) ⟩
  ∣ RealI.l x ∣
    ≤⟨ m≤m+nℚ ∣ RealI.l x ∣ ∣ RealI.u x ∣ (0≤∣p∣ (RealI.u x)) ⟩
  ∣ RealI.l x ∣ + ∣ RealI.u x ∣
  ∎

------------------------------------------------------------------------
-- The membership bound
--
-- 成员界

-- Every point between the ends of the n-th interval is bounded by the magnitude bound.
--
-- 第 n 层两端之间的点由幅度界界住。
inside : (x : RealI) (n : ℕ) (a : ℚ) →
  l x n ≤ a → a ≤ u x n → ∣ a ∣ ≤ bound x
inside x n a lxn≤a a≤uxn with ∣p∣≡p∨∣p∣≡-p a
... | inj₁ |a|≡a = begin
  ∣ a ∣
    ≤⟨ ≤-reflexive |a|≡a ⟩
  a
    ≤⟨ a≤A+B x a (a≤ux0 x n a a≤uxn) ⟩
  ∣ RealI.l x ∣ + ∣ RealI.u x ∣
    ≤⟨ A+B≤bound x ⟩
  bound x
  ∎
... | inj₂ |a|≡-a = begin
  ∣ a ∣
    ≤⟨ ≤-reflexive |a|≡-a ⟩
  - a
    ≤⟨ -a≤A+B x a (l0≤a x n a lxn≤a) ⟩
  ∣ RealI.l x ∣ + ∣ RealI.u x ∣
    ≤⟨ A+B≤bound x ⟩
  bound x
  ∎

------------------------------------------------------------------------
-- Boundedness
--
-- 有界性

-- The magnitude bound together with its non negativity and the interior estimate.
--
-- 幅度界及其非负性与内部估计一并给出。
bounded : (x : RealI) → Σ ℚ λ M →
          0ℚ ≤ M ×
          (∀ n a → l x n ≤ a → a ≤ u x n → ∣ a ∣ ≤ M)
bounded x = bound x , 0≤bound x , inside x
