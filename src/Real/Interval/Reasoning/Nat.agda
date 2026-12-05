------------------------------------------------------------------------
-- Chain syntax for the natural-number order, mirroring the rational one
--
-- 自然数序的链式语法，与有理数上的语法同形
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Reasoning.Nat where

open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.Nat.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; <-trans; <-≤-trans; ≤-<-trans)
open import Relation.Binary.PropositionalEquality using (_≡_)

infix 1 beginℕ≤_ beginℕ<_
infixr 2 _≈ℕ⟨_⟩_ _≤ℕ⟨_⟩_ _≤ℕ⟨_⟩<_ _<ℕ⟨_⟩<_ _<ℕ⟨_⟩≤_
infix 3 _≤ℕ∎ _<ℕ⟨_⟩≤[_] _<ℕ⟨_⟩<[_] _≤ℕ⟨_⟩<[_] _≤ℕ⟨_⟩≤ℕ⟨_⟩<[_] _<ℕ⟨_⟩≤ℕ⟨_⟩≤[_] _≤ℕ⟨_⟩<ℕ⟨_⟩≤ℕ[_]

------------------------------------------------------------------------
-- Non-strict chains
--
-- 非严格链

-- Start a chain over the natural numbers, or restate a single comparison
-- as a chain.
--
-- 开始一条自然数上的链，或把单个比较写成链。
beginℕ≤_ : {x y : ℕ} → x ≤ y → x ≤ y
beginℕ≤ x≤y = x≤y

-- One equality step; the equality enters the non-strict relation on the
-- left.
--
-- 一步命题相等；相等经左侧进入非严格关系。
_≈ℕ⟨_⟩_ : (x : ℕ) {y z : ℕ} → x ≡ y → y ≤ z → x ≤ z
x ≈ℕ⟨ p ⟩ q = ≤-trans (≤-reflexive p) q

-- One non-strict step.
--
-- 一步非严格比较。
_≤ℕ⟨_⟩_ : (x : ℕ) {y z : ℕ} → x ≤ y → y ≤ z → x ≤ z
x ≤ℕ⟨ p ⟩ q = ≤-trans p q

-- End a chain.
--
-- 结束一条链。
_≤ℕ∎ : (x : ℕ) → x ≤ x
x ≤ℕ∎ = ≤-refl

------------------------------------------------------------------------
-- Strict chains
--
-- 严格链

-- Start a chain whose first step is strict.
--
-- 开始一条首步严格的链。
beginℕ<_ : {x y : ℕ} → x < y → x < y
beginℕ<_ x<y = x<y

-- One non-strict step inside a strict chain.
--
-- 严格链中的一步非严格比较。
_≤ℕ⟨_⟩<_ : (x : ℕ) {y z : ℕ} → x ≤ y → y < z → x < z
x ≤ℕ⟨ p ⟩< q = ≤-<-trans p q

-- One strict step.
--
-- 一步严格比较。
_<ℕ⟨_⟩<_ : (x : ℕ) {y z : ℕ} → x < y → y < z → x < z
x <ℕ⟨ p ⟩< q = <-trans p q

-- One strict step followed by a non-strict one.
--
-- 一步严格比较接一步非严格比较。
_<ℕ⟨_⟩≤_ : (x : ℕ) {y z : ℕ} → x < y → y ≤ z → x < z
x <ℕ⟨ p ⟩≤ q = <-≤-trans p q

-- Terminal of a strict chain whose last step is non-strict.
--
-- 以非严格比较收尾的严格链的收尾。
_<ℕ⟨_⟩≤[_] : (x : ℕ) {y z : ℕ} → x < y → y ≤ z → x < z
x <ℕ⟨ p ⟩≤[ q ] = x <ℕ⟨ p ⟩≤ q

-- Terminal of a strict chain whose last step is strict.
--
-- 以严格比较收尾的严格链的收尾。
_<ℕ⟨_⟩<[_] : (x : ℕ) {y z : ℕ} → x < y → y < z → x < z
x <ℕ⟨ p ⟩<[ q ] = x <ℕ⟨ p ⟩< q

-- Terminal of a chain that opens with a non-strict step and closes with a
-- strict comparison in brackets.
--
-- 以非严格步开头、以方括号中的严格比较收尾的链。
_≤ℕ⟨_⟩<[_] : (x : ℕ) {y z : ℕ} → x ≤ y → y < z → x < z
x ≤ℕ⟨ p ⟩<[ q ] = x ≤ℕ⟨ p ⟩< q

-- Terminal of a chain with two non-strict steps closed by one strict step.
--
-- 两步非严格、一步严格收尾的链终点。
_≤ℕ⟨_⟩≤ℕ⟨_⟩<[_] : ∀ (x : ℕ) {y z w : ℕ}
  → x ≤ y → y ≤ z → z < w → x < w
_≤ℕ⟨_⟩≤ℕ⟨_⟩<[_] x p q r = _≤ℕ⟨_⟩<[_] x (_≤ℕ⟨_⟩_ x p q) r

-- Terminal of a chain with a non-strict step, a strict step and a
-- non-strict step: the closing pair is given in brackets.
--
-- 一步非严格、一步严格、一步非严格收尾的链终点：收尾两步写在方括号里。
_≤ℕ⟨_⟩<ℕ⟨_⟩≤ℕ[_] : (x : ℕ) {y z w : ℕ}
  → x ≤ y → y < z → z ≤ w → x < w
_≤ℕ⟨_⟩<ℕ⟨_⟩≤ℕ[_] x p q r = _<ℕ⟨_⟩≤_ x (_≤ℕ⟨_⟩<_ x p q) r

-- Terminal of a chain opening strict and closing with two non-strict steps:
-- the closing pair is given in brackets.
--
-- 以严格步开头、以两步非严格收尾的链终点：收尾的两步写在方括号里。
_<ℕ⟨_⟩≤ℕ⟨_⟩≤[_] : ∀ (x : ℕ) {y z w : ℕ}
  → x < y → y ≤ z → z ≤ w → x < w
_<ℕ⟨_⟩≤ℕ⟨_⟩≤[_] x p q r = _<ℕ⟨_⟩≤_ x (_<ℕ⟨_⟩≤_ x p q) r
