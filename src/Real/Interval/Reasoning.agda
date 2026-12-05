------------------------------------------------------------------------
-- Reasoning about rational inequalities
--
-- 有理数不等式的推理
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Reasoning where

open import Data.Rational using (ℚ; _≤_; _<_)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; <-trans; <-≤-trans; ≤-<-trans)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)

------------------------------------------------------------------------
-- Equational reasoning syntax for _≤_ and _<_ on ℚ
--
-- ℚ 上 _≤_ 与 _<_ 的链式推理语法

infix 1 begin≤_ begin<_
infixr 2 _≈⟨_⟩_ _≤⟨_⟩_ _≤⟨_⟩<_ _<⟨_⟩<_ _<⟨_⟩≤_
infix 3 _<⟨_⟩≤[_] _<⟨_⟩≈[_] _<⟨_⟩<[_] _≤⟨_⟩<[_] _≤⟨_⟩≤⟨_⟩<[_] _≤⟨_⟩<⟨_⟩<[_] _<⟨_⟩≤⟨_⟩≤[_] _≤⟨_⟩<⟨_⟩≤[_] _<⟨_⟩≤⟨_⟩≤⟨_⟩≤[_] _<⟨_⟩≤⟨_⟩<[_] _≤⟨_⟩≈[_]
infix 3 _≤∎

begin≤_ : ∀ {x y : ℚ} → x ≤ y → x ≤ y
begin≤ x≤y = x≤y

begin<_ : ∀ {x y : ℚ} → x < y → x < y
begin< x<y = x<y

-- Transport along propositional equality on the left.
--
-- 沿左侧的命题相等传输。
_≈⟨_⟩_ : ∀ (x {y z} : ℚ) → x ≡ y → y ≤ z → x ≤ z
x ≈⟨ p ⟩ q = ≤-trans (≤-reflexive p) q

-- Basic chain step and terminal.
--
-- 基本链步骤与终点。
_≤⟨_⟩_ : ∀ (x {y z} : ℚ) → x ≤ y → y ≤ z → x ≤ z
x ≤⟨ p ⟩ q = ≤-trans p q

_≤∎ : ∀ (x : ℚ) → x ≤ x
x ≤∎ = ≤-refl

-- Mixed chains: each step switches between ≤ and <.
--
-- 混合链：每步在 ≤ 与 < 之间切换。
_≤⟨_⟩<_ : ∀ (x {y z} : ℚ) → x ≤ y → y < z → x < z
x ≤⟨ p ⟩< q = ≤-<-trans p q

_<⟨_⟩<_ : ∀ (x {y z} : ℚ) → x < y → y < z → x < z
x <⟨ p ⟩< q = <-trans p q

-- One strict step followed by a non-strict one; a strict comparison may
-- be continued after a non-strict step of this shape.
--
-- 一步严格比较接一步非严格比较；严格比较后面仍可继续接非严格步。
_<⟨_⟩≤_ : ∀ (x {y z} : ℚ) → x < y → y ≤ z → x < z
x <⟨ p ⟩≤ q = <-≤-trans p q

-- Termination of a mixed chain: the proof is bracketed explicitly.
--
-- 混合链的收尾：证明用方括号显式给出。
_<⟨_⟩≤[_] : ∀ (x {y z} : ℚ) → x < y → y ≤ z → x < z
x <⟨ p ⟩≤[ q ] = x <⟨ p ⟩≤ q

-- Terminal of a strict chain whose last step is itself strict: the closing
-- strict comparison is given in brackets, and the end point is read off.
--
-- 最后一步仍为严格比较的严格链的收尾：收尾的严格比较写在方括号里，终点由
-- 它确定。
_<⟨_⟩<[_] : ∀ (x : ℚ) {y z : ℚ} → x < y → y < z → x < z
_<⟨_⟩<[_] x p q = _<⟨_⟩<_ x p q

-- Terminal of a chain that opens with a non-strict step and closes with a
-- strict comparison in brackets.
--
-- 以非严格步开头、以方括号中的严格比较收尾的链。
_≤⟨_⟩<[_] : ∀ (x : ℚ) {y z : ℚ} → x ≤ y → y < z → x < z
_≤⟨_⟩<[_] x p q = _≤⟨_⟩<_ x p q

-- Terminal of a chain with two non-strict steps closed by one strict step.
--
-- 两步非严格、一步严格收尾的链终点。
_≤⟨_⟩≤⟨_⟩<[_] : ∀ (x : ℚ) {y z w : ℚ}
  → x ≤ y → y ≤ z → z < w → x < w
_≤⟨_⟩≤⟨_⟩<[_] x p q r = _≤⟨_⟩<_ x (_≤⟨_⟩_ x p q) r

-- Terminal of a chain opening non-strict and closing with two strict steps:
-- the closing pair is given in brackets.
--
-- 以非严格步开头、以两步严格比较收尾的链终点：收尾的两步写在方括号里。
_≤⟨_⟩<⟨_⟩<[_] : ∀ (x : ℚ) {y z w : ℚ}
  → x ≤ y → y < z → z < w → x < w
_≤⟨_⟩<⟨_⟩<[_] x {y} p q r = _≤⟨_⟩<_ x p (_<⟨_⟩<_ y q r)

-- Terminal of a chain opening strict and closing with two non-strict steps:
-- the closing pair is given in brackets.
--
-- 以严格步开头、以两步非严格收尾的链终点：收尾的两步写在方括号里。
_<⟨_⟩≤⟨_⟩≤[_] : ∀ (x : ℚ) {y z w : ℚ}
  → x < y → y ≤ z → z ≤ w → x < w
_<⟨_⟩≤⟨_⟩≤[_] x p q r = _<⟨_⟩≤_ x (_<⟨_⟩≤_ x p q) r

-- Terminal of a chain with a non-strict step, a strict step and a
-- non-strict step: the closing pair is given in brackets.
--
-- 一步非严格、一步严格、一步非严格收尾的链终点：收尾两步写在方括号里。
_≤⟨_⟩<⟨_⟩≤[_] : ∀ (x : ℚ) {y z w : ℚ}
  → x ≤ y → y < z → z ≤ w → x < w
_≤⟨_⟩<⟨_⟩≤[_] x p q r = _<⟨_⟩≤_ x (_≤⟨_⟩<_ x p q) r

-- Terminal of a chain opening strict and closing with three non-strict steps:
-- the closing three are given in brackets.
--
-- 以严格步开头、以三步非严格收尾的链终点：收尾三步写在方括号里。
_<⟨_⟩≤⟨_⟩≤⟨_⟩≤[_] : ∀ (x : ℚ) {y z w v : ℚ}
  → x < y → y ≤ z → z ≤ w → w ≤ v → x < v
_<⟨_⟩≤⟨_⟩≤⟨_⟩≤[_] x p q r s =
  _<⟨_⟩≤_ x (_<⟨_⟩≤_ x (_<⟨_⟩≤_ x p q) r) s

-- Terminal of a chain opening and closing strict with a non-strict middle
-- step: the closing comparison is given in brackets.
--
-- 以严格步开头和收尾、中间一步非严格的链终点：收尾的比较写在方括号里。
_<⟨_⟩≤⟨_⟩<[_] : ∀ (x : ℚ) {y z w : ℚ}
  → x < y → y ≤ z → z < w → x < w
_<⟨_⟩≤⟨_⟩<[_] x p q r = _<⟨_⟩<_ x (_<⟨_⟩≤_ x p q) r

-- Strict chain closed by a propositional equality: the equality is given
-- in brackets, and the end point is read off from it.
--
-- 以命题等式收尾的严格链：等式写在方括号里，终点由它确定。
_<⟨_⟩≈[_] : ∀ (x {y z} : ℚ) → x < y → y ≡ z → x < z
x <⟨ p ⟩≈[ q ] = subst (λ w → x < w) q p

-- Terminal of a non-strict chain whose last step is a propositional equality:
-- the equality is given in brackets, and the end point is read off from it.
--
-- 以命题等式收尾的非严格链：等式写在方括号里，终点由它确定。
_≤⟨_⟩≈[_] : ∀ (x {y z} : ℚ) → x ≤ y → y ≡ z → x ≤ z
x ≤⟨ p ⟩≈[ q ] = subst (λ w → x ≤ w) q p
