------------------------------------------------------------------------
-- Chain syntax for the interval order, mirroring the rational one
--
-- 区间序的链式语法，与有理数上的语法同形
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Reasoning.Order where

open import Real.Interval using (RealI)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (≤ℝ-refl; <-≤ℝ-trans; ≤ℝ-<trans; ≈⇒≤ℝ)

infix 1 beginℝ≤_ beginℝ<_
infixr 2 _≈ℝ⟨_⟩≤_ _≤ℝ⟨_⟩_ _≤ℝ⟨_⟩<_ _<ℝ⟨_⟩<_ _≈ℝ⟨_⟩<_ _<ℝ⟨_⟩≤_
infix 3 _≤ℝ∎ _<ℝ⟨_⟩≤[_] _<ℝ⟨_⟩≈[_] _<ℝ⟨_⟩<[_] _≤ℝ⟨_⟩<[_] _≤ℝ⟨_⟩≤ℝ⟨_⟩<[_] _<ℝ⟨_⟩≤ℝ⟨_⟩≤[_] _≤ℝ⟨_⟩<ℝ⟨_⟩≤ℝ[_]

------------------------------------------------------------------------
-- Non-strict chains
--
-- 非严格链

-- Start a chain, or restate a single comparison as a chain.
--
-- 开始一条链，或把单个比较写成链。
beginℝ≤_ : {x y : RealI} → x ≤ℝ y → x ≤ℝ y
beginℝ≤_ x≤y = x≤y

-- One non-strict step; equality steps enter through `≈⇒≤ℝ` on the left.
--
-- 一步非严格比较；等式步经左侧的 `≈⇒≤ℝ` 进入。
_≤ℝ⟨_⟩_ : (x : RealI) {y z : RealI} → x ≤ℝ y → y ≤ℝ z → x ≤ℝ z
_≤ℝ⟨_⟩_ _ p q = ≤ℝ-trans p q

-- One equality step opening or continuing a non-strict chain.
--
-- 开启或延续非严格链的等式步。
_≈ℝ⟨_⟩≤_ : (x : RealI) {y z : RealI} → x ≈ℝ y → y ≤ℝ z → x ≤ℝ z
_≈ℝ⟨_⟩≤_ _ p q = ≤ℝ-trans (≈⇒≤ℝ p) q

-- End a chain.
--
-- 结束一条链。
_≤ℝ∎ : (x : RealI) → x ≤ℝ x
_≤ℝ∎ _ = ≤ℝ-refl

------------------------------------------------------------------------
-- Strict chains
--
-- 严格链

-- Start a chain whose head step is non-strict and whose later steps are
-- strict. A strict chain cannot start with a bare term, because the
-- relation of the chain is fixed by its markers.
--
-- 开始一条首步非严格、后续严格的链。严格链不能以裸项开头，链的关系由
-- 标记决定。
beginℝ<_ : {x y : RealI} → x <ℝ y → x <ℝ y
beginℝ<_ x<y = x<y

-- One non-strict step inside a strict chain.
--
-- 严格链中的一步非严格比较。
_≤ℝ⟨_⟩<_ : (x : RealI) {y z : RealI} → x ≤ℝ y → y <ℝ z → x <ℝ z
_≤ℝ⟨_⟩<_ _ p q = ≤ℝ-<trans p q

-- One strict step followed by a non-strict one.
--
-- 一步严格比较接一步非严格比较。
_<ℝ⟨_⟩≤_ : (x : RealI) {y z : RealI} → x <ℝ y → y ≤ℝ z → x <ℝ z
_<ℝ⟨_⟩≤_ _ p q = <-≤ℝ-trans p q

-- One strict step.
--
-- 一步严格比较。
_<ℝ⟨_⟩<_ : (x : RealI) {y z : RealI} → x <ℝ y → y <ℝ z → x <ℝ z
_<ℝ⟨_⟩<_ _ p q = <-trans p q

-- Terminal of a strict chain: the closing non-strict comparison is given
-- in brackets, and the end point is read off from it. This terminal is
-- postfix, so the step it closes must be the last one written.
--
-- 严格链的收尾：收尾的非严格比较写在方括号里，终点由它确定。该收尾是
-- 后置运算符，故它只能紧接所收尾的最后一步。
_<ℝ⟨_⟩≤[_] : (x : RealI) {y z : RealI} → x <ℝ y → y ≤ℝ z → x <ℝ z
_<ℝ⟨_⟩≤[_] _ p q = _<ℝ⟨_⟩≤_ _ p q

-- One equality step opening a strict chain.
--
-- 以一步等式开头的严格链。
_≈ℝ⟨_⟩<_ : (x : RealI) {y z : RealI} → x ≈ℝ y → y <ℝ z → x <ℝ z
_≈ℝ⟨_⟩<_ _ p q = ≤ℝ-<trans (≈⇒≤ℝ p) q

-- Terminal of a strict chain whose last step is itself strict.
--
-- 最后一步仍为严格比较的严格链的收尾。
_<ℝ⟨_⟩<[_] : (x : RealI) {y z : RealI} → x <ℝ y → y <ℝ z → x <ℝ z
_<ℝ⟨_⟩<[_] x p q = _<ℝ⟨_⟩<_ x p q

-- Terminal of a chain that opens with a non-strict step and closes with a
-- strict comparison in brackets.
--
-- 以非严格步开头、以方括号中的严格比较收尾的链。
_≤ℝ⟨_⟩<[_] : (x : RealI) {y z : RealI} → x ≤ℝ y → y <ℝ z → x <ℝ z
_≤ℝ⟨_⟩<[_] x p q = _≤ℝ⟨_⟩<_ x p q

-- Terminal of a chain with two non-strict steps closed by one strict step.
--
-- 两步非严格、一步严格收尾的链终点。
_≤ℝ⟨_⟩≤ℝ⟨_⟩<[_] : (x : RealI) {y z w : RealI}
  → x ≤ℝ y → y ≤ℝ z → z <ℝ w → x <ℝ w
_≤ℝ⟨_⟩≤ℝ⟨_⟩<[_] x p q r = _≤ℝ⟨_⟩<_ x (_≤ℝ⟨_⟩_ x p q) r

-- Terminal of a chain with a non-strict step, a strict step and a
-- non-strict step: the closing pair is given in brackets.
--
-- 一步非严格、一步严格、一步非严格收尾的链终点：收尾两步写在方括号里。
_≤ℝ⟨_⟩<ℝ⟨_⟩≤ℝ[_] : (x : RealI) {y z w : RealI}
  → x ≤ℝ y → y <ℝ z → z ≤ℝ w → x <ℝ w
_≤ℝ⟨_⟩<ℝ⟨_⟩≤ℝ[_] x p q r = _<ℝ⟨_⟩≤_ x (_≤ℝ⟨_⟩<_ x p q) r

-- Terminal of a chain opening strict and closing with two non-strict steps:
-- the closing pair is given in brackets.
--
-- 以严格步开头、以两步非严格收尾的链终点：收尾的两步写在方括号里。
_<ℝ⟨_⟩≤ℝ⟨_⟩≤[_] : (x : RealI) {y z w : RealI}
  → x <ℝ y → y ≤ℝ z → z ≤ℝ w → x <ℝ w
_<ℝ⟨_⟩≤ℝ⟨_⟩≤[_] x p q r = _<ℝ⟨_⟩≤_ x (_<ℝ⟨_⟩≤_ x p q) r

-- Terminal of a strict chain closed by an equality: the equality is given
-- in brackets, and the end point is read off from it.
--
-- 以等式收尾的严格链的收尾：等式写在方括号里，终点由它确定。
_<ℝ⟨_⟩≈[_] : (x : RealI) {y z : RealI} → x <ℝ y → y ≈ℝ z → x <ℝ z
_<ℝ⟨_⟩≈[_] _ p q = <-≤ℝ-trans p (≈⇒≤ℝ q)
