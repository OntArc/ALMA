------------------------------------------------------------------------
-- Additive group laws for RealI
--
-- RealI 的加法群律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.ArithLaws where

open import Data.Rational using (_+_; _-_; _<_; ∣_∣) renaming (-_ to neg)
open import Data.Rational.Base using (0ℚ)
open import Data.Rational.Properties using
  (+-identityˡ; +-identityʳ; +-inverseˡ; +-inverseʳ; +-assoc; +-comm
  ; neg-distrib-+)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; sym; trans; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive; neg-0; sub-cancel-common)
open import Real.IntervalEquiv using (centre)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; negℝ; _-ℝ_)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Kit using (≈ℝ-of-eq)
open import Real.Interval.Node using (centre-add; centre-neg; centre-sub; centre-0ℝ)

------------------------------------------------------------------------
-- Associativity
--
-- 结合律

+ℝ-assoc : (x y z : RealI) →
           (x +ℝ y) +ℝ z ≈ℝ x +ℝ (y +ℝ z)
+ℝ-assoc x y z = ≈ℝ-of-eq _ _ λ n →
  let
    cx = centre x n
    cy = centre y n
    cz = centre z n

    lhs : centre ((x +ℝ y) +ℝ z) n ≡ (cx + cy) + cz
    lhs = begin
        centre ((x +ℝ y) +ℝ z) n
      ≡⟨ centre-add (x +ℝ y) z n ⟩
        centre (x +ℝ y) n + cz
      ≡⟨ cong (λ w → w + cz) (centre-add x y n) ⟩
        (cx + cy) + cz
      ∎

    rhs : centre (x +ℝ (y +ℝ z)) n ≡ cx + (cy + cz)
    rhs = begin
        centre (x +ℝ (y +ℝ z)) n
      ≡⟨ centre-add x (y +ℝ z) n ⟩
        cx + centre (y +ℝ z) n
      ≡⟨ cong (λ w → cx + w) (centre-add y z n) ⟩
        cx + (cy + cz)
      ∎
  in begin
      centre ((x +ℝ y) +ℝ z) n
    ≡⟨ lhs ⟩
      (cx + cy) + cz
    ≡⟨ +-assoc cx cy cz ⟩
      cx + (cy + cz)
    ≡⟨ sym rhs ⟩
      centre (x +ℝ (y +ℝ z)) n
    ∎

------------------------------------------------------------------------
-- Commutativity
--
-- 交换律

+ℝ-comm : (x y : RealI) → x +ℝ y ≈ℝ y +ℝ x
+ℝ-comm x y = ≈ℝ-of-eq _ _ λ n →
  begin
    centre (x +ℝ y) n
  ≡⟨ centre-add x y n ⟩
    centre x n + centre y n
  ≡⟨ +-comm (centre x n) (centre y n) ⟩
    centre y n + centre x n
  ≡⟨ sym (centre-add y x n) ⟩
    centre (y +ℝ x) n
  ∎

------------------------------------------------------------------------
-- Identities
--
-- 单位元

+ℝ-identityˡ : (x : RealI) → 0ℝ +ℝ x ≈ℝ x
+ℝ-identityˡ x = ≈ℝ-of-eq _ _ λ n →
  begin
    centre (0ℝ +ℝ x) n
  ≡⟨ centre-add 0ℝ x n ⟩
    centre 0ℝ n + centre x n
  ≡⟨ cong (λ w → w + centre x n) (centre-0ℝ n) ⟩
    0ℚ + centre x n
  ≡⟨ +-identityˡ (centre x n) ⟩
    centre x n
  ∎

+ℝ-identityʳ : (x : RealI) → x +ℝ 0ℝ ≈ℝ x
+ℝ-identityʳ x = ≈ℝ-of-eq _ _ λ n →
  begin
    centre (x +ℝ 0ℝ) n
  ≡⟨ centre-add x 0ℝ n ⟩
    centre x n + centre 0ℝ n
  ≡⟨ cong (λ w → centre x n + w) (centre-0ℝ n) ⟩
    centre x n + 0ℚ
  ≡⟨ +-identityʳ (centre x n) ⟩
    centre x n
  ∎

------------------------------------------------------------------------
-- Inverses
--
-- 逆元

+ℝ-inverseˡ : (x : RealI) → negℝ x +ℝ x ≈ℝ 0ℝ
+ℝ-inverseˡ x = ≈ℝ-of-eq _ _ λ n →
  begin
    centre (negℝ x +ℝ x) n
  ≡⟨ centre-add (negℝ x) x n ⟩
    centre (negℝ x) n + centre x n
  ≡⟨ cong (λ w → w + centre x n) (centre-neg x n) ⟩
    neg (centre x n) + centre x n
  ≡⟨ +-inverseˡ (centre x n) ⟩
    0ℚ
  ≡⟨ sym (centre-0ℝ n) ⟩
    centre 0ℝ n
  ∎

+ℝ-inverseʳ : (x : RealI) → x +ℝ negℝ x ≈ℝ 0ℝ
+ℝ-inverseʳ x = ≈ℝ-of-eq _ _ λ n →
  begin
    centre (x +ℝ negℝ x) n
  ≡⟨ centre-add x (negℝ x) n ⟩
    centre x n + centre (negℝ x) n
  ≡⟨ cong (λ w → centre x n + w) (centre-neg x n) ⟩
    centre x n + neg (centre x n)
  ≡⟨ +-inverseʳ (centre x n) ⟩
    0ℚ
  ≡⟨ sym (centre-0ℝ n) ⟩
    centre 0ℝ n
  ∎

------------------------------------------------------------------------
-- Negation involution
--
-- 取负对合

-- Negation is an involution at the approximate level.
--
-- 取负在近似层是对合。
negℝ-negℝ : (x : RealI) → negℝ (negℝ x) ≈ℝ x
negℝ-negℝ x = ≈ℝ-of-eq _ _ λ n →
  begin
    centre (negℝ (negℝ x)) n
  ≡⟨ centre-neg (negℝ x) n ⟩
    neg (centre (negℝ x) n)
  ≡⟨ cong neg (centre-neg x n) ⟩
    neg (neg (centre x n))
  ≡⟨ neg-involutive (centre x n) ⟩
    centre x n
  ∎

-- The negation of zero is zero.
--
-- 零的相反数是零。
negℝ-0ℝ : negℝ 0ℝ ≈ℝ 0ℝ
negℝ-0ℝ = ≈ℝ-of-eq _ _ λ n →
  begin
    centre (negℝ 0ℝ) n
  ≡⟨ centre-neg 0ℝ n ⟩
    neg (centre 0ℝ n)
  ≡⟨ cong neg (centre-0ℝ n) ⟩
    neg 0ℚ
  ≡⟨ sym (centre-0ℝ n) ⟩
    centre 0ℝ n
  ∎

------------------------------------------------------------------------
-- Derived laws
--
-- 导出律

-- Subtracting an interval from itself gives zero.
--
-- 区间减去自身得零。
x-ℝx : (x : RealI) → x -ℝ x ≈ℝ 0ℝ
x-ℝx x = +ℝ-inverseʳ x

-ℝ-add : (x y z : RealI) → (x -ℝ y) +ℝ z ≈ℝ (x +ℝ z) -ℝ y
-ℝ-add x y z = ≈ℝ-of-eq _ _ λ n →
  let
    cx  = centre x n
    cy  = centre y n
    cz  = centre z n
    ncy = neg cy

    lhs : centre ((x -ℝ y) +ℝ z) n ≡ (cx + ncy) + cz
    lhs = begin
        centre ((x -ℝ y) +ℝ z) n
      ≡⟨ centre-add (x -ℝ y) z n ⟩
        centre (x -ℝ y) n + cz
      ≡⟨ cong (λ w → w + cz) (begin
            centre (x -ℝ y) n
          ≡⟨ centre-add x (negℝ y) n ⟩
            cx + centre (negℝ y) n
          ≡⟨ cong (λ w → cx + w) (centre-neg y n) ⟩
            cx + ncy
          ∎) ⟩
        (cx + ncy) + cz
      ∎

    rhs : centre ((x +ℝ z) -ℝ y) n ≡ (cx + cz) + ncy
    rhs = begin
        centre ((x +ℝ z) -ℝ y) n
      ≡⟨ centre-add (x +ℝ z) (negℝ y) n ⟩
        centre (x +ℝ z) n + centre (negℝ y) n
      ≡⟨ cong (λ w → w + centre (negℝ y) n) (centre-add x z n) ⟩
        (cx + cz) + centre (negℝ y) n
      ≡⟨ cong (λ w → (cx + cz) + w) (centre-neg y n) ⟩
        (cx + cz) + ncy
      ∎

    key : (cx + ncy) + cz ≡ (cx + cz) + ncy
    key = begin
        (cx + ncy) + cz
      ≡⟨ +-assoc cx ncy cz ⟩
        cx + (ncy + cz)
      ≡⟨ cong (cx +_) (+-comm ncy cz) ⟩
        cx + (cz + ncy)
      ≡⟨ sym (+-assoc cx cz ncy) ⟩
        (cx + cz) + ncy
      ∎
  in begin
      centre ((x -ℝ y) +ℝ z) n
    ≡⟨ lhs ⟩
      (cx + ncy) + cz
    ≡⟨ key ⟩
      (cx + cz) + ncy
    ≡⟨ sym rhs ⟩
      centre ((x +ℝ z) -ℝ y) n
    ∎

-- Subtracting then adding back cancels
-- The centre of `x -ℝ y` is `cx - cy`, and `(cx - cy) + cy` collapses
-- through associativity and the additive inverse.
--
-- 减去再加回相消
-- `x -ℝ y` 的中心是 `cx - cy`，`(cx - cy) + cy` 经结合律与加法逆元收缩。
sub-add-cancelℝ : (x y : RealI) → (x -ℝ y) +ℝ y ≈ℝ x
sub-add-cancelℝ x y = ≈ℝ-of-eq _ _ λ n →
  let
    cx = centre x n
    cy = centre y n

    sub : centre (x -ℝ y) n ≡ cx + neg cy
    sub = begin
        centre (x -ℝ y) n
      ≡⟨ centre-add x (negℝ y) n ⟩
        cx + centre (negℝ y) n
      ≡⟨ cong (λ w → cx + w) (centre-neg y n) ⟩
        cx + neg cy
      ∎
  in begin
      centre ((x -ℝ y) +ℝ y) n
    ≡⟨ centre-add (x -ℝ y) y n ⟩
      centre (x -ℝ y) n + cy
    ≡⟨ cong (λ w → w + cy) sub ⟩
      (cx + neg cy) + cy
    ≡⟨ +-assoc cx (neg cy) cy ⟩
      cx + (neg cy + cy)
    ≡⟨ cong (λ w → cx + w) (+-inverseˡ cy) ⟩
      cx + 0ℚ
    ≡⟨ +-identityʳ cx ⟩
      cx
    ∎

------------------------------------------------------------------------
-- Zero on the right of a difference
--
-- 差运算右端的零

-- Subtracting zero leaves a real unchanged.
--
-- 减去零不改变实数。
-ℝ-identity : (x : RealI) → x -ℝ 0ℝ ≈ℝ x
-ℝ-identity x = ≈ℝ-of-eq _ _ λ n → begin
    centre (x -ℝ 0ℝ) n
  ≡⟨ centre-add x (negℝ 0ℝ) n ⟩
    centre x n + centre (negℝ 0ℝ) n
  ≡⟨ cong (λ w → centre x n + w) (centre-neg 0ℝ n) ⟩
    centre x n + neg (centre 0ℝ n)
  ≡⟨ cong (λ w → centre x n + neg w) (centre-0ℝ n) ⟩
    centre x n + neg 0ℚ
  ≡⟨ cong (λ w → centre x n + w) neg-0 ⟩
    centre x n + 0ℚ
  ≡⟨ +-identityʳ (centre x n) ⟩
    centre x n
  ∎

-- Zero minus a real is its negation.
--
-- 零减去实数等于其相反数。
-ℝ-zeroˡ : (x : RealI) → 0ℝ -ℝ x ≈ℝ negℝ x
-ℝ-zeroˡ x = ≈ℝ-of-eq _ _ λ n → begin
    centre (0ℝ -ℝ x) n
  ≡⟨ centre-add 0ℝ (negℝ x) n ⟩
    centre 0ℝ n + centre (negℝ x) n
  ≡⟨ cong (λ w → w + centre (negℝ x) n) (centre-0ℝ n) ⟩
    0ℚ + centre (negℝ x) n
  ≡⟨ cong (λ w → 0ℚ + w) (centre-neg x n) ⟩
    0ℚ + neg (centre x n)
  ≡⟨ +-identityˡ (neg (centre x n)) ⟩
    neg (centre x n)
  ≡⟨ sym (centre-neg x n) ⟩
    centre (negℝ x) n
  ∎

------------------------------------------------------------------------
-- Antisymmetry of the difference
--
-- 差的反对称性

-- Subtracting in the other order is the negation of the difference.
-- One chain walks from the centre of the negated difference to the
-- centre of the difference, `+-comm` swapping the two summands mid-way.
--
-- 换个次序相减等于差的相反数。
-- 一条链从取负后的差的中心走到差的中心，中途由 `+-comm` 交换两个加数。
-ℝ-anti : (x y : RealI) → x -ℝ y ≈ℝ negℝ (y -ℝ x)
-ℝ-anti x y = ≈ℝ-of-eq _ _ λ n → begin
    centre (x +ℝ negℝ y) n
  ≡⟨ centre-add x (negℝ y) n ⟩
    centre x n + centre (negℝ y) n
  ≡⟨ cong (λ w → centre x n + w) (centre-neg y n) ⟩
    centre x n + neg (centre y n)
  ≡⟨ +-comm (centre x n) (neg (centre y n)) ⟩
    neg (centre y n) + centre x n
  ≡⟨ cong (λ w → neg (centre y n) + w)
       (sym (neg-involutive (centre x n))) ⟩
    neg (centre y n) + neg (neg (centre x n))
  ≡⟨ sym (neg-distrib-+ (centre y n) (neg (centre x n))) ⟩
    neg (centre y n + neg (centre x n))
  ≡⟨ cong (λ w → neg (centre y n + w)) (sym (centre-neg x n)) ⟩
    neg (centre y n + centre (negℝ x) n)
  ≡⟨ cong neg (sym (centre-add y (negℝ x) n)) ⟩
    neg (centre (y -ℝ x) n)
  ≡⟨ sym (centre-neg (y -ℝ x) n) ⟩
    centre (negℝ (y -ℝ x)) n
  ∎

------------------------------------------------------------------------
-- Negated difference of negations
--
-- 相反数之差的相反侧

-- Negating both operands of a difference reverses the difference.
-- The double negation on the second centre is removed by involution.
--
-- 两个操作数同时取相反数会把差反向。
-- 第二个中心上的双重否定经对合律消去。
negℝ-sub-negℝ : (x y : RealI) → negℝ x -ℝ negℝ y ≈ℝ y -ℝ x
negℝ-sub-negℝ x y = ≈ℝ-of-eq _ _ λ n → begin
    centre (negℝ x +ℝ negℝ (negℝ y)) n
  ≡⟨ centre-add (negℝ x) (negℝ (negℝ y)) n ⟩
    centre (negℝ x) n + centre (negℝ (negℝ y)) n
  ≡⟨ cong (λ w → w + centre (negℝ (negℝ y)) n)
       (centre-neg x n) ⟩
    neg (centre x n) + centre (negℝ (negℝ y)) n
  ≡⟨ cong (λ w → neg (centre x n) + w)
       (centre-neg (negℝ y) n) ⟩
    neg (centre x n) + neg (centre (negℝ y) n)
  ≡⟨ cong (λ w → neg (centre x n) + neg w) (centre-neg y n) ⟩
    neg (centre x n) + neg (neg (centre y n))
  ≡⟨ cong (λ w → neg (centre x n) + w)
       (neg-involutive (centre y n)) ⟩
    neg (centre x n) + centre y n
  ≡⟨ +-comm (neg (centre x n)) (centre y n) ⟩
    centre y n + neg (centre x n)
  ≡⟨ cong (λ w → centre y n + w) (sym (centre-neg x n)) ⟩
    centre y n + centre (negℝ x) n
  ≡⟨ sym (centre-add y (negℝ x) n) ⟩
    centre (y +ℝ negℝ x) n
  ∎
