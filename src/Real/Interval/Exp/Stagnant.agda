------------------------------------------------------------------------
-- Stagnant widths cannot satisfy the nesting clause
--
-- 停滞的宽度无法满足嵌套条件
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Exp.Stagnant where

open import Data.Empty using (⊥)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_)
open import Data.Rational.Properties using
  (*-distribˡ-+; *-identityʳ; +-mono-≤; <-irrefl; <-≤-trans)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; cong; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (half)
open import Real.Interval.Kit using (halveQ; half+half≡1; pos-lt-double)

------------------------------------------------------------------------
-- Halving bound is impossible for a positive width
--
-- 正宽度不可能被自身的一半界住

-- A positive rational is never bounded above by its own halving. This is
-- the arithmetic core of the obstruction to extracting bracket endpoints
-- at a fixed depth: such a stream has widths levelling off at a positive
-- constant, while the nesting clause asks for a halving at every step.
--
-- 正有理数不会被自身的一半从上界住。这是「固定深度提取括号端点」的
-- 阻碍在算术层的核心：那样得到的流其宽度停在正的水平上，而嵌套条件
-- 要求每一步减半。
no-halve : (c : ℚ) → 0ℚ < c → c ≤ halveQ c → ⊥
no-halve c 0<c c≤ch =
  <-irrefl refl
    (<-≤-trans (pos-lt-double c 0<c)
      (subst (λ z → c + c ≤ z) double-eq (+-mono-≤ c≤ch c≤ch)))
  where
  double-eq : halveQ c + halveQ c ≡ c
  double-eq = begin
    halveQ c + halveQ c   ≡⟨ sym (*-distribˡ-+ c half half) ⟩
    c * (half + half)     ≡⟨ cong (λ z → c * z) half+half≡1 ⟩
    c * 1ℚ                ≡⟨ *-identityʳ c ⟩
    c                     ∎
