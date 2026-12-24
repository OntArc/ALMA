------------------------------------------------------------------------
-- Algebraic tangent addition and the Machin certificate
--
-- 代数正切加法与 Machin 证书
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.Add where

open import Data.Integer using (+_)
open import Data.Product using (_×_; _,_)
open import Data.Rational
open import Data.Rational.Properties using
  (*-comm; +-comm; *-zeroʳ; *-zeroˡ; *-identityʳ; +-identityʳ; +-identityˡ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; cong; module ≡-Reasoning)
open ≡-Reasoning

------------------------------------------------------------------------
-- The addition and subtraction relations
--
-- 加法与减法关系

-- The number z is the tangent of the sum of two angles with tangents x
-- and y exactly when z (1 - x y) = x + y.
--
-- 当且仅当 z (1 - x y) = x + y 时，z 是正切为 x 与 y 的两角之和的正切。
tanAddRel : ℚ → ℚ → ℚ → Set
tanAddRel x y z = z * ((+ 1 / 1) - x * y) ≡ x + y

-- The number z is the tangent of the difference of two angles with
-- tangents x and y exactly when z (1 + x y) = x - y.
--
-- 当且仅当 z (1 + x y) = x - y 时，z 是正切为 x 与 y 的两角之差的正切。
tanSubRel : ℚ → ℚ → ℚ → Set
tanSubRel x y z = z * ((+ 1 / 1) + x * y) ≡ x - y

-- Doubling is the addition relation with equal arguments.
--
-- 倍角是两参数相等的加法关系。
tanAddRel-self : (x z : ℚ) → tanAddRel x x z → z * ((+ 1 / 1) - x * x) ≡ x + x
tanAddRel-self x z h = h

-- The addition relation is symmetric in its two angle arguments.
--
-- 加法关系对其两个角参数对称。
tanAddRel-comm : (x y z : ℚ) → tanAddRel x y z → tanAddRel y x z
tanAddRel-comm x y z h = begin
  z * ((+ 1 / 1) - y * x)
    ≡⟨ cong (λ t → z * ((+ 1 / 1) - t)) (*-comm y x) ⟩
  z * ((+ 1 / 1) - x * y)
    ≡⟨ h ⟩
  x + y
    ≡⟨ +-comm x y ⟩
  y + x
  ∎

-- A zero angle leaves the other angle unchanged on the right.
--
-- 零角在右侧不改变另一角。
tanAddRel-zero-right : (x : ℚ) → tanAddRel x 0ℚ x
tanAddRel-zero-right x = begin
  x * ((+ 1 / 1) - x * 0ℚ)
    ≡⟨ cong (λ t → x * ((+ 1 / 1) - t)) (*-zeroʳ x) ⟩
  x * ((+ 1 / 1) - 0ℚ)
    ≡⟨ cong (λ t → x * t) one-minus-zero ⟩
  x * (+ 1 / 1)
    ≡⟨ *-identityʳ x ⟩
  x
    ≡⟨ sym (+-identityʳ x) ⟩
  x + 0ℚ
  ∎
  where
  one-minus-zero : ((+ 1 / 1) - 0ℚ) ≡ (+ 1 / 1)
  one-minus-zero = +-identityʳ (+ 1 / 1)

-- A zero angle leaves the other angle unchanged on the left.
--
-- 零角在左侧不改变另一角。
tanAddRel-zero-left : (x : ℚ) → tanAddRel 0ℚ x x
tanAddRel-zero-left x = begin
  x * ((+ 1 / 1) - 0ℚ * x)
    ≡⟨ cong (λ t → x * ((+ 1 / 1) - t)) (*-zeroˡ x) ⟩
  x * ((+ 1 / 1) - 0ℚ)
    ≡⟨ cong (λ t → x * t) one-minus-zero ⟩
  x * (+ 1 / 1)
    ≡⟨ *-identityʳ x ⟩
  x
    ≡⟨ sym (+-identityˡ x) ⟩
  0ℚ + x
  ∎
  where
  one-minus-zero : ((+ 1 / 1) - 0ℚ) ≡ (+ 1 / 1)
  one-minus-zero = +-identityʳ (+ 1 / 1)

------------------------------------------------------------------------
-- Small rational certificates
--
-- 小有理数证书

-- The tangent of the sum of two angles with tangent one half is one.
--
-- 两个正切为二分之一的角之和的正切为一。
tanAdd-half-third : tanAddRel (+ 1 / 2) (+ 1 / 3) (+ 1 / 1)
tanAdd-half-third = refl

-- Doubling the angle with tangent one fifth gives tangent five twelfths.
--
-- 正切为五分之一的角加倍得到正切十二分之五。
tanAdd-fifth : tanAddRel (+ 1 / 5) (+ 1 / 5) (+ 5 / 12)
tanAdd-fifth = refl

-- Doubling five twelfths gives one hundred twenty over one hundred
-- nineteen.
--
-- 十二分之五加倍得到一百一十九分之一百二十。
tanAdd-five-twelfths : tanAddRel (+ 5 / 12) (+ 5 / 12) (+ 120 / 119)
tanAdd-five-twelfths = refl

-- Subtracting the angle with tangent one over two hundred thirty nine
-- from one hundred twenty over one hundred nineteen gives tangent one.
--
-- 从一百一十九分之一百二十减去正切为二百三十九分之一的角得到正切一。
tanSub-machin : tanSubRel (+ 120 / 119) (+ 1 / 239) (+ 1 / 1)
tanSub-machin = refl

------------------------------------------------------------------------
-- The rational Machin certificate
--
-- 有理 Machin 证书

-- Four times the angle with tangent one fifth, minus the angle with
-- tangent one over two hundred thirty nine, has tangent one. The chain
-- is purely rational: it records the algebraic skeleton of Machin's
-- identity, not yet the analytic statement about arctangent.
--
-- 正切为五分之一的角的四倍，减去正切为二百三十九分之一的角，正切为一。
-- 该链纯为有理数：它记录 Machin 恒等式的代数骨架，尚非关于反正切的解析命题。
machin-certificate :
  tanAddRel (+ 1 / 5) (+ 1 / 5) (+ 5 / 12)
  × tanAddRel (+ 5 / 12) (+ 5 / 12) (+ 120 / 119)
  × tanSubRel (+ 120 / 119) (+ 1 / 239) (+ 1 / 1)
machin-certificate = tanAdd-fifth , tanAdd-five-twelfths , tanSub-machin
