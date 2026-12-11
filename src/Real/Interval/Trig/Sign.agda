------------------------------------------------------------------------
-- The wide cosine changes sign between one and two
--
-- 宽域余弦在一与二之间变号
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Sign where

open import Data.Nat using (ℕ; suc)
open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _<_; _≤_)
open import Data.Rational.Base using (1/_; positive) renaming (-_ to neg)
open import Data.Rational.Properties as RP using
  (_<?_; ≤-refl; +-identityʳ; +-identityˡ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; subst; subst₂)
open import Relation.Nullary.Decidable using (from-yes)

open import Base.RationalRing using (lt-shift)
open import Real using (2ℚ; embed; CauchySeq; 0≤embed)
open import Real.CauchyToInterval using (cauchy→realI; a)
open import Real.Interval using (δ)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Exp.Ceil using (cauchy-u)
open import Real.Interval.Node using (l-dyadic)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.Trig.Term using (cosAbs)
open import Real.Interval.Trig.Order using (cosqW; cosW-mod; cosPairW)
open import Real.Interval.Trig.Wide using (unit≤2; cosqW-pos)

------------------------------------------------------------------------
-- The sampled cosine sequence at two
--
-- 二处的余弦采样序列

-- Zero is below two.
--
-- 零小于二。
zero≤two : 0ℚ ≤ 2ℚ
zero≤two = 0≤embed 2

-- Two is at most two.
--
-- 二不超过二。
two≤two : 2ℚ ≤ 2ℚ
two≤two = ≤-refl

-- The cosine sequence at two, with the wide modulus.
--
-- 二处的余弦序列，配宽域模数。
cosSeqW : CauchySeq
cosSeqW = record
  { f      = λ n → altSum (cosAbs 2ℚ) n
  ; μ      = λ k → suc (cosW-mod k)
  ; cauchy = cosPairW 2ℚ zero≤two two≤two
  }

------------------------------------------------------------------------
-- One level where the partial sum is negative
--
-- 部分和为负的一层

-- At the second level the partial sum is below minus one third, so adding two radii
-- still leaves it negative; the decision procedure reduces both sides to
-- normal form.
--
-- 第二层的部分和低于负三分之一，加两个半径仍为负；由判定过程把两端化到正规形。
cosW-two-gap : a cosSeqW 2 + δ 2 + δ 2 < 0ℚ
cosW-two-gap = from-yes ((a cosSeqW 2 + δ 2 + δ 2) <? 0ℚ)

-- Hence the sampled centre one radius out is already below the lower
-- endpoint of zero.
--
-- 故采样中心退一个半径后已低于零的下端点。
cosW-two-lt : a cosSeqW 2 + δ 2 < neg (δ 2)
cosW-two-lt =
  subst (λ z → a cosSeqW 2 + δ 2 < z) (+-identityˡ (neg (δ 2)))
    (lt-shift (a cosSeqW 2 + δ 2) 0ℚ (δ 2) cosW-two-gap)

-- A level below zero yields a negative real, for any sampled sequence.
--
-- 任取采样序列，只要有一层低于零，该实数即为负。
level-below-zero : (x : CauchySeq) (n : ℕ)
  → a x n + δ n < neg (δ n) → cauchy→realI x <ℝ 0ℝ
level-below-zero x n h =
  (n , subst₂ _<_
    (sym (cauchy-u x n))
    (sym (trans (l-dyadic 0ℚ n) (+-identityʳ (neg (δ n)))))
    h)

------------------------------------------------------------------------
-- The sign at two and at one
--
-- 二处与一处的符号

-- The sampled cosine at two is negative.
--
-- 二处的采样余弦为负。
cosW-two-neg-cauchy : cauchy→realI cosSeqW <ℝ 0ℝ
cosW-two-neg-cauchy = level-below-zero cosSeqW 2 cosW-two-lt

-- The wide cosine at two is negative, its value being that sample.
--
-- 二处的宽域余弦为负，其值即该采样。
cosW-two-neg : cosqW 2ℚ zero≤two two≤two <ℝ 0ℝ
cosW-two-neg = cosW-two-neg-cauchy

-- Zero is below one.
--
-- 零小于一。
zero≤one : 0ℚ ≤ 1ℚ
zero≤one = 0≤embed 1

-- One is at most one.
--
-- 一不超过一。
one≤one : 1ℚ ≤ 1ℚ
one≤one = ≤-refl

-- The wide cosine at one is positive.
--
-- 一处的宽域余弦为正。
cosW-one-pos : 0ℝ <ℝ cosqW 1ℚ zero≤one (unit≤2 1ℚ one≤one)
cosW-one-pos = cosqW-pos 1ℚ zero≤one one≤one

-- The bracket of the sign change: positive at one, negative at two.
--
-- 变号的夹逼：一处为正、二处为负。
cosW-bracket : (0ℝ <ℝ cosqW 1ℚ zero≤one (unit≤2 1ℚ one≤one))
             × (cosqW 2ℚ zero≤two two≤two <ℝ 0ℝ)
cosW-bracket = cosW-one-pos , cosW-two-neg
