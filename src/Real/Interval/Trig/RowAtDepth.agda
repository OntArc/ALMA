------------------------------------------------------------------------
-- The square-sum row identity at an arbitrary depth
--
-- 任意深度处的平方和行恒等式
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.RowAtDepth where

open import Data.Nat using (ℕ; suc; _∸_) renaming (_≤_ to _≤ℕ_)
open import Data.Rational using (ℚ; 1ℚ; _+_; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; sym; trans)

open import Real.Interval.Atan.Core using (sign; altSum)
open import Real.Interval.Trig.Order using (suc-pred)
open import Real.Interval.Trig.SumSquare using (convRow; up-term)
open import Real.Interval.Trig.RowEstimate using (sumSqRow)
open import Real.Interval.Trig.Term using (cosAbs; sinAbs)

------------------------------------------------------------------------
-- The row identity at a named depth
--
-- 具名深度处的行恒等式

-- The square sum of the two partial sums at a given depth.
--
-- 给定深度处两个部分和的平方和。
sqRow : (p : ℚ) (d : ℕ) → ℚ
sqRow p d =
  altSum (cosAbs p) d * altSum (cosAbs p) d
  + altSum (sinAbs p) d * altSum (sinAbs p) d

-- The closed form of the same row.
--
-- 同一行的闭式。
rowErr : (p : ℚ) (d : ℕ) → ℚ
rowErr p d =
  1ℚ + sign (d ∸ 1) * convRow (cosAbs p) (cosAbs p) d
  + up-term (cosAbs p) (cosAbs p) (d ∸ 1)
  + up-term (sinAbs p) (sinAbs p) (d ∸ 1)

-- The two shapes agree at the successor of the predecessor.
--
-- 两种形状在前驱的后继处一致。
row-shape : (p : ℚ) (m : ℕ) → sqRow p (suc m) ≡ rowErr p (suc m)
row-shape p m = sumSqRow p m

-- The square sum at a positive depth equals its closed form.
--
-- 正深度处的平方和等于其闭式。
row-mid : (p : ℚ) (d : ℕ) → 1 ≤ℕ d → sqRow p (suc (d ∸ 1)) ≡ rowErr p d
row-mid p d 1≤d =
  trans (row-shape p (d ∸ 1)) (cong (rowErr p) (suc-pred d 1≤d))

-- The square sum at a positive depth equals its closed form.
--
-- 正深度处的平方和等于其闭式。
rowAt : (p : ℚ) (d : ℕ) → 1 ≤ℕ d → sqRow p d ≡ rowErr p d
rowAt p d 1≤d =
  trans (sym (cong (sqRow p) (suc-pred d 1≤d))) (row-mid p d 1≤d)
