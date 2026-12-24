------------------------------------------------------------------------
-- The logarithm as a partial setoid endomorphism
--
-- 对数作为部分 setoid 自同态
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.LogProper where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-cong)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.Proper using (SetoidPartialEndo)

------------------------------------------------------------------------
-- The logarithm respects real equality on positive arguments
--
-- 对数在正自变量上尊重实数相等

-- The logarithm on the positive half-line, exposed as a total function
-- on its domain.
--
-- 正半轴上的对数，在定义域上作为全函数暴露。
logDia : (x : RealI) → 0ℝ <ℝ x → RealI
logDia x 0<x = logℝ-total x 0<x

-- The logarithm is partial: its domain is the positive real numbers.
--
-- 对数是部分函数：定义域为正实数。
logOp : SetoidPartialEndo
logOp = record
  { dom = λ x → 0ℝ <ℝ x
  ; map = logDia
  ; cong = λ {x} {y} dx dy x≈y → log-total-cong x y dx dy x≈y
  }
