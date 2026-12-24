------------------------------------------------------------------------
-- The reciprocal as a partial setoid endomorphism
--
-- 倒数作为部分 setoid 自同态
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.RecipProper where

open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.Proper using (SetoidPartialEndo)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-cong)

------------------------------------------------------------------------
-- The reciprocal respects real equality on positive arguments
--
-- 倒数在正自变量上尊重实数相等

-- The reciprocal is partial: its domain is the positive real numbers.
-- The map and the compatibility proof are restricted to that domain.
--
-- 倒数是部分函数：定义域为正实数。映射与相容性证明都限制在该域上。
recipOp : SetoidPartialEndo
recipOp = record
  { dom = λ x → 0ℝ <ℝ x
  ; map = recipℝ
  ; cong = λ {x} {y} dx dy x≈y → recipℝ-cong x y dx dy x≈y
  }
