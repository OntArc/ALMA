------------------------------------------------------------------------
-- The real tangent as a partial function
--
-- 实值正切作为部分函数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.TanDia where

open import Data.Sum using (_⊎_)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Division using (_/ℝ_; /ℝ-cong)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.Trig.CosDiag using (cosDia)
open import Real.Interval.Trig.CosDiagCong using (cosDia-cong)
open import Real.Interval.Trig.SinDiaCong using (sinDia-cong)
open import Real.Interval.Trig.SinDiaReal using (sinDia)

------------------------------------------------------------------------
-- The domain of the tangent
--
-- 正切的定义域

-- The cosine must carry an explicit non-zero sign witness. Deciding
-- whether the cosine is zero is not available constructively, so a total
-- tangent on RealI is not definable.
--
-- 余弦必须携带显式的非零符号见证。构造性地无法判定余弦是否为零，
-- 因此 RealI 上的全函数正切不可定义。
TanDom : RealI → Set
TanDom x = (0ℝ <ℝ cosDia x) ⊎ (cosDia x <ℝ 0ℝ)

------------------------------------------------------------------------
-- Tangent as sine over cosine
--
-- 正切即正弦除以余弦

-- The quotient uses the sign witness as its division argument.
--
-- 商以符号见证作为除法参数。
tanDia : (x : RealI) → TanDom x → RealI
tanDia x nz = _/ℝ_ (sinDia x) (cosDia x) nz

------------------------------------------------------------------------
-- Congruence
--
-- 合同性

-- The tangent respects real equivalence on its domain.
--
-- 正切在定义域上保持实数等价。
tanDia-cong : ∀ {x y} (dx : TanDom x) (dy : TanDom y)
            → x ≈ℝ y → tanDia x dx ≈ℝ tanDia y dy
tanDia-cong {x} {y} dx dy x≈y =
  /ℝ-cong dx dy (sinDia-cong x y x≈y) (cosDia-cong x y x≈y)
