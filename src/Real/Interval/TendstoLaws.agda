------------------------------------------------------------------------
-- Laws of neighbourhood convergence
--
-- 邻域收敛的定律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.TendstoLaws where

open import Data.Nat using (ℕ)

open import Real.Interval using (RealI)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.RegLimitLaws using (RegTendsto-const; RegTendsto-unique)
open import Real.Interval.RegTendstoFromTendsto using (RegTendsto-of-Tendsto)
open import Real.Interval.Tendsto using (Tendsto)
open import Real.Interval.TendstoReg using (Tendsto-of-RegTendsto)

------------------------------------------------------------------------
-- Uniqueness
--
-- 唯一性

-- A neighbourhood-convergent sequence has one limit up to equivalence: the
-- bridge reads both hypotheses as regular convergence, and the regular
-- uniqueness finishes the argument.
--
-- 邻域收敛的序列在等价意义下只有一个极限：桥把两个前提读成正则收敛，其余由
-- 正则唯一性完成。
Tendsto-unique : {f : ℕ → RealI} {L M : RealI} → Tendsto f L → Tendsto f M → L ≈ℝ M
Tendsto-unique {f} {L} {M} tL tM =
  RegTendsto-unique (RegTendsto-of-Tendsto {f} {L} tL) (RegTendsto-of-Tendsto {f} {M} tM)

------------------------------------------------------------------------
-- Constant sequences
--
-- 常序列

-- A constant sequence converges to its value, carried across from the
-- constant law of the regular reading.
--
-- 常序列收敛到它的取值，由正则读法的常序列律搬运而来。
Tendsto-const : (x : RealI) → Tendsto (λ _ → x) x
Tendsto-const x = Tendsto-of-RegTendsto (RegTendsto-const x)
