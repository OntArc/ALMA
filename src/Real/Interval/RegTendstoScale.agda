------------------------------------------------------------------------
-- Scalar multiples and squares of convergent families on regular representatives
--
-- 正则代表上收敛族的数乘与平方
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.RegTendstoScale where

open import Data.Nat using (ℕ)

open import Real.Interval using (RealI)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.RegTendsto using (RegTendsto)
open import Real.Interval.RegTendstoMul using (RegTendsto-mul)
open import Real.Interval.RegLimitLaws using (RegTendsto-const)

-- Multiplication by a fixed real on the left preserves regular
-- convergence, since the constant sequence converges to that real.
--
-- 左侧乘以固定实数保持正则收敛，因为常序列收敛到该实数。
RegTendsto-const-mul : (c : RealI) {f : ℕ → RealI} {L : RealI} →
  RegTendsto f L → RegTendsto (λ n → c *ℝ f n) (c *ℝ L)
RegTendsto-const-mul c {f} {L} cf =
  RegTendsto-mul (λ _ → c) f c L (RegTendsto-const c) cf

-- The same on the right.
--
-- 右侧同样成立。
RegTendsto-mul-const : (c : RealI) {f : ℕ → RealI} {L : RealI} →
  RegTendsto f L → RegTendsto (λ n → f n *ℝ c) (L *ℝ c)
RegTendsto-mul-const c {f} {L} cf =
  RegTendsto-mul f (λ _ → c) L c cf (RegTendsto-const c)

-- The pointwise square of a convergent family converges to the square of
-- its limit.
--
-- 收敛族的逐点平方收敛到其极限的平方。
RegTendsto-square : {f : ℕ → RealI} {L : RealI} →
  RegTendsto f L → RegTendsto (λ n → f n *ℝ f n) (L *ℝ L)
RegTendsto-square {f} {L} cf = RegTendsto-mul f f L L cf cf
