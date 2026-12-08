------------------------------------------------------------------------
-- Completeness read in the neighbourhood form
--
-- 以邻域形式读出的完备性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.TendstoComplete where

open import Data.Nat using (ℕ)

open import Real.Interval using (RealI)
open import Real.Interval.Complete using (CauchyR)
open import Real.Interval.CompleteReg using (complete-reg; limR)
open import Real.Interval.Tendsto using (Tendsto)
open import Real.Interval.TendstoReg using (Tendsto-of-RegTendsto)

-- Every regular Cauchy sequence converges to its regular limit, here in
-- the public neighbourhood form rather than at regular representatives.
--
-- 每个正则柯西序列都收敛到它的正则极限，此处取公开的邻域形式，而非正则
-- 代表上的形式。
complete-tendsto : (f : ℕ → RealI) (cf : CauchyR f) → Tendsto f (limR f cf)
complete-tendsto f cf = Tendsto-of-RegTendsto (complete-reg f cf)
