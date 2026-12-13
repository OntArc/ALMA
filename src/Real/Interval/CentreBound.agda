------------------------------------------------------------------------
-- A uniform range for the centre of an interval real
--
-- 区间实数中心的一致范围
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.CentreBound where

open import Data.Nat using (ℕ; zero; z≤n)
open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; _≤_)
open import Data.Rational.Properties using (≤-trans)

open import Real.Interval using (RealI)
open import Real.IntervalEquiv using
  (l; u; centre; l-mono; u-mono; centre-l; centre-u)

------------------------------------------------------------------------
-- The centre never leaves the first interval
--
-- 中心始终不越出首层区间

-- The lower endpoint only rises, so the first lower bound sits below the
-- centre at every level.
--
-- 下端点逐层不减，故首层下界在每个层级的中心之下。
centre-lower : (r : RealI) (n : ℕ) → l r 0 ≤ centre r n
centre-lower r n = ≤-trans (l-mono r {n = zero} {m = n} z≤n) (centre-l r n)

-- The upper endpoint only falls, so the centre at every level sits below
-- the first upper bound.
--
-- 上端点逐层不增，故每个层级的中心都在首层上界之下。
centre-upper : (r : RealI) (n : ℕ) → centre r n ≤ u r 0
centre-upper r n = ≤-trans (centre-u r n) (u-mono r {n = zero} {m = n} z≤n)

-- Both bounds together: the centre stays inside the first interval.
--
-- 两界并陈：中心留在首层区间之内。
centre-range : (r : RealI) (n : ℕ) → l r 0 ≤ centre r n × centre r n ≤ u r 0
centre-range r n = centre-lower r n , centre-upper r n
