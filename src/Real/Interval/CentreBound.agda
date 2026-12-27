------------------------------------------------------------------------
-- A uniform range for the centre of an interval real, and its drift
--
-- 区间实数中心的一致范围与漂移
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.CentreBound where

open import Data.Nat using (ℕ; zero; z≤n) renaming (_≤_ to _≤N_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (_×_; Σ; _,_; proj₁; proj₂)
open import Data.Rational using (_≤_; _<_; _*_; _-_; ∣_∣)
open import Data.Rational.Properties using (≤-trans; ≤-<-trans)

open import Real using (ε)
open import Real.Interval using (RealI)
open import Real.Interval.Kit using (recipPow2-bound)
open import Real.Interval.Node using (0≤width-n)
open import Real.IntervalEquiv using
  (l; u; centre; l-mono; u-mono; centre-l; centre-u; width; recipPow2
  ; centre-diff≤)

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

------------------------------------------------------------------------
-- Centres at two deep levels stay close
--
-- 两层深处的中心彼此靠近

-- From one level on, the centres at any two deeper levels differ by less
-- than the tolerance of the target level: both centres lie in the same
-- shallow interval, whose geometric width is already below that tolerance.
--
-- 自某一层起，任意两层更深处上的中心相差小于目标层的容差：两个中心同落在
-- 同一个较浅的区间内，而该区间的几何宽度已经低于该容差。
centre-drift : (r : RealI) (k : ℕ) →
  Σ ℕ (λ N → ∀ a b → N ≤N a → N ≤N b → ∣ centre r a - centre r b ∣ < ε k)
centre-drift r k =
  N , (λ a b N≤a N≤b →
    ≤-<-trans (centre-diff≤ r N a b N≤a N≤b) (below N ≤-refl))
  where
  h : Σ ℕ (λ N → ∀ n → N ≤N n → width r 0 * recipPow2 n < ε k)
  h = recipPow2-bound (width r 0) (0≤width-n r 0) k

  N : ℕ
  N = proj₁ h

  below : ∀ n → N ≤N n → width r 0 * recipPow2 n < ε k
  below = proj₂ h
