------------------------------------------------------------------------
-- Bounds of interval representatives
--
-- 区间代表的有界性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.RepBound where

open import Data.Nat using (ℕ; suc; s≤s; z≤n) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Properties using () renaming (≤-refl to ≤ℕ-refl)
open import Data.Product using (proj₁)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _<_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; 0≤∣p∣)

open import Real using (embed; ε; 0≤embed; 2ℚ; embed-mono-≤)
open import Real.IntervalEquiv using (centre; centre-in-l; centre-in-u)
open import Real.Interval using (RealI)
open import Real.Interval.Bounded using (bound; inside)
open import Real.Interval.Kit using (recipPow2-bound)
open import Real.Interval.Rational using (r≤|r|)
open import Real.Interval.Trig.Term using (cosAbs; cosAbs-lt-ε-three)

------------------------------------------------------------------------
-- The centre stays inside the uniform bound
--
-- 中心落在一致界之内

-- The absolute value of a centre at any level is bounded by the uniform
-- bound of the interval, since the centre lies between the endpoints.
--
-- 任何层级的中心其绝对值都被区间的一致界界住，因为中心落在两端点之间。
centre-abs≤bound : (x : RealI) (n : ℕ) → ∣ centre x n ∣ ≤ bound x
centre-abs≤bound x n =
  inside x n (centre x n) (centre-in-l x {n} {n} ≤ℕ-refl)
    (centre-in-u x {n} {n} ≤ℕ-refl)

-- The centre itself is below the uniform bound.
--
-- 中心本身低于一致界。
centre≤bound : (x : RealI) (n : ℕ) → centre x n ≤ bound x
centre≤bound x n = ≤-trans (r≤|r| (centre x n)) (centre-abs≤bound x n)

------------------------------------------------------------------------
-- Cosine coefficients of a bounded representative
--
-- 有界代表的余弦系数

-- A representative whose uniform bound stays below three has every cosine
-- coefficient from index three on below the k-th precision.
--
-- 一致界不超过三的代表，其三以上的每个余弦系数都落在第 k 层精度之下。
cosAbs-centre-lt : (x : RealI) (xb : bound x ≤ embed 3) (k m : ℕ)
  → proj₁ (recipPow2-bound (embed 9) (0≤embed 9) k) ≤ℕ m
  → cosAbs ∣ centre x m ∣ (suc (suc (suc m))) < ε k
cosAbs-centre-lt x xb k m N≤m =
  cosAbs-lt-ε-three ∣ centre x m ∣ (0≤∣p∣ (centre x m))
    (≤-trans (centre-abs≤bound x m) xb) k m N≤m

-- The absolute centre is non-negative, which the cosine series needs as
-- its lower domain bound.
--
-- 中心绝对值非负，这是余弦级数所需的下域界。
abs-centre-nonNeg : (x : RealI) (n : ℕ) → 0ℚ ≤ ∣ centre x n ∣
abs-centre-nonNeg x n = 0≤∣p∣ (centre x n)

-- A uniform bound of two is in particular below the wide constant three.
--
-- 一致界不超过二自然也不超过宽常数三。
bound-two-three : (x : RealI) → bound x ≤ 2ℚ → bound x ≤ embed 3
bound-two-three x xb = ≤-trans xb (embed-mono-≤ {2} {3} (s≤s (s≤s z≤n)))
