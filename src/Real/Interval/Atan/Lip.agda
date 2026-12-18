------------------------------------------------------------------------
-- Lipschitz estimate for the arctangent on the unit interval
--
-- 单位区间上反正切的 Lipschitz 估计
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.Lip where

open import Data.Nat using (ℕ; suc)
open import Data.Product using (proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _-_)
open import Data.Rational.Properties using (≤-trans; ≤-reflexive)
open import Relation.Binary.PropositionalEquality using (_≡_; cong₂)

open import Real.Interval.Atan.Core using
  (altSum; altSum-bounds; atanTerm; atanTerm-zero)
open import Real.Interval.Atan.Series using (atanTerm-mono)
open import Real.Interval.Atan.DiffDec using (diff-dec)
open import Real.Interval.Kit using (0≤diff)

------------------------------------------------------------------------
-- The difference of two terms is non negative and decreases
--
-- 两项之差非负且递减

-- The dominant base has the larger term at every index, so the
-- difference of the two terms is non negative.
--
-- 较大底数在每一指标上的通项更大，故两项之差非负。
atan-diff-nonNeg : (q r : ℚ) (0≤r : 0ℚ ≤ r) (r≤q : r ≤ q) (k : ℕ)
                 → 0ℚ ≤ atanTerm q k - atanTerm r k
atan-diff-nonNeg q r 0≤r r≤q k =
  0≤diff (atanTerm-mono r q 0≤r r≤q k)

-- Adjacent differences decrease, which is the term-level premise of
-- the alternating-sum bound.
--
-- 相邻差递减，这是交错和界所需的通项层前提。
atan-diff-dec : (q r : ℚ) (0≤r : 0ℚ ≤ r) (r≤q : r ≤ q) (q≤1 : q ≤ 1ℚ)
                (k : ℕ)
              → atanTerm q (suc k) - atanTerm r (suc k)
                ≤ atanTerm q k - atanTerm r k
atan-diff-dec q r 0≤r r≤q q≤1 k = diff-dec r q 0≤r r≤q q≤1 k

------------------------------------------------------------------------
-- The alternating sum of the differences is bounded by the first term
--
-- 差序列的交错和由首项界住

-- The first difference is q - r, so the alternating sum of the
-- difference sequence stays below the distance of the two bases.
--
-- 首个差为 q - r，故差序列的交错和不超过两底数之距。
atanq-diff-bound : (q r : ℚ) (0≤r : 0ℚ ≤ r) (r≤q : r ≤ q) (q≤1 : q ≤ 1ℚ)
                   (d : ℕ)
                 → altSum (λ k → atanTerm q k - atanTerm r k) d ≤ q - r
atanq-diff-bound q r 0≤r r≤q q≤1 d =
  ≤-trans
    (proj₂ (altSum-bounds (λ k → atanTerm q k - atanTerm r k)
             (atan-diff-dec q r 0≤r r≤q q≤1)
             (λ k → atan-diff-nonNeg q r 0≤r r≤q k)
             d))
    (≤-reflexive (cong₂ _-_ (atanTerm-zero q) (atanTerm-zero r)))
