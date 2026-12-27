------------------------------------------------------------------------
-- Lipschitz estimates for the arctangent on the unit interval
--
-- 单位区间上反正切的 Lipschitz 估计
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.Lip where

open import Data.Nat using (ℕ; suc)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _-_; ∣_∣)
  renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-trans; ≤-reflexive; neg-antimono-≤; ∣p∣≡p∨∣p∣≡-p)
open import Data.Sum using (inj₁; inj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂)

open import Base.RationalRing using (neg-0)
open import Real.Interval.Atan.Core using
  (altSum; altSum-bounds; altSum-diff; atanTerm; atanTerm-zero)
open import Real.Interval.Atan.DiffDec using (diff-dec)
open import Real.Interval.Atan.Series using (atanTerm-mono)
open import Real.Interval.Kit using (0≤diff)
open import Real.Interval.Reasoning using (begin≤_; _≤∎; _≈⟨_⟩_; _≤⟨_⟩_)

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

------------------------------------------------------------------------
-- The one-Lipschitz estimate
--
-- 一-Lipschitz 估计

-- Two partial sums of the arctangent series at bases r ≤ q differ by at
-- most the distance of the bases, at every depth. The difference sequence
-- is non-negative and decreasing, so its partial sum lies between zero and
-- its leading term q - r.
--
-- 底数 r ≤ q 处反正切级数的两个部分和，在每一深度上相差不超过两底数之距。
-- 差序列非负且递减，故其部分和落在零与首项 q - r 之间。
atanLip-sum : (q r : ℚ) (0≤r : 0ℚ ≤ r) (r≤q : r ≤ q) (q≤1 : q ≤ 1ℚ) (D : ℕ)
  → ∣ altSum (atanTerm q) D - altSum (atanTerm r) D ∣ ≤ q - r
atanLip-sum q r 0≤r r≤q q≤1 D =
  let
    c : ℕ → ℚ
    c = λ k → atanTerm q k - atanTerm r k
    dec : ∀ k → c (suc k) ≤ c k
    dec = atan-diff-dec q r 0≤r r≤q q≤1
    nonNeg : ∀ k → 0ℚ ≤ c k
    nonNeg = λ k → atan-diff-nonNeg q r 0≤r r≤q k
    score : (0ℚ ≤ altSum c D) × (altSum c D ≤ c 0)
    score = altSum-bounds c dec nonNeg D
    upper : altSum c D ≤ q - r
    upper = ≤-trans (proj₂ score)
              (≤-reflexive (cong₂ _-_ (atanTerm-zero q) (atanTerm-zero r)))
    lower : neg (altSum c D) ≤ q - r
    lower = begin≤ neg (altSum c D)
              ≤⟨ neg-antimono-≤ (proj₁ score) ⟩
              neg 0ℚ
              ≈⟨ neg-0 ⟩
              0ℚ
              ≤⟨ 0≤diff r≤q ⟩
              q - r
            ≤∎
    same : altSum (atanTerm q) D - altSum (atanTerm r) D ≡ altSum c D
    same = altSum-diff (atanTerm q) (atanTerm r) D
    flat : altSum (atanTerm q) D - altSum (atanTerm r) D ≤ q - r
    flat = ≤-trans (≤-reflexive same) upper
    flip : neg (altSum (atanTerm q) D - altSum (atanTerm r) D) ≤ q - r
    flip = ≤-trans (≤-reflexive (cong neg same)) lower
  in case_of_ {B = ∣ altSum (atanTerm q) D - altSum (atanTerm r) D ∣ ≤ q - r}
       (∣p∣≡p∨∣p∣≡-p (altSum (atanTerm q) D - altSum (atanTerm r) D))
       λ { (inj₁ abs≡) → ≤-trans (≤-reflexive abs≡) flat
         ; (inj₂ abs≡) → ≤-trans (≤-reflexive abs≡) flip
         }
