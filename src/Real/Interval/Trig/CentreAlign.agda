------------------------------------------------------------------------
-- Wide centres against one common depth
--
-- 宽域中心与同一公共深度
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CentreAlign where

open import Data.Nat using (suc; s≤s; ℕ) renaming (_≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (_,_; Σ)
open import Data.Rational using (0ℚ; _-_; _<_; _≤_; ℚ; ∣_∣)
open import Data.Rational.Properties using (<-respˡ-≡)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; sym)

open import Real using (2ℚ; ε)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Reasoning.Nat using (_≤ℕ∎; _≤ℕ⟨_⟩_; beginℕ≤_)
open import Real.Interval.Trig.CosDiagPoint using
  (centre-cosqW; cosqW-idx; cosqW-idx-suc)
open import Real.Interval.Trig.Order using (cosPairW; cosW-mod; cosqW)
open import Real.Interval.Trig.SinPoint using
  (centre-sinqW; sinqW-idx; sinqW-idx-suc)
open import Real.Interval.Trig.SinWide using (sinOdd; sinPairW; sinqW)
open import Real.Interval.Trig.Term using (cosAbs)
open import Real.IntervalEquiv using (centre)

------------------------------------------------------------------------
-- The cosine side
--
-- 余弦侧

-- The centre of the wide cosine agrees with the partial sum at the common
-- depth one past the layer, up to the tolerance of that layer.
--
-- 宽域余弦的中心与该层之后一层的公共深度处的部分和相差不超过该层的容差。
cosW-align : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW q 0≤q q≤2) n - altSum (cosAbs q) (suc n) ∣ < ε k)
cosW-align q 0≤q q≤2 k =
  cosW-mod k , λ n N≤n →
    let
      e : centre (cosqW q 0≤q q≤2) n
          ≡ altSum (cosAbs q) (cosqW-idx q 0≤q q≤2 n)
      e = centre-cosqW q 0≤q q≤2 n
      hX : suc (cosW-mod k) ≤ℕ cosqW-idx q 0≤q q≤2 n
      hX = beginℕ≤ suc (cosW-mod k)
        ≤ℕ⟨ s≤s N≤n ⟩
        suc n
        ≤ℕ⟨ cosqW-idx-suc q 0≤q q≤2 n ⟩
        cosqW-idx q 0≤q q≤2 n
        ≤ℕ∎
      hY : suc (cosW-mod k) ≤ℕ suc n
      hY = s≤s N≤n
      w : ∣ altSum (cosAbs q) (cosqW-idx q 0≤q q≤2 n)
            - altSum (cosAbs q) (suc n) ∣ < ε k
      w = cosPairW q 0≤q q≤2 k (cosqW-idx q 0≤q q≤2 n) (suc n) hX hY
    in <-respˡ-≡
         (sym (cong (λ z → ∣ z - altSum (cosAbs q) (suc n) ∣) e)) w

------------------------------------------------------------------------
-- The sine side
--
-- 正弦侧

-- The centre of the wide sine agrees with the partial sum at the common
-- depth one past the layer, up to the tolerance of that layer.
--
-- 宽域正弦的中心与该层之后一层的公共深度处的部分和相差不超过该层的容差。
sinW-align : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (sinqW q 0≤q q≤2) n - altSum (sinOdd q) (suc n) ∣ < ε k)
sinW-align q 0≤q q≤2 k =
  cosW-mod k , λ n N≤n →
    let
      e : centre (sinqW q 0≤q q≤2) n
          ≡ altSum (sinOdd q) (sinqW-idx q 0≤q q≤2 n)
      e = centre-sinqW q 0≤q q≤2 n
      hX : suc (cosW-mod k) ≤ℕ sinqW-idx q 0≤q q≤2 n
      hX = beginℕ≤ suc (cosW-mod k)
        ≤ℕ⟨ s≤s N≤n ⟩
        suc n
        ≤ℕ⟨ sinqW-idx-suc q 0≤q q≤2 n ⟩
        sinqW-idx q 0≤q q≤2 n
        ≤ℕ∎
      hY : suc (cosW-mod k) ≤ℕ suc n
      hY = s≤s N≤n
      w : ∣ altSum (sinOdd q) (sinqW-idx q 0≤q q≤2 n)
            - altSum (sinOdd q) (suc n) ∣ < ε k
      w = sinPairW q 0≤q q≤2 k (sinqW-idx q 0≤q q≤2 n) (suc n) hX hY
    in <-respˡ-≡
         (sym (cong (λ z → ∣ z - altSum (sinOdd q) (suc n) ∣) e)) w
