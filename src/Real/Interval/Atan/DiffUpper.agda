------------------------------------------------------------------------
-- Upper bound on the geometric sum of power differences
--
-- 幂差几何和的上界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.DiffUpper where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _+_; _*_)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-identityˡ; +-mono-≤; *-identityˡ; *-zeroʳ
  ; *-distribʳ-+)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:*_; _:=_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (embed; embed1≡1)
open import Real.Interval.Atan.Core using (qpow; qpow-zero)
open import Real.Interval.Atan.DiffDec using
  (geomDiff; geomDiff-lower; geomDiff-nonNeg)
open import Real.Interval.Atan.Series using (qpow-mono)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; embed-suc-eq)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)

------------------------------------------------------------------------
-- The sum is at most its length times the dominant power
--
-- 该和至多为长度与主导幂之积

-- In the base case both sides collapse to one, since the empty sum
-- vanishes and both zeroth powers are one.
--
-- 基准情形两侧都归到一：空和为零，两个零次幂为一。
geomDiff-one : (q q' : ℚ) → geomDiff q' q (suc zero) ≡ 1ℚ
geomDiff-one q q' = begin
  q' * geomDiff q' q zero + qpow q zero
    ≡⟨ cong (λ z → q' * geomDiff q' q zero + z) (qpow-zero q) ⟩
  q' * geomDiff q' q zero + 1ℚ
    ≡⟨ cong (λ z → z + 1ℚ) (*-zeroʳ q') ⟩
  0ℚ + 1ℚ
    ≡⟨ +-identityˡ 1ℚ ⟩
  1ℚ
  ∎

-- One inductive step: the recurrence multiplies the previous sum by the
-- larger base, the new power by the smaller one, and the two pieces recombine
-- into the length-plus-one multiple of the next power.
--
-- 一步归纳：递推把前一和乘以较大底数、把新幂乘以较小底数，两块再合并为
-- 长度加一倍的下一幂。
geomDiff-upper-step :
  (q q' : ℚ) (0≤q : 0ℚ ≤ q) (0≤q' : 0ℚ ≤ q') (q≤q' : q ≤ q') (k : ℕ)
  → geomDiff q' q (suc k) ≤ embed (suc k) * qpow q' k
  → geomDiff q' q (suc (suc k)) ≤ embed (suc (suc k)) * qpow q' (suc k)
geomDiff-upper-step q q' 0≤q 0≤q' q≤q' k ih =
  begin≤
    q' * geomDiff q' q (suc k) + qpow q (suc k)
      ≤⟨ +-mono-≤
           (*-mono-≤-nonNeg 0≤q' (≤-refl {q'})
             (geomDiff-nonNeg q q' 0≤q 0≤q' (suc k)) ih)
           (qpow-mono q q' 0≤q q≤q' (suc k)) ⟩
    q' * (embed (suc k) * qpow q' k) + qpow q' (suc k)
      ≤⟨ ≤-reflexive (cong (_+ qpow q' (suc k))
           (solve 3 (λ Q X Y → (Q :* (X :* Y)) := (X :* (Y :* Q)))
             refl q' (embed (suc k)) (qpow q' k))) ⟩
    embed (suc k) * qpow q' (suc k) + qpow q' (suc k)
      ≤⟨ ≤-reflexive (sym (trans
           (*-distribʳ-+ (qpow q' (suc k)) (embed (suc k)) 1ℚ)
           (cong (embed (suc k) * qpow q' (suc k) +_)
             (*-identityˡ (qpow q' (suc k))))) ) ⟩
    (embed (suc k) + 1ℚ) * qpow q' (suc k)
      ≤⟨ ≤-reflexive (cong (λ z → z * qpow q' (suc k)) (sym (embed-suc-eq k))) ⟩
    embed (suc (suc k)) * qpow q' (suc k)
      ≤∎

-- Every summand is a product of powers of the two bases, and the larger
-- base dominates each product, so the whole sum is bounded by its length
-- times the largest power.
--
-- 每一项都是两底数幂的积，较大底数支配每个积，故整个和被其长度与最大幂
-- 之积控制。
geomDiff-upper : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (k : ℕ)
               → geomDiff q' q (suc k) ≤ embed (suc k) * qpow q' k
geomDiff-upper q q' 0≤q q≤q' zero =
  ≤-reflexive (trans (geomDiff-one q q')
    (sym (begin
      embed (suc zero) * qpow q' zero
        ≡⟨ cong (λ z → z * qpow q' zero) embed1≡1 ⟩
      1ℚ * qpow q' zero
        ≡⟨ *-identityˡ (qpow q' zero) ⟩
      qpow q' zero
        ≡⟨ qpow-zero q' ⟩
      1ℚ
        ∎)))
geomDiff-upper q q' 0≤q q≤q' (suc k) =
  geomDiff-upper-step q q' 0≤q (≤-trans 0≤q q≤q') q≤q' k
    (geomDiff-upper q q' 0≤q q≤q' k)

------------------------------------------------------------------------
-- The sandwich of the geometric sum
--
-- 几何和的夹逼

-- The geometric sum of the power difference stays between its length
-- times the smaller power and the same length times the larger power.
-- Recording both halves as one statement is what the difference quotient
-- consumes downstream.
--
-- 幂差的几何和夹在「长度乘较小幂」与「长度乘较大幂」之间。把两半记成一条
-- 命题，正是下游差商所需。
geomDiff-squeeze : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (k : ℕ)
                 → embed (suc k) * qpow q k ≤ geomDiff q' q (suc k)
                 × geomDiff q' q (suc k) ≤ embed (suc k) * qpow q' k
geomDiff-squeeze q q' 0≤q q≤q' k =
  geomDiff-lower q q' 0≤q q≤q' k , geomDiff-upper q q' 0≤q q≤q' k
