------------------------------------------------------------------------
-- The wide cosine lies between minus one and one
--
-- 宽域余弦落在负一与一之间
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosWideOne where

open import Data.Nat using (ℕ; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_)
  renaming (-_ to neg)
open import Data.Rational.Properties as RP using
  (≤-refl; ≤-trans; ≤-reflexive; <⇒≤; ≤-<-trans; <-asym; neg-antimono-<
  ; +-comm; +-mono-≤; +-identityʳ)
open import Relation.Binary.PropositionalEquality using (sym; subst; subst₂)

open import Base.RationalRing using (0<1)
open import Real using (CauchySeq)
open import Real.Archimedean using (lt-add-right)
open import Real.CauchyToInterval using (cauchy→realI; a; M)
open import Real.Interval using (δ; δ-pos; embedℚ)
open import Real.Interval.Arith using (1ℝ; negℝ)
open import Real.Interval.Atan.Core using (altSum-bounds)
open import Real.Interval.Embed using (embedℚ-neg)
open import Real.Interval.Equiv using (≈ℝ-refl)
open import Real.Interval.Exp.Ceil using (cauchy-u; cauchy-le-embed)
open import Real.Interval.Node using (l-dyadic)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (≤ℝ-resp-≈)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.AtanCos using (neg-zero)
open import Real.Interval.Trig.Order using
  (cosqW; cosW-mod; cosPairW; cosAbs-zero≡1)
open import Real.Interval.Trig.Series using (altSeq)
open import Real.Interval.Trig.Term using (cosAbs; cosAbs-dec; cosAbs-nonNeg)
open import Real.Interval.Trig.Wide using (unit≤2)

------------------------------------------------------------------------
-- Ordering a rational against a completion
--
-- 有理数与完备化的序关系

-- The negative of a positive rational is non-positive.
--
-- 正有理数的负元非正。
neg-pos≤0 : (y : ℚ) → 0ℚ < y → neg y ≤ 0ℚ
neg-pos≤0 y 0<y =
  <⇒≤ (subst (λ z → neg y < z) (sym neg-zero) (neg-antimono-< 0<y))

-- A sampled sequence above a rational keeps its completion above it. This is
-- the lower companion of the ceiling lemma that the exponential already uses.
--
-- 采样序列若在有理数之上，其完备化也在该数之上。这是指数上界所用的上界
-- 搬运引理的下方对偶。
cauchy-ge-embed : (x : CauchySeq) (C : ℚ) (bnd : ∀ n → C ≤ a x n)
                → embedℚ C ≤ℝ cauchy→realI x
cauchy-ge-embed x C bnd (n , lt) =
  <-asym above (subst₂ _<_ (cauchy-u x n) (l-dyadic C n) lt)
  where
  -- Subtracting a non-negative radius keeps the sample in place.
  --
  -- 减去非负半径后采样仍在其位。
  shrink : neg (δ n) + a x n ≤ a x n
  shrink = begin≤ (neg (δ n) + a x n)
             ≤⟨ ≤-reflexive (+-comm (neg (δ n)) (a x n)) ⟩
           a x n + neg (δ n)
             ≤⟨ +-mono-≤ (≤-refl {a x n}) (neg-pos≤0 (δ n) (δ-pos n)) ⟩
           a x n + 0ℚ
             ≤⟨ ≤-reflexive (+-identityʳ (a x n)) ⟩
           a x n
            ≤∎

  -- The rational minus the radius stays below the sample.
  --
  -- 该有理数减去半径后仍在采样之下。
  lower : neg (δ n) + C ≤ a x n
  lower = ≤-trans (+-mono-≤ (≤-refl {neg (δ n)}) (bnd n)) shrink

  -- The lower endpoint of the completion is above the rational.
  --
  -- 完备化的下端点在该有理数之上。
  above : neg (δ n) + C < a x n + δ n
  above = ≤-<-trans lower (lt-add-right (a x n) {δ n} (δ-pos n))

------------------------------------------------------------------------
-- The bracket of the wide cosine on the unit interval
--
-- 单位区间上宽域余弦的括号

-- At a rational of the unit interval the wide cosine, sampled in its own
-- bracket, stays between minus one and one. Both sides are read off the
-- partial sums: they never exceed the leading coefficient one, and they are
-- never negative.
--
-- 在单位区间的有理数上，按自身括号采样的宽域余弦保持在负一与一之间。
-- 两侧都由部分和读出：部分和不超过首项一，也从不取负。
module OneBracket (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) where

  -- The coefficients of the wide cosine at the wide modulus.
  --
  -- 宽域余弦的系数按宽域模数取列。
  seq : CauchySeq
  seq = altSeq (cosAbs q) (λ k → suc (cosW-mod k))
          (cosPairW q 0≤q (unit≤2 q q≤1))

  -- The level at which the wide modulus samples the series.
  --
  -- 宽域模数取样的层。
  level : (n : ℕ) → ℕ
  level n = M seq n

  -- Every sample is at most one.
  --
  -- 每个采样都不超过一。
  sample≤1 : (n : ℕ) → a seq n ≤ 1ℚ
  sample≤1 n =
    ≤-trans (proj₂ (altSum-bounds (cosAbs q) (cosAbs-dec q 0≤q q≤1)
                                  (cosAbs-nonNeg q 0≤q) (level n)))
            (≤-reflexive (cosAbs-zero≡1 q))

  -- Every sample is non-negative.
  --
  -- 每个采样都非负。
  sample≥0 : (n : ℕ) → 0ℚ ≤ a seq n
  sample≥0 n =
    proj₁ (altSum-bounds (cosAbs q) (cosAbs-dec q 0≤q q≤1)
                         (cosAbs-nonNeg q 0≤q) (level n))

  -- The wide cosine is at most one.
  --
  -- 宽域余弦不超过一。
  le-one : cosqW q 0≤q (unit≤2 q q≤1) ≤ℝ 1ℝ
  le-one = cauchy-le-embed seq 1ℚ sample≤1

  -- The wide cosine is at least minus one.
  --
  -- 宽域余弦不小于负一。
  ge-neg-one : negℝ 1ℝ ≤ℝ cosqW q 0≤q (unit≤2 q q≤1)
  ge-neg-one =
    ≤ℝ-resp-≈ (embedℚ-neg 1ℚ) ≈ℝ-refl
      (cauchy-ge-embed seq (neg 1ℚ)
        (λ n → ≤-trans (neg-pos≤0 1ℚ 0<1) (sample≥0 n)))

  -- The bracket itself.
  --
  -- 括号本身。
  bracket : (negℝ 1ℝ ≤ℝ cosqW q 0≤q (unit≤2 q q≤1))
          × (cosqW q 0≤q (unit≤2 q q≤1) ≤ℝ 1ℝ)
  bracket = ge-neg-one , le-one
