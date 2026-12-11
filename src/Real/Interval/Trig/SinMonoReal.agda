------------------------------------------------------------------------
-- Monotonicity of the sine value in the base
--
-- 正弦值关于底数单调
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinMonoReal where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; _⊔_)
open import Data.Product using (Σ; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _-_; _+_; _*_)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; <⇒≤; <-irrefl; ≤-<-trans; +-assoc; +-identityˡ; <-≤-trans
  ; +-monoˡ-<; +-mono-<)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; subst; subst₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (le-sub-shift; sub-shift-cancel; neg-sub)
open import Real using (ε; CauchySeq)
open import Real.CauchyToInterval using (M; a)
open import Real.IntervalEquiv using (l; u)
open import Real.Interval using (δ)
open import Real.Interval.Atan.Core using (altSum; altSum-diff)
open import Real.Interval.Exp.Ceil using (cauchy-u; cauchy-l)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Trig.Term using (sinAbs)
open import Real.Interval.Trig.Series using (sinPair)
open import Real.Interval.Trig.Order using (sinq; δ-double-pos)
open import Real.Interval.Trig.Step using (neg)
open import Real.Interval.Trig.Mono using (neg-nonPos)
open import Real.Interval.Trig.SinMono using
  (sinDiff; sinAltSum-flip; sinAbs-altSum-nonNeg)

------------------------------------------------------------------------
-- The sine coefficient sequence
--
-- 正弦系数序列

-- The Cauchy sequence underlying the sine value.
--
-- 正弦值底下的柯西序列。
sinSeq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) → CauchySeq
sinSeq q 0≤q q≤1 = record
  { f      = λ n → altSum (sinAbs q) n
  ; μ      = λ k → suc k
  ; cauchy = sinPair q 0≤q q≤1
  }

-- The sampling index depends only on the modulus, so both sine sequences
-- share it levelwise.
--
-- 采样下标只依赖模数，故两条正弦序列在每一层共用它。
M-sin-eq : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
           (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
         → M (sinSeq q 0≤q q≤1) n ≡ M (sinSeq r 0≤r r≤1) n
M-sin-eq q r 0≤q q≤1 0≤r r≤1 zero = refl
M-sin-eq q r 0≤q q≤1 0≤r r≤1 (suc n) =
  cong₂ _⊔_ (M-sin-eq q r 0≤q q≤1 0≤r r≤1 n) refl

------------------------------------------------------------------------
-- The gap between the sampled centres
--
-- 采样中心之间的差

-- The gap between the sampled sine centres is the alternating sum of the
-- coefficient gaps, at the sampling index of the smaller base.
--
-- 采样正弦中心之差即系数差的交错和，取较小底数的采样下标。
sinGap-eq : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
            (n : ℕ)
  → a (sinSeq r 0≤r r≤1) n
    - a (sinSeq q 0≤q (≤-trans q≤r r≤1)) n
  ≡ altSum (sinDiff r q) (M (sinSeq q 0≤q (≤-trans q≤r r≤1)) n)
sinGap-eq q r 0≤q 0≤r q≤r r≤1 n =
  subst (λ z → z - altSum (sinAbs q)
                  (M (sinSeq q 0≤q (≤-trans q≤r r≤1)) n)
                ≡ altSum (sinDiff r q)
                    (M (sinSeq q 0≤q (≤-trans q≤r r≤1)) n))
    (cong (altSum (sinAbs r))
      (M-sin-eq q r 0≤q (≤-trans q≤r r≤1) 0≤r r≤1 n))
    (altSum-diff (sinAbs r) (sinAbs q)
      (M (sinSeq q 0≤q (≤-trans q≤r r≤1)) n))

-- The gap read in the reverse direction is the negated alternating sum
-- of the coefficient gaps, at the sampling index of the larger base.
--
-- 反向读出中心差即系数差交错和取负，取较大底数的采样下标。
sinGap-rev : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
             (n : ℕ)
  → a (sinSeq q 0≤q (≤-trans q≤r r≤1)) n
    - a (sinSeq r 0≤r r≤1) n
  ≡ altSum (sinDiff q r) (M (sinSeq r 0≤r r≤1) n)
sinGap-rev q r 0≤q 0≤r q≤r r≤1 n = begin
  a (sinSeq q 0≤q (≤-trans q≤r r≤1)) n
    - a (sinSeq r 0≤r r≤1) n
    ≡⟨ sym (neg-sub (a (sinSeq r 0≤r r≤1) n)
             (a (sinSeq q 0≤q (≤-trans q≤r r≤1)) n)) ⟩
  neg (a (sinSeq r 0≤r r≤1) n
        - a (sinSeq q 0≤q (≤-trans q≤r r≤1)) n)
    ≡⟨ cong neg (sinGap-eq q r 0≤q 0≤r q≤r r≤1 n) ⟩
  neg (altSum (sinDiff r q) (M (sinSeq q 0≤q (≤-trans q≤r r≤1)) n))
    ≡⟨ cong (λ z → neg (altSum (sinDiff r q) z))
         (M-sin-eq q r 0≤q (≤-trans q≤r r≤1) 0≤r r≤1 n) ⟩
  neg (altSum (sinDiff r q) (M (sinSeq r 0≤r r≤1) n))
    ≡⟨ sym (sinAltSum-flip q r (M (sinSeq r 0≤r r≤1) n)) ⟩
  altSum (sinDiff q r) (M (sinSeq r 0≤r r≤1) n) ∎

-- The reversed centre gap is non-positive.
--
-- 反向的中心差不正。
sinGap-nonPos : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
                (n : ℕ)
  → a (sinSeq q 0≤q (≤-trans q≤r r≤1)) n
    - a (sinSeq r 0≤r r≤1) n ≤ 0ℚ
sinGap-nonPos q r 0≤q 0≤r q≤r r≤1 n =
  subst (λ z → z ≤ 0ℚ) (sym (sinGap-rev q r 0≤q 0≤r q≤r r≤1 n))
    (subst (λ z → z ≤ 0ℚ)
      (sym (sinAltSum-flip q r (M (sinSeq r 0≤r r≤1) n)))
      (neg-nonPos (altSum (sinDiff r q) (M (sinSeq r 0≤r r≤1) n))
        (sinAbs-altSum-nonNeg q r 0≤q q≤r r≤1
          (M (sinSeq r 0≤r r≤1) n))))

------------------------------------------------------------------------
-- Refutation of the strict separation
--
-- 反驳严格分离

-- Reading a strict separation through the bridge endpoints puts the
-- larger base's centre two radii above the smaller base's centre.
--
-- 把严格分离经桥的端点读出，较大底数的中心便高出较小底数的中心两个
-- 半径。
sinSep : (q r : ℚ) (0<q : 0ℚ < q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
         (n : ℕ)
       → u (sinq r (<-≤-trans 0<q q≤r) r≤1) n
         < l (sinq q 0<q (≤-trans q≤r r≤1)) n
       → a (sinSeq r (<⇒≤ (<-≤-trans 0<q q≤r)) r≤1) n + δ n
         < a (sinSeq q (<⇒≤ 0<q) (≤-trans q≤r r≤1)) n - δ n
sinSep q r 0<q q≤r r≤1 n h =
  subst₂ _<_
    (cauchy-u (sinSeq r (<⇒≤ (<-≤-trans 0<q q≤r)) r≤1) n)
    (cauchy-l (sinSeq q (<⇒≤ 0<q) (≤-trans q≤r r≤1)) n)
    h

-- Adding the radius once more clears the subtraction on both sides.
--
-- 两侧各再加一个半径即消去两侧的减法。
sinDouble-lt : (q r : ℚ) (0<q : 0ℚ < q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
               (n : ℕ)
             → a (sinSeq r (<⇒≤ (<-≤-trans 0<q q≤r)) r≤1) n + δ n
               < a (sinSeq q (<⇒≤ 0<q) (≤-trans q≤r r≤1)) n - δ n
             → a (sinSeq r (<⇒≤ (<-≤-trans 0<q q≤r)) r≤1) n + (δ n + δ n)
               < a (sinSeq q (<⇒≤ 0<q) (≤-trans q≤r r≤1)) n
sinDouble-lt q r 0<q q≤r r≤1 n h =
  subst₂ _<_
    (+-assoc (a (sinSeq r (<⇒≤ (<-≤-trans 0<q q≤r)) r≤1) n) (δ n) (δ n))
    (sub-shift-cancel (a (sinSeq q (<⇒≤ 0<q) (≤-trans q≤r r≤1)) n) (δ n))
    (+-monoˡ-< (δ n) h)

-- The doubled radius lies below the reversed centre gap and hence below
-- zero.
--
-- 双倍半径落在反向中心差之下，因而落在零之下。
sinDouble-nonPos : (q r : ℚ) (0<q : 0ℚ < q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
                   (n : ℕ)
                 → u (sinq r (<-≤-trans 0<q q≤r) r≤1) n
                   < l (sinq q 0<q (≤-trans q≤r r≤1)) n
                 → δ n + δ n ≤ 0ℚ
sinDouble-nonPos q r 0<q q≤r r≤1 n h =
  ≤-trans
    (le-sub-shift (a (sinSeq q (<⇒≤ 0<q) (≤-trans q≤r r≤1)) n)
      (a (sinSeq r (<⇒≤ (<-≤-trans 0<q q≤r)) r≤1) n) (δ n + δ n)
      (<⇒≤ (sinDouble-lt q r 0<q q≤r r≤1 n
        (sinSep q r 0<q q≤r r≤1 n h))))
    (sinGap-nonPos q r (<⇒≤ 0<q) (<⇒≤ (<-≤-trans 0<q q≤r)) q≤r r≤1 n)

-- The strict separation is impossible: the doubled radius would have to
-- lie both below the reversed centre gap and above it.
--
-- 严格分离不可能：双倍半径既须落在反向中心差之下，又须落在其非正界之上。
sinq-refute : (q r : ℚ) (0<q : 0ℚ < q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
              (n : ℕ)
            → u (sinq r (<-≤-trans 0<q q≤r) r≤1) n
              < l (sinq q 0<q (≤-trans q≤r r≤1)) n
            → ⊥
sinq-refute q r 0<q q≤r r≤1 n h =
  <-irrefl refl
    (≤-<-trans (sinDouble-nonPos q r 0<q q≤r r≤1 n h)
      (δ-double-pos n))

------------------------------------------------------------------------
-- The sine value increases in the base
--
-- 正弦值关于底数递增

-- Sine increases in the base on the unit interval.
--
-- 正弦在单位区间上关于底数递增。
sinq-mono : (q r : ℚ) (0<q : 0ℚ < q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
          → sinq q 0<q (≤-trans q≤r r≤1) ≤ℝ sinq r (<-≤-trans 0<q q≤r) r≤1
sinq-mono q r 0<q q≤r r≤1 (n , h) = sinq-refute q r 0<q q≤r r≤1 n h
