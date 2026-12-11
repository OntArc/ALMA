------------------------------------------------------------------------
-- Antitonicity of the cosine value in the base
--
-- 余弦值关于底数反向单调
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.MonoReal where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; _⊔_)
open import Data.Product using (Σ; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _-_; _+_; _*_)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; <⇒≤; <-irrefl; ≤-<-trans; +-assoc; +-identityˡ
  ; +-monoˡ-<; +-mono-<)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; subst; subst₂)

open import Base.RationalRing using (lt-shift; le-sub-shift; sub-shift-cancel)
open import Real using (ε; CauchySeq)
open import Real.CauchyToInterval using (M; a; cauchy→realI)
open import Real.IntervalEquiv using (l; u)
open import Real.Interval using (δ)
open import Real.Interval.Atan.Core using (altSum; altSum-diff)
open import Real.Interval.Exp.Ceil using (cauchy-u; cauchy-l)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Trig.Term using (cosAbs)
open import Real.Interval.Trig.Series using (cosPair)
open import Real.Interval.Trig.Order using (cosq; δ-double-pos)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.Interval.Trig.Mono using (cosDiff; cosDiff-altSum-nonPos)

------------------------------------------------------------------------
-- The cosine coefficient sequence
--
-- 余弦系数序列

-- The Cauchy sequence underlying the cosine value.
--
-- 余弦值底下的柯西序列。
cosSeq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) → CauchySeq
cosSeq q 0≤q q≤1 = record
  { f      = λ n → altSum (cosAbs q) n
  ; μ      = λ k → suc (suc k)
  ; cauchy = cosPair q 0≤q q≤1
  }

-- The sampling index depends only on the modulus, so both cosine
-- sequences share it levelwise.
--
-- 采样下标只依赖模数，故两条余弦序列在每一层共用它。
M-cos-eq : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
           (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
         → M (cosSeq q 0≤q q≤1) n ≡ M (cosSeq r 0≤r r≤1) n
M-cos-eq q r 0≤q q≤1 0≤r r≤1 zero = refl
M-cos-eq q r 0≤q q≤1 0≤r r≤1 (suc n) =
  cong₂ _⊔_ (M-cos-eq q r 0≤q q≤1 0≤r r≤1 n) refl

------------------------------------------------------------------------
-- The gap between the sampled centres
--
-- 采样中心之间的差

-- The gap between the sampled cosine centres is the alternating sum of
-- the coefficient gaps, at the sampling index of the smaller base.
--
-- 采样余弦中心之差即系数差的交错和，取较小底数的采样下标。
centre-gap-eq : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
                (n : ℕ)
  → a (cosSeq r 0≤r r≤1) n
    - a (cosSeq q 0≤q (≤-trans q≤r r≤1)) n
  ≡ altSum (cosDiff r q) (M (cosSeq q 0≤q (≤-trans q≤r r≤1)) n)
centre-gap-eq q r 0≤q 0≤r q≤r r≤1 n =
  subst (λ z → z - altSum (cosAbs q)
                  (M (cosSeq q 0≤q (≤-trans q≤r r≤1)) n)
                ≡ altSum (cosDiff r q)
                    (M (cosSeq q 0≤q (≤-trans q≤r r≤1)) n))
    (cong (altSum (cosAbs r))
      (M-cos-eq q r 0≤q (≤-trans q≤r r≤1) 0≤r r≤1 n))
    (altSum-diff (cosAbs r) (cosAbs q)
      (M (cosSeq q 0≤q (≤-trans q≤r r≤1)) n))

-- The sampled cosine centre of the smaller base lies above the one of
-- the larger base.
--
-- 较小底数的采样余弦中心不低于较大底数的。
centre-gap-nonPos : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
                    (n : ℕ)
                  → a (cosSeq r 0≤r r≤1) n
                    - a (cosSeq q 0≤q (≤-trans q≤r r≤1)) n ≤ 0ℚ
centre-gap-nonPos q r 0≤q 0≤r q≤r r≤1 n =
  subst (λ z → z ≤ 0ℚ) (sym (centre-gap-eq q r 0≤q 0≤r q≤r r≤1 n))
    (cosDiff-altSum-nonPos q r 0≤q q≤r (unit≤2 r r≤1)
      (M (cosSeq q 0≤q (≤-trans q≤r r≤1)) n))

------------------------------------------------------------------------
-- Refutation of the strict separation
--
-- 反驳严格分离

-- Reading a strict separation through the bridge endpoints puts the
-- smaller base's centre two radii above the larger base's centre.
--
-- 把严格分离经桥的端点读出，较小底数的中心便高出较大底数的中心两个
-- 半径。
sep-centres : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
              (n : ℕ)
            → u (cosq q 0≤q (≤-trans q≤r r≤1)) n
              < l (cosq r 0≤r r≤1) n
            → a (cosSeq q 0≤q (≤-trans q≤r r≤1)) n + δ n
              < a (cosSeq r 0≤r r≤1) n - δ n
sep-centres q r 0≤q 0≤r q≤r r≤1 n h =
  subst₂ _<_
    (cauchy-u (cosSeq q 0≤q (≤-trans q≤r r≤1)) n)
    (cauchy-l (cosSeq r 0≤r r≤1) n)
    h

-- Adding the radius once more clears the subtraction on both sides.
--
-- 两侧各再加一个半径即消去两侧的减法。
centre-double-lt : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
                   (n : ℕ)
                 → a (cosSeq q 0≤q (≤-trans q≤r r≤1)) n + δ n
                   < a (cosSeq r 0≤r r≤1) n - δ n
                 → a (cosSeq q 0≤q (≤-trans q≤r r≤1)) n + (δ n + δ n)
                   < a (cosSeq r 0≤r r≤1) n
centre-double-lt q r 0≤q 0≤r q≤r r≤1 n h =
  subst₂ _<_
    (+-assoc (a (cosSeq q 0≤q (≤-trans q≤r r≤1)) n) (δ n) (δ n))
    (sub-shift-cancel (a (cosSeq r 0≤r r≤1) n) (δ n))
    (+-monoˡ-< (δ n) h)

-- The doubled radius lies below the centre gap and hence below zero.
--
-- 双倍半径落在中心差之下，因而落在零之下。
delta-double-nonPos : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
                      (n : ℕ)
                    → u (cosq q 0≤q (≤-trans q≤r r≤1)) n
                      < l (cosq r 0≤r r≤1) n
                    → δ n + δ n ≤ 0ℚ
delta-double-nonPos q r 0≤q 0≤r q≤r r≤1 n h =
  ≤-trans
    (le-sub-shift (a (cosSeq r 0≤r r≤1) n)
      (a (cosSeq q 0≤q (≤-trans q≤r r≤1)) n) (δ n + δ n)
      (<⇒≤ (centre-double-lt q r 0≤q 0≤r q≤r r≤1 n
        (sep-centres q r 0≤q 0≤r q≤r r≤1 n h))))
    (centre-gap-nonPos q r 0≤q 0≤r q≤r r≤1 n)

-- The strict separation is impossible: the doubled radius would have to
-- lie both below the centre gap and above it.
--
-- 严格分离不可能：双倍半径既须落在中心差之下，又须落在其非正界之上。
cosq-refute : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
              (n : ℕ)
            → u (cosq q 0≤q (≤-trans q≤r r≤1)) n
              < l (cosq r 0≤r r≤1) n
            → ⊥
cosq-refute q r 0≤q 0≤r q≤r r≤1 n h =
  <-irrefl refl
    (≤-<-trans (delta-double-nonPos q r 0≤q 0≤r q≤r r≤1 n h)
      (δ-double-pos n))

------------------------------------------------------------------------
-- The cosine value decreases in the base
--
-- 余弦值关于底数递减

-- Cosine decreases in the base on the unit interval.
--
-- 余弦在单位区间上关于底数递减。
cosq-antitone : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
              → cosq r 0≤r r≤1 ≤ℝ cosq q 0≤q (≤-trans q≤r r≤1)
cosq-antitone q r 0≤q 0≤r q≤r r≤1 (n , h) = cosq-refute q r 0≤q 0≤r q≤r r≤1 n h
