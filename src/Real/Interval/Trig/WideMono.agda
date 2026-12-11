------------------------------------------------------------------------
-- Antitonicity of the wide cosine value in the base
--
-- 宽域余弦值关于底数反向单调
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.WideMono where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; _⊔_)
open import Data.Product using (Σ; _,_)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _<_; _-_; _+_)
open import Data.Rational.Properties using
  (≤-trans; <⇒≤; <-irrefl; ≤-<-trans; +-assoc; +-monoˡ-<)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; subst; subst₂)

open import Base.RationalRing using (le-sub-shift; sub-shift-cancel)
open import Real using (CauchySeq; 2ℚ)
open import Real.CauchyToInterval using (M; a; cauchy→realI)
open import Real.IntervalEquiv using (l; u)
open import Real.Interval using (δ)
open import Real.Interval.Atan.Core using (altSum; altSum-diff)
open import Real.Interval.Exp.Ceil using (cauchy-u; cauchy-l)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Trig.Term using (cosAbs)
open import Real.Interval.Trig.Order using
  (cosqW; cosW-mod; cosPairW; δ-double-pos)
open import Real.Interval.Trig.Mono using (cosDiff; cosDiff-altSum-nonPos)

------------------------------------------------------------------------
-- The wide cosine coefficient sequence
--
-- 宽域余弦系数序列

-- The Cauchy sequence underlying the wide cosine value. Its modulus is
-- the global one, hence independent of the base.
--
-- 宽域余弦值底下的柯西序列。其模数取全局的那个，因而与底数无关。
cosSeqW : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) → CauchySeq
cosSeqW q 0≤q q≤2 = record
  { f      = λ n → altSum (cosAbs q) n
  ; μ      = λ k → suc (cosW-mod k)
  ; cauchy = cosPairW q 0≤q q≤2
  }

-- The sampling index is shared by both wide cosine sequences.
--
-- 两条宽域余弦序列共用采样下标。
M-cosW-eq : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
            (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ) (n : ℕ)
          → M (cosSeqW q 0≤q q≤2) n ≡ M (cosSeqW r 0≤r r≤2) n
M-cosW-eq q r 0≤q q≤2 0≤r r≤2 zero = refl
M-cosW-eq q r 0≤q q≤2 0≤r r≤2 (suc n) =
  cong₂ _⊔_ (M-cosW-eq q r 0≤q q≤2 0≤r r≤2 n) refl

------------------------------------------------------------------------
-- The gap between the sampled centres
--
-- 采样中心之间的差

-- The gap between the sampled wide cosine centres is the alternating sum
-- of the coefficient gaps, at the sampling index of the smaller base.
--
-- 采样宽域余弦中心之差即系数差的交错和，取较小底数的采样下标。
W-centre-gap-eq : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r) (r≤2 : r ≤ 2ℚ)
                  (n : ℕ)
  → a (cosSeqW r 0≤r r≤2) n
    - a (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n
  ≡ altSum (cosDiff r q) (M (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n)
W-centre-gap-eq q r 0≤q 0≤r q≤r r≤2 n =
  subst (λ z → z - altSum (cosAbs q)
                  (M (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n)
                ≡ altSum (cosDiff r q)
                    (M (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n))
    (cong (altSum (cosAbs r))
      (M-cosW-eq q r 0≤q (≤-trans q≤r r≤2) 0≤r r≤2 n))
    (altSum-diff (cosAbs r) (cosAbs q)
      (M (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n))

-- The sampled wide cosine centre of the smaller base lies above the one
-- of the larger base.
--
-- 较小底数的采样宽域余弦中心不低于较大底数的。
W-centre-gap-nonPos : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r)
                      (r≤2 : r ≤ 2ℚ) (n : ℕ)
                    → a (cosSeqW r 0≤r r≤2) n
                      - a (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n ≤ 0ℚ
W-centre-gap-nonPos q r 0≤q 0≤r q≤r r≤2 n =
  subst (λ z → z ≤ 0ℚ) (sym (W-centre-gap-eq q r 0≤q 0≤r q≤r r≤2 n))
    (cosDiff-altSum-nonPos q r 0≤q q≤r r≤2
      (M (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n))

------------------------------------------------------------------------
-- Refutation of the strict separation
--
-- 反驳严格分离

-- Reading a strict separation through the bridge endpoints puts the
-- smaller base's centre two radii above the larger base's centre.
--
-- 把严格分离经桥的端点读出，较小底数的中心便高出较大底数的中心两个
-- 半径。
W-sep-centres : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r)
                (r≤2 : r ≤ 2ℚ) (n : ℕ)
              → u (cosqW q 0≤q (≤-trans q≤r r≤2)) n
                < l (cosqW r 0≤r r≤2) n
              → a (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n + δ n
                < a (cosSeqW r 0≤r r≤2) n - δ n
W-sep-centres q r 0≤q 0≤r q≤r r≤2 n h =
  subst₂ _<_
    (cauchy-u (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n)
    (cauchy-l (cosSeqW r 0≤r r≤2) n)
    h

-- Adding the radius once more clears the subtraction on both sides.
--
-- 两侧各再加一个半径即消去两侧的减法。
W-centre-double-lt : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r)
                     (r≤2 : r ≤ 2ℚ) (n : ℕ)
                   → a (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n + δ n
                     < a (cosSeqW r 0≤r r≤2) n - δ n
                   → a (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n + (δ n + δ n)
                     < a (cosSeqW r 0≤r r≤2) n
W-centre-double-lt q r 0≤q 0≤r q≤r r≤2 n h =
  subst₂ _<_
    (+-assoc (a (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n) (δ n) (δ n))
    (sub-shift-cancel (a (cosSeqW r 0≤r r≤2) n) (δ n))
    (+-monoˡ-< (δ n) h)

-- The doubled radius lies below the centre gap and hence below zero.
--
-- 双倍半径落在中心差之下，因而落在零之下。
W-delta-double-nonPos : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r)
                        (r≤2 : r ≤ 2ℚ) (n : ℕ)
                      → u (cosqW q 0≤q (≤-trans q≤r r≤2)) n
                        < l (cosqW r 0≤r r≤2) n
                      → δ n + δ n ≤ 0ℚ
W-delta-double-nonPos q r 0≤q 0≤r q≤r r≤2 n h =
  ≤-trans
    (le-sub-shift (a (cosSeqW r 0≤r r≤2) n)
      (a (cosSeqW q 0≤q (≤-trans q≤r r≤2)) n) (δ n + δ n)
      (<⇒≤ (W-centre-double-lt q r 0≤q 0≤r q≤r r≤2 n
        (W-sep-centres q r 0≤q 0≤r q≤r r≤2 n h))))
    (W-centre-gap-nonPos q r 0≤q 0≤r q≤r r≤2 n)

-- The strict separation is impossible: the doubled radius would have to
-- lie both below the centre gap and above it.
--
-- 严格分离不可能：双倍半径既须落在中心差之下，又须落在其非正界之上。
cosqW-refute : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r)
               (r≤2 : r ≤ 2ℚ) (n : ℕ)
             → u (cosqW q 0≤q (≤-trans q≤r r≤2)) n
               < l (cosqW r 0≤r r≤2) n
             → ⊥
cosqW-refute q r 0≤q 0≤r q≤r r≤2 n h =
  <-irrefl refl
    (≤-<-trans (W-delta-double-nonPos q r 0≤q 0≤r q≤r r≤2 n h)
      (δ-double-pos n))

------------------------------------------------------------------------
-- The wide cosine value decreases in the base
--
-- 宽域余弦值关于底数递减

-- Cosine decreases in the base on the interval from zero to two.
--
-- 余弦在零到二的区间上关于底数递减。
cosqW-antitone : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r)
                 (r≤2 : r ≤ 2ℚ)
               → cosqW r 0≤r r≤2 ≤ℝ cosqW q 0≤q (≤-trans q≤r r≤2)
cosqW-antitone q r 0≤q 0≤r q≤r r≤2 (n , h) =
  cosqW-refute q r 0≤q 0≤r q≤r r≤2 n h
