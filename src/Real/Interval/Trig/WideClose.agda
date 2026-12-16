------------------------------------------------------------------------
-- Closeness of the wide cosine value in its base
--
-- 宽域余弦值关于底数的接近性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.WideClose where

open import Data.Nat using (ℕ; zero; suc) renaming (_*_ to _*ℕ_)
open import Data.Nat.Properties using (n<1+n)
open import Data.Product using (Σ; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _+_; _-_; _<_; ∣_∣)
  renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-mono-<; ≤-<-trans; <-≤-trans; *-identityˡ
  ; +-identityˡ; +-inverseʳ; <⇒≤)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; trans; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-sub; neg-0)
open import Real using (2ℚ; ε; ε-half; _≈_)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Exp.Core using (abs-le)
open import Real.Interval.Kit using (close-increase)
open import Real.Interval.RetractCauchy using (cauchy→realI-cong)
open import Real.Interval.Trig.Limit using (ε-lt-of-lt)
open import Real.Interval.Trig.Term using (cosAbs)
open import Real.Interval.Trig.Mono using
  (cosDiff; cosDiff-nonNeg; cosAbs-altSum-le-one; cosAbs-altSum-ge-one)
open import Real.Interval.Trig.GapBound using (cosDiff-one-le)
open import Real.Interval.Trig.WideMono using (cosSeqW)
open import Real.Interval.Trig.Order using (cosqW; altSum-one)

------------------------------------------------------------------------
-- Two tolerances make one
--
-- 两份容差合一

-- The leading gap is below the tolerance once the base difference is
-- below the half level, the gap being at most twice the difference.
--
-- 首个差低于容差：底数差在半层之下时，该差不超过它的两倍。
close-single : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤2 : r ≤ 2ℚ)
               (k : ℕ)
             → r - q < ε (suc (2 *ℕ k)) → cosDiff r q 1 < ε k
close-single q r 0≤q q≤r r≤2 k rq =
  ≤-<-trans (cosDiff-one-le q r 0≤q q≤r r≤2) (close-increase q r k rq)

------------------------------------------------------------------------
-- The two-term cosine partial sum
--
-- 两项余弦部分和

-- The difference at the first partial sum vanishes, both sides being
-- zero.
--
-- 首个部分和处的差为零：两侧皆为零。
cosAbs-diff-zero : (q r : ℚ)
                 → altSum (cosAbs r) 0 + neg (altSum (cosAbs q) 0) ≡ 0ℚ
cosAbs-diff-zero q r = begin
  altSum (cosAbs r) 0 + neg (altSum (cosAbs q) 0)
    ≡⟨ cong (λ z → 0ℚ + z) neg-0 ⟩
  0ℚ + 0ℚ
    ≡⟨ +-identityˡ 0ℚ ⟩
  0ℚ
  ∎

-- The difference at the second partial sum vanishes as well, both sides
-- being one.
--
-- 第二个部分和处的差同样为零：两侧皆为一。
cosAbs-diff-one : (q r : ℚ)
                → altSum (cosAbs r) 1 + neg (altSum (cosAbs q) 1) ≡ 0ℚ
cosAbs-diff-one q r = begin
  altSum (cosAbs r) 1 + neg (altSum (cosAbs q) 1)
    ≡⟨ cong₂ (λ a b → a + neg b)
         (altSum-one (cosAbs r)) (altSum-one (cosAbs q)) ⟩
  1ℚ + neg 1ℚ
    ≡⟨ +-inverseʳ 1ℚ ⟩
  0ℚ
  ∎

------------------------------------------------------------------------
-- The difference against the leading gap at every index
--
-- 每个下标处的差与首个差

-- The difference of the two cosine partial sums stays at most the leading
-- gap at every index, the first two cases vanishing and the rest lying in
-- the alternating sum of the gaps.
--
-- 两条余弦部分和之差在每个下标处都不超过首个差：前两档为零，其余落在差序列的交错和里。
cosAbs-pair-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤2 : r ≤ 2ℚ)
                 (n : ℕ)
               → altSum (cosAbs r) n + neg (altSum (cosAbs q) n)
                 ≤ cosDiff r q 1
cosAbs-pair-le q r 0≤q q≤r r≤2 zero =
  ≤-trans (≤-reflexive (cosAbs-diff-zero q r))
          (cosDiff-nonNeg q r 0≤q q≤r 1)
cosAbs-pair-le q r 0≤q q≤r r≤2 (suc zero) =
  ≤-trans (≤-reflexive (cosAbs-diff-one q r))
          (cosDiff-nonNeg q r 0≤q q≤r 1)
cosAbs-pair-le q r 0≤q q≤r r≤2 (suc (suc m)) =
  cosAbs-altSum-le-one q r 0≤q q≤r r≤2 m

-- The negated difference stays at most the leading gap at every index,
-- the first two cases vanishing and the rest lying in the negated
-- alternating sum of the gaps.
--
-- 取负后的差在每个下标处也不超过首个差：前两档为零，其余落在差序列交错和的相反数里。
cosAbs-pair-ge : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤2 : r ≤ 2ℚ)
                 (n : ℕ)
               → neg (altSum (cosAbs r) n - altSum (cosAbs q) n)
                 ≤ cosDiff r q 1
cosAbs-pair-ge q r 0≤q q≤r r≤2 zero =
  ≤-trans (≤-reflexive (trans (cong neg (cosAbs-diff-zero q r)) neg-0))
          (cosDiff-nonNeg q r 0≤q q≤r 1)
cosAbs-pair-ge q r 0≤q q≤r r≤2 (suc zero) =
  ≤-trans (≤-reflexive (trans (cong neg (cosAbs-diff-one q r)) neg-0))
          (cosDiff-nonNeg q r 0≤q q≤r 1)
cosAbs-pair-ge q r 0≤q q≤r r≤2 (suc (suc m)) =
  cosAbs-altSum-ge-one q r 0≤q q≤r r≤2 m

------------------------------------------------------------------------
-- The negated difference below the tolerance
--
-- 取负后的差低于容差

-- The negated difference is below the tolerance at every index, the gap
-- bound carrying the leading gap and the leading gap carrying the
-- tolerance.
--
-- 取负后的差在每个下标处都低于容差：差界带着首个差，首个差带着容差。
close-neg : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤2 : r ≤ 2ℚ)
            (k : ℕ) (rq : r - q < ε (suc (2 *ℕ k))) (n : ℕ)
          → neg (altSum (cosAbs r) n - altSum (cosAbs q) n) < ε k
close-neg q r 0≤q q≤r r≤2 k rq n =
  ≤-<-trans (cosAbs-pair-ge q r 0≤q q≤r r≤2 n)
            (close-single q r 0≤q q≤r r≤2 k rq)

------------------------------------------------------------------------
-- The two wide cosine sequences are close
--
-- 两条宽域余弦序列相接近

-- Below the half level in the base the two wide cosine sequences are
-- symmetrically close at every precision, each index bounded on both
-- sides by the leading gap.
--
-- 底数差在半层之下时，两条宽域余弦序列在每一精度上对称接近：每个下标的两侧
-- 都被首个差控制。
cosAbs-close : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r)
               (r≤2 : r ≤ 2ℚ)
               (close : ∀ k → r - q < ε (suc (2 *ℕ k)))
             → cosSeqW r 0≤r r≤2 ≈ cosSeqW q 0≤q (≤-trans q≤r r≤2)
cosAbs-close q r 0≤q 0≤r q≤r r≤2 close k =
  0 , λ n _ →
    ( ≤-<-trans (cosAbs-pair-le q r 0≤q q≤r r≤2 n)
                (close-single q r 0≤q q≤r r≤2 k (close k))
    , ≤-<-trans (≤-reflexive (sym (neg-sub (altSum (cosAbs r) n)
                                            (altSum (cosAbs q) n))))
                (close-neg q r 0≤q q≤r r≤2 k (close k) n) )

------------------------------------------------------------------------
-- The wide cosine value is continuous in its base
--
-- 宽域余弦值关于底数连续

-- The wide cosine values at two close bases are equal, the completion
-- bridge carrying the closeness of the underlying sequences.
--
-- 两个接近底数上的宽域余弦值相等：完备性桥承载底层序列的接近性。
cosqW-close : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (q≤r : q ≤ r)
              (r≤2 : r ≤ 2ℚ)
              (close : ∀ k → r - q < ε (suc (2 *ℕ k)))
            → cosqW r 0≤r r≤2 ≈ℝ cosqW q 0≤q (≤-trans q≤r r≤2)
cosqW-close q r 0≤q 0≤r q≤r r≤2 close =
  cauchy→realI-cong {cosSeqW r 0≤r r≤2} {cosSeqW q 0≤q (≤-trans q≤r r≤2)}
    (cosAbs-close q r 0≤q 0≤r q≤r r≤2 close)

------------------------------------------------------------------------
-- Uniform closeness of the cosine partial sums
--
-- 余弦部分和在底数上的一致接近性

-- The absolute difference of the cosine partial sums is within the
-- tolerance at every index, the two one-sided bounds carrying the
-- leading gap.
--
-- 余弦部分和之差的绝对值在每个下标处都在容差内：两条单侧界各带首个差。
cosAbs-eq-abs-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
                   (r≤2 : r ≤ 2ℚ) (k : ℕ)
                   (rq : r - q < ε (suc (2 *ℕ k))) (n : ℕ)
                 → ∣ altSum (cosAbs r) n - altSum (cosAbs q) n ∣ ≤ ε k
cosAbs-eq-abs-le q r 0≤q q≤r r≤2 k rq n =
  abs-le (altSum (cosAbs r) n - altSum (cosAbs q) n) (ε k)
    (<⇒≤ (≤-<-trans (cosAbs-pair-le q r 0≤q q≤r r≤2 n)
                       (close-single q r 0≤q q≤r r≤2 k rq)))
    (<⇒≤ (≤-<-trans (cosAbs-pair-ge q r 0≤q q≤r r≤2 n)
                     (close-single q r 0≤q q≤r r≤2 k rq)))

-- One level finer the absolute difference is strictly within the
-- tolerance, the tolerance itself decreasing with the level.
--
-- 再精一层时该绝对差严格在容差内：容差本身随层数递减。
cosAbs-eq-lt : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
               (r≤2 : r ≤ 2ℚ) (k : ℕ)
               (rq : r - q < ε (suc (2 *ℕ suc k))) (n : ℕ)
             → ∣ altSum (cosAbs r) n - altSum (cosAbs q) n ∣ < ε k
cosAbs-eq-lt q r 0≤q q≤r r≤2 k rq n =
  ≤-<-trans (cosAbs-eq-abs-le q r 0≤q q≤r r≤2 (suc k) rq n)
            (ε-lt-of-lt k (suc k) (n<1+n k))
