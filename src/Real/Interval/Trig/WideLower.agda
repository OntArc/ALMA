------------------------------------------------------------------------
-- A lower bound for the wide cosine
--
-- 宽域余弦的一个下界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.WideLower where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _-_; _+_)
open import Data.Rational.Base using () renaming (-_ to neg)
open import Data.Rational.Properties as RP using
  (≤-refl; ≤-trans; ≤-reflexive; <⇒≤; <-irrefl; <-trans; ≤-<-trans
  ; +-comm; +-mono-≤; +-monoˡ-<; neg-antimono-≤; neg-antimono-<)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Base.RationalRing using (0<1; neg-0)
open import Real using (CauchySeq; 2ℚ)
open import Real.CauchyToInterval using (M; a; cauchy→realI)
open import Real.IntervalEquiv using (l; u)
open import Real.Interval using (RealI; embedℚ; δ; negδ<δ)
open import Real.Interval.Atan.Core using (altSum; altSum-bounds)
open import Real.Interval.Exp.Ceil using (cauchy-u)
open import Real.Interval.Node using (l-dyadic)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Trig.Term using
  (cosAbs; cosAbs-tail-dec; cosAbs-nonNeg; cosAbs-one≤two)
open import Real.Interval.Trig.Order using
  (cosqW; cosAbs-zero≡1; altSum-shift-one)
open import Real.Interval.Trig.WideMono using (cosSeqW)

------------------------------------------------------------------------
-- The rational bound minus one
--
-- 有理下界减一

-- Negative one is non-positive.
--
-- 负一非正。
neg-one≤zero : neg 1ℚ ≤ 0ℚ
neg-one≤zero =
  subst (λ z → neg 1ℚ ≤ z) neg-0
    (<⇒≤ (neg-antimono-< {0ℚ} {1ℚ} 0<1))

------------------------------------------------------------------------
-- The tail of the cosine series
--
-- 余弦级数的尾部

-- The tail coefficients from the first index on are non-negative and
-- bounded by their head.
--
-- 从第一下标起的尾部系数非负，且被其首项所界。
tail-bounds : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
            → (0ℚ ≤ altSum (λ j → cosAbs q (suc j)) m)
              × (altSum (λ j → cosAbs q (suc j)) m ≤ cosAbs q 1)
tail-bounds q 0≤q q≤2 m =
  altSum-bounds (λ j → cosAbs q (suc j))
    (λ j → cosAbs-tail-dec q 0≤q q≤2 j)
    (λ j → cosAbs-nonNeg q 0≤q (suc j)) m

-- The head-free lower bound survives the shift.
--
-- 去掉首项的下界在平移后仍成立。
series-lower-tail : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
                  → cosAbs q 0 - cosAbs q 1 ≤ altSum (cosAbs q) (suc m)
series-lower-tail q 0≤q q≤2 m =
  subst (λ z → cosAbs q 0 - cosAbs q 1 ≤ z)
    (sym (altSum-shift-one (cosAbs q) m))
    (+-mono-≤ {cosAbs q 0} {cosAbs q 0}
      {neg (cosAbs q 1)} {neg (altSum (λ j → cosAbs q (suc j)) m)}
      (≤-refl {cosAbs q 0})
      (neg-antimono-≤ (proj₂ (tail-bounds q 0≤q q≤2 m))))

------------------------------------------------------------------------
-- The cosine coefficients are bounded below by minus one
--
-- 余弦系数以负一为下界

-- One minus the second coefficient is at least minus one.
--
-- 一减第二个系数不小于负一。
one-minus-second : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
                 → neg 1ℚ ≤ 1ℚ - cosAbs q 1
one-minus-second q 0≤q q≤2 =
  +-mono-≤ {1ℚ} {1ℚ} {neg 2ℚ} {neg (cosAbs q 1)}
    (≤-refl {1ℚ}) (neg-antimono-≤ (cosAbs-one≤two q 0≤q q≤2))

-- Every cosine partial sum is at least minus one up to two.
--
-- 底数不超过二时，余弦的每个部分和都不小于负一。
cosAbs-lower : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
             → neg 1ℚ ≤ altSum (cosAbs q) n
cosAbs-lower q 0≤q q≤2 zero = neg-one≤zero
cosAbs-lower q 0≤q q≤2 (suc m) =
  ≤-trans (one-minus-second q 0≤q q≤2)
    (subst (λ z → z ≤ altSum (cosAbs q) (suc m))
      (cong (λ z → z - cosAbs q 1) (cosAbs-zero≡1 q))
      (series-lower-tail q 0≤q q≤2 m))

------------------------------------------------------------------------
-- Limits of partial sums bounded below
--
-- 有下界的部分和的极限

-- The separating inequality rewritten at the sampled partial sum.
--
-- 把分离不等式改写到采样部分和上。
sum-lt-bound : (x : CauchySeq) (b : ℚ) (n : ℕ)
             → u (cauchy→realI x) n < l (embedℚ b) n
             → a x n + δ n < neg (δ n) + b
sum-lt-bound x b n h =
  subst (λ z → z < neg (δ n) + b) (cauchy-u x n)
    (subst (λ z → u (cauchy→realI x) n < z) (l-dyadic b n) h)

-- The bound shifted by one radius stays below the left endpoint.
--
-- 平移一个半径后，下界仍在左端点之下。
bound-gap : (x : CauchySeq) (b : ℚ) (hb : (n : ℕ) → b ≤ a x n) (n : ℕ)
          → u (cauchy→realI x) n < l (embedℚ b) n
          → b + δ n < neg (δ n) + b
bound-gap x b hb n h =
  ≤-<-trans
    (+-mono-≤ {b} {a x n} {δ n} {δ n} (hb n) (≤-refl {δ n}))
    (sum-lt-bound x b n h)

-- A separating level would force a sampled partial sum below its own
-- bound, contradicting the bound at that level.
--
-- 分离层级会迫使某个采样部分和落到它自己的下界之下，与该层级上的
-- 下界矛盾。
bound-refute : (x : CauchySeq) (b : ℚ) (hb : (n : ℕ) → b ≤ a x n) (n : ℕ)
             → u (cauchy→realI x) n < l (embedℚ b) n → ⊥
bound-refute x b hb n h =
  <-irrefl refl
    (<-trans (bound-gap x b hb n h)
      (subst (λ z → neg (δ n) + b < z)
        {x = δ n + b} {y = b + δ n}
        (+-comm (δ n) b)
        (+-monoˡ-< b (negδ<δ n))))

-- A sequence whose sampled partial sums stay above a rational bound has
-- its real limit above that bound.
--
-- 采样部分和不低于有理下界的序列，其实数极限也不低于该下界。
bound≤limit : (x : CauchySeq) (b : ℚ) (hb : (n : ℕ) → b ≤ a x n)
            → embedℚ b ≤ℝ cauchy→realI x
bound≤limit x b hb (n , h) = bound-refute x b hb n h

-- Cosine is at least minus one from zero to two.
--
-- 余弦在零到二上不小于负一。
cosqW-lower : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
            → embedℚ (neg 1ℚ) ≤ℝ cosqW q 0≤q q≤2
cosqW-lower q 0≤q q≤2 =
  bound≤limit (cosSeqW q 0≤q q≤2) (neg 1ℚ)
    (λ n → cosAbs-lower q 0≤q q≤2 (M (cosSeqW q 0≤q q≤2) n))
