------------------------------------------------------------------------
-- Monotonicity tools for the cosine coefficient gaps
--
-- 余弦系数差的单调性工具
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Mono where

open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Product using (proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _*_; _-_; _+_; -_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-identityˡ; +-inverseʳ; neg-antimono-≤; <⇒≤)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; trans; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-0; neg-involutive)
open import Real using (embed; 2ℚ; 0<embed; embed-*-hom; embed-mono-≤)
open import Real.Interval.Atan.Core using
  (altSum; altSum-suc; sign; altSum-neg; altSum-diff; altSum-bounds)
open import Real.Interval.Exp.Core using (term; term-suc; sub-nonNeg; abs-le)
open import Real.Interval.Exp.Order using (term-mono)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.Term using (cosIdx; cosAbs; cosAbs-nonNeg)
open import Real.Interval.Trig.Step using (cosDiff-dec; neg; le-of-nonPos-diff)
open import Real.Interval.Trig.Order using (altSum-shift-one)

------------------------------------------------------------------------
-- The coefficient gap
--
-- 系数差

-- The gap between two cosine coefficients at the same index.
--
-- 同一指标处两条余弦系数之差。
cosDiff : (r q : ℚ) → ℕ → ℚ
cosDiff r q j = cosAbs r j - cosAbs q j

-- The cosine coefficients increase in the base.
--
-- 余弦系数关于底数递增。
cosAbs-mono : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (n : ℕ)
            → cosAbs q n ≤ cosAbs r n
cosAbs-mono q r 0≤q q≤r n = term-mono q r 0≤q q≤r (cosIdx n)

-- The gap between two cosine coefficients is non-negative.
--
-- 两条余弦系数之差非负。
cosDiff-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (n : ℕ)
               → 0ℚ ≤ cosDiff r q n
cosDiff-nonNeg q r 0≤q q≤r n =
  sub-nonNeg (cosAbs q n) (cosAbs r n) (cosAbs-mono q r 0≤q q≤r n)

-- The gap decreases in the index.
--
-- 系数差关于指标递减。
cosDiff-step : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤2 : r ≤ 2ℚ)
               (j : ℕ)
             → cosDiff r q (suc (suc j)) ≤ cosDiff r q (suc j)
cosDiff-step q r 0≤q q≤r r≤2 j = cosDiff-dec q r 0≤q q≤r r≤2 j

-- The zeroth gap vanishes, both leading coefficients being one.
--
-- 零阶差消失，两条首项系数都为一。
cosDiff-zero : (q r : ℚ) → cosDiff r q 0 ≡ 0ℚ
cosDiff-zero q r = +-inverseʳ 1ℚ

------------------------------------------------------------------------
-- The alternating sums of the gaps
--
-- 差序列的交错和

-- The difference of the two cosine partial sums is the alternating sum
-- of the gaps.
--
-- 两条余弦部分和之差即差序列的交错和。
cosDiff-altSum : (q r : ℚ) (m : ℕ)
  → altSum (cosAbs r) (suc (suc m)) - altSum (cosAbs q) (suc (suc m))
  ≡ altSum (cosDiff r q) (suc (suc m))
cosDiff-altSum q r m = altSum-diff (cosAbs r) (cosAbs q) (suc (suc m))

-- Negating a non-negative rational gives a non-positive one.
--
-- 非负有理数取负后非正。
neg-nonPos : (x : ℚ) → 0ℚ ≤ x → neg x ≤ 0ℚ
neg-nonPos x 0≤x =
  subst (λ z → neg x ≤ z) (neg-0) (neg-antimono-≤ {0ℚ} {x} 0≤x)

-- The tail of the gap series has non-negative partial sums, its terms
-- being non-negative and decreasing.
--
-- 差级数尾部的部分和非负，因为它的各项非负且递减。
cosDiff-tail-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
                      (r≤2 : r ≤ 2ℚ) (m : ℕ)
                    → 0ℚ ≤ altSum (λ i → cosDiff r q (suc i)) m
cosDiff-tail-nonNeg q r 0≤q q≤r r≤2 m =
  proj₁ (altSum-bounds (λ i → cosDiff r q (suc i))
    (λ n → cosDiff-step q r 0≤q q≤r r≤2 n)
    (λ n → cosDiff-nonNeg q r 0≤q q≤r (suc n)) m)

------------------------------------------------------------------------
-- Non-positivity of the gap series
--
-- 差级数的非正性

-- The tail partial sum is the negated leading coefficient plus the next
-- partial sum, the leading gap vanishing.
--
-- 首项差消失后，尾部部分和即首项系数取负再加上后继部分和。
cosDiff-shift : (q r : ℚ) (m : ℕ)
  → altSum (cosDiff r q) (suc m)
  ≡ neg (altSum (λ i → cosDiff r q (suc i)) m)
cosDiff-shift q r m = begin
  altSum (cosDiff r q) (suc m)
    ≡⟨ altSum-shift-one (cosDiff r q) m ⟩
  cosDiff r q 0 - altSum (λ i → cosDiff r q (suc i)) m
    ≡⟨ cong (λ z → z - altSum (λ i → cosDiff r q (suc i)) m)
         (cosDiff-zero q r) ⟩
  0ℚ - altSum (λ i → cosDiff r q (suc i)) m
    ≡⟨ +-identityˡ (neg (altSum (λ i → cosDiff r q (suc i)) m)) ⟩
  neg (altSum (λ i → cosDiff r q (suc i)) m) ∎

-- Every partial sum of the gap series is non-positive.
--
-- 差级数的每个部分和都非正。
cosDiff-altSum-nonPos : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
                        (r≤2 : r ≤ 2ℚ) (j : ℕ)
                      → altSum (cosDiff r q) j ≤ 0ℚ
cosDiff-altSum-nonPos q r 0≤q q≤r r≤2 zero = ≤-refl
cosDiff-altSum-nonPos q r 0≤q q≤r r≤2 (suc m) =
  subst (λ z → z ≤ 0ℚ) (sym (cosDiff-shift q r m))
    (neg-nonPos (altSum (λ i → cosDiff r q (suc i)) m)
      (cosDiff-tail-nonNeg q r 0≤q q≤r r≤2 m))

------------------------------------------------------------------------
-- The cosine partial sums are antitone in the base
--
-- 余弦部分和关于底数反向单调

-- The cosine partial sums decrease in the base from the second partial
-- sum on, the gap series having non-positive partial sums.
--
-- 从第二个部分和起，余弦部分和关于底数递减：差级数的部分和恒非正。
cosAbs-altSum-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤2 : r ≤ 2ℚ)
                   (m : ℕ)
  → altSum (cosAbs r) (suc (suc m)) ≤ altSum (cosAbs q) (suc (suc m))
cosAbs-altSum-le q r 0≤q q≤r r≤2 m =
  le-of-nonPos-diff (altSum (cosAbs r) (suc (suc m)))
    (altSum (cosAbs q) (suc (suc m)))
    (subst (λ z → z ≤ 0ℚ) (sym (cosDiff-altSum q r m))
      (cosDiff-altSum-nonPos q r 0≤q q≤r r≤2 (suc (suc m))))

------------------------------------------------------------------------
-- The gap series stays between its first tail coefficient and zero
--
-- 差级数夹在首个尾系数与零之间

-- The tail partial sums do not exceed the leading coefficient, their
-- terms being non-negative and decreasing.
--
-- 尾部部分和不超过首个系数，其各项非负且递减。
cosDiff-tail-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
                  (r≤2 : r ≤ 2ℚ) (m : ℕ)
                → altSum (λ i → cosDiff r q (suc i)) m ≤ cosDiff r q 1
cosDiff-tail-le q r 0≤q q≤r r≤2 m =
  proj₂ (altSum-bounds (λ i → cosDiff r q (suc i))
    (λ n → cosDiff-step q r 0≤q q≤r r≤2 n)
    (λ n → cosDiff-nonNeg q r 0≤q q≤r (suc n)) m)

-- The partial sums stay at or above the negated leading coefficient, the
-- tail being at most that coefficient and the shift turning its negation
-- back into the sum.
--
-- 部分和不低于首个系数的相反数：尾部不超该系数，取负再经平移转回部分和。
cosDiff-altSum-ge : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤2 : r ≤ 2ℚ)
                    (m : ℕ)
                  → neg (altSum (cosDiff r q) (suc m)) ≤ cosDiff r q 1
cosDiff-altSum-ge q r 0≤q q≤r r≤2 m =
  ≤-trans (≤-reflexive (begin
    neg (altSum (cosDiff r q) (suc m))
      ≡⟨ cong neg (cosDiff-shift q r m) ⟩
    neg (neg (altSum (λ i → cosDiff r q (suc i)) m))
      ≡⟨ neg-involutive (altSum (λ i → cosDiff r q (suc i)) m) ⟩
    altSum (λ i → cosDiff r q (suc i)) m
      ∎))
    (cosDiff-tail-le q r 0≤q q≤r r≤2 m)

-- The gap series is bounded in absolute value by the leading coefficient,
-- lying between its negation and zero.
--
-- 差级数的绝对值被首个系数控制：它夹在该系数的相反数与零之间。
cosDiff-altSum-abs-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
                        (r≤2 : r ≤ 2ℚ) (m : ℕ)
                      → ∣ altSum (cosDiff r q) (suc m) ∣ ≤ cosDiff r q 1
cosDiff-altSum-abs-le q r 0≤q q≤r r≤2 m =
  abs-le (altSum (cosDiff r q) (suc m)) (cosDiff r q 1)
    (≤-trans (cosDiff-altSum-nonPos q r 0≤q q≤r r≤2 (suc m))
             (cosDiff-nonNeg q r 0≤q q≤r 1))
    (cosDiff-altSum-ge q r 0≤q q≤r r≤2 m)

-- The difference of the two cosine partial sums inherits the same bound,
-- being the alternating sum of the gaps.
--
-- 两条余弦部分和之差承袭同一上界，因为它是差序列的交错和。
cosAbs-altSum-le-one : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
                       (r≤2 : r ≤ 2ℚ) (m : ℕ)
  → altSum (cosAbs r) (suc (suc m)) - altSum (cosAbs q) (suc (suc m))
    ≤ cosDiff r q 1
cosAbs-altSum-le-one q r 0≤q q≤r r≤2 m =
  begin≤
    altSum (cosAbs r) (suc (suc m)) - altSum (cosAbs q) (suc (suc m))
      ≤⟨ ≤-reflexive (cosDiff-altSum q r m) ⟩
    altSum (cosDiff r q) (suc (suc m))
      ≤⟨ cosDiff-altSum-nonPos q r 0≤q q≤r r≤2 (suc (suc m)) ⟩
    0ℚ
      ≤⟨ cosDiff-nonNeg q r 0≤q q≤r 1 ⟩
    cosDiff r q 1
      ≤∎

-- The negated difference obeys the same bound, by negating the alternating
-- sum of the gaps.
--
-- 取负后的差同受该界：对差序列的交错和取负即得。
cosAbs-altSum-ge-one : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
                       (r≤2 : r ≤ 2ℚ) (m : ℕ)
  → neg (altSum (cosAbs r) (suc (suc m)) - altSum (cosAbs q) (suc (suc m)))
    ≤ cosDiff r q 1
cosAbs-altSum-ge-one q r 0≤q q≤r r≤2 m =
  ≤-trans (≤-reflexive (cong neg (cosDiff-altSum q r m)))
          (cosDiff-altSum-ge q r 0≤q q≤r r≤2 (suc m))

-- The name kept for the absolute-value form of the two bounds.
--
-- 两条界的绝对值形式保留原名。
cosAbs-altSum-abs-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
                       (r≤2 : r ≤ 2ℚ) (m : ℕ)
  → ∣ altSum (cosAbs r) (suc (suc m)) - altSum (cosAbs q) (suc (suc m)) ∣
    ≤ cosDiff r q 1
cosAbs-altSum-abs-le q r 0≤q q≤r r≤2 m =
  abs-le (altSum (cosAbs r) (suc (suc m)) - altSum (cosAbs q) (suc (suc m)))
         (cosDiff r q 1)
    (cosAbs-altSum-le-one q r 0≤q q≤r r≤2 m)
    (cosAbs-altSum-ge-one q r 0≤q q≤r r≤2 m)
