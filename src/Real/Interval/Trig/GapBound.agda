------------------------------------------------------------------------
-- The leading cosine gap against the difference of the two bases
--
-- 首个余弦差与两底数之差
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.GapBound where

open import Data.Nat using (ℕ; suc)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _+_; _*_; _-_; -_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; *-comm; *-distribʳ-+)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:-_; _:=_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong₂; sym; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (2ℚ; half; 2ℚ≡1+1)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Exp.Core using (term; sub-nonNeg)
open import Real.Interval.Exp.UpperBound using (term-two-eq)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; 0≤half; 2ℚ*half≡1)
open import Real.Interval.Rational using (0≤sum)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.Mono using (cosDiff; cosAbs-altSum-abs-le)
open import Real.Interval.Trig.Term using (cosAbs)
open import Real.Interval.Trig.Step using (mul-nonNeg)

------------------------------------------------------------------------
-- Four halves make two
--
-- 四个半恰为二

-- The sum of two copies of two halved is one and one, which is two.
--
-- 两份二各自减半得一，两个一即二。
four-half : (2ℚ + 2ℚ) * half ≡ 2ℚ
four-half = begin
  (2ℚ + 2ℚ) * half
    ≡⟨ *-distribʳ-+ half 2ℚ 2ℚ ⟩
  2ℚ * half + 2ℚ * half
    ≡⟨ cong₂ _+_ (2ℚ*half≡1) (2ℚ*half≡1) ⟩
  1ℚ + 1ℚ
    ≡⟨ sym 2ℚ≡1+1 ⟩
  2ℚ
  ∎

------------------------------------------------------------------------
-- The leading gap in closed form
--
-- 首个差之闭式

-- The first gap is the base difference multiplied by the half scaled sum,
-- since the second term is the square scaled by a half and the difference
-- of two scaled squares factors.
--
-- 首个差是底数差乘以半倍和：第二项是平方乘二分之一，两个缩放平方之差
-- 可以分解。
cosDiff-one : (q r : ℚ) → cosDiff r q 1 ≡ (r - q) * ((r + q) * half)
cosDiff-one q r = begin
  cosDiff r q 1
    ≡⟨ cong₂ (λ a b → a - b) (term-two-eq r) (term-two-eq q) ⟩
  r * (r * half) - q * (q * half)
    ≡⟨ solve 3
         (λ R Q H → (R :* (R :* H)) :- (Q :* (Q :* H))
                    := (R :- Q) :* ((R :+ Q) :* H))
         refl r q half ⟩
  (r - q) * ((r + q) * half)
  ∎

------------------------------------------------------------------------
-- The half scaled sum stays at most two
--
-- 半倍和不超过二

-- The half scaled sum of two bases below two is at most two, the sum
-- being at most four and four halves being two.
--
-- 两个不超过二的底数之和的半倍不超过二：和不超过四，四个半恰为二。
sum-half-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤2 : r ≤ 2ℚ)
            → (r + q) * half ≤ 2ℚ
sum-half-le q r 0≤q q≤r r≤2 =
  ≤-trans
    (*-mono-≤-nonNeg
      (0≤sum r q (≤-trans 0≤q q≤r) 0≤q)
      (+-mono-≤ r≤2 (≤-trans q≤r r≤2))
      0≤half (≤-refl {half}))
    (≤-reflexive four-half)

------------------------------------------------------------------------
-- The leading gap is at most twice the base difference
--
-- 首个差不超过底数差的两倍

-- The first gap is bounded by twice the base difference, the closed form
-- carrying that difference as a factor and the remaining factor being at
-- most two.
--
-- 首个差被底数差的两倍控制：闭式带着该差为因子，剩余因子不超过二。
cosDiff-one-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤2 : r ≤ 2ℚ)
               → cosDiff r q 1 ≤ 2ℚ * (r - q)
cosDiff-one-le q r 0≤q q≤r r≤2 =
  begin≤
    cosDiff r q 1
      ≤⟨ ≤-reflexive (cosDiff-one q r) ⟩
    (r - q) * ((r + q) * half)
      ≤⟨ *-mono-≤-nonNeg
           (sub-nonNeg q r q≤r) (≤-refl {r - q})
           (mul-nonNeg (r + q) half
             (0≤sum r q (≤-trans 0≤q q≤r) 0≤q) 0≤half)
           (sum-half-le q r 0≤q q≤r r≤2) ⟩
    (r - q) * 2ℚ
      ≤⟨ ≤-reflexive (*-comm (r - q) 2ℚ) ⟩
    2ℚ * (r - q)
      ≤∎

------------------------------------------------------------------------
-- The difference of the two partial sums against the base difference
--
-- 两条部分和之差与底数之差

-- The difference of the two cosine partial sums is bounded by twice the
-- base difference, the gap bound carrying the leading coefficient and the
-- leading coefficient carrying that difference.
--
-- 两条余弦部分和之差被底数差的两倍控制：差界带着首个系数，首个系数带着该差。
cosAbs-altSum-abs-le-two : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
                           (r≤2 : r ≤ 2ℚ) (m : ℕ)
  → ∣ altSum (cosAbs r) (suc (suc m)) - altSum (cosAbs q) (suc (suc m)) ∣
    ≤ 2ℚ * (r - q)
cosAbs-altSum-abs-le-two q r 0≤q q≤r r≤2 m =
  ≤-trans (cosAbs-altSum-abs-le q r 0≤q q≤r r≤2 m)
          (cosDiff-one-le q r 0≤q q≤r r≤2)
