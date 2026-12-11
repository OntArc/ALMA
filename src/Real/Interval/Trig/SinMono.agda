------------------------------------------------------------------------
-- Monotonicity tools for the sine coefficient gaps
--
-- 正弦系数差的单调性工具
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinMono where

open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product using (proj₁)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _*_; _-_; _+_; -_)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-identityˡ; +-identityʳ; +-inverseʳ
  ; *-identityˡ; *-identityʳ; *-comm; +-comm; *-distribʳ-+; positive⁻¹; +-mono-≤
  ; neg-antimono-≤; <⇒≤)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; trans; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-0; neg-sub)
open import Real using
  (embed; 2ℚ; 2ℚ≡1+1; 0<embed; 0≤embed; embed-*-hom; embed-mono-≤)
open import Real.Interval.Atan.Core using
  (idx; altSum; altSum-diff; altSum-bounds; altSum-neg)
open import Real.Interval.Exp.Core using (term; term-suc; sub-nonNeg)
open import Real.Interval.Exp.Order using (term-mono)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Rational using (powQ)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.Term using (sinAbs; sinAbs-nonNeg; powQ-nonNeg)
open import Real.Interval.Trig.Step using
  (neg; cosFact; cosFact-pos; mul-subʳ; term-pow-fact; powQ-base-mono
  ; le-cancel-pos)
open import Real.Interval.Trig.Order using (sinAbs-zero≡q)
open import Real.Interval.Trig.SinStep using
  (sinDiff-dec; powQ-step2; pow-diff-split)

------------------------------------------------------------------------
-- The coefficient gap
--
-- 系数差

-- The gap between two sine coefficients at the same index.
--
-- 同一指标处两条正弦系数之差。
sinDiff : (r q : ℚ) → ℕ → ℚ
sinDiff r q j = sinAbs r j - sinAbs q j

-- The sine coefficients increase in the base.
--
-- 正弦系数关于底数递增。
sinAbs-mono : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (n : ℕ)
            → sinAbs q n ≤ sinAbs r n
sinAbs-mono q r 0≤q q≤r n = term-mono q r 0≤q q≤r (idx n)

-- The gap between two sine coefficients is non-negative.
--
-- 两条正弦系数之差非负。
sinDiff-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (n : ℕ)
               → 0ℚ ≤ sinDiff r q n
sinDiff-nonNeg q r 0≤q q≤r n =
  sub-nonNeg (sinAbs q n) (sinAbs r n) (sinAbs-mono q r 0≤q q≤r n)

-- The gap decreases in the index from the first index on.
--
-- 从第一指标起，系数差关于指标递减。
sinTail-step : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
               (n : ℕ)
             → sinDiff r q (suc (suc n)) ≤ sinDiff r q (suc n)
sinTail-step q r 0≤q q≤r r≤1 n = sinDiff-dec q r 0≤q q≤r r≤1 n

------------------------------------------------------------------------
-- The alternating sums of the gaps
--
-- 差序列的交错和

-- The difference of the two sine partial sums is the alternating sum of
-- the gaps.
--
-- 两条正弦部分和之差即差序列的交错和。
sinDiff-altSum : (q r : ℚ) (m : ℕ)
  → altSum (sinAbs r) (suc m) - altSum (sinAbs q) (suc m)
  ≡ altSum (sinDiff r q) (suc m)
sinDiff-altSum q r m = altSum-diff (sinAbs r) (sinAbs q) (suc m)

-- The tail of the gap series has non-negative partial sums, its terms
-- being non-negative and decreasing.
--
-- 差级数尾部的部分和非负，因为它的各项非负且递减。
sinTail-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
                 (r≤1 : r ≤ 1ℚ) (m : ℕ)
               → 0ℚ ≤ altSum (λ i → sinDiff r q (suc i)) m
sinTail-nonNeg q r 0≤q q≤r r≤1 m =
  proj₁ (altSum-bounds (λ i → sinDiff r q (suc i))
    (λ n → sinTail-step q r 0≤q q≤r r≤1 n)
    (λ n → sinDiff-nonNeg q r 0≤q q≤r (suc n)) m)

-- Swapping the two bases negates the gap.
--
-- 两条底数互换，系数差取负。
sinDiff-flip : (q r : ℚ) (j : ℕ)
             → sinDiff q r j ≡ neg (sinDiff r q j)
sinDiff-flip q r j = sym (neg-sub (sinAbs r j) (sinAbs q j))

------------------------------------------------------------------------
-- The leading gap
--
-- 首项差

-- The first sine coefficient carries the cube of the base over six.
--
-- 一号正弦系数等于底数立方除以六。
sinOne-fact : (x : ℚ) → sinAbs x 1 * cosFact 3 ≡ powQ x 3
sinOne-fact x = term-pow-fact x 3

-- Clearing the leading gap by the common denominator factor.
--
-- 用公共分母因子消去首项差。
sinOne-gap : (q r : ℚ)
  → sinDiff r q 1 * cosFact 3 ≡ powQ r 3 - powQ q 3
sinOne-gap q r = begin
  (sinAbs r 1 - sinAbs q 1) * cosFact 3
    ≡⟨ mul-subʳ (cosFact 3) (sinAbs r 1) (sinAbs q 1) ⟩
  sinAbs r 1 * cosFact 3 - sinAbs q 1 * cosFact 3
    ≡⟨ cong₂ _-_ (sinOne-fact r) (sinOne-fact q) ⟩
  powQ r 3 - powQ q 3 ∎

-- The square of a base below one stays below one.
--
-- 小于一的底数，其平方仍小于一。
sq-le-one : (x : ℚ) (0≤x : 0ℚ ≤ x) (x≤1 : x ≤ 1ℚ)
          → powQ x 2 ≤ 1ℚ
sq-le-one x 0≤x x≤1 =
  begin≤ powQ x 2
    ≈⟨ powQ-step2 x 0 ⟩
    1ℚ * (x * x)
    ≈⟨ *-identityˡ (x * x) ⟩
    x * x
    ≤⟨ *-mono-≤-nonNeg {a = x} {a' = 1ℚ} {b = x} {b' = 1ℚ} 0≤x x≤1 0≤x x≤1 ⟩
    1ℚ * 1ℚ
    ≈⟨ *-identityˡ 1ℚ ⟩
    1ℚ
    ≤∎

-- The first power is the base itself.
--
-- 一次幂即底数本身。
powQ-one : (x : ℚ) → powQ x 1 ≡ x
powQ-one x = *-identityʳ x

-- The squared gap is bounded by twice the plain gap.
--
-- 平方间隙不超过两倍底线间隙。
sq-gap-two : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
           → powQ r 2 - powQ q 2 ≤ (r - q) + (r - q)
sq-gap-two q r 0≤q q≤r r≤1 =
  begin≤ powQ r 2 - powQ q 2
    ≈⟨ sym (pow-diff-split r q 1) ⟩
    powQ r 1 * (r - q) + q * (powQ r 1 - powQ q 1)
    ≈⟨ cong₂ _+_
         (cong₂ _*_ (powQ-one r) (refl {x = r - q}))
         (cong₂ _*_ (refl {x = q}) (cong₂ _-_ (powQ-one r) (powQ-one q))) ⟩
    r * (r - q) + q * (r - q)
    ≤⟨ +-mono-≤
         (≤-trans
           (*-mono-≤-nonNeg {a = r} {a' = 1ℚ} {b = r - q} {b' = r - q}
             (≤-trans 0≤q q≤r) r≤1 (sub-nonNeg q r q≤r) (≤-refl {r - q}))
           (≤-reflexive (*-identityˡ (r - q))))
         (≤-trans
           (*-mono-≤-nonNeg {a = q} {a' = 1ℚ} {b = r - q} {b' = r - q}
             0≤q (≤-trans q≤r r≤1) (sub-nonNeg q r q≤r) (≤-refl {r - q}))
           (≤-reflexive (*-identityˡ (r - q)))) ⟩
    (r - q) + (r - q)
    ≤∎

-- The cubed gap is bounded by three times the plain gap.
--
-- 立方间隙不超过三倍底线间隙。
cube-gap-three : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
               → powQ r 3 - powQ q 3 ≤ (r - q) + ((r - q) + (r - q))
cube-gap-three q r 0≤q q≤r r≤1 =
  begin≤ powQ r 3 - powQ q 3
    ≈⟨ sym (pow-diff-split r q 2) ⟩
    powQ r 2 * (r - q) + q * (powQ r 2 - powQ q 2)
    ≤⟨ +-mono-≤
         (≤-trans
           (*-mono-≤-nonNeg {a = powQ r 2} {a' = 1ℚ}
             {b = r - q} {b' = r - q}
             (powQ-nonNeg r (≤-trans 0≤q q≤r) 2) (sq-le-one r (≤-trans 0≤q q≤r) r≤1)
             (sub-nonNeg q r q≤r) (≤-refl {r - q}))
           (≤-reflexive (*-identityˡ (r - q))))
         (≤-trans
           (*-mono-≤-nonNeg {a = q} {a' = 1ℚ}
             {b = powQ r 2 - powQ q 2} {b' = powQ r 2 - powQ q 2}
             0≤q (≤-trans q≤r r≤1)
             (sub-nonNeg (powQ q 2) (powQ r 2)
               (powQ-base-mono q r 0≤q q≤r 2))
             (≤-refl {powQ r 2 - powQ q 2}))
           (≤-reflexive (*-identityˡ (powQ r 2 - powQ q 2))))
       ⟩
    (r - q) + (powQ r 2 - powQ q 2)
    ≤⟨ +-mono-≤ (≤-refl {r - q}) (sq-gap-two q r 0≤q q≤r r≤1) ⟩
    (r - q) + ((r - q) + (r - q))
    ≤∎

-- Three is at most the leading denominator factor.
--
-- 三不超过首项分母因子。
three-le-six : (2ℚ + 1ℚ) ≤ cosFact 3
three-le-six = embed-mono-≤ (NP.m≤m+n 3 3)

-- The zeroth sine gap is the plain gap of the bases.
--
-- 零号正弦系数差即底数之差。
sinDiff-zero : (q r : ℚ) → sinDiff r q 0 ≡ r - q
sinDiff-zero q r = cong₂ _-_ (sinAbs-zero≡q r) (sinAbs-zero≡q q)

-- Two copies of a rational equal the doubled factor times it.
--
-- 两份自身之和即二倍因子乘它。
double-mul : (d : ℚ) → d + d ≡ (1ℚ + 1ℚ) * d
double-mul d = sym (begin
  (1ℚ + 1ℚ) * d
    ≡⟨ *-distribʳ-+ d 1ℚ 1ℚ ⟩
  1ℚ * d + 1ℚ * d
    ≡⟨ cong₂ _+_ (*-identityˡ d) (*-identityˡ d) ⟩
  d + d ∎)

-- Three times a rational is the sum of three copies.
--
-- 三倍有理数即三份自身之和。
three-mul : (d : ℚ) → d + (d + d) ≡ (2ℚ + 1ℚ) * d
three-mul d = begin
  d + (d + d)
    ≡⟨ cong (d +_) (double-mul d) ⟩
  d + (1ℚ + 1ℚ) * d
    ≡⟨ cong₂ _+_ (sym (*-identityˡ d)) (cong (_* d) (sym 2ℚ≡1+1)) ⟩
  1ℚ * d + 2ℚ * d
    ≡⟨ sym (*-distribʳ-+ d 1ℚ 2ℚ) ⟩
  (1ℚ + 2ℚ) * d
    ≡⟨ cong (_* d) (+-comm 1ℚ 2ℚ) ⟩
  (2ℚ + 1ℚ) * d ∎

-- Two plus one is non-negative.
--
-- 二加一非负。
three-nonNeg : 0ℚ ≤ 2ℚ + 1ℚ
three-nonNeg =
  ≤-trans (≤-reflexive (sym (+-identityʳ 0ℚ)))
    (+-mono-≤ (0≤embed 2) (0≤embed 1))

-- The leading sine gap does not exceed the zeroth one.
--
-- 正弦首项差不超过零号差。
sinDiff-lead : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
             → sinDiff r q 1 ≤ sinDiff r q 0
sinDiff-lead q r 0≤q q≤r r≤1 =
  le-cancel-pos (sinDiff r q 1) (sinDiff r q 0) (cosFact 3)
    (positive⁻¹ (cosFact 3) {{cosFact-pos 3}})
    (subst (λ z → sinDiff r q 1 * cosFact 3 ≤ z * cosFact 3)
      (sym (sinDiff-zero q r))
      (begin≤ sinDiff r q 1 * cosFact 3
        ≈⟨ sinOne-gap q r ⟩
        powQ r 3 - powQ q 3
        ≤⟨ cube-gap-three q r 0≤q q≤r r≤1 ⟩
        (r - q) + ((r - q) + (r - q))
        ≈⟨ three-mul (r - q) ⟩
        (2ℚ + 1ℚ) * (r - q)
        ≤⟨ *-mono-≤-nonNeg {a = 2ℚ + 1ℚ} {a' = cosFact 3}
             {b = r - q} {b' = r - q}
             three-nonNeg three-le-six
             (sub-nonNeg q r q≤r) (≤-refl {r - q}) ⟩
        cosFact 3 * (r - q)
        ≈⟨ *-comm (cosFact 3) (r - q) ⟩
        (r - q) * cosFact 3
        ≤∎))

-- The gap decreases at every index from zero on.
--
-- 间隙自零号起逐指标递减。
sinStepAll : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
             (n : ℕ) → sinDiff r q (suc n) ≤ sinDiff r q n
sinStepAll q r 0≤q q≤r r≤1 zero = sinDiff-lead q r 0≤q q≤r r≤1
sinStepAll q r 0≤q q≤r r≤1 (suc n) = sinDiff-dec q r 0≤q q≤r r≤1 n

-- Every partial sum of the gap series is non-negative.
--
-- 间隙级数的每个部分和都非负。
sinAbs-altSum-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
                       (m : ℕ) → 0ℚ ≤ altSum (sinDiff r q) m
sinAbs-altSum-nonNeg q r 0≤q q≤r r≤1 m =
  proj₁ (altSum-bounds (sinDiff r q) (sinStepAll q r 0≤q q≤r r≤1)
    (sinDiff-nonNeg q r 0≤q q≤r) m)

-- Reversing the bases negates the partial sums of the gap series.
--
-- 互换底数使间隙级数的部分和取负。
sinAltSum-flip : (q r : ℚ) (m : ℕ)
               → altSum (sinDiff q r) m ≡ neg (altSum (sinDiff r q) m)
sinAltSum-flip q r m = altSum-neg (sinDiff r q) (sinDiff q r) (sinDiff-flip q r) m
