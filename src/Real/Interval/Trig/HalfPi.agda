------------------------------------------------------------------------
-- Half pi lies between one and two
--
-- π/2 落在一与二之间
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.HalfPi where

open import Data.Integer using (+_)
open import Data.Nat using (ℕ; zero; suc; _∸_; z≤n; s≤s)
  renaming (_≤_ to _≤ℕ_; _+_ to _+ℕ_)
open import Data.Nat.Properties using (≤-trans; ≤-refl; +-mono-≤; m+[n∸m]≡n)
open import Data.Product using (_×_; _,_; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_; _-_; _/_)
open import Data.Rational.Properties as RP using (_<?_; _≤?_; *-identityˡ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; cong; subst; module ≡-Reasoning)
open ≡-Reasoning
open import Relation.Nullary.Decidable using (from-yes)

open import Base.RationalRing using (neg-involutive; 0≤1)
open import Real using (2ℚ)
open import Real.CauchyToInterval using (M; M-mono)
open import Real.Interval using (embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ)
open import Real.Interval.Atan.Core using
  (altSum; altSum-bounds; shift; atanTerm; atanTerm-dec; atanTerm-nonNeg; sign)
open import Real.Interval.Atan.Total using (one<half-pi)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.Embed using (embedℚ-*)
open import Real.Interval.Equiv using (≈ℝ-sym)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-comm)
open import Real.Interval.Mul.Order using (*ℝ-≤-mono; <-*mono)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLe using (≤ℝ-resp-≈; ≤ℝ-<trans; <⇒≤ℝ)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Pi.Core using
  (atan1; atanPartial; sample; half-pi; pi; pi≈two-half-pi; four≈two-two)
open import Real.Interval.Reasoning.Order using
  (beginℝ<_; _≈ℝ⟨_⟩<_; _<ℝ⟨_⟩≈[_])
open import Real.Interval.Trig.Upper using (limit≤bound)

------------------------------------------------------------------------
-- Size bounds for the sampling index
--
-- 采样指标的大小界

-- Two is at most the level at zero, a numeral computation.
--
-- 二不超过零处的层级，一个数值计算。
two≤five : 2 ≤ℕ 5
two≤five = s≤s (s≤s z≤n)

-- The level at zero is at most every later level.
--
-- 零处的层级不超过其后每个层级。
M0≤M : (n : ℕ) → M sample 0 ≤ℕ M sample n
M0≤M zero = ≤-refl
M0≤M (suc n) = ≤-trans (M0≤M n) (M-mono sample n)

-- Two is at most the sampling index.
--
-- 二不超过采样指标。
two≤M : (n : ℕ) → 2 ≤ℕ M sample n
two≤M n = ≤-trans two≤five (M0≤M n)

------------------------------------------------------------------------
-- Partial sums from the second index on
--
-- 从第二下标起的部分和

-- The shifted series starting at the second term.
--
-- 从第二项起的平移级数。
atanShift : ℕ → ℚ
atanShift j = atanTerm 1ℚ (2 +ℕ j)

-- The shifted series is decreasing.
--
-- 平移级数递减。
atanShift-dec : (j : ℕ) → atanShift (suc j) ≤ atanShift j
atanShift-dec j = atanTerm-dec 1ℚ 0≤1 (RP.≤-refl {1ℚ}) (2 +ℕ j)

-- The shifted series is non-negative.
--
-- 平移级数非负。
atanShift-nonNeg : (j : ℕ) → 0ℚ ≤ atanShift j
atanShift-nonNeg j = atanTerm-nonNeg 1ℚ 0≤1 (2 +ℕ j)

-- The shifted partial sums are below the first shifted term.
--
-- 平移部分和低于第一个平移项。
atanShift≤term2 : (d : ℕ) → altSum atanShift d ≤ atanTerm 1ℚ 2
atanShift≤term2 d =
  proj₂ (altSum-bounds atanShift atanShift-dec atanShift-nonNeg d)

-- The first two terms leave a margin below thirteen fifteenths.
--
-- 前两项在十三分之十五之下留下余量。
atan-two-bound : atanPartial 2 + atanTerm 1ℚ 2 ≤ (+ 13 / 15)
atan-two-bound = from-yes ((atanPartial 2 + atanTerm 1ℚ 2) ≤? (+ 13 / 15))

------------------------------------------------------------------------
-- The bound for the partial sums
--
-- 部分和的界

-- Splitting off the first two terms turns the partial sum into the first
-- two terms plus a shifted alternating sum.
--
-- 剥掉前两项后，部分和化为前两项加一个平移交错和。
atan-shift-two : (d : ℕ)
  → atanPartial (suc (suc d)) ≡ atanPartial 2 + altSum atanShift d
atan-shift-two d =
  begin
    atanPartial (suc (suc d))
  ≡⟨ shift (atanTerm 1ℚ) 2 d ⟩
    atanPartial 2 + sign 2 * altSum atanShift d
  ≡⟨ cong (λ s → atanPartial 2 + s * altSum atanShift d) (neg-involutive 1ℚ) ⟩
    atanPartial 2 + 1ℚ * altSum atanShift d
  ≡⟨ cong (λ z → atanPartial 2 + z) (*-identityˡ (altSum atanShift d)) ⟩
    atanPartial 2 + altSum atanShift d
  ∎

-- From the second index on the partial sums stay below thirteen
-- fifteenths.
--
-- 从第二下标起，部分和保持在十三分之十五之下。
atanPartial-suc2 : (d : ℕ) → atanPartial (suc (suc d)) ≤ (+ 13 / 15)
atanPartial-suc2 d =
  subst (λ z → z ≤ (+ 13 / 15)) (sym (atan-shift-two d))
    (RP.≤-trans (RP.+-mono-≤ (RP.≤-refl {atanPartial 2}) (atanShift≤term2 d)) atan-two-bound)

-- Every sampled partial sum stays below thirteen fifteenths.
--
-- 每个采样部分和都保持在十三分之十五之下。
atan-sampled-bound : (n : ℕ) → atanPartial (M sample n) ≤ (+ 13 / 15)
atan-sampled-bound n =
  subst (λ z → atanPartial z ≤ (+ 13 / 15))
    (m+[n∸m]≡n {2} {M sample n} (two≤M n))
    (atanPartial-suc2 (M sample n ∸ 2))

------------------------------------------------------------------------
-- The arctangent of one is below thirteen fifteenths
--
-- 一的反正切低于十三分之十五

-- The limit of the sampled partial sums is bounded by thirteen fifteenths.
--
-- 采样部分和的极限被十三分之十五界定。
atan1≤13/15 : atan1 ≤ℝ embedℚ (+ 13 / 15)
atan1≤13/15 = limit≤bound sample (+ 13 / 15) atan-sampled-bound

------------------------------------------------------------------------
-- Half pi is below two
--
-- π/2 低于二

-- Two is non-negative as a real.
--
-- 二作为实数非负。
0≤two : 0ℝ ≤ℝ embedℚ 2ℚ
0≤two = <⇒≤ℝ (0<embedℚ 2ℚ (from-yes (0ℚ <? 2ℚ)))

-- Two is positive as a real, the same estimate read as a strict bound.
--
-- 二作为实数为正，即同一估计读作严格界。
0<two : 0ℝ <ℝ embedℚ 2ℚ
0<two = 0<embedℚ 2ℚ (from-yes (0ℚ <? 2ℚ))

-- Half pi is at most twice thirteen fifteenths.
--
-- π/2 不超过十三分之十五的二倍。
half-pi≤26/15 : half-pi ≤ℝ embedℚ ((+ 13 / 15) * 2ℚ)
half-pi≤26/15 =
  ≤ℝ-resp-≈ (*ℝ-comm atan1 (embedℚ 2ℚ))
    (≈ℝ-sym (embedℚ-* (+ 13 / 15) 2ℚ))
    (*ℝ-≤-mono atan1 (embedℚ (+ 13 / 15)) (embedℚ 2ℚ) atan1≤13/15 0≤two)

-- Thirteen fifteenths times two is below two.
--
-- 十三分之十五乘二低于二。
26/15<two : ((+ 13 / 15) * 2ℚ) < 2ℚ
26/15<two = from-yes (((+ 13 / 15) * 2ℚ) <? 2ℚ)

-- Half pi is below two.
--
-- π/2 低于二。
half-pi<two : half-pi <ℝ embedℚ 2ℚ
half-pi<two = ≤ℝ-<trans half-pi≤26/15 (embedℚ-mono ((+ 13 / 15) * 2ℚ) 2ℚ 26/15<two)

-- Half pi lies strictly between one and two.
--
-- π/2 严格位于一与二之间。
half-pi-bracket : (1ℝ <ℝ half-pi) × (half-pi <ℝ embedℚ 2ℚ)
half-pi-bracket = one<half-pi , half-pi<two

------------------------------------------------------------------------
-- Pi is below four
--
-- π 低于四

-- Twice pi/2 is below twice two, and pi is twice pi/2, so pi is below the
-- product of two with itself, which is four.
--
-- 二倍的 π/2 低于二乘二，而 π 是二倍的 π/2，故 π 低于二与自身之积，即四。
π<4 : pi <ℝ embedℚ (+ 4 / 1)
π<4 =
  beginℝ<
    pi
  ≈ℝ⟨ pi≈two-half-pi ⟩<
    embedℚ 2ℚ *ℝ half-pi
  ≈ℝ⟨ ≈ℝ-sym (*ℝ-comm half-pi (embedℚ 2ℚ)) ⟩<
    half-pi *ℝ embedℚ 2ℚ
  <ℝ⟨ <-*mono half-pi (embedℚ 2ℚ) (embedℚ 2ℚ) half-pi<two 0<two ⟩≈[
    ≈ℝ-sym four≈two-two ]
