------------------------------------------------------------------------
-- Sample, window and absolute bound of the shifted carrier
--
-- 平移载元的样本、窗口与绝对界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.GapMod where

open import Data.Nat using (ℕ)
import Data.Nat.Properties as NP
open import Data.Rational using (ℚ; 0ℚ; ∣_∣; _*_; _-_; -_; _<_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using
  (≤-trans; ≤-reflexive; +-mono-≤; 0≤p⇒∣p∣≡p)
open import Relation.Binary.PropositionalEquality using (sym; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (2ℚ; module CauchySeq)
open import Real.CauchyToInterval using (M)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (_+ℝ_)
open import Real.Interval.Rational using (mag)
open import Real.Interval.Trig.CosDiag using (cosDiaSeq)
open import Real.Interval.Trig.DiaPoint using (0≤centre-of-l; shift-abs-of-l)
open import Real.Interval.Trig.RepBound using (abs-centre≤two-mag)
open import Real.IntervalEquiv using (centre; l)

------------------------------------------------------------------------
-- The shifted sample
--
-- 平移样本

-- The shifted carrier reads its wide cosine at the sample of its shifted
-- centre, which the centre shift turns into the plain shifted rational.
--
-- 平移载元在其平移中心处的样本上读宽域余弦；中心的平移把该样本化成普通的
-- 有理平移。
shiftSample : (x : RealI) (h : ℚ) (n : ℕ) → ℚ
shiftSample x h n = centre x (M (cosDiaSeq (x +ℝ embedℚ h)) n) +ℚ h

------------------------------------------------------------------------
-- The shifted sample is non-negative
--
-- 平移样本非负

-- The zeroth lower endpoint carries its sign down to the sample, and the
-- shift is non-negative, so the sample is non-negative.
--
-- 第零层下端点把符号传到样本，平移量非负，故样本非负。
0≤shiftSample : (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ) (0≤h : 0ℚ ≤ℚ h)
  (n : ℕ) → 0ℚ ≤ℚ shiftSample x h n
0≤shiftSample x xl h 0≤h n =
  +-mono-≤ (0≤centre-of-l x xl (M (cosDiaSeq (x +ℝ embedℚ h)) n)) 0≤h

------------------------------------------------------------------------
-- The shifted sample stays inside the width-two window
--
-- 平移样本仍在宽度二窗口内

-- The sample of the shifted carrier is the plain shifted sample, whose
-- absolute value the centre bound of the shifted carrier caps at two.
--
-- 平移载元的样本就是普通平移样本，其绝对值被平移载元的中心界压到二以内。
shiftSample≤two-c : (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ) (0≤h : 0ℚ ≤ℚ h)
  (cb : (m : ℕ) → ∣ centre (x +ℝ embedℚ h) m ∣ ≤ℚ 2ℚ) (n : ℕ)
  → shiftSample x h n ≤ℚ 2ℚ
shiftSample≤two-c x xl h 0≤h cb n =
  ≤-trans
    (≤-reflexive
      (sym (shift-abs-of-l x h xl 0≤h (M (cosDiaSeq (x +ℝ embedℚ h)) n))))
    (cb (M (cosDiaSeq (x +ℝ embedℚ h)) n))

------------------------------------------------------------------------
-- The plain centre stays inside the width-two window
--
-- 普通中心仍在宽度二窗口内

-- The lower endpoint carries its sign to the sample, so the absolute
-- bound of the window turns into the plain one.
--
-- 下端点把符号传给样本，故窗口的绝对界化成普通界。
centre≤two : (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ) (n : ℕ)
  → centre x n ≤ℚ 2ℚ
centre≤two x xl xb n =
  ≤-trans
    (≤-reflexive (sym (0≤p⇒∣p∣≡p (0≤centre-of-l x xl n))))
    (abs-centre≤two-mag x n xb)
