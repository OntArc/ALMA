------------------------------------------------------------------------
-- The rational gap at the lower endpoint of the fine window
--
-- 细窗下端点的有理间隙
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.AtanGap where

open import Data.Integer using (+_)
open import Data.Rational using (ℚ; _<_; _*_; _/_)
open import Data.Rational.Properties using (_<?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary.Decidable using (from-yes)

open import Real.Interval using (embedℚ)
open import Real.Interval.Atan.Total using (two-embed-pos)
open import Real.Interval.Embed using (embedℚ-*)
open import Real.Interval.Equiv using (≈ℝ-sym)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-comm)
open import Real.Interval.Mul.Order using (<-*mono; ≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLaws using (≈-<-resp)
open import Real.Interval.Pi.Core using (atan1; half-pi)

------------------------------------------------------------------------
-- The lower endpoint halved
--
-- 下端点的一半

-- Half of the lower endpoint of the fine window, the value that the
-- arctangent would have to exceed.
--
-- 细窗下端点的一半，即反正切必须超过的值。
q-lo2-half : ℚ
q-lo2-half = (+ 15707963 / 20000000)

------------------------------------------------------------------------
-- It lies strictly between the current lower bound and the upper bound
--
-- 它严格位于现有下界与上界之间

-- The current lower bound three quarters is strictly below the halved
-- endpoint.
--
-- 现有下界四分之三严格低于该半端点。
three-quarters<q-lo2-half : (+ 3 / 4) < q-lo2-half
three-quarters<q-lo2-half = from-yes (_<?_ (+ 3 / 4) q-lo2-half)

-- The halved endpoint is strictly below the known upper bound thirteen
-- fifteenths, so the target sits inside the existing arctangent bracket.
--
-- 该半端点严格低于已知上界十三分之十五，故目标落在现有反正切夹逼之内。
q-lo2-half<13/15 : q-lo2-half < (+ 13 / 15)
q-lo2-half<13/15 = from-yes (_<?_ q-lo2-half (+ 13 / 15))

------------------------------------------------------------------------
-- The reduction to the halved endpoint
--
-- 化到半端点

-- Doubling the halved endpoint returns the lower endpoint of the fine
-- window.
--
-- 半端点加倍回到细窗下端点。
q-lo2-half-times-two :
  q-lo2-half * (+ 2 / 1) ≡ (+ 15707963 / 10000000)
q-lo2-half-times-two = refl

-- A strict bound at the halved endpoint doubles to the lower endpoint
-- of the fine window against half pi.
--
-- 半端点处的严格界加倍后给出细窗下端点对 π/2 的严格界。
q-lo2<half-pi-of :
  embedℚ q-lo2-half <ℝ atan1 →
  embedℚ (+ 15707963 / 10000000) <ℝ half-pi
q-lo2<half-pi-of h =
  ≈-<-respʳ (*ℝ-comm atan1 (embedℚ (+ 2 / 1)))
    (subst (λ q → embedℚ q <ℝ atan1 *ℝ embedℚ (+ 2 / 1))
      q-lo2-half-times-two
      (≈-<-resp (≈ℝ-sym (embedℚ-* q-lo2-half (+ 2 / 1)))
        (<-*mono (embedℚ q-lo2-half) atan1 (embedℚ (+ 2 / 1))
          h two-embed-pos)))
