------------------------------------------------------------------------
-- The logarithm inverts the exponential
--
-- 对数在指数一侧的往返
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.LogInverse where

open import Data.Rational using (ℚ; 0ℚ; _<_)
open import Data.Rational.Properties using (<⇒≤)

open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.Full using (expq-total; expq-total-nonNeg)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using
  (expℝ-mono; expℝ-strict-mono; expℝ-pos; expℝ-ge-one)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg; expℝ-at-rat)
open import Real.Interval.Elementary.LogAdjunction using
  (log-total-le-expq; rat-le-log-of-expq-lt)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-nonNeg)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using
  (<⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-antisym; ≤ℝ-<trans; ≤-of-rat-above; ≤-of-rat-below-pos)
open import Real.Interval.OrderLaws using (≈-<-resp)
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect)

------------------------------------------------------------------------
-- The logarithm of the exponential
--
-- 指数之上的对数

-- The logarithm of `exp t` stays below `t`. Every rational above `t`
-- dominates the exponential by monotonicity, and the adjunction then puts
-- the logarithm under that rational as well.
--
-- `exp t` 之上的对数不超过 `t`。每个在 `t` 之上的有理数经单调性支配该指数，
-- 伴随关系随即把对数也压到该有理数之下。
log-exp-le :
  (t : RealI) (0≤t : 0ℝ ≤ℝ t) →
  logℝ-total (expℝ t 0≤t) (expℝ-pos t 0≤t) ≤ℝ t
log-exp-le t 0≤t =
  let
    E = expℝ t 0≤t
    0<E = expℝ-pos t 0≤t
  in
  ≤-of-rat-above (logℝ-total E 0<E) t
    (λ q t<eq →
      let
        0<eq = ≤ℝ-<trans {x = 0ℝ} {y = t} {z = embedℚ q} 0≤t t<eq
        0<q = embedℚ-reflect 0ℚ q 0<eq
        0≤q = <⇒≤ 0<q
        0≤eq = embed-nonNeg q 0≤q
        mono = expℝ-mono t (embedℚ q) 0≤t 0≤eq (<⇒≤ℝ t<eq)
        s1 = ≤ℝ-resp-≈ ≈ℝ-refl (expℝ-at-rat q 0≤q) mono
        s2 = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (expq-total-nonNeg q 0≤q)) s1
      in
      log-total-le-expq E 0<E q s2)

-- The logarithm of `exp t` stays above `t`. Every non-negative rational
-- below `t` is dominated by the exponential by strict monotonicity, and
-- the adjunction then puts that rational under the logarithm.
--
-- `exp t` 之上的对数不低于 `t`。每个在 `t` 之下的非负有理数经严格单调性被
-- 该指数支配，伴随关系随即把该有理数放到对数之下。
log-exp-ge :
  (t : RealI) (0≤t : 0ℝ ≤ℝ t) →
  t ≤ℝ logℝ-total (expℝ t 0≤t) (expℝ-pos t 0≤t)
log-exp-ge t 0≤t =
  let
    E = expℝ t 0≤t
    0<E = expℝ-pos t 0≤t
    logE = logℝ-total E 0<E
    0≤logE = log-total-nonNeg E 0<E (expℝ-ge-one t 0≤t)
  in
  ≤-of-rat-below-pos logE t 0≤logE
    (λ q 0≤q eq<t →
      let
        0≤eq = embed-nonNeg q 0≤q
        mono = expℝ-strict-mono (embedℚ q) t 0≤eq 0≤t eq<t
        shift = ≈ℝ-trans (expq-total-nonNeg q 0≤q)
                  (≈ℝ-sym (expℝ-at-rat q 0≤q))
        step = ≈-<-resp (≈ℝ-sym shift) mono
      in
      rat-le-log-of-expq-lt E 0<E q step)

-- The logarithm of the exponential is the argument itself, for any
-- non-negative argument.
--
-- 指数之上的对数就是自变量本身，对任何非负自变量成立。
log-exp-roundtrip :
  (t : RealI) (0≤t : 0ℝ ≤ℝ t) →
  logℝ-total (expℝ t 0≤t) (expℝ-pos t 0≤t) ≈ℝ t
log-exp-roundtrip t 0≤t = ≤ℝ-antisym (log-exp-le t 0≤t) (log-exp-ge t 0≤t)
