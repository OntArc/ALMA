------------------------------------------------------------------------
-- Where a zero of the wide cosine may sit
--
-- 宽域余弦的零点可以落在何处
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosZeroRange where

open import Data.Product.Base using (_×_; _,_; uncurry)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _<_)
open import Data.Rational.Properties as RP using (≤-trans; ≰⇒>)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation using (¬_)

open import Real using (2ℚ)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.Order using (<-irrefl; _<ℝ_)
open import Real.Interval.OrderLe using (<-≤ℝ-trans; ≤ℝ-<trans)
open import Real.Interval.OrderLaws using (≈-<-resp)
open import Real.Interval.Trig.Order using (cosqW)
open import Real.Interval.Trig.TanWide using (cosqW-irr)
open import Real.Interval.Trig.WideMono using (cosqW-antitone)
open import Real.Interval.Trig.ZeroBound using
  (q-lo2; q-lo2≤2; q-hi2; q-hi2≤2; 0≤q-hi2; cosqW-hi2-neg; cosW-pos-below)

------------------------------------------------------------------------
-- The sign above the upper endpoint
--
-- 上端点之上的符号

-- Above the upper endpoint the wide cosine is negative, because it is
-- antitone and already negative at the endpoint.
--
-- 上端点之上宽域余弦为负，因为它在端点处已为负且单调不增。
cosqW-neg-above : (q : ℚ) (0≤q : 0ℚ ≤ q) (hi2≤q : q-hi2 ≤ q) (q≤2 : q ≤ 2ℚ)
  → cosqW q 0≤q q≤2 <ℝ 0ℝ
cosqW-neg-above q 0≤q hi2≤q q≤2 =
  ≤ℝ-<trans
    (cosqW-antitone q-hi2 q 0≤q-hi2 0≤q hi2≤q q≤2)
    (≈-<-resp
      (cosqW-irr q-hi2 0≤q-hi2 0≤q-hi2 q-hi2≤2 (≤-trans hi2≤q q≤2))
      cosqW-hi2-neg)

------------------------------------------------------------------------
-- The wide cosine does not vanish outside the fine bracket
--
-- 宽域余弦在细带之外不为零

-- Below the lower endpoint the value is positive, so it is not zero.
--
-- 下端点之下取值为正，故不为零。
cosqW-no-zero-below : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤lo2 : q ≤ q-lo2)
  → ¬_ (cosqW q 0≤q (≤-trans q≤lo2 q-lo2≤2) ≈ℝ 0ℝ)
cosqW-no-zero-below q 0≤q q≤lo2 c≈0 =
  <-irrefl 0ℝ (≈-<-respʳ c≈0 (cosW-pos-below q 0≤q q≤lo2))

-- Above the upper endpoint the value is negative, so it is not zero either.
--
-- 上端点之上取值为负，故同样不为零。
cosqW-no-zero-above : (q : ℚ) (0≤q : 0ℚ ≤ q) (hi2≤q : q-hi2 ≤ q) (q≤2 : q ≤ 2ℚ)
  → ¬_ (cosqW q 0≤q q≤2 ≈ℝ 0ℝ)
cosqW-no-zero-above q 0≤q hi2≤q q≤2 c≈0 =
  <-irrefl (cosqW q 0≤q q≤2)
    (≈-<-respʳ (≈ℝ-sym c≈0) (cosqW-neg-above q 0≤q hi2≤q q≤2))

------------------------------------------------------------------------
-- The location of a zero
--
-- 零点的位置

-- A zero of the wide cosine lies strictly inside the fine bracket: below
-- the lower endpoint the value is positive and above the upper one it is
-- negative.
--
-- 宽域余弦的零点严格落在细带内部：下端点之下取值为正，上端点之上取值为负。
cosqW-zero-locus : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → cosqW q 0≤q q≤2 ≈ℝ 0ℝ
  → (q-lo2 < q) × (q < q-hi2)
cosqW-zero-locus q 0≤q q≤2 c≈0 =
  ≰⇒> (λ q≤lo2 →
    cosqW-no-zero-below q 0≤q q≤lo2
      (≈ℝ-trans
        (≈ℝ-sym
          (cosqW-irr q 0≤q 0≤q q≤2 (≤-trans q≤lo2 q-lo2≤2)))
        c≈0))
  , ≰⇒> (λ hi2≤q →
    cosqW-no-zero-above q 0≤q hi2≤q q≤2 c≈0)

------------------------------------------------------------------------
-- The bracket is not degenerate at a zero
--
-- 零点处的细带不退化为空

-- A zero forces the two endpoints to be strictly ordered, so the window it
-- is confined to is non-empty.
--
-- 零点迫使两个端点严格有序，故它所处的窗口非空。
cosqW-window-bite : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → cosqW q 0≤q q≤2 ≈ℝ 0ℝ
  → q-lo2 < q-hi2
cosqW-window-bite q 0≤q q≤2 c≈0 =
  uncurry RP.<-trans (cosqW-zero-locus q 0≤q q≤2 c≈0)

------------------------------------------------------------------------
-- No zero lies outside the bracket, in either direction
--
-- 细带两侧都不含零点

-- The two one-sided exclusions packaged over the disjunction of the two
-- placement cases; the domain witness is transported by proof irrelevance.
--
-- 把两个单向排除打包到「两种位置情形」的析取上；域见证由证明无关性搬运。
cosqW-no-zero-outside :
  (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → (q ≤ q-lo2) ⊎ (q-hi2 ≤ q)
  → ¬_ (cosqW q 0≤q q≤2 ≈ℝ 0ℝ)
cosqW-no-zero-outside q 0≤q q≤2 (inj₁ q≤lo2) c≈0 =
  cosqW-no-zero-below q 0≤q q≤lo2
    (≈ℝ-trans
      (cosqW-irr q 0≤q 0≤q (≤-trans q≤lo2 q-lo2≤2) q≤2)
      c≈0)
cosqW-no-zero-outside q 0≤q q≤2 (inj₂ hi2≤q) =
  cosqW-no-zero-above q 0≤q hi2≤q q≤2
