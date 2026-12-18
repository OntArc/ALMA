------------------------------------------------------------------------
-- The square root at zero and the total square root
--
-- 零处的平方根与全域平方根
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Sqrt.Zero where

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation using (¬_)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; negℝ)
open import Real.Interval.ArithLaws using (negℝ-0ℝ)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-zeroˡ)
open import Real.Interval.Mul.Order using (sq-nonNeg; ≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (≤ℝ-refl; ≤ℝ-resp-≈)
open import Real.Interval.OrderLaws using (<-neg)
open import Real.Interval.Sqrt.Core using (sqrtℝ; sqrt-nonNeg)
open import Real.Interval.Sqrt.Laws using (sqrt-square)

------------------------------------------------------------------------
-- The value at zero
--
-- 零处的取值

-- Zero is its own square root: the radical of a base that is exactly zero
-- is defined outright rather than through the strictly positive
-- construction, and it squares back to zero.
--
-- 零是自身的平方根：底数恰为零时平方根直接定义，而不经由严格正的构造，
-- 且其平方回到零。
sqrt0 : RealI
sqrt0 = 0ℝ

-- The square root of zero squares to zero.
--
-- 零的平方根平方为零。
sqrt0-square : sqrt0 *ℝ sqrt0 ≈ℝ 0ℝ
sqrt0-square = *ℝ-zeroˡ 0ℝ

-- The square root of zero is non negative.
--
-- 零的平方根非负。
sqrt0-nonNeg : 0ℝ ≤ℝ sqrt0
sqrt0-nonNeg = ≤ℝ-refl

------------------------------------------------------------------------
-- The total square root
--
-- 全域平方根

-- The square root on the non-negative line, with the sign of the base
-- carried as data: a strictly positive base goes through the supremum, a
-- base equal to zero returns zero. The two cases are data rather than a
-- test because the order of the reals is not decidable.
--
-- 非负半轴上的平方根，底数的符号作为数据传入：严格正的底数走上确界，
-- 等于零的底数返回零。两种情况作为数据而非被检定的条件，是因为实数序
-- 不可判定。
sqrt-signed : (y : RealI) → (0ℝ <ℝ y) ⊎ (y ≈ℝ 0ℝ) → RealI
sqrt-signed y (inj₁ 0<y) = sqrtℝ y 0<y
sqrt-signed y (inj₂ y≈0) = sqrt0

-- The total radical squares back to its base on both branches.
--
-- 全域根在两支上都平方回到其底数。
sqrt-signed-square :
  (y : RealI) (s : (0ℝ <ℝ y) ⊎ (y ≈ℝ 0ℝ)) →
  sqrt-signed y s *ℝ sqrt-signed y s ≈ℝ y
sqrt-signed-square y (inj₁ 0<y) = sqrt-square y 0<y
sqrt-signed-square y (inj₂ y≈0) =
  ≈ℝ-trans sqrt0-square (≈ℝ-sym y≈0)

-- The total radical is non-negative on both branches.
--
-- 全域根在两支上都非负。
sqrt-signed-nonNeg :
  (y : RealI) (s : (0ℝ <ℝ y) ⊎ (y ≈ℝ 0ℝ)) →
  0ℝ ≤ℝ sqrt-signed y s
sqrt-signed-nonNeg y (inj₁ 0<y) = sqrt-nonNeg y 0<y
sqrt-signed-nonNeg y (inj₂ y≈0) = sqrt0-nonNeg

------------------------------------------------------------------------
-- No total square root
--
-- 不存在全域平方根

-- A total radical whose square returns every real would make minus one a
-- square, which the non-negativity of squares forbids.
--
-- 平方后回到任意实数的全域根会使负一成为平方数，而平方非负禁止这一点。
no-total-sqrt :
  (f : RealI → RealI) → ¬ ((y : RealI) → y ≈ℝ f y *ℝ f y)
no-total-sqrt f sq =
  let
    y = negℝ 1ℝ
    y<0 : y <ℝ 0ℝ
    y<0 = ≈-<-respʳ negℝ-0ℝ (<-neg 0ℝ 1ℝ 0ℝ<ℝ1ℝ)
    0≤sq : 0ℝ ≤ℝ f y *ℝ f y
    0≤sq = sq-nonNeg (f y)
    0≤y : 0ℝ ≤ℝ y
    0≤y = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (sq y)) 0≤sq
  in 0≤y y<0
