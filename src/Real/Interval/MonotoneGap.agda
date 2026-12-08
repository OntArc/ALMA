------------------------------------------------------------------------
-- Convergence does not pin the limit as a real
--
-- 收敛不以实数的等同确定极限
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.MonotoneGap where

open import Data.Nat using (ℕ; suc)
open import Data.Product using (proj₁; proj₂)
open import Relation.Nullary using (¬_)

open import Real using (ε; 0<ε)
open import Real.Interval using (RealI)
open import Real.Interval.Complete using (_⟶_)
open import Real.Interval.Countermodel using (shifted)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (≤ℝ-refl)
open import Real.Interval.Separation using (rep-invariance-fails)

------------------------------------------------------------------------
-- A constant sequence at a shifted representative
--
-- 取偏移代表的常序列

-- The sequence repeats the representative that sits one full tolerance
-- away from the real at layer zero.
--
-- 该序列重复在第 0 层上偏离该实数整整一个容差的代表。
seq : RealI → ℕ → RealI
seq L _ = shifted L (ε 0) (0<ε 0)

-- The sequence is monotone.
--
-- 该序列单调。
seq-mono : (L : RealI) → ∀ n → seq L n ≤ℝ seq L (suc n)
seq-mono _ _ = ≤ℝ-refl

-- The sequence is bounded by its own value, so it lies inside the
-- hypothesis class of monotone convergence.
--
-- 该序列以自身的值为界，故落在单调收敛的假设类之内。
seq-bounded : (L : RealI) → ∀ n → seq L n ≤ℝ seq L 0
seq-bounded _ _ = ≤ℝ-refl

------------------------------------------------------------------------
-- Convergence is not stable under equivalent limits
--
-- 收敛在等价极限下并不稳定

-- A sequence in that class converges to one representative of a real and
-- fails to converge to the real it represents, so no law replaces the
-- limit by an equivalent real, and the limit is not determined by the
-- sequence alone.
--
-- 该类中的一个序列收敛到某实数的一个代表，却不收敛到它所代表的那个
-- 实数，故没有定律能把极限换成等价实数，极限不由序列单独确定。
convergence-not-resp-≈ :
  (L : RealI) →
  ¬ ((f : ℕ → RealI) (x y : RealI) → x ≈ℝ y → f ⟶ x → f ⟶ y)
convergence-not-resp-≈ L resp =
  proj₂ (proj₂ (rep-invariance-fails L))
    (resp (seq L) (seq L 0) L
      (proj₁ (proj₂ (rep-invariance-fails L)))
      (proj₁ (rep-invariance-fails L)))
