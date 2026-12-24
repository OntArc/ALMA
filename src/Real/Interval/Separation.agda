------------------------------------------------------------------------
-- Layer-wise convergence depends on the chosen representative
--
-- 逐层收敛依赖于所选代表
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Separation where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≥_)
open import Data.Nat.Properties as NatP using ()
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational using (0ℚ; _+_; _-_; _<_; ∣_∣)
open import Data.Rational.Base using (_÷_)
open import Data.Rational.Properties using
  (≤-refl; <⇒≤; <-irrefl; 0≤p⇒∣p∣≡p; +-inverseʳ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)

open import Real using (ε; 0<ε; embed)
open import Real.IntervalEquiv using (centre; node)
open import Real.Interval using (module RealI)
open import Real.Interval.Complete using (LevelwiseConvergence)
open import Real.Interval.Countermodel using
  (shifted; shifted-centre0; shifted-tail)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.LimitLaws using (levelwise-const)
open import Real.Interval.Mul using (cancel-z)
open import Real.Interval.RegTendsto using (RegTendsto; RegTendsto-≈)
open import Real.Interval.RegLimitLaws using (RegTendsto-const)

-- The layer-0 tolerance is positive.
--
-- 第 0 层容差为正。
0<ε0 : 0ℚ < ε 0
0<ε0 = 0<ε 0

-- From layer 1 on the shifted real has the same nodes as the original.
--
-- 从第 1 层起，偏移实数与原实数具有相同的节点。
node-suc-shift : ∀ L d (0<d : 0ℚ < d) k →
  node (shifted L d 0<d) (suc k) ≡ node L (suc k)
node-suc-shift L d 0<d zero    = shifted-tail L d 0<d
node-suc-shift L d 0<d (suc k) = cong RealI.next (node-suc-shift L d 0<d k)

-- From layer 1 on the shifted real has the same centres as the original.
--
-- 从第 1 层起，偏移实数与原实数具有相同的中心。
centre-suc-shift : ∀ L d (0<d : 0ℚ < d) k →
  centre (shifted L d 0<d) (suc k) ≡ centre L (suc k)
centre-suc-shift L d 0<d k =
  cong (λ r → (RealI.l r + RealI.u r) ÷ embed 2) (node-suc-shift L d 0<d k)

-- At every positive layer the centre error vanishes.
--
-- 在每一个正层上，中心误差为零。
centre-agree : ∀ L d (0<d : 0ℚ < d) n → 1 ≤ n →
  centre (shifted L d 0<d) n ≡ centre L n
centre-agree L d 0<d zero    ()
centre-agree L d 0<d (suc k) _ = centre-suc-shift L d 0<d k

-- A real is equivalent to any of its shifts.
--
-- 实数与其任意偏移等价。
shifted-≈ : ∀ L d (0<d : 0ℚ < d) → shifted L d 0<d ≈ℝ L
shifted-≈ L d 0<d k = 1 , λ n 1≤n →
  subst (λ z → z < ε k)
    (sym (trans
      (cong ∣_∣ (trans
        (cong (λ z → z - centre L n) (centre-agree L d 0<d n 1≤n))
        (+-inverseʳ (centre L n))))
      (0≤p⇒∣p∣≡p (≤-refl {0ℚ}))))
    (0<ε k)

-- At layer 0 the shift of one full tolerance cancels the centre of the
-- original exactly.
--
-- 在第 0 层，整整一个容差的偏移恰好抵消原实数的中心。
layer0-diff : ∀ L →
  centre (shifted L (ε 0) 0<ε0) 0 - centre L 0 ≡ ε 0
layer0-diff L =
  trans (cong (λ z → z - centre L 0) (shifted-centre0 L (ε 0) 0<ε0))
        (cancel-z (centre L 0) (ε 0))

-- The layer-0 centre error of that shift is the full tolerance.
--
-- 该偏移在第 0 层的中心误差就是整个容差。
layer0-abs : ∀ L →
  ∣ centre (shifted L (ε 0) 0<ε0) 0 - centre L 0 ∣ ≡ ε 0
layer0-abs L =
  trans (cong ∣_∣ (layer0-diff L)) (0≤p⇒∣p∣≡p (<⇒≤ 0<ε0))

-- A shift of exactly the layer-0 tolerance is not small enough.
--
-- 取第 0 层容差作为偏移量并不够小。
at-zero-fails : ∀ L (N : ℕ)
  (h : ∀ n → n ≥ N →
    ∣ centre (shifted L (ε 0) 0<ε0) 0 - centre L 0 ∣ < ε 0) → ⊥
at-zero-fails L N h =
  <-irrefl refl (subst (λ z → z < ε 0) (layer0-abs L) (h N (NatP.≤-refl {N})))

-- The constant sequence of the shifted real does not converge to the
-- original real.
--
-- 偏移实数的常序列不收敛到原实数。
not-converges : ∀ L →
  ¬ (LevelwiseConvergence (λ _ → shifted L (ε 0) 0<ε0) L)
not-converges L conv = at-zero-fails L (proj₁ (conv 0)) (proj₂ (conv 0))

-- The same sequence converges to its own value but not to an equivalent
-- real, so convergence is not invariant under the representative of the
-- limit.
--
-- 同一序列收敛到自身，却不收敛到等价实数，因此收敛性在极限的代表
-- 之下并不不变。
rep-invariance-fails : ∀ L →
  LevelwiseConvergence (λ _ → shifted L (ε 0) 0<ε0) (shifted L (ε 0) 0<ε0)
  × (shifted L (ε 0) 0<ε0 ≈ℝ L)
  × ¬ (LevelwiseConvergence (λ _ → shifted L (ε 0) 0<ε0) L)
rep-invariance-fails L =
  levelwise-const (shifted L (ε 0) 0<ε0)
  , shifted-≈ L (ε 0) 0<ε0
  , not-converges L

------------------------------------------------------------------------
-- The same family under the regular notion
--
-- 同一族在正则概念下

-- Under the regular notion the shifted family does converge to the
-- original limit, for every positive shift: the equivalence of the two
-- limits carries the constant law across, so the layer-zero offset that
-- refutes the per-layer relation is absorbed.
--
-- 在正则概念下，偏移族对每个正偏移都收敛到原极限：两个极限的等价把
-- 常序列律搬了过来，于是否证逐层关系的第 0 层偏移被吸收。
shifted-reg-converges : ∀ L d (0<d : 0ℚ < d) →
  RegTendsto (λ _ → shifted L d 0<d) L
shifted-reg-converges L d 0<d =
  RegTendsto-≈ (shifted-≈ L d 0<d) (RegTendsto-const (shifted L d 0<d))

------------------------------------------------------------------------
-- The replacement, stated as one type
--
-- 替换本身，写成一个类型

-- For every real, the shift by one full tolerance fails the per-layer
-- relation while the regular notion accepts it, so both halves of the
-- argument sit side by side in one statement.
--
-- 对每个实数，偏移整整一个容差在逐层关系下失败，在正则概念下成立，
-- 于是论证的两半并置在一条陈述里。
reg-restores-invariance : ∀ L →
  RegTendsto (λ _ → shifted L (ε 0) 0<ε0) L
  × (LevelwiseConvergence (λ _ → shifted L (ε 0) 0<ε0) L → ⊥)
reg-restores-invariance L =
  shifted-reg-converges L (ε 0) 0<ε0 , not-converges L
