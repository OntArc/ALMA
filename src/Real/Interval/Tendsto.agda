------------------------------------------------------------------------
-- Neighbourhood form of pointwise convergence
--
-- 点收敛的邻域形态
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Tendsto where

open import Data.Nat using (ℕ; _≥_)
open import Data.Product using (Σ; _×_; _,_; map; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _<_)

open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl)
open import Real.Interval.Mul.Order using (≈-neg; ≈-<-respʳ; +ℝ-cong)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLaws using (≈-<-resp)

-- Convergence is stated by two strict neighbourhood bounds instead of a
-- distance, so no absolute value is needed. This is the public notion of
-- convergence, stated on points; `Real.Interval.Complete.LevelwiseConvergence` stays as the
-- legacy layer-wise relation behind `LimitLaws` and `Countermodel`, whose
-- conclusions are the representative-free ones. `RegTendsto` and this
-- notion are equivalent: `Real.Interval.TendstoReg` carries the regular
-- form to points, and `Real.Interval.RegTendstoFromTendsto` carries
-- points back to the regular form. Each keeps its own consumers, so
-- neither replaces the other. This notion does not imply `LevelwiseConvergence`: the
-- widened representative of zero converges here but fails the layer
-- relation at layer zero, a counterexample in `Real.Interval.TendstoGap`.
--
-- 收敛用两条严格邻域界陈述，不使用距离，因而无需绝对值。这是公开的收敛
-- 概念，陈述在点上；`Real.Interval.Complete.LevelwiseConvergence` 保留为遗留的逐层关系，
-- 支撑 `LimitLaws` 与 `Countermodel`，其结论都是与代表无关的那些。
-- `RegTendsto` 与本概念等价：`Real.Interval.TendstoReg` 把正则形式搬到
-- 点上，`Real.Interval.RegTendstoFromTendsto` 把点搬回正则形式。两者各有
-- 自己的消费者，互不替代。本概念不蕴涵 `LevelwiseConvergence`：零的加宽代表在这里收敛，
-- 却在第零层上不满足逐层关系，反例见 `Real.Interval.TendstoGap`。
Tendsto : (ℕ → RealI) → RealI → Set
Tendsto f L = ∀ (e : ℚ) → 0ℚ < e →
  Σ ℕ (λ N → ∀ n → n ≥ N →
    (L -ℝ embedℚ e <ℝ f n) × (f n <ℝ L +ℝ embedℚ e))

-- Differences of equivalent pairs are equivalent.
--
-- 等价对的差仍然等价。
sub-cong : (x x' y y' : RealI) → x ≈ℝ x' → y ≈ℝ y' → (x -ℝ y) ≈ℝ (x' -ℝ y')
sub-cong x x' y y' x≈x' y≈y' = +ℝ-cong x≈x' (≈-neg y≈y')

-- The neighbourhood form does not depend on the representative chosen
-- for the limit.
--
-- 邻域形态不依赖于极限所选的代表。
Tendsto-≈ : {f : ℕ → RealI} {L L' : RealI} → L ≈ℝ L' → Tendsto f L → Tendsto f L'
Tendsto-≈ {f} {L} {L'} L≈L' tf e 0<e =
  map (λ N → N) (λ h n n≥N →
      ≈-<-resp (sub-cong L L' (embedℚ e) (embedℚ e) L≈L' ≈ℝ-refl)
        (proj₁ (h n n≥N))
    , ≈-<-respʳ (+ℝ-cong L≈L' ≈ℝ-refl) (proj₂ (h n n≥N)))
    (tf e 0<e)

-- The neighbourhood form is invariant under pointwise equivalent
-- sequences.
--
-- 邻域形态在逐点等价序列下不变。
Tendsto-seq : {f g : ℕ → RealI} {L : RealI} → (∀ n → f n ≈ℝ g n) →
  Tendsto f L → Tendsto g L
Tendsto-seq {f} {g} {L} f≈g tf e 0<e =
  map (λ N → N) (λ h n n≥N →
      ≈-<-respʳ (f≈g n) (proj₁ (h n n≥N))
    , ≈-<-resp (f≈g n) (proj₂ (h n n≥N)))
    (tf e 0<e)
