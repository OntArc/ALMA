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
-- convergence, stated on points; `Real.Interval.Complete._⟶_` stays as the
-- legacy layer-wise relation behind `LimitLaws` and `Countermodel`, whose
-- conclusions are the representative-free ones. `RegTendsto` implies this
-- notion, proved in `Real.Interval.TendstoReg` by widening tail gaps; that
-- module imports this one, so the dependency runs one way. This notion
-- does not imply `_⟶_`: the widened representative of zero converges here but
-- fails the layer relation at layer zero, a counterexample in
-- `Real.Interval.TendstoGap`. The reverse implication is unproved: `_<ℝ_` is
-- witnessed at a single level while `_⟶_` fixes the level first.
--
-- 收敛用两条严格邻域界陈述，不使用距离，因而无需绝对值。这是公开的收敛
-- 概念，陈述在点上；`Real.Interval.Complete._⟶_` 保留为遗留的逐层关系，
-- 支撑 `LimitLaws` 与 `Countermodel`，其结论都是与代表无关的那些。
-- `RegTendsto` 蕴涵本概念，由 `Real.Interval.TendstoReg` 经放宽尾段间隙
-- 证明；该模块 import 本模块，依赖单向。本概念不蕴涵 `_⟶_`：零的加宽代表
-- 在这里收敛，却在第零层上不满足逐层关系，反例见 `Real.Interval.TendstoGap`。
-- 反方向尚无证明：`_<ℝ_` 只由某一层作见证，而 `_⟶_` 先固定层。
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
