------------------------------------------------------------------------
-- Completeness of real intervals
--
-- 实数区间的完备性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Complete where

open import Data.Nat using (ℕ; _⊔_; _≥_) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m) renaming (≤-refl to ≤ℕ-refl)
open import Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _*_; _<_; _≤_; ∣_∣; positive)
open import Data.Rational.Properties using
  (≤-<-trans; +-mono-<; <-trans; pos*pos⇒pos; positive⁻¹)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)

open import Real using (CauchySeq; half; ε; 0<ε)
open import Real.CauchyToInterval using
  (cauchy→realI; M; centre-cauchy→realI; K; μ≤M; K≥k)
open import Real.IntervalEquiv using (width; centre; centre-diff)
open import Real.Interval using (RealI)
open import Real.Interval.Kit using (0<half; two-half; tri-diff; pos-lt-double)
open import Real.Interval.Reasoning.Nat using (beginℕ≤_; _≤ℕ⟨_⟩_; _≤ℕ∎)
open import Real.Interval.RegularRep using (reg)

------------------------------------------------------------------------
-- ε-half
--
-- ε 减半

-- Half of the tolerance is positive.
--
-- 容差的一半为正。
ε-half-pos : ∀ k → 0ℚ < ε k * half
ε-half-pos k = positive⁻¹ (ε k * half)
  {{pos*pos⇒pos (ε k) {{positive (0<ε k)}} half {{positive 0<half}}}}

-- Half of the tolerance is strictly below it, which splits error bounds in
-- the completeness proof.
--
-- 容差的一半严格小于它本身，用于在完备性证明中拆分误差界。
ε-half< : ∀ k → ε k * half < ε k
ε-half< k =
  subst (λ z → ε k * half < z) (two-half (ε k))
    (pos-lt-double (ε k * half) (ε-half-pos k))

------------------------------------------------------------------------
-- Cauchy condition for RealI sequences
--
-- RealI 序列的柯西条件

-- A modulus-carrying condition on interval representatives: beyond μ k the
-- intervals are narrower than ε k / 2 and their centres agree to ε k / 2.
-- This is not the standard Cauchy condition on points, since at level 0 it
-- demands widths below `half`, which the constant `0ℝ` sequence fails with
-- `width 0ℝ 0 = 1`; the failure is proved as
-- `Real.Interval.DensityArch.not-RegularIntervalCauchy-zero`, so `complete` is a statement
-- about sequences meeting this hypothesis, not about every Cauchy sequence.
-- The definition is kept as an archive. The regular layer states completeness
-- without a width premise, at the cost of a single `width-i` theorem, so
-- `RegularIntervalCauchy` preserves the earlier shape of this construction the way the
-- `SecondPass` and `SketchPass` trees preserve earlier Cosmos designs.
-- `Real.Interval.WeakCompleteFromRegularIntervalCauchy` still consumes it, so it is neither
-- dead code nor a candidate for removal.
--
-- 区间代表上的带模条件：超过 μ k 的项宽度小于 ε k / 2，中心彼此在 ε k / 2 内。
-- 这不是点上的标准柯西条件，因为第 0 层要求宽度小于 `half`，而常值 `0ℝ`
-- 序列因 `width 0ℝ 0 = 1` 不满足（否定性证明见
-- `Real.Interval.DensityArch.not-RegularIntervalCauchy-zero`）；`complete` 是关于满足此假设
-- 的序列的陈述，而非关于每个柯西序列。
-- 该定义作为存档保留。正则层用一条 `width-i` 定理代替宽度前提来陈述完备性，
-- 因此 `RegularIntervalCauchy` 保存的是这一构造的早期形态，正如 `SecondPass` 与
-- `SketchPass` 两棵树保存早期 Cosmos 设计。`Real.Interval.WeakCompleteFromRegularIntervalCauchy`
-- 仍在消费它，故它既非死代码，也不在待删之列。
RegularIntervalCauchy : (ℕ → RealI) → Set
RegularIntervalCauchy f = Σ (ℕ → ℕ) (λ μ →
              (∀ k → μ k ≥ k) ×
              (∀ k j → k ≤ℕ j → μ k ≤ℕ μ j) ×
              (∀ k → (∀ n → n ≥ μ k → width (f n) k < ε k * half) ×
                     (∀ n m → n ≥ μ k → m ≥ μ k →
                       ∣ centre (f n) n - centre (f m) m ∣ < ε k * half)))

------------------------------------------------------------------------
-- Converting a Cauchy RealI sequence to a CauchySeq
--
-- 将柯西 RealI 序列转换为 CauchySeq

-- Centre values are extracted from a Cauchy interval sequence to form a
-- standard rational Cauchy sequence, and ε-half< supplies the Cauchy
-- condition at full ε tolerance.
--
-- 从柯西区间序列中提取中心值，构成标准的有理数柯西序列；ε-half< 提供完整
-- ε 容差下的柯西条件。
toCauchy : (f : ℕ → RealI) → RegularIntervalCauchy f → CauchySeq
toCauchy f cf = record
  { f      = λ n → centre (f n) n
  ; μ      = proj₁ cf
  ; cauchy = λ k n m n≥μ m≥μ →
      <-trans (proj₂ (proj₂ (proj₂ (proj₂ cf)) k) n m n≥μ m≥μ)
              (ε-half< k)
  }

------------------------------------------------------------------------
-- Limit construction
--
-- 极限构造

-- The limit converts the interval sequence to a Cauchy sequence and then
-- applies the cauchy→realI construction.
--
-- 极限先化为柯西序列，再应用 cauchy→realI 构造。
lim : (f : ℕ → RealI) → RegularIntervalCauchy f → RealI
lim f cf = cauchy→realI (toCauchy f cf)

------------------------------------------------------------------------
-- Convergence
--
-- 收敛性

-- Convergence is decided level by level on representatives: for every
-- precision k there is an index beyond which the k-th centres of f n and of L
-- differ by less than ε k. Comparing representatives makes the notion
-- sensitive to the representative of the limit: `Countermodel.shifted` agrees
-- with L from level one on and differs at level zero, so the constant sequence
-- converges to L while its sum does not converge to L + L
-- (`Countermodel.sum-goal-fails`). Addition is not available on this
-- relation; `LimitLaws` records only the constant, negation and uniqueness
-- laws.
-- The public notion of convergence lives in
-- `Real.Interval.Tendsto.Tendsto`; this relation stays as the legacy
-- layer-wise form, kept because the laws above and the countermodel are
-- stated on it. No further producer is added on it.
--
-- 收敛性逐层落在代表上判定：对每个精度 k，存在指标使 f n 与 L 的第 k 层中心
-- 之差小于 ε k。由于比较的是代表，该概念对极限的代表敏感：`Countermodel.shifted`
-- 自第一层起与 L 一致、第零层不同，故其常序列收敛到 L，而该常序列之和不收敛到
-- L + L（`Countermodel.sum-goal-fails`）。加法不能建立在这一关系上；
-- `LimitLaws` 只登记常序列、取负与唯一性三条。
-- 公开的收敛概念在 `Real.Interval.Tendsto.Tendsto`；本关系保留为遗留的
-- 逐层形态，因为上述定律与反模型都陈述在它上面。不再在其上新增生产者。
LevelwiseConvergence : (ℕ → RealI) → RealI → Set
LevelwiseConvergence f L = ∀ k → Σ ℕ (λ N → ∀ n → n ≥ N →
              ∣ centre (f n) k - centre L k ∣ < ε k)

------------------------------------------------------------------------
-- Completeness
--
-- 完备性

-- A triangle inequality splits the distance into the approximation error
-- inside f n and the Cauchy closeness between f n and the limit
-- representative f j.
--
-- 三角不等式把距离拆成 f n 内部的逼近误差，以及 f n 同极限代表元 f j 之间的
-- 柯西接近程度。
complete : (f : ℕ → RealI) (cf : RegularIntervalCauchy f) →
  LevelwiseConvergence f (lim f cf)
complete f cf k = N , proof
  where
    μ : ℕ → ℕ
    μ = proj₁ cf

    μ≥ : ∀ i → μ i ≥ i
    μ≥ = proj₁ (proj₂ cf)

    μ-mono : ∀ i j → i ≤ℕ j → μ i ≤ℕ μ j
    μ-mono = proj₁ (proj₂ (proj₂ cf))

    width-cond : ∀ i n → n ≥ μ i → width (f n) i < ε i * half
    width-cond i = proj₁ (proj₂ (proj₂ (proj₂ cf)) i)

    centre-cond : ∀ i n m → n ≥ μ i → m ≥ μ i →
                  ∣ centre (f n) n - centre (f m) m ∣ < ε i * half
    centre-cond i = proj₂ (proj₂ (proj₂ (proj₂ cf)) i)

    cs : CauchySeq
    cs = toCauchy f cf

    L : RealI
    L = cauchy→realI cs

    j : ℕ
    j = M cs k

    j≥μk : j ≥ μ k
    j≥μk = beginℕ≤ μ k ≤ℕ⟨ μ-mono k (K k) (K≥k k) ⟩ μ (K k) ≤ℕ⟨ μ≤M cs k ⟩ j ≤ℕ∎

    centre-L : centre L k ≡ centre (f j) j
    centre-L = centre-cauchy→realI cs k

    N : ℕ
    N = μ k ⊔ j

    N≥μk : N ≥ μ k
    N≥μk = m≤m⊔n (μ k) j

    N≥j : N ≥ j
    N≥j = m≤n⊔m (μ k) j

    proof : ∀ n → n ≥ N → ∣ centre (f n) k - centre L k ∣ < ε k
    proof n n≥N =
      let
        n≥μk : n ≥ μ k
        n≥μk = beginℕ≤ μ k ≤ℕ⟨ N≥μk ⟩ N ≤ℕ⟨ n≥N ⟩ n ≤ℕ∎

        n≥j : n ≥ j
        n≥j = beginℕ≤ j ≤ℕ⟨ N≥j ⟩ N ≤ℕ⟨ n≥N ⟩ n ≤ℕ∎

        k≤j : k ≤ℕ j
        k≤j = beginℕ≤ k ≤ℕ⟨ μ≥ k ⟩ μ k ≤ℕ⟨ j≥μk ⟩ j ≤ℕ∎

        k≤n : k ≤ℕ n
        k≤n = beginℕ≤ k ≤ℕ⟨ k≤j ⟩ j ≤ℕ⟨ n≥j ⟩ n ≤ℕ∎

        tri1 : ∣ centre (f n) k - centre (f n) n ∣ ≤ width (f n) k
        tri1 = centre-diff (f n) k k n (≤ℕ-refl {k}) k≤n

        first : ∣ centre (f n) k - centre (f n) n ∣ < ε k * half
        first = ≤-<-trans tri1 (width-cond k n n≥μk)

        second : ∣ centre (f n) n - centre (f j) j ∣ < ε k * half
        second = centre-cond k n j n≥μk j≥μk

        tri : ∣ centre (f n) k - centre (f j) j ∣
              < ε k * half + ε k * half
        tri = ≤-<-trans
                (tri-diff (centre (f n) k) (centre (f n) n) (centre (f j) j))
                (+-mono-< first second)

        sum-eps : ε k * half + ε k * half ≡ ε k
        sum-eps = two-half (ε k)

        final : ∣ centre (f n) k - centre L k ∣ < ε k
        final = subst (λ z → ∣ centre (f n) k - z ∣ < ε k)
                      (sym centre-L)
                      (subst (λ z → ∣ centre (f n) k - centre (f j) j ∣ < z)
                             sum-eps
                             tri)
      in final

------------------------------------------------------------------------
-- Cauchy condition at the regular readout
--
-- 正则读出上的柯西条件

-- A family is Cauchy when, for every positive tolerance, some regular
-- level carries its own tolerance below that figure and, past some index,
-- every pair of regular values at that level lies within it.
-- The level travels with the tolerance, so the regular width is paid
-- inside the budget and no hypothesis is placed on the representatives.
-- The width premise of `RegularIntervalCauchy` is not repeated here: at the regular
-- level it is a theorem, not an assumption (`width-i`).
--
-- 族柯西，指：对每个正容差，存在一个自身容差低于它的正则层，且自某指标
-- 起，该层上任意两项的正则值都落在容差之内。层随容差一同给出，故正则宽度
-- 在预算之内被花掉，且不对代表施加任何假设。
-- 这里不重复 `RegularIntervalCauchy` 的宽度前提：在正则层上它是定理而非假设（`width-i`）。
CauchyR : (ℕ → RealI) → Set
CauchyR f =
  ∀ (d : ℚ) (0<d : 0ℚ < d) →
    Σ ℕ (λ t → (ε t < d) ×
      Σ ℕ (λ N → ∀ n m → n ≥ N → m ≥ N →
        ∣ reg (f n) t - reg (f m) t ∣ < d))
