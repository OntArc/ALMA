------------------------------------------------------------------------
-- Neighbourhood convergence from convergence on regular values
--
-- 由正则值收敛得到邻域收敛
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.TendstoReg where

open import Data.Nat using (ℕ; _⊔_; _≥_)
open import Data.Nat.Properties using (m≤m⊔n; ≤-trans)
open import Data.Product using (Σ; _,_)
open import Data.Rational using (ℚ; 0ℚ; _<_; _≤_; _+_; _-_; ∣_∣)
open import Data.Rational.Properties using (≤-<-trans)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; subst)

open import Real using (ε)
open import Real.IntervalEquiv using (width)
open import Real.Interval using (RealI; δ)
open import Real.Interval.Budget using (budget-of; budget-8; eight-eighth)
open import Real.Interval.Continuity using (Close)
open import Real.Interval.Kit using (halveQ; two-half; abs-swap)
open import Real.Interval.Mul.Order using (δ≤ε; δ-mono)
open import Real.Interval.RegularRep using (reg; i; i≥self)
open import Real.Interval.RegClose using (close-of-reg)
open import Real.Interval.RegTendsto using
  (RegTendsto; RegTendsto-widen; layer; layer-bound; eighth; 0<eighth
  ; ε-suc<; width-i<)
open import Real.Interval.Tendsto using (Tendsto)

------------------------------------------------------------------------
-- The paired level
--
-- 配对层

-- The level whose own tolerance already lies below an eighth.
--
-- 自身容差已低于八分之一的那一层。
depth : (d : ℚ) (0<d : 0ℚ < d) → ℕ
depth d 0<d = layer (eighth d) (0<eighth d 0<d)

-- The depth chosen for d has precision below the eighth of d.
--
-- 为 d 选取的深度，其精度低于 d 的八分之一。
depth-ε : (d : ℚ) (0<d : 0ℚ < d) → ε (depth d 0<d) < eighth d
depth-ε d 0<d = layer-bound (eighth d) (0<eighth d 0<d)

------------------------------------------------------------------------
-- Level-wise bounds
--
-- 逐层界

-- At depth t the width is below an eighth of d whenever the precision is.
--
-- 精度足够时，t 层宽度低于 d 的八分之一。
width-at : (r : RealI) (d : ℚ) (t : ℕ) → ε t < eighth d →
  width r (i r t) < eighth d
width-at r d t εt = width-i< r t (eighth d) (ε-suc< t (eighth d) εt)

-- The step never exceeds the one at the paired level.
--
-- 该步长不超过配对层上的步长。
δ-joint≤ : (f : ℕ → RealI) (L : RealI) (t : ℕ) (n : ℕ) →
  δ (i L t ⊔ i (f n) t) ≤ δ t
δ-joint≤ f L t n =
  δ-mono (≤-trans (i≥self L t) (m≤m⊔n (i L t) (i (f n) t)))

-- The dyadic step of a level is below an eighth whenever that level's
-- tolerance is.
--
-- 只要该层的容差低于八分之一，该层的二进步长也低于八分之一。
δ-small-at : (d : ℚ) (t : ℕ) → ε t < eighth d → δ t < eighth d
δ-small-at d t εt = ≤-<-trans (δ≤ε t) εt

-- The dyadic step of the joint level is below an eighth as well.
--
-- 合流层的二进步长同样低于八分之一。
δ-at : (f : ℕ → RealI) (L : RealI) (d : ℚ) (t : ℕ) → ε t < eighth d →
  (n : ℕ) → δ (i L t ⊔ i (f n) t) < eighth d
δ-at f L d t εt n =
  ≤-<-trans (δ-joint≤ f L t n) (δ-small-at d t εt)

------------------------------------------------------------------------
-- The budget below the tolerance
--
-- 低于容差的预算

-- Three widths below an eighth of d, summed with three eighths, stay below d.
--
-- 三个低于 d 八分之一的宽度加三个八分之一，仍低于 d。
budget-step : (d : ℚ) (0<d : 0ℚ < d) (wl wf dd : ℚ) →
  wl < eighth d → wf < eighth d → dd < eighth d →
  budget-of wl wf (eighth d + (eighth d + eighth d)) dd < d
budget-step d 0<d wl wf dd wl< wf< dd< =
  subst (λ z → budget-of wl wf (eighth d + (eighth d + eighth d)) dd < z)
        (eight-eighth d)
        (budget-8 wl wf (eighth d) dd (0<eighth d 0<d) wl< wf< dd<)

-- The pointwise budget stays below d at any index, given the depth bound.
--
-- 在深度界之下，逐点预算对任意下标都低于 d。
budget-at : (f : ℕ → RealI) (L : RealI) (d : ℚ) (0<d : 0ℚ < d) (t : ℕ) →
  ε t < eighth d → (n : ℕ) →
  budget-of (width L (i L t)) (width (f n) (i (f n) t))
    (eighth d + (eighth d + eighth d)) (δ (i L t ⊔ i (f n) t)) < d
budget-at f L d 0<d t εt n =
  budget-step d 0<d (width L (i L t)) (width (f n) (i (f n) t))
    (δ (i L t ⊔ i (f n) t))
    (width-at L d t εt) (width-at (f n) d t εt) (δ-at f L d t εt n)

------------------------------------------------------------------------
-- From a reg gap to the neighbourhood
--
-- 由正则间隙得邻域

-- A difference bound at depth t yields closeness of `L` and `f n` at precision d.
--
-- t 层的差值界给出 `L` 与 `f n` 在精度 d 下的接近。
close-at : (f : ℕ → RealI) (L : RealI) (d : ℚ) (0<d : 0ℚ < d) (t : ℕ) →
  ε t < eighth d → (n : ℕ) →
  ∣ reg (f n) t - reg L t ∣ < eighth d + (eighth d + eighth d) →
  Close d L (f n)
close-at f L d 0<d t εt n gap =
  close-of-reg d (eighth d + (eighth d + eighth d)) L (f n) t
    (subst (λ z → z < eighth d + (eighth d + eighth d))
           (abs-swap (reg (f n) t) (reg L t)) gap)
    (budget-at f L d 0<d t εt n)

------------------------------------------------------------------------
-- The bridge
--
-- 桥

-- The pointwise difference converges, giving the index beyond which the bound holds.
--
-- 逐点差值收敛，给出界成立的起始下标。
witness : (f : ℕ → RealI) (L : RealI) (d : ℚ) (0<d : 0ℚ < d) (t : ℕ) →
  ε t < eighth d →
  Σ ℕ (λ N → ∀ n → n ≥ N →
    ∣ reg (f n) t - reg L t ∣ < eighth d + (eighth d + eighth d)) →
  Σ ℕ (λ N → ∀ n → n ≥ N → Close d L (f n))
witness f L d 0<d t εt (N , tail) =
  N , (λ n n≥N → close-at f L d 0<d t εt n (tail n n≥N))

-- Pointwise convergence yields closeness at precision d from some index on.
--
-- 逐点收敛给出从某下标起在精度 d 下的接近。
tendsto-at : (f : ℕ → RealI) (L : RealI) (d : ℚ) (0<d : 0ℚ < d) (t : ℕ) →
  ε t < eighth d → RegTendsto f L →
  Σ ℕ (λ N → ∀ n → n ≥ N → Close d L (f n))
tendsto-at f L d 0<d t εt c =
  witness f L d 0<d t εt
    (RegTendsto-widen c (eighth d) (0<eighth d 0<d) t εt)

-- Convergence on regular values implies convergence of the points: the
-- tail bound is read at the paired level and each index is closed by the
-- assembled budget.
--
-- 正则值收敛蕴涵点收敛：尾段界在配对层上读取，每个指标由组装好的预算收口。
Tendsto-of-RegTendsto : {f : ℕ → RealI} {L : RealI} → RegTendsto f L → Tendsto f L
Tendsto-of-RegTendsto {f} {L} c d 0<d =
  tendsto-at f L d 0<d (depth d 0<d) (depth-ε d 0<d) c
