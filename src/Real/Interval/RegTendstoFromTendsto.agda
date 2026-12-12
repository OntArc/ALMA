------------------------------------------------------------------------
-- Neighbourhood convergence back to convergence on regular values
--
-- 由邻域收敛回到正则值上的收敛
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.RegTendstoFromTendsto where

open import Data.Nat using (ℕ; suc; _≥_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _<_; _+_; _-_; ∣_∣)
open import Data.Rational.Properties using (≤-refl; <-trans; +-mono-<; +-mono-≤-<)
open import Relation.Binary.PropositionalEquality using (subst)

open import Real using (ε)
open import Real.Archimedean using (ε-archimedean)
open import Real.Interval using (RealI)
open import Real.Interval.CompleteReg using
  (cc-q; cc-e; 0<cc-q; 0<cc-e; cc-q<d; cc-sum)
open import Real.Interval.Continuity using (Close)
open import Real.Interval.Kit using (abs-swap)
open import Real.Interval.RegClose using (close-reg)
open import Real.Interval.RegTendsto using (RegTendsto; ε-suc<)
open import Real.Interval.RegularRep using (reg)
open import Real.Interval.Tendsto using (Tendsto)

------------------------------------------------------------------------
-- The level and its budget
--
-- 层与其预算

-- The level whose own tolerance lies below the level budget.
--
-- 自身容差低于层预算的那一层。
level-under : (d : ℚ) (0<d : 0ℚ < d) → Σ ℕ (λ t → ε t < cc-q d)
level-under d 0<d = ε-archimedean (cc-q d) (0<cc-q d 0<d)

-- Replacing the layer tolerance by the level budget keeps the assembled
-- bound below the assembled budget.
--
-- 把层容差换成层预算之后，组装好的界仍低于组装好的预算。
bound-shift : (q e E : ℚ) → E < q →
  E + ((E + (e + E)) + E) < q + ((q + (e + q)) + q)
bound-shift q e E E<q =
  +-mono-< E<q
    (+-mono-< (+-mono-< E<q (+-mono-≤-< (≤-refl {x = e}) E<q)) E<q)

------------------------------------------------------------------------
-- The regular gap at the level
--
-- 该层上的正则值间隙

-- The regular values of a close pair lie within the assembled budget once
-- the layer tolerance is spent inside it.
--
-- 一对接近的正则值在层容差于组装预算之内花掉之后落在组装预算之内。
reg-gap-mid :
  (f : ℕ → RealI) (L : RealI) (d : ℚ) (0<d : 0ℚ < d) (t : ℕ) →
  ε (suc t) < cc-q d → (n : ℕ) → Close (cc-e d) L (f n) →
  ∣ reg L t - reg (f n) t ∣ < cc-q d + ((cc-q d + (cc-e d + cc-q d)) + cc-q d)
reg-gap-mid f L d 0<d t εt n H =
  <-trans (close-reg (cc-e d) L (f n) t H)
    (bound-shift (cc-q d) (cc-e d) (ε (suc t)) εt)

-- The same gap read in the order the regular condition states it.
--
-- 以正则条件所陈述的次序读同一个间隙。
reg-gap-below :
  (f : ℕ → RealI) (L : RealI) (d : ℚ) (0<d : 0ℚ < d) (t : ℕ) →
  ε (suc t) < cc-q d → (n : ℕ) → Close (cc-e d) L (f n) →
  ∣ reg (f n) t - reg L t ∣ < d
reg-gap-below f L d 0<d t εt n H =
  <-trans
    (subst (λ z → z < cc-q d + ((cc-q d + (cc-e d + cc-q d)) + cc-q d))
      (abs-swap (reg L t) (reg (f n) t))
      (reg-gap-mid f L d 0<d t εt n H))
    (cc-sum d 0<d)

------------------------------------------------------------------------
-- The bridge
--
-- 桥

-- The index of the neighbourhood condition serves as the index of the
-- regular condition, with each index closed by the gap bound above.
--
-- 邻域条件的指标直接用作正则条件的指标，每个指标由上文的间隙界收口。
reg-from-tail :
  (f : ℕ → RealI) (L : RealI) (d : ℚ) (0<d : 0ℚ < d) →
  (b : Σ ℕ (λ t → ε t < cc-q d)) →
  (c : Σ ℕ (λ N → ∀ n → n ≥ N → Close (cc-e d) L (f n))) →
  Σ ℕ (λ t → (ε t < d) ×
    Σ ℕ (λ N → ∀ n → n ≥ N → ∣ reg (f n) t - reg L t ∣ < d))
reg-from-tail f L d 0<d (t , εt<q) (N , h) =
  t
    , (<-trans εt<q (cc-q<d d 0<d)
       , (N
          , (λ n n≥N →
               reg-gap-below f L d 0<d t (ε-suc< t (cc-q d) εt<q) n (h n n≥N))))

-- Neighbourhood convergence implies convergence on regular values, with
-- the closeness budget of the regular condition serving as the budget of
-- the neighbourhood.
--
-- 邻域收敛蕴涵正则值收敛：正则条件的贴近预算就用作邻域条件的预算。
RegTendsto-of-Tendsto :
  {f : ℕ → RealI} {L : RealI} → Tendsto f L → RegTendsto f L
RegTendsto-of-Tendsto {f} {L} tf d 0<d =
  reg-from-tail f L d 0<d (level-under d 0<d) (tf (cc-e d) (0<cc-e d 0<d))
