------------------------------------------------------------------------
-- Dyadic decay budgets of the trigonometric coefficient tails
--
-- 三角系数尾部的二进衰减预算
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaTail where

open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s; _+_; _∸_; _≤_; _⊔_)
  renaming (_*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ∣_∣; _*_; _-_; -_; _<_; _÷_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using
  (≤-trans; ≤-refl; ≤-reflexive; ≤-total; 0≤∣p∣; +-mono-≤; *-assoc; *-zeroˡ
  ; *-zeroʳ; ≤-<-trans; <⇒≤; 0≤p⇒∣p∣≡p; ∣p-q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣
  ; ∣p+q∣≤∣p∣+∣q∣; <-respˡ-≡; *-comm; ∣p*q∣≡∣p∣*∣q∣; +-assoc
  ; +-identityʳ; *-identityˡ; *-identityʳ; +-identityˡ; +-inverseˡ; +-inverseʳ
  ; *-distribˡ-+; neg-distrib-+; neg-distribʳ-*)
  renaming (+-comm to +-commℚ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (2ℚ; half; ε; module CauchySeq)
open import Real.Interval.Atan.Core using (idx; idx-suc)
open import Real.Interval.Bounded using (m≤m+nℚ)
open import Real.Interval.Exp.Core using (term)
open import Real.Interval.Kit using
 (*-mono-≤-nonNeg; 0≤half; 0≤recipPow2; powQ-nonNeg; recipPow2-bound)
open import Real.Interval.Rational using (powQ; powQ-suc)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.Bounds using (0≤2ℚ; recipPow2-0)
open import Real.Interval.Series.SumTools using
  (rSum; rSum-nonNeg; rSum-tel; totSum; totSum-mono; totSum-scale)
open import Real.Interval.Trig.Order using (sinAbs-zero≡q)
open import Real.Interval.Trig.SinUpWide using (sinAbs-dec-wide)
open import Real.Interval.Trig.Term using
  (cosAbs; cosAbs≤two-recipPow2; cosStep-term; cosStep-third
  ; cosStep-third-nonNeg; cosStep-third≤half; sinAbs; sinAbs-nonNeg)
open import Real.Interval.WeakArith using (half*recipPow2)
open import Real.IntervalEquiv using (recipPow2)

-- Twice two is non-negative, written once for both tail budgets.
--
-- 二乘二非负，两条尾部预算共用一次。
0≤twice-two : 0ℚ ≤ℚ 2ℚ * 2ℚ
0≤twice-two = ≤-trans (≤-reflexive (sym (*-zeroʳ 2ℚ)))
  (*-mono-≤-nonNeg {a = 2ℚ} {a' = 2ℚ} {b = 0ℚ} {b' = 2ℚ}
    0≤2ℚ ≤-refl (≤-refl {0ℚ}) 0≤2ℚ)

-- Twice the dyadic reciprocal is non-negative at every shifted index.
--
-- 平移下标处的二倍二进倒数非负。
0≤two-recip : ∀ n d → 0ℚ ≤ℚ 2ℚ * recipPow2 (n + d)
0≤two-recip n d = ≤-trans (≤-reflexive (sym (*-zeroʳ 2ℚ)))
  (*-mono-≤-nonNeg
    {a = 2ℚ} {a' = 2ℚ} {b = 0ℚ} {b' = recipPow2 (n + d)}
    0≤2ℚ ≤-refl (≤-refl {0ℚ}) (0≤recipPow2 (n + d)))

-- The geometric sum of dyadic reciprocals is at most twice the first one.
--
-- 二进倒数的几何和至多为首项的两倍。
rSum-dyadic : ∀ n d → rSum n d ≤ℚ 2ℚ * recipPow2 n
rSum-dyadic n d =
  ≤-trans (m≤m+nℚ (rSum n d) (2ℚ * recipPow2 (n + d)) (0≤two-recip n d))
    (≤-reflexive (rSum-tel n d))

-- The cosine prefix tail is bounded by an explicit dyadic budget.
--
-- 余弦前缀尾巴被显式的二进预算界住。
cosTot-tail-mod :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n d → N ≤ n
      → totSum (λ j → cosAbs q (suc (n + j))) d < ε k)
cosTot-tail-mod q 0≤q q≤2 k = N , step
  where
  w = recipPow2-bound (2ℚ * 2ℚ) 0≤twice-two k

  N : ℕ
  N = proj₁ w

  w' : ∀ n → N ≤ n → (2ℚ * 2ℚ) * recipPow2 n < ε k
  w' = proj₂ w

  key : ∀ n d
      → totSum (λ j → cosAbs q (suc (n + j))) d ≤ℚ (2ℚ * 2ℚ) * recipPow2 n
  key n d =
    begin≤ totSum (λ j → cosAbs q (suc (n + j))) d
      ≤⟨ totSum-mono (λ j → cosAbs q (suc (n + j)))
           (λ j → 2ℚ * recipPow2 (n + j))
           (λ j → cosAbs≤two-recipPow2 q 0≤q q≤2 (n + j)) d ⟩
      totSum (λ j → 2ℚ * recipPow2 (n + j)) d
      ≈⟨ totSum-scale 2ℚ (λ j → recipPow2 (n + j)) d ⟩
      2ℚ * rSum n d
      ≤⟨ *-mono-≤-nonNeg {a = 2ℚ} {a' = 2ℚ} {b = rSum n d}
           {b' = 2ℚ * recipPow2 n}
           0≤2ℚ ≤-refl (rSum-nonNeg n d) (rSum-dyadic n d) ⟩
      2ℚ * (2ℚ * recipPow2 n)
      ≈⟨ sym (*-assoc 2ℚ 2ℚ (recipPow2 n)) ⟩
      (2ℚ * 2ℚ) * recipPow2 n
    ≤∎

  step : ∀ n d → N ≤ n → totSum (λ j → cosAbs q (suc (n + j))) d < ε k
  step n d N≤n = ≤-<-trans (key n d) (w' n N≤n)

-- One sine step contracts by one third from the first step on.
--
-- 从首步起，正弦单步即按三分之一收缩。
sinStep-term :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (j : ℕ)
  → term q (idx (suc (suc j))) ≤ℚ term q (idx (suc j)) * cosStep-third
sinStep-term q 0≤q q≤2 j =
  begin≤ term q (idx (suc (suc j)))
    ≈⟨ cong (λ z → term q z) (idx-suc (suc j)) ⟩
    term q (suc (suc (idx (suc j))))
    ≈⟨ cong (λ z → term q (suc (suc z))) (idx-suc j) ⟩
    term q (suc (suc (suc (suc (idx j)))))
    ≤⟨ cosStep-term q 0≤q q≤2 (idx j) ⟩
    term q (suc (suc (idx j))) * cosStep-third
    ≈⟨ cong (λ z → term q z * cosStep-third) (sym (idx-suc j)) ⟩
    term q (idx (suc j)) * cosStep-third
  ≤∎

-- One sine step contracts by one half, since one third sits below one half.
--
-- 三分之一在一半之下，故正弦单步按二分之一收缩。
sinAbs-step :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (j : ℕ)
  → sinAbs q (suc (suc j)) ≤ℚ sinAbs q (suc j) * half
sinAbs-step q 0≤q q≤2 j =
  begin≤ sinAbs q (suc (suc j))
    ≤⟨ sinStep-term q 0≤q q≤2 j ⟩
    sinAbs q (suc j) * cosStep-third
    ≤⟨ *-mono-≤-nonNeg {a = sinAbs q (suc j)} {a' = sinAbs q (suc j)}
         {b = cosStep-third} {b' = half}
         (sinAbs-nonNeg q 0≤q (suc j)) (≤-refl)
         cosStep-third-nonNeg cosStep-third≤half ⟩
    sinAbs q (suc j) * half
  ≤∎

-- Iterating the contraction gives a geometric bound from the first index.
--
-- 迭代该收缩即得从一下标起的几何界。
sinAbs-geo :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (n : ℕ)
  → sinAbs q (suc n) ≤ℚ sinAbs q 1 * powQ half n
sinAbs-geo q 0≤q q≤2 zero =
  ≤-reflexive (sym (*-identityʳ (sinAbs q 1)))
sinAbs-geo q 0≤q q≤2 (suc n) =
  begin≤ sinAbs q (suc (suc n))
    ≤⟨ sinAbs-step q 0≤q q≤2 n ⟩
    sinAbs q (suc n) * half
    ≤⟨ *-mono-≤-nonNeg {a = sinAbs q (suc n)} {a' = sinAbs q 1 * powQ half n}
         {b = half} {b' = half}
         (sinAbs-nonNeg q 0≤q (suc n)) (sinAbs-geo q 0≤q q≤2 n)
         0≤half (≤-refl) ⟩
    (sinAbs q 1 * powQ half n) * half
    ≈⟨ trans (*-assoc (sinAbs q 1) (powQ half n) half)
         (cong (λ z → sinAbs q 1 * z)
           (trans (*-comm (powQ half n) half) (sym (powQ-suc half n)))) ⟩
    sinAbs q 1 * powQ half (suc n)
  ≤∎

-- The sine coefficients are bounded by twice the halved power, the sine
-- counterpart of the two-rate bound that the cosine side already has.
--
-- 正弦系数被减半幂的两倍界住，这是余弦侧已有的二倍速率界的正弦对偶。
sinAbs-two-rate :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (n : ℕ)
  → sinAbs q (suc n) ≤ℚ 2ℚ * powQ half n
sinAbs-two-rate q 0≤q q≤2 n =
  begin≤ sinAbs q (suc n)
    ≤⟨ sinAbs-geo q 0≤q q≤2 n ⟩
    sinAbs q 1 * powQ half n
    ≤⟨ *-mono-≤-nonNeg {a = sinAbs q 1} {a' = 2ℚ}
         {b = powQ half n} {b' = powQ half n}
         (sinAbs-nonNeg q 0≤q 1) (sinAbs-one≤two)
         (powQ-nonNeg half 0≤half n) (≤-refl) ⟩
    2ℚ * powQ half n
  ≤∎
  where
  sinAbs-one≤two : sinAbs q 1 ≤ℚ 2ℚ
  sinAbs-one≤two =
    begin≤ sinAbs q 1
      ≤⟨ sinAbs-dec-wide q 0≤q q≤2 0 ⟩
      sinAbs q 0
      ≈⟨ sinAbs-zero≡q q ⟩
      q
      ≤⟨ q≤2 ⟩
    2ℚ
    ≤∎

-- The halved power is the dyadic reciprocal of the same index.
--
-- 减半幂与同下标的二进倒数同值。
powQ-half-recip : (n : ℕ) → powQ half n ≡ recipPow2 n
powQ-half-recip zero = sym recipPow2-0
powQ-half-recip (suc n) =
  trans (cong (λ z → half * z) (powQ-half-recip n)) (half*recipPow2 n)

-- The sine two-rate bound written with the dyadic reciprocal on the right.
--
-- 正弦二倍速率界改用二进倒数作右端。
sinAbs-recip-rate :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (n : ℕ)
  → sinAbs q (suc n) ≤ℚ 2ℚ * recipPow2 n
sinAbs-recip-rate q 0≤q q≤2 n =
  ≤-trans (sinAbs-two-rate q 0≤q q≤2 n)
    (≤-reflexive (cong (λ z → 2ℚ * z) (powQ-half-recip n)))

-- The sine prefix tail is bounded by the same explicit dyadic budget.
--
-- 正弦前缀尾巴被同一条显式的二进预算界住。
sinTot-tail-mod :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n d → N ≤ n
      → totSum (λ j → sinAbs q (suc (n + j))) d < ε k)
sinTot-tail-mod q 0≤q q≤2 k = N , step
  where
  w = recipPow2-bound (2ℚ * 2ℚ) 0≤twice-two k

  N : ℕ
  N = proj₁ w

  w' : ∀ n → N ≤ n → (2ℚ * 2ℚ) * recipPow2 n < ε k
  w' = proj₂ w

  key : ∀ n d
      → totSum (λ j → sinAbs q (suc (n + j))) d ≤ℚ (2ℚ * 2ℚ) * recipPow2 n
  key n d =
    begin≤ totSum (λ j → sinAbs q (suc (n + j))) d
      ≤⟨ totSum-mono (λ j → sinAbs q (suc (n + j)))
           (λ j → 2ℚ * recipPow2 (n + j))
           (λ j → sinAbs-recip-rate q 0≤q q≤2 (n + j)) d ⟩
      totSum (λ j → 2ℚ * recipPow2 (n + j)) d
      ≈⟨ totSum-scale 2ℚ (λ j → recipPow2 (n + j)) d ⟩
      2ℚ * rSum n d
      ≤⟨ *-mono-≤-nonNeg {a = 2ℚ} {a' = 2ℚ} {b = rSum n d}
           {b' = 2ℚ * recipPow2 n}
           0≤2ℚ ≤-refl (rSum-nonNeg n d) (rSum-dyadic n d) ⟩
      2ℚ * (2ℚ * recipPow2 n)
      ≈⟨ sym (*-assoc 2ℚ 2ℚ (recipPow2 n)) ⟩
      (2ℚ * 2ℚ) * recipPow2 n
    ≤∎

  step : ∀ n d → N ≤ n → totSum (λ j → sinAbs q (suc (n + j))) d < ε k
  step n d N≤n = ≤-<-trans (key n d) (w' n N≤n)
