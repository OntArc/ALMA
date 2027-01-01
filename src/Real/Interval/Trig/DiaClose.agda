------------------------------------------------------------------------
-- Level changes of the point carrier's diagonal truncations
--
-- 点载元对角截断的层数变更

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaClose where

open import Data.Nat using (ℕ; _+_; _∸_; _≤_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; ∣_∣; _*_; _-_; _<_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using
  (≤-trans; ≤-refl; ≤-reflexive; +-mono-≤; *-assoc; *-zeroˡ; ≤-<-trans; <⇒≤
  ; 0≤p⇒∣p∣≡p)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; cong₂)

open import Real using (embed; 2ℚ; ε)
open import Real.CauchyToInterval using (point; centre-point)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; 0≤recipPow2; recipPow2-bound; recipPow2-mono; add-self
  ; 0<embed2)
open import Real.Interval.Rational using (0≤sum)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.CosDiagPoint using (cosDiaTerm-point)
open import Real.Interval.Trig.CosDiagTail using (cosDiaTerm)
open import Real.Interval.Trig.CosTotal using
  (cosBoundN; cosGeo-const; 0≤cosGeo-double; centre≤cosBoundN)
open import Real.Interval.Trig.DiaTerm using (cosAbs-anchor)
open import Real.Interval.Trig.Term using (cosAbs)
open import Real.IntervalEquiv using (centre; recipPow2)

------------------------------------------------------------------------
-- The base of a point carrier
--
-- 点载元的底数

-- A nonnegative base is the absolute value of the point carrier's centre.
--
-- 非负底数就是点载元中心的绝对值。
pt-base : (r : ℚ) (0≤r : 0ℚ ≤ℚ r) → ∣ centre (point r) 0 ∣ ≡ r
pt-base r 0≤r = trans (cong (λ z → ∣ z ∣) (centre-point r 0)) (0≤p⇒∣p∣≡p {r} 0≤r)

-- The point carrier's base lies below its own anchor.
--
-- 点载元的底数落在它自己的锚点之下。
pt≤anchor : (r : ℚ) (0≤r : 0ℚ ≤ℚ r) → r ≤ℚ embed (cosBoundN (point r))
pt≤anchor r 0≤r =
  ≤-trans (≤-reflexive (sym (pt-base r 0≤r))) (centre≤cosBoundN (point r) 0)

------------------------------------------------------------------------
-- A level-free threshold for the point carrier
--
-- 点载元的与层数无关的阈值

-- The quadrupled scale at the point carrier's anchor is nonnegative.
--
-- 点载元锚点处四倍的几何量标非负。
0≤ptScale : (r : ℚ)
  → 0ℚ ≤ℚ (cosGeo-const (cosBoundN (point r)) * 2ℚ) * 2ℚ
0≤ptScale r =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg ≤-refl (0≤cosGeo-double (cosBoundN (point r))) ≤-refl (<⇒≤ 0<embed2))

-- The point carrier's decay threshold, read off its quadrupled scale.
--
-- 点载元的衰减阈值，取它四倍量标所对应的那个。
ptModC : (r : ℚ) (k : ℕ) → ℕ
ptModC r k =
  proj₁ (recipPow2-bound
    ((cosGeo-const (cosBoundN (point r)) * 2ℚ) * 2ℚ) (0≤ptScale r) k)

------------------------------------------------------------------------
-- The point carrier's truncations agree past a computable level
--
-- 点载元的截断在一个可算的层数之后一致

-- Past the level-free threshold both geometric tails fall below the k-th
-- precision, since the base and the anchor never move with the level.
--
-- 越过与层数无关的阈值后，两段几何尾部都落到第 k 层精度之下，因为底数与
-- 锚点都不随层数变化。
cosDiaTerm-point-ε : (r : ℚ) (0≤r : 0ℚ ≤ℚ r) (k n m : ℕ)
  (hN₁ : 3 + cosBoundN (point r) + ptModC r k ≤ n)
  (hN₂ : 3 + cosBoundN (point r) + ptModC r k ≤ m)
  → ∣ cosDiaTerm (point r) n - cosDiaTerm (point r) m ∣ < ε k
cosDiaTerm-point-ε r 0≤r k n m hN₁ hN₂ =
  ≤-<-trans
    (begin≤ ∣ cosDiaTerm (point r) n - cosDiaTerm (point r) m ∣
      ≈⟨ cong₂ (λ p q → ∣ p - q ∣) (cosDiaTerm-point r 0≤r n) (cosDiaTerm-point r 0≤r m) ⟩
    ∣ altSum (cosAbs r) (3 + a + n) - altSum (cosAbs r) (3 + a + m) ∣
      ≤⟨ anchor-bound ⟩
    (cosGeo-const a * 2ℚ)
      * (recipPow2 ((3 + a + n) ∸ (3 + a)) +ℚ recipPow2 ((3 + a + m) ∸ (3 + a)))
      ≤⟨ widen ⟩
    (cosGeo-const a * 2ℚ) * (2ℚ * recipPow2 (ptModC r k))
      ≤⟨ ≤-reflexive (sym (*-assoc (cosGeo-const a * 2ℚ) 2ℚ (recipPow2 (ptModC r k)))) ⟩
    ((cosGeo-const a * 2ℚ) * 2ℚ) * recipPow2 (ptModC r k)
      ≤∎)
    (proj₂ (recipPow2-bound ((cosGeo-const a * 2ℚ) * 2ℚ) (0≤ptScale r) k)
      (ptModC r k) NP.≤-refl)
  where
  a : ℕ
  a = cosBoundN (point r)

  anchor-bound : ∣ altSum (cosAbs r) (3 + a + n) - altSum (cosAbs r) (3 + a + m) ∣
    ≤ℚ (cosGeo-const a * 2ℚ)
      * (recipPow2 ((3 + a + n) ∸ (3 + a)) +ℚ recipPow2 ((3 + a + m) ∸ (3 + a)))
  anchor-bound =
    cosAbs-anchor r 0≤r a (pt≤anchor r 0≤r) (3 + a + n) (3 + a + m)
      (NP.m≤m+n (3 + a) n) (NP.m≤m+n (3 + a) m)

  M≤n : ptModC r k ≤ n
  M≤n = NP.≤-trans (NP.m≤n+m (ptModC r k) (3 + a)) hN₁

  M≤m : ptModC r k ≤ m
  M≤m = NP.≤-trans (NP.m≤n+m (ptModC r k) (3 + a)) hN₂

  e₁ : recipPow2 ((3 + a + n) ∸ (3 + a)) ≤ℚ recipPow2 (ptModC r k)
  e₁ = recipPow2-mono (NP.≤-trans M≤n (NP.≤-reflexive (sym (NP.m+n∸m≡n (3 + a) n))))

  e₂ : recipPow2 ((3 + a + m) ∸ (3 + a)) ≤ℚ recipPow2 (ptModC r k)
  e₂ = recipPow2-mono (NP.≤-trans M≤m (NP.≤-reflexive (sym (NP.m+n∸m≡n (3 + a) m))))

  pair : recipPow2 ((3 + a + n) ∸ (3 + a)) +ℚ recipPow2 ((3 + a + m) ∸ (3 + a))
           ≤ℚ 2ℚ * recipPow2 (ptModC r k)
  pair = ≤-trans (+-mono-≤ e₁ e₂) (≤-reflexive (add-self (recipPow2 (ptModC r k))))

  nonNeg-tail : 0ℚ ≤ℚ recipPow2 ((3 + a + n) ∸ (3 + a))
                      +ℚ recipPow2 ((3 + a + m) ∸ (3 + a))
  nonNeg-tail =
    0≤sum (recipPow2 ((3 + a + n) ∸ (3 + a))) (recipPow2 ((3 + a + m) ∸ (3 + a)))
      (0≤recipPow2 ((3 + a + n) ∸ (3 + a))) (0≤recipPow2 ((3 + a + m) ∸ (3 + a)))

  widen : (cosGeo-const a * 2ℚ)
            * (recipPow2 ((3 + a + n) ∸ (3 + a)) +ℚ recipPow2 ((3 + a + m) ∸ (3 + a)))
          ≤ℚ (cosGeo-const a * 2ℚ) * (2ℚ * recipPow2 (ptModC r k))
  widen = *-mono-≤-nonNeg (0≤cosGeo-double a) ≤-refl nonNeg-tail pair

-- One computable level serves both truncations of the point carrier.
--
-- 一个可算的层数同时服务点载元的两段截断。
cosDiaTerm-point-mod : (r : ℚ) (0≤r : 0ℚ ≤ℚ r) (k : ℕ)
  → Σ ℕ (λ N → ∀ n m → N ≤ n → N ≤ m
      → ∣ cosDiaTerm (point r) n - cosDiaTerm (point r) m ∣ < ε k)
cosDiaTerm-point-mod r 0≤r k =
  ( 3 + cosBoundN (point r) + ptModC r k
  , λ n m hN₁ hN₂ → cosDiaTerm-point-ε r 0≤r k n m hN₁ hN₂
  )
