------------------------------------------------------------------------
-- Convergent sequences are Cauchy in the regular read-out
--
-- 收敛序列在正则读法下是柯西列
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.RegCauchy where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _<_; _-_; _*_; _≤_; ∣_∣)
open import Data.Rational.Base using (positive)
open import Data.Rational.Properties using
  (∣p+q∣≤∣p∣+∣q∣; +-mono-<; ≤-<-trans; <-trans; pos*pos⇒pos; positive⁻¹)
open import Relation.Binary.PropositionalEquality using (subst)

open import Real using (ε; half)
open import Real.Interval using (RealI)
open import Real.Interval.Complete using (CauchyR)
open import Real.Interval.Kit using (0<half; two-half; abs-swap)
open import Real.Interval.Rational using (diff-chain)
open import Real.Interval.RegularRep using (reg)
open import Real.Interval.RegTendsto using (RegTendsto; halveQ-lt)

------------------------------------------------------------------------
-- Cauchy property of a convergent sequence
--
-- 收敛序列的柯西性质

-- Convergence at regular levels already carries the Cauchy property:
-- the two tail values are compared through the limit at one level, and
-- two tolerances of d * half are absorbed by d.
--
-- 正则层上的收敛已经携带柯西性质：两个尾值经由同一层上的极限比较，
-- 两个 d * half 的容差被 d 吸收。
CauchyR-of-RegTendsto : {f : ℕ → RealI} {L : RealI} → RegTendsto f L → CauchyR f
CauchyR-of-RegTendsto {f} {L} rt d 0<d =
  let 0<e : 0ℚ < d * half
      0<e = positive⁻¹ (d * half)
              {{pos*pos⇒pos d {{positive 0<d}} half {{positive 0<half}}}}
      t = proj₁ (rt (d * half) 0<e)
      εt<e = proj₁ (proj₂ (rt (d * half) 0<e))
      N = proj₁ (proj₂ (proj₂ (rt (d * half) 0<e)))
      h = proj₂ (proj₂ (proj₂ (rt (d * half) 0<e)))
      εt<d : ε t < d
      εt<d = <-trans εt<e (halveQ-lt d 0<d)
  in t , εt<d , N , λ n m n≥N m≥N →
    let p = reg (f n) t
        q = reg L t
        r = reg (f m) t
        h1 : ∣ p - q ∣ < d * half
        h1 = h n n≥N
        h2 : ∣ r - q ∣ < d * half
        h2 = h m m≥N
        h2' : ∣ q - r ∣ < d * half
        h2' = subst (λ z → z < d * half) (abs-swap r q) h2
        tri : ∣ p - r ∣ ≤ ∣ p - q ∣ + ∣ q - r ∣
        tri = subst (λ z → ∣ z ∣ ≤ ∣ p - q ∣ + ∣ q - r ∣)
                    (diff-chain p q r)
                    (∣p+q∣≤∣p∣+∣q∣ (p - q) (q - r))
        lt = +-mono-< h1 h2'
    in subst (λ z → ∣ p - r ∣ < z) (two-half d) (≤-<-trans tri lt)
