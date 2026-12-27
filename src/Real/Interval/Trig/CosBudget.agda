------------------------------------------------------------------------
-- Budgets for the two-depth diagonal cosine gap
--
-- 对角余弦跨层差界所用的预算

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosBudget where

open import Data.Nat using (ℕ) renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; _+_; _*_; _<_; _-_; ∣_∣)
  renaming (_≤_ to _≤ℚ_)
open import Data.Rational.Base using (nonNegative)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; +-mono-≤; ≤-<-trans; *-monoˡ-≤-nonNeg)
open import Relation.Binary.PropositionalEquality using (cong)
  renaming (trans to ≡-trans)

open import Real using (ε)
open import Real.Interval using (RealI)
open import Real.IntervalEquiv using (centre; recipPow2)
open import Real.Interval.Budget using (gapBudget)
open import Real.Interval.Kit using (recipPow2-mono)
open import Real.Interval.Rational using (0≤sum)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.CosDiagBound using
  (cosDiaSumConst; cosDiaTailConst; 0≤cosDiaSumConst; 0≤cosDiaTailConst)
open import Real.Interval.Trig.CosDiagTail using (cosDiaTerm)
open import Real.CauchyToInterval using (M)
open import Real.Interval.Trig.CosDiag using (cosDia; cosDiaSeq)
open import Real.Interval.Trig.CosDiaClose using
  (cosDiaTerm-gap; regroup; cosDiaCentre; dia-≤)
open import Real.Interval.Trig.CosTotal using (cosBoundN)

------------------------------------------------------------------------
-- Two tails falling under one floor
--
-- 两段尾巴落到同一个地板之下

-- Two tails read at their own depths, each dominated by the same floor,
-- leave the budget shape dominated by the floor.
--
-- 两段尾巴在各自深度上读出、各自被同一地板压住时，预算形状也被该地板压住。
mono-two : (C D S rj rk rN w : ℚ) (0≤C : 0ℚ ≤ℚ C) (0≤D : 0ℚ ≤ℚ D)
         → rj ≤ℚ rN → rk ≤ℚ rN
         → C * rj + (S * w + D * rk) ≤ℚ (C + D) * rN + S * w
mono-two C D S rj rk rN w 0≤C 0≤D rj≤ rk≤ = begin≤
    C * rj + (S * w + D * rk)
      ≤⟨ +-mono-≤ a₁ (+-mono-≤ (≤-refl {S * w}) a₂) ⟩
    C * rN + (S * w + D * rN)
      ≤⟨ ≤-reflexive (regroup C D S rN w) ⟩
    (C + D) * rN + S * w
  ≤∎
  where
  a₁ : C * rj ≤ℚ C * rN
  a₁ = *-monoˡ-≤-nonNeg C {{nonNegative 0≤C}} rj≤

  a₂ : D * rk ≤ℚ D * rN
  a₂ = *-monoˡ-≤-nonNeg D {{nonNegative 0≤D}} rk≤

-- A budget for two distinct depths: one width and one floor level serve
-- every pair of depths beyond the floor.
--
-- 两个不同深度的预算：一个宽度与一个地板层数即可服务地板之后的所有深度对。
gapBudget-two : (C D S : ℚ) (0≤C : 0ℚ ≤ℚ C) (0≤D : 0ℚ ≤ℚ D) (0≤S : 0ℚ ≤ℚ S)
                (k : ℕ)
              → Σ (ℚ × ℕ) (λ (w , N) → (0ℚ < w)
                  × ((j k′ : ℕ) → N ≤ℕ j → N ≤ℕ k′
                     → C * recipPow2 j + (S * w + D * recipPow2 k′) < ε k))
gapBudget-two C D S 0≤C 0≤D 0≤S k =
  let (w , N) , 0<w , bound = gapBudget (C + D) S (0≤sum C D 0≤C 0≤D) 0≤S k
  in (w , N) , 0<w , λ j k′ N≤j N≤k′ →
       ≤-<-trans
         (mono-two C D S (recipPow2 j) (recipPow2 k′) (recipPow2 N) w
           0≤C 0≤D (recipPow2-mono N≤j) (recipPow2-mono N≤k′))
         (bound N NP.≤-refl)

------------------------------------------------------------------------
-- The two-depth term gap falls under any requested precision
--
-- 跨层项差落到任意给定精度之下

-- The diagonal cosine terms at two depths, with centres close at the
-- budget width, differ by less than the k-th precision beyond the floor.
--
-- 对角余弦的两项在两个深度上、中心差不超过预算宽度时，越过地板层数后相差
-- 小于第 k 层精度。
cosDiaTerm-two-mod : (x y : RealI) (k : ℕ)
  → Σ (ℚ × ℕ) (λ (w , N) → (0ℚ < w)
      × ((j k′ : ℕ) → N ≤ℕ j → N ≤ℕ k′
         → ∣ centre x j - centre y k′ ∣ ≤ℚ w
         → ∣ cosDiaTerm x j - cosDiaTerm y k′ ∣ < ε k))
cosDiaTerm-two-mod x y k =
  let (w , N) , 0<w , bound =
        gapBudget-two (cosDiaTailConst x) (cosDiaTailConst y)
          (cosDiaSumConst (cosBoundN x +ℕ cosBoundN y))
          (0≤cosDiaTailConst x) (0≤cosDiaTailConst y)
          (0≤cosDiaSumConst (cosBoundN x +ℕ cosBoundN y)) k
  in (w , N) , 0<w , λ j k′ N≤j N≤k′ hyp →
       ≤-<-trans
         (cosDiaTerm-gap x y w j k′ hyp)
         (bound j k′ N≤j N≤k′)

------------------------------------------------------------------------
-- The sampled centres of the diagonal cosine align
--
-- 对角余弦的采样中心对齐

-- Beyond the budget floor, two sampled centres of the diagonal cosine are
-- as close as the two carriers' own sampled centres are, at any requested
-- precision. Both carriers are arbitrary reals, so rational points are a
-- special case.
--
-- 越过预算地板后，对角余弦的两个采样中心之间的距离，不超过
-- 两个载元自身采样中心的距离，精度任意。两个载元都是任意实数，有理点为
-- 特例。
cosDiaCentre-align : (x y : RealI) (k : ℕ)
  → Σ (ℚ × ℕ) (λ (w , N) → (0ℚ < w)
      × ((n : ℕ) → N ≤ℕ n
         → ∣ centre x (M (cosDiaSeq x) n) - centre y (M (cosDiaSeq y) n) ∣ ≤ℚ w
         → ∣ centre (cosDia x) n - centre (cosDia y) n ∣ < ε k))
cosDiaCentre-align x y k =
  let (w , N) , 0<w , bound = cosDiaTerm-two-mod x y k
  in (w , N) , 0<w , λ n N≤n hyp →
       ≤-<-trans
         (≤-reflexive (cong (λ t → ∣ t ∣)
            (≡-trans
              (cong (λ t → t - centre (cosDia y) n) (cosDiaCentre x n))
              (cong (λ t → cosDiaTerm x (M (cosDiaSeq x) n) - t)
                    (cosDiaCentre y n)))))
         (bound (M (cosDiaSeq x) n) (M (cosDiaSeq y) n)
            (NP.≤-trans N≤n (dia-≤ x n))
            (NP.≤-trans N≤n (dia-≤ y n))
            hyp)
