------------------------------------------------------------------------
-- Bounds of interval representatives
--
-- 区间代表的有界性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.RepBound where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; suc; s≤s; z≤n) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Properties using () renaming (≤-refl to ≤ℕ-refl)
open import Data.Product using (proj₁)
open import Data.Rational using (0ℚ; 1ℚ; _≤_; _<_; _+_; ∣_∣)
open import Data.Rational.Base using () renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-trans; 0≤∣p∣; ≤-refl; ≤-reflexive; ∣p+q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣
  ; +-mono-<-≤; +-identityˡ; +-comm; <-≤-trans; <-irrefl)
open import Relation.Binary.PropositionalEquality using (subst; cong; refl)

open import Real using (embed; ε; 0≤embed; 2ℚ; embed-mono-≤)
open import Real.Interval using (RealI)
open import Real.Interval.Bounded using (bound; inside)
open import Real.Interval.Kit using (recipPow2-bound)
open import Real.Interval.Rational using (r≤|r|; mag; mag-≤)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.Term using (cosAbs; cosAbs-lt-ε-three)
open import Real.IntervalEquiv using
  (centre; centre-in-l; centre-in-u; width; 0<width)

------------------------------------------------------------------------
-- The centre stays inside the uniform bound
--
-- 中心落在一致界之内

-- The absolute value of a centre at any level is bounded by the uniform
-- bound of the interval, since the centre lies between the endpoints.
--
-- 任何层级的中心其绝对值都被区间的一致界界住，因为中心落在两端点之间。
centre-abs≤bound : (x : RealI) (n : ℕ) → ∣ centre x n ∣ ≤ bound x
centre-abs≤bound x n =
  inside x n (centre x n) (centre-in-l x {n} {n} ≤ℕ-refl)
    (centre-in-u x {n} {n} ≤ℕ-refl)

-- The centre itself is below the uniform bound.
--
-- 中心本身低于一致界。
centre≤bound : (x : RealI) (n : ℕ) → centre x n ≤ bound x
centre≤bound x n = ≤-trans (r≤|r| (centre x n)) (centre-abs≤bound x n)

-- The magnitude of the level-zero endpoints bounds every centre.
--
-- 零层端点量级界住任何层级的中心。
centre-abs≤mag : (x : RealI) (n : ℕ) → ∣ centre x n ∣ ≤ mag (RealI.l x) (RealI.u x)
centre-abs≤mag x n =
  mag-≤ (centre-in-l x {0} {n} z≤n) (centre-in-u x {0} {n} z≤n)

-- The centre stays below two whenever the endpoint magnitude does.
--
-- 端点量级不过二则中心之模不过二。
abs-centre≤two-mag : (x : RealI) (n : ℕ) → mag (RealI.l x) (RealI.u x) ≤ 2ℚ
                   → ∣ centre x n ∣ ≤ 2ℚ
abs-centre≤two-mag x n xm = ≤-trans (centre-abs≤mag x n) xm

-- The endpoint sum has the width as a lower bound.
--
-- 端点绝对值之和以区间宽度为下界。
width≤endpoint-sum : (x : RealI) → width x 0 ≤ ∣ RealI.u x ∣ + ∣ RealI.l x ∣
width≤endpoint-sum x =
  begin≤ width x 0                    ≤⟨ r≤|r| (width x 0) ⟩
          ∣ width x 0 ∣               ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (RealI.u x) (neg (RealI.l x)) ⟩
          ∣ RealI.u x ∣ + ∣ neg (RealI.l x) ∣
                                      ≤⟨ ≤-reflexive (cong (∣ RealI.u x ∣ +_) (∣-p∣≡∣p∣ (RealI.l x))) ⟩
          ∣ RealI.u x ∣ + ∣ RealI.l x ∣
                                      ≤∎

-- The endpoint sum is strictly positive, since the interval has positive width.
--
-- 因为区间宽度为正，端点绝对值之和严格为正。
0<endpoint-sum : (x : RealI) → 0ℚ < ∣ RealI.l x ∣ + ∣ RealI.u x ∣
0<endpoint-sum x =
  subst (λ z → 0ℚ < z) (+-comm (∣ RealI.u x ∣) (∣ RealI.l x ∣))
    (<-≤-trans (0<width x) (width≤endpoint-sum x))

-- The uniform bound is strictly above one.
--
-- 一致界严格大于一。
one<bound : (x : RealI) → 1ℚ < bound x
one<bound x =
  subst (λ z → z < (∣ RealI.l x ∣ + ∣ RealI.u x ∣) + 1ℚ) (+-identityˡ 1ℚ)
    (+-mono-<-≤ (0<endpoint-sum x) (≤-refl {1ℚ}))

-- The unit window of the uniform bound is empty for every representative.
--
-- 一切代表的一致界都取不到单位窗口。
bound-one-impossible : (x : RealI) → bound x ≤ 1ℚ → ⊥
bound-one-impossible x b = <-irrefl refl (<-≤-trans (one<bound x) b)

------------------------------------------------------------------------
-- Cosine coefficients of a bounded representative
--
-- 有界代表的余弦系数

-- A representative whose uniform bound stays below three has every cosine
-- coefficient from index three on below the k-th precision.
--
-- 一致界不超过三的代表，其三以上的每个余弦系数都落在第 k 层精度之下。
cosAbs-centre-lt : (x : RealI) (xb : bound x ≤ embed 3) (k m : ℕ)
  → proj₁ (recipPow2-bound (embed 9) (0≤embed 9) k) ≤ℕ m
  → cosAbs ∣ centre x m ∣ (suc (suc (suc m))) < ε k
cosAbs-centre-lt x xb k m N≤m =
  cosAbs-lt-ε-three ∣ centre x m ∣ (0≤∣p∣ (centre x m))
    (≤-trans (centre-abs≤bound x m) xb) k m N≤m

-- The absolute centre is non-negative, which the cosine series needs as
-- its lower domain bound.
--
-- 中心绝对值非负，这是余弦级数所需的下域界。
abs-centre-nonNeg : (x : RealI) (n : ℕ) → 0ℚ ≤ ∣ centre x n ∣
abs-centre-nonNeg x n = 0≤∣p∣ (centre x n)

-- A uniform bound of two is in particular below the wide constant three.
--
-- 一致界不超过二自然也不超过宽常数三。
bound-two-three : (x : RealI) → bound x ≤ 2ℚ → bound x ≤ embed 3
bound-two-three x xb = ≤-trans xb (embed-mono-≤ {2} {3} (s≤s (s≤s z≤n)))
