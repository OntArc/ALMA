------------------------------------------------------------------------
-- Coefficient stepping and geometric budgets
--
-- 系数步进与几何预算
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosCoeff where

open import Data.Nat using
  (ℕ; zero; suc; z≤n; s≤s; _^_; NonZero; pred; ≢-nonZero)
  renaming (_+_ to _+ℕ_; _*_ to _*ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; proj₁; proj₂; _,_)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; -_; _*_; _≤_; _<_; ∣_∣; nonNegative)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-<-trans; ≤-reflexive; ≤-total; <⇒≤; +-mono-≤; +-identityˡ
  ; +-assoc; +-identityʳ; *-assoc; *-identityˡ; *-identityʳ; *-zeroˡ; *-zeroʳ
  ; *-comm; *-distribʳ-+; *-distribˡ-+; +-comm; neg-antimono-≤; ∣p∣≡p∨∣p∣≡-p
  ; ∣p+q∣≤∣p∣+∣q∣; ∣p*q∣≡∣p∣*∣q∣; +-inverseʳ; ∣-p∣≡∣p∣; <-irrefl
  ; 0≤p⇒∣p∣≡p; 0≤∣p∣; *-monoʳ-≤-nonNeg; *-monoˡ-≤-nonNeg; *-cancelˡ-≤-pos
  ; neg-distribʳ-*; <-≤-trans; neg-distribˡ-*; neg-distrib-+; ⊔-lub)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using
  (0≤1; 0<1; neg-sub; sub-shift-cancel; swap-mid; flip3; sub-add-split
  ; neg-involutive; neg-0)
open import Real using
  (CauchySeq; ε; 0<ε; embed; 0≤embed; 2ℚ; 2ℚ≡1+1; half; _s≈_; embed-*-hom
  ; embed-+-hom; embed-mono-≤; embed-suc-pos)
open import Real.IntervalEquiv using (centre; recipPow2)
open import Real.Interval using (RealI)
open import Real.Interval.Bounded using (bound; m≤m+nℚ)
open import Real.Interval.Exp.Factorial using
  (invProd; invProd-suc; embed-ε; invProd-nonNeg)
open import Real.Interval.Kit using
  (recipPow2-bound; two-half; *-mono-≤-nonNeg; 2ℚ*half≡1; 0≤half; 1-half≡half
  ; half+half≡1; abs-swap)
open import Real.Interval.Mul.Core using (half*half≤half)
open import Real.Interval.Rational using (r≤|r|; powQ; mag; mag-≤)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎; _≤⟨_⟩≈[_]; _≤⟨_⟩<[_]; _≤⟨_⟩≤⟨_⟩<[_])
open import Real.Interval.Reasoning.Nat using (beginℕ≤_; _≤ℕ⟨_⟩_; _≤ℕ∎)
open import Real.Interval.Series.SumTools using
  (sumTo; sumTo-mono; sumTo-scale; sumTo-abs)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Trig.Step using (powQ-add; powQ-mul)
open import Real.Interval.Trig.Term using
  (cosAbs; cosIdx; cosIdx-eq; cosAbs-nonNeg; cosAbs-geo-three)
open import Real.Interval.Trig.CosSeqCore
open import Real.Interval.Trig.CosRep
open import Real.Interval.WeakArith using (half*recipPow2)

------------------------------------------------------------------------
-- Halving arithmetic for the coefficient step
--
-- 系数步进的对半算术

-- Four times the offset by three stays below the product of the two
-- prior offsets once the index has reached four.
--
-- 下标到四之后，四倍的加三偏移低于两个前偏移之积。
step-arith : (j : ℕ) → 4 ≤ℕ j → 4 *ℕ (j +ℕ 3) ≤ℕ (j +ℕ 2) *ℕ (j +ℕ 1)
step-arith j 4≤j =
  beginℕ≤ 4 *ℕ (j +ℕ 3)
    ≤ℕ⟨ NP.≤-reflexive (trans (cong (4 *ℕ_) (sym (NP.+-assoc j 1 2)))
           (NP.*-distribˡ-+ 4 (j +ℕ 1) 2)) ⟩
  4 *ℕ (j +ℕ 1) +ℕ 8
    ≤ℕ⟨ NP.+-mono-≤ {4 *ℕ (j +ℕ 1)} {4 *ℕ (j +ℕ 1)} {8} {2 *ℕ (j +ℕ 1)}
           (NP.≤-refl {4 *ℕ (j +ℕ 1)})
           (NP.*-mono-≤ {2} {2} {4} {j +ℕ 1} NP.≤-refl
             (NP.≤-trans 4≤j (NP.m≤m+n j 1))) ⟩
  4 *ℕ (j +ℕ 1) +ℕ 2 *ℕ (j +ℕ 1)
    ≤ℕ⟨ NP.≤-reflexive (sym (NP.*-distribʳ-+ (j +ℕ 1) 4 2)) ⟩
  (4 +ℕ 2) *ℕ (j +ℕ 1)
    ≤ℕ⟨ NP.*-mono-≤ {4 +ℕ 2} {j +ℕ 2} {j +ℕ 1} {j +ℕ 1}
           (NP.+-mono-≤ {4} {j} {2} {2} 4≤j (NP.≤-refl {2}))
           (NP.≤-refl {j +ℕ 1}) ⟩
  (j +ℕ 2) *ℕ (j +ℕ 1)
  ≤ℕ∎

-- The same bound at the rational level, read through the embedding.
--
-- 同一界在有理数层经嵌入读出。
step-bound : (j : ℕ) → 4 ≤ℕ j
          → embed 4 * embed (j +ℕ 3) ≤ embed (j +ℕ 2) * embed (j +ℕ 1)
step-bound j 4≤j =
  begin≤ embed 4 * embed (j +ℕ 3)
    ≈⟨ sym (embed-*-hom 4 (j +ℕ 3)) ⟩
  embed (4 *ℕ (j +ℕ 3))
    ≤⟨ embed-mono-≤ (step-arith j 4≤j) ⟩
  embed ((j +ℕ 2) *ℕ (j +ℕ 1))
    ≈⟨ embed-*-hom (j +ℕ 2) (j +ℕ 1) ⟩
  embed (j +ℕ 2) * embed (j +ℕ 1)
  ≤∎

------------------------------------------------------------------------
-- The halving core of the coefficient step
--
-- 系数步进的对半核

-- Two halves and the precision factor regroup to the step bound.
--
-- 两个一半与精度因子重新结合成步进界。
half-e1 : (j : ℕ) → 2ℚ * (embed (j +ℕ 3) * 2ℚ * ε j)
  ≡ (embed 4 * embed (j +ℕ 3)) * ε j
half-e1 j = begin
    2ℚ * (embed (j +ℕ 3) * 2ℚ * ε j)
      ≡⟨ sym (*-assoc 2ℚ (embed (j +ℕ 3) * 2ℚ) (ε j)) ⟩
    (2ℚ * (embed (j +ℕ 3) * 2ℚ)) * ε j
      ≡⟨ cong (_* ε j) (sym (*-assoc 2ℚ (embed (j +ℕ 3)) 2ℚ)) ⟩
    ((2ℚ * embed (j +ℕ 3)) * 2ℚ) * ε j
      ≡⟨ cong (_* ε j) (*-comm (2ℚ * embed (j +ℕ 3)) 2ℚ) ⟩
    (2ℚ * (2ℚ * embed (j +ℕ 3))) * ε j
      ≡⟨ cong (_* ε j) (sym (*-assoc 2ℚ 2ℚ (embed (j +ℕ 3)))) ⟩
    ((2ℚ * 2ℚ) * embed (j +ℕ 3)) * ε j
      ≡⟨ cong (λ z → (z * embed (j +ℕ 3)) * ε j) (sym (embed-*-hom 2 2)) ⟩
    ((embed 4 * embed (j +ℕ 3)) * ε j) ∎

-- Twice a half recovers the unit at the next index.
--
-- 两倍一半在下一层下标处还原为单位。
half-e2 : (j : ℕ) → 2ℚ * (half * embed (j +ℕ 2)) ≡ embed (j +ℕ 2)
half-e2 j = begin
    2ℚ * (half * embed (j +ℕ 2))
      ≡⟨ sym (*-assoc 2ℚ half (embed (j +ℕ 2))) ⟩
    (2ℚ * half) * embed (j +ℕ 2)
      ≡⟨ cong (_* embed (j +ℕ 2)) 2ℚ*half≡1 ⟩
    1ℚ * embed (j +ℕ 2)
      ≡⟨ *-identityˡ (embed (j +ℕ 2)) ⟩
    embed (j +ℕ 2) ∎

-- The precision factor absorbs the next index.
--
-- 精度因子吸收下一层下标。
half-e3 : (j : ℕ) → (embed (j +ℕ 2) * embed (j +ℕ 1)) * ε j ≡ embed (j +ℕ 2)
half-e3 j = begin
    (embed (j +ℕ 2) * embed (j +ℕ 1)) * ε j
      ≡⟨ *-assoc (embed (j +ℕ 2)) (embed (j +ℕ 1)) (ε j) ⟩
    embed (j +ℕ 2) * (embed (j +ℕ 1) * ε j)
      ≡⟨ cong (embed (j +ℕ 2) *_)
           (trans (cong (λ z → z * ε j) (cong embed (NP.+-comm j 1))) (embed-ε j)) ⟩
    embed (j +ℕ 2) * 1ℚ
      ≡⟨ *-identityʳ (embed (j +ℕ 2)) ⟩
    embed (j +ℕ 2) ∎

-- Two quarters of the step bound give one half once the precision is
-- folded in.
--
-- 步进界的两个四分之一在并入精度之后合为一个半。
half-core : (j : ℕ) → 4 ≤ℕ j
          → embed (j +ℕ 3) * 2ℚ * ε j ≤ half * embed (j +ℕ 2)
half-core j 4≤j = *-cancelˡ-≤-pos 2ℚ {{embed-suc-pos {1}}}
  (begin≤ (2ℚ * (embed (j +ℕ 3) * 2ℚ * ε j))
  ≈⟨ half-e1 j ⟩
  (embed 4 * embed (j +ℕ 3)) * ε j
  ≤⟨ *-monoʳ-≤-nonNeg (ε j) {{nonNegative (<⇒≤ (0<ε j))}} (step-bound j 4≤j) ⟩
  (embed (j +ℕ 2) * embed (j +ℕ 1)) * ε j
  ≤⟨ ≤-reflexive (half-e3 j) ⟩
  embed (j +ℕ 2)
  ≤⟨ ≤-refl ⟩≈[ sym (half-e2 j) ])

------------------------------------------------------------------------
-- The coefficient step halves
--
-- 系数步进的对半

-- The advanced coefficient factorises into the step factor and the current
-- coefficient factors.
--
-- 前进后的系数分解为步进因子与当前系数因子之积。
coef-step-eL : (j : ℕ)
  → embed ((j +ℕ 3) *ℕ 2 ^ suc j) * invProd (suc j)
  ≡ (embed (j +ℕ 3) * 2ℚ * ε j) * (embed (2 ^ j) * invProd j)
coef-step-eL j = begin
    embed ((j +ℕ 3) *ℕ 2 ^ suc j) * invProd (suc j)
      ≡⟨ cong (λ z → z * invProd (suc j))
           (cong embed (cong ((j +ℕ 3) *ℕ_) (NP.*-comm 2 (2 ^ j)))) ⟩
    embed ((j +ℕ 3) *ℕ (2 ^ j *ℕ 2)) * invProd (suc j)
      ≡⟨ cong (λ z → embed ((j +ℕ 3) *ℕ (2 ^ j *ℕ 2)) * z)
           (sym (invProd-suc j)) ⟩
    embed ((j +ℕ 3) *ℕ (2 ^ j *ℕ 2)) * (invProd j * ε j)
      ≡⟨ cong (λ z → z * (invProd j * ε j))
           (trans (embed-*-hom (j +ℕ 3) (2 ^ j *ℕ 2))
                  (cong (embed (j +ℕ 3) *_) (embed-*-hom (2 ^ j) 2))) ⟩
    (embed (j +ℕ 3) * (embed (2 ^ j) * 2ℚ)) * (invProd j * ε j)
      ≡⟨ cong (λ z → z * (invProd j * ε j))
           (sym (*-assoc (embed (j +ℕ 3)) (embed (2 ^ j)) 2ℚ)) ⟩
    ((embed (j +ℕ 3) * embed (2 ^ j)) * 2ℚ) * (invProd j * ε j)
      ≡⟨ cong (λ z → z * (invProd j * ε j))
           (flip3 (embed (j +ℕ 3)) (embed (2 ^ j)) 2ℚ) ⟩
    ((embed (j +ℕ 3) * 2ℚ) * embed (2 ^ j)) * (invProd j * ε j)
      ≡⟨ cong (λ z → ((embed (j +ℕ 3) * 2ℚ) * embed (2 ^ j)) * z)
           (*-comm (invProd j) (ε j)) ⟩
    ((embed (j +ℕ 3) * 2ℚ) * embed (2 ^ j)) * (ε j * invProd j)
      ≡⟨ swap-mid (embed (j +ℕ 3) * 2ℚ) (embed (2 ^ j)) (ε j) (invProd j) ⟩
    (embed (j +ℕ 3) * 2ℚ * ε j) * (embed (2 ^ j) * invProd j) ∎

-- The trailing product factorises the same way.
--
-- 尾部乘积亦作同样的分解。
coef-step-eR : (j : ℕ)
  → half * (embed ((j +ℕ 2) *ℕ 2 ^ j) * invProd j)
  ≡ (half * embed (j +ℕ 2)) * (embed (2 ^ j) * invProd j)
coef-step-eR j = begin
    half * (embed ((j +ℕ 2) *ℕ 2 ^ j) * invProd j)
      ≡⟨ cong (λ z → half * (z * invProd j)) (embed-*-hom (j +ℕ 2) (2 ^ j)) ⟩
    half * ((embed (j +ℕ 2) * embed (2 ^ j)) * invProd j)
      ≡⟨ cong (half *_) (*-assoc (embed (j +ℕ 2)) (embed (2 ^ j)) (invProd j)) ⟩
    half * (embed (j +ℕ 2) * (embed (2 ^ j) * invProd j))
      ≡⟨ sym (*-assoc half (embed (j +ℕ 2)) (embed (2 ^ j) * invProd j)) ⟩
    (half * embed (j +ℕ 2)) * (embed (2 ^ j) * invProd j) ∎

-- The current coefficient factors are non-negative.
--
-- 当前系数因子非负。
coef-step-nonNeg : (j : ℕ) → 0ℚ ≤ embed (2 ^ j) * invProd j
coef-step-nonNeg j =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = embed (2 ^ j)} {b = 0ℚ} {b' = invProd j}
      (≤-refl {0ℚ}) (0≤embed (2 ^ j)) (≤-refl {0ℚ}) (invProd-nonNeg j))

-- Advancing the coefficient index divides the series term by two once the
-- precision factor is set aside.
--
-- 系数下标前进一步，级数项在撇开精度因子之后至多减半。
coef-halve : (j : ℕ) → 4 ≤ℕ j
           → embed ((j +ℕ 3) *ℕ 2 ^ suc j) * invProd (suc j)
             ≤ half * (embed ((j +ℕ 2) *ℕ 2 ^ j) * invProd j)
coef-halve j 4≤j =
  begin≤ embed ((j +ℕ 3) *ℕ 2 ^ suc j) * invProd (suc j)
  ≈⟨ coef-step-eL j ⟩
  (embed (j +ℕ 3) * 2ℚ * ε j) * (embed (2 ^ j) * invProd j)
  ≤⟨ *-monoʳ-≤-nonNeg (embed (2 ^ j) * invProd j)
       {{nonNegative (coef-step-nonNeg j)}} (half-core j 4≤j) ⟩
  (half * embed (j +ℕ 2)) * (embed (2 ^ j) * invProd j)
  ≤⟨ ≤-refl ⟩≈[ sym (coef-step-eR j) ]

------------------------------------------------------------------------
-- Geometric decay of the coefficient
--
-- 系数的几何衰减

-- The rational value of the pair coefficient at a given index.
--
-- 给定下标处的对系数之有理数值。
pairCoefQ : ℕ → ℚ
pairCoefQ j = embed ((j +ℕ 2) *ℕ 2 ^ j) * invProd j

-- The successor index rewrites the coefficient at the next index.
--
-- 后继下标把系数改写成下一层下标的形状。
pairCoefQ-suc : (j : ℕ)
              → pairCoefQ (suc j)
                ≡ embed ((j +ℕ 3) *ℕ 2 ^ suc j) * invProd (suc j)
pairCoefQ-suc j =
  cong (λ z → embed (z *ℕ 2 ^ suc j) * invProd (suc j))
       (sym (NP.+-suc j 2))

-- Iterating the halving step splits off a power of one half.
--
-- 迭代对半步进，每走一步就拆出一个二分幂。
coef-decay : (j : ℕ) → 4 ≤ℕ j → (N : ℕ)
           → pairCoefQ (j +ℕ N) ≤ powQ half N * pairCoefQ j
coef-decay j 4≤j zero =
  ≤-trans (≤-reflexive (cong pairCoefQ (NP.+-identityʳ j)))
          (≤-reflexive (sym (*-identityˡ (pairCoefQ j))))
coef-decay j 4≤j (suc N) =
  begin≤ pairCoefQ (j +ℕ suc N)
  ≈⟨ cong pairCoefQ (NP.+-suc j N) ⟩
  pairCoefQ (suc (j +ℕ N))
  ≤⟨ ≤-trans (≤-reflexive (pairCoefQ-suc (j +ℕ N)))
       (coef-halve (j +ℕ N) (NP.≤-trans 4≤j (NP.m≤m+n j N))) ⟩
  half * pairCoefQ (j +ℕ N)
  ≤⟨ *-monoˡ-≤-nonNeg half {{nonNegative 0≤half}} (coef-decay j 4≤j N) ⟩
  half * (powQ half N * pairCoefQ j)
  ≤⟨ ≤-refl ⟩≈[ sym (*-assoc half (powQ half N) (pairCoefQ j)) ]

------------------------------------------------------------------------
-- The truncated geometric sum of halves
--
-- 二分的截断几何和

-- The partial sum of the halving powers up to a given index.
--
-- 二分幂到给定下标的截断和。
halfPowSum : ℕ → ℚ
halfPowSum zero    = powQ half 0
halfPowSum (suc N) = halfPowSum N + powQ half (suc N)

-- Every halving power is nonnegative.
--
-- 每个二分幂都非负。
0≤powQ : (N : ℕ) → 0ℚ ≤ powQ half N
0≤powQ zero = <⇒≤ 0<1
0≤powQ (suc N) =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
          (*-mono-≤-nonNeg {a = 0ℚ} {a' = half} {b = 0ℚ} {b' = powQ half N}
            (≤-refl {0ℚ}) 0≤half (≤-refl {0ℚ}) (0≤powQ N))

-- Two copies of the next power add back to the current one.
--
-- 下一层幂的两份加回当前这一层。
two-half-pow : (N : ℕ) → powQ half (suc N) + powQ half (suc N) ≡ powQ half N
two-half-pow N = begin
  powQ half (suc N) + powQ half (suc N)
    ≡⟨ cong₂ _+_ (*-comm half (powQ half N)) (*-comm half (powQ half N)) ⟩
  powQ half N * half + powQ half N * half
    ≡⟨ two-half (powQ half N) ⟩
  powQ half N ∎

-- The partial sum plus its own top power is two.
--
-- 截断和加上它自己的最高次幂等于二。
halfPowSum-sum : (N : ℕ) → halfPowSum N + powQ half N ≡ 2ℚ
halfPowSum-sum zero = sym 2ℚ≡1+1
halfPowSum-sum (suc N) = begin
  halfPowSum (suc N) + powQ half (suc N)
    ≡⟨ +-assoc (halfPowSum N) (powQ half (suc N)) (powQ half (suc N)) ⟩
  halfPowSum N + (powQ half (suc N) + powQ half (suc N))
    ≡⟨ cong (halfPowSum N +_) (two-half-pow N) ⟩
  halfPowSum N + powQ half N
    ≡⟨ halfPowSum-sum N ⟩
  2ℚ ∎

-- The partial sum never exceeds two.
--
-- 截断和永不超过二。
halfPowSum-bound : (N : ℕ) → halfPowSum N ≤ 2ℚ
halfPowSum-bound N =
  begin≤ halfPowSum N
  ≈⟨ sym (+-identityʳ (halfPowSum N)) ⟩
  halfPowSum N + 0ℚ
  ≤⟨ +-mono-≤ (≤-refl {halfPowSum N}) (0≤powQ N) ⟩
  halfPowSum N + powQ half N
  ≤⟨ ≤-refl ⟩≈[ halfPowSum-sum N ]

------------------------------------------------------------------------
-- Sums of coefficient tails
--
-- 系数尾部求和

-- The finite sum of the halving powers is the partial geometric sum.
--
-- 二分幂的有限和就是截断几何和。
sumTo-pow : (N : ℕ) → sumTo (λ i → powQ half i) N ≡ halfPowSum N
sumTo-pow zero = refl
sumTo-pow (suc N) =
  cong (λ z → z + powQ half (suc N)) (sumTo-pow N)

-- The pair coefficient is nonnegative at every index.
--
-- 对系数在每个下标处都非负。
0≤pairCoefQ : (m : ℕ) → 0ℚ ≤ pairCoefQ m
0≤pairCoefQ m =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
          (*-mono-≤-nonNeg
            {a = 0ℚ} {a' = embed ((m +ℕ 2) *ℕ 2 ^ m)}
            {b = 0ℚ} {b' = invProd m}
            (≤-refl {0ℚ}) (0≤embed ((m +ℕ 2) *ℕ 2 ^ m)) (≤-refl {0ℚ}) (invProd-nonNeg m))

-- The coefficient tail sums to at most twice its leading term.
--
-- 系数尾部的和不超过其首项的两倍。
geo-sum : (m : ℕ) → 4 ≤ℕ m → (N : ℕ)
        → sumTo (λ i → pairCoefQ (m +ℕ i)) N ≤ 2ℚ * pairCoefQ m
geo-sum m 4≤m N =
  begin≤ sumTo (λ i → pairCoefQ (m +ℕ i)) N
  ≤⟨ sumTo-mono (λ i → pairCoefQ (m +ℕ i)) (λ i → powQ half i * pairCoefQ m)
       (λ i → coef-decay m 4≤m i) N ⟩
  sumTo (λ i → powQ half i * pairCoefQ m) N
  ≈⟨ sumTo-scale (λ i → powQ half i) (pairCoefQ m) N ⟩
  sumTo (λ i → powQ half i) N * pairCoefQ m
  ≈⟨ cong (_* pairCoefQ m) (sumTo-pow N) ⟩
  halfPowSum N * pairCoefQ m
  ≤⟨ *-monoʳ-≤-nonNeg (pairCoefQ m) {{nonNegative (0≤pairCoefQ m)}}
       (halfPowSum-bound N) ⟩
  2ℚ * pairCoefQ m
  ≤∎

-- A nonnegative gap factor rides along the tail bound.
--
-- 非负的间距因子随尾部界一起放大。
geo-sum-mul : (m : ℕ) → 4 ≤ℕ m → (d : ℚ) → 0ℚ ≤ d → (N : ℕ)
            → sumTo (λ i → pairCoefQ (m +ℕ i) * d) N ≤ 2ℚ * pairCoefQ m * d
geo-sum-mul m 4≤m d 0≤d N =
  begin≤ sumTo (λ i → pairCoefQ (m +ℕ i) * d) N
  ≈⟨ sumTo-scale (λ i → pairCoefQ (m +ℕ i)) d N ⟩
  sumTo (λ i → pairCoefQ (m +ℕ i)) N * d
  ≤⟨ *-monoʳ-≤-nonNeg d {{nonNegative 0≤d}} (geo-sum m 4≤m N) ⟩
  2ℚ * pairCoefQ m * d
  ≤∎

-- Embedding one successor plus one yields the embedding of the next one.
--
-- 后继元的嵌入加一等于再后继元的嵌入。
embed-succ-succ : (N : ℕ) → embed (suc N) + 1ℚ ≡ embed (suc (suc N))
embed-succ-succ N = begin
  embed (suc N) + 1ℚ
    ≡⟨ sym (embed-+-hom (suc N) 1) ⟩
  embed (suc N +ℕ 1)
    ≡⟨ cong embed (NP.+-comm (suc N) 1) ⟩
  embed (suc (suc N)) ∎

-- A constant sum equals its term times the number of terms.
--
-- 常数求和等于其项与项数的乘积。
sumTo-const : (c : ℚ) (N : ℕ) → sumTo (λ _ → c) N ≡ embed (suc N) * c
sumTo-const c zero = sym (*-identityˡ c)
sumTo-const c (suc N) = begin
  sumTo (λ _ → c) (suc N)
    ≡⟨ cong (λ z → z + c) (sumTo-const c N) ⟩
  embed (suc N) * c + c
    ≡⟨ cong (λ z → embed (suc N) * c + z) (sym (*-identityˡ c)) ⟩
  embed (suc N) * c + 1ℚ * c
    ≡⟨ sym (*-distribʳ-+ c (embed (suc N)) 1ℚ) ⟩
  (embed (suc N) + 1ℚ) * c
    ≡⟨ cong (λ z → z * c) (embed-succ-succ N) ⟩
  embed (suc (suc N)) * c ∎

-- A dominated sum of absolute values is dominated termwise.
--
-- 绝对值之和被逐点控制时，整体也被控制。
sumTo-abs-le : (f g : ℕ → ℚ) → ((i : ℕ) → ∣ f i ∣ ≤ g i)
             → (N : ℕ) → ∣ sumTo f N ∣ ≤ sumTo g N
sumTo-abs-le f g h N =
  ≤-trans (sumTo-abs f N) (sumTo-mono (λ i → ∣ f i ∣) g h N)

-- A zero-based sum of absolute values is bounded by a pointwise bound.
--
-- 绝对值的零基和被逐点界界定。
sumTo-abs-bound : (g b : ℕ → ℚ) (N : ℕ)
  → (∀ i → ∣ g i ∣ ≤ b i) → sumTo (λ i → ∣ g i ∣) N ≤ sumTo b N
sumTo-abs-bound g b N h = sumTo-mono (λ i → ∣ g i ∣) b h N

-- Two pointwise equal summands give equal finite sums.
--
-- 逐点相等的被加项给出相等的有限和。
sumTo-cong : (f g : ℕ → ℚ) → ((i : ℕ) → f i ≡ g i) → (N : ℕ)
           → sumTo f N ≡ sumTo g N
sumTo-cong f g h zero = h zero
sumTo-cong f g h (suc N) =
  cong₂ _+_ (sumTo-cong f g h N) (h (suc N))

-- Two index steps halve the coefficient twice, so the pair coefficient
-- decays geometrically with ratio one quarter.
--
-- 每跨两步系数对折两次，故对系数以四分之一为比几何衰减。
pairCoefQ-step-two : (j : ℕ) → 4 ≤ℕ j → (i : ℕ)
                   → pairCoefQ (j +ℕ (i +ℕ i))
                   ≤ powQ (half * half) i * pairCoefQ j
pairCoefQ-step-two j 4≤j i =
  ≤-trans (coef-decay j 4≤j (i +ℕ i))
    (≤-reflexive (cong (λ z → z * pairCoefQ j)
      (trans (powQ-add half i i) (sym (powQ-mul half half i)))))

-- The crossing coefficient with a gap factor matches the pair coefficient.
--
-- 带间距因子的跨底数系数与对系数一致。
pairCoefQ-gap : (n : ℕ) (d : ℚ)
              → (embed (pairCoef n) * d) * invProd (cosIdx (pairIdx n))
                ≡ pairCoefQ (cosIdx (pairIdx n)) * d
pairCoefQ-gap n d = begin
  (embed (pairCoef n) * d) * invProd (cosIdx (pairIdx n))
    ≡⟨ *-assoc (embed (pairCoef n)) d (invProd (cosIdx (pairIdx n))) ⟩
  embed (pairCoef n) * (d * invProd (cosIdx (pairIdx n)))
    ≡⟨ cong (embed (pairCoef n) *_) (*-comm d (invProd (cosIdx (pairIdx n)))) ⟩
  embed (pairCoef n) * (invProd (cosIdx (pairIdx n)) * d)
    ≡⟨ sym (*-assoc (embed (pairCoef n)) (invProd (cosIdx (pairIdx n))) d) ⟩
  (embed (pairCoef n) * invProd (cosIdx (pairIdx n))) * d ∎

-- A finite sum of cosine differences is bounded by the sum of the
-- coefficient gaps.
--
-- 余弦项差的有限和被系数间距之和控制。
cosSum-abs-le : (x : RealI) (x2 : bound x ≤ 2ℚ)
                (y : RealI) (y2 : bound y ≤ 2ℚ)
                (m : ℕ) (d : ℚ) (N : ℕ)
              → ((i : ℕ) → ∣ centre x (m +ℕ i) - centre y (m +ℕ i) ∣ ≤ d)
              → ∣ sumTo (λ i → cosTerm x (m +ℕ i) - cosTerm y (m +ℕ i)) N ∣
              ≤ sumTo (λ i → embed (pairCoef (m +ℕ i)) * d
                       * invProd (cosIdx (pairIdx (m +ℕ i)))) N
cosSum-abs-le x x2 y y2 m d N h =
  sumTo-abs-le (λ i → cosTerm x (m +ℕ i) - cosTerm y (m +ℕ i))
    (λ i → embed (pairCoef (m +ℕ i)) * d * invProd (cosIdx (pairIdx (m +ℕ i))))
    (λ i → cosTerm-pair-gap x x2 y y2 (m +ℕ i) d (h i)) N

------------------------------------------------------------------------
-- Index arithmetic for the shifted cosine block
--
-- 余弦块位移的索引算术

-- Rebracketing the offset three across a sum.
--
-- 将偏移三在求和上重新结合。
off-three : (m i : ℕ) → (m +ℕ i) +ℕ 3 ≡ (m +ℕ 3) +ℕ i
off-three m i = begin
  (m +ℕ i) +ℕ 3
    ≡⟨ NP.+-assoc m i 3 ⟩
  m +ℕ (i +ℕ 3)
    ≡⟨ cong (m +ℕ_) (NP.+-comm i 3) ⟩
  m +ℕ (3 +ℕ i)
    ≡⟨ sym (NP.+-assoc m 3 i) ⟩
  (m +ℕ 3) +ℕ i ∎

-- Shuffling a doubled sum into paired halves.
--
-- 将双倍和洗牌为成对的两半。
pair-shuffle : (a i : ℕ) → (a +ℕ i) +ℕ (a +ℕ i) ≡ (a +ℕ a) +ℕ (i +ℕ i)
pair-shuffle a i = begin
  (a +ℕ i) +ℕ (a +ℕ i)
    ≡⟨ NP.+-assoc a i (a +ℕ i) ⟩
  a +ℕ (i +ℕ (a +ℕ i))
    ≡⟨ cong (a +ℕ_) (sym (NP.+-assoc i a i)) ⟩
  a +ℕ ((i +ℕ a) +ℕ i)
    ≡⟨ cong (a +ℕ_) (cong (_+ℕ i) (NP.+-comm i a)) ⟩
  a +ℕ ((a +ℕ i) +ℕ i)
    ≡⟨ cong (a +ℕ_) (NP.+-assoc a i i) ⟩
  a +ℕ (a +ℕ (i +ℕ i))
    ≡⟨ sym (NP.+-assoc a a (i +ℕ i)) ⟩
  (a +ℕ a) +ℕ (i +ℕ i) ∎

-- Two is below any offset sum with three.
--
-- 二不超过任何加三的偏移和。
two≤m3 : (m : ℕ) → 2 ≤ℕ m +ℕ 3
two≤m3 m = NP.≤-trans (s≤s (s≤s z≤n)) (NP.≤-reflexive (sym (NP.+-comm m 3)))

-- The doubled shifted sum is at least four.
--
-- 双倍移位和至少为四。
4≤pair-sum3 : (m : ℕ) → 4 ≤ℕ (3 +ℕ m) +ℕ (3 +ℕ m)
4≤pair-sum3 m =
  NP.+-mono-≤ {2} {3 +ℕ m} {2} {3 +ℕ m} (s≤s (s≤s z≤n)) (s≤s (s≤s z≤n))

-- The cosine index of a pair index is a doubled shifted sum.
--
-- 对索引的余弦索引是双倍移位和。
cosIdx-pair-eq : (n : ℕ) → cosIdx (pairIdx n) ≡ (3 +ℕ n) +ℕ (3 +ℕ n)
cosIdx-pair-eq n = cosIdx-eq (pairIdx n)

-- Shifting three past an offset sum.
--
-- 三在偏移和上可移位。
three-shift : (m i : ℕ) → 3 +ℕ (m +ℕ i) ≡ (3 +ℕ m) +ℕ i
three-shift m i = refl

-- The cosine index of a shifted pair index grows by twice the shift.
--
-- 移位对索引的余弦索引增加两倍位移。
cosIdx-pair-add : (m i : ℕ)
                → cosIdx (pairIdx (m +ℕ i)) ≡ cosIdx (pairIdx m) +ℕ (i +ℕ i)
cosIdx-pair-add m i = begin
  cosIdx (pairIdx (m +ℕ i))
    ≡⟨ cosIdx-pair-eq (m +ℕ i) ⟩
  (3 +ℕ (m +ℕ i)) +ℕ (3 +ℕ (m +ℕ i))
    ≡⟨ cong₂ _+ℕ_ (three-shift m i) (three-shift m i) ⟩
  ((3 +ℕ m) +ℕ i) +ℕ ((3 +ℕ m) +ℕ i)
    ≡⟨ pair-shuffle (3 +ℕ m) i ⟩
  ((3 +ℕ m) +ℕ (3 +ℕ m)) +ℕ (i +ℕ i)
    ≡⟨ sym (cong (_+ℕ (i +ℕ i)) (cosIdx-pair-eq m)) ⟩
  cosIdx (pairIdx m) +ℕ (i +ℕ i) ∎

-- The cosine index of a pair index is at least four.
--
-- 对索引的余弦索引至少为四。
J≥4 : (m : ℕ) → 4 ≤ℕ cosIdx (pairIdx m)
J≥4 m = NP.≤-trans (4≤pair-sum3 m) (NP.≤-reflexive (sym (cosIdx-pair-eq m)))

-- The gap sum equals the pair-coefficient sum.
--
-- 间距和等于对系数和。
gapSum-eq : (m : ℕ) (d : ℚ) (N : ℕ)
          → sumTo (λ i → embed (pairCoef (m +ℕ i)) * d
                   * invProd (cosIdx (pairIdx (m +ℕ i)))) N
          ≡ sumTo (λ i → pairCoefQ (cosIdx (pairIdx (m +ℕ i))) * d) N
gapSum-eq m d N =
  sumTo-cong (λ i → embed (pairCoef (m +ℕ i)) * d * invProd (cosIdx (pairIdx (m +ℕ i))))
    (λ i → pairCoefQ (cosIdx (pairIdx (m +ℕ i))) * d)
    (λ i → pairCoefQ-gap (m +ℕ i) d) N

------------------------------------------------------------------------
-- Quarter geometric budget
--
-- 四分之一几何预算

-- The squared half is nonnegative.
--
-- 半的平方非负。
0≤half² : 0ℚ ≤ half * half
0≤half² = *-mono-≤-nonNeg {0ℚ} {half} {0ℚ} {half}
  (≤-refl {0ℚ}) 0≤half (≤-refl {0ℚ}) 0≤half

-- Powers of a nonnegative base stay nonnegative.
--
-- 非负底的幂保持非负。
0≤powQ-gen : (q : ℚ) → 0ℚ ≤ q → (i : ℕ) → 0ℚ ≤ powQ q i
0≤powQ-gen q 0≤q zero =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg {0ℚ} {1ℚ} {0ℚ} {1ℚ}
      (≤-refl {0ℚ}) (<⇒≤ 0<1) (≤-refl {0ℚ}) (<⇒≤ 0<1))
0≤powQ-gen q 0≤q (suc i) =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg {0ℚ} {q} {0ℚ} {powQ q i}
      (≤-refl {0ℚ}) 0≤q (≤-refl {0ℚ}) (0≤powQ-gen q 0≤q i))

-- Quarter powers are bounded by half powers.
--
-- 四分之一幂被半幂控制。
powQ-quarter-le-half : (i : ℕ) → powQ (half * half) i ≤ powQ half i
powQ-quarter-le-half zero = ≤-refl
powQ-quarter-le-half (suc i) =
  *-mono-≤-nonNeg {half * half} {half} {powQ (half * half) i} {powQ half i}
    0≤half² half*half≤half (0≤powQ-gen (half * half) 0≤half² i) (powQ-quarter-le-half i)

-- The truncated quarter geometric sum is bounded by two.
--
-- 截断的四分之一几何和被二控制。
quarterSum-bound : (N : ℕ) → sumTo (λ i → powQ (half * half) i) N ≤ 2ℚ
quarterSum-bound N =
  begin≤ sumTo (λ i → powQ (half * half) i) N
  ≤⟨ sumTo-mono (λ i → powQ (half * half) i) (λ i → powQ half i)
       (λ i → powQ-quarter-le-half i) N ⟩
  sumTo (λ i → powQ half i) N
  ≤⟨ ≤-reflexive (sumTo-pow N) ⟩
  halfPowSum N
  ≤⟨ halfPowSum-bound N ⟩
  2ℚ
  ≤∎

-- The per-term geometric bound sums up to the block budget.
--
-- 逐项几何界求和得到块预算。
sumTo-budget : (m : ℕ) (d : ℚ) (0≤d : 0ℚ ≤ d) (N : ℕ)
  → sumTo (λ i → embed (pairCoef (m +ℕ i)) * d
           * invProd (cosIdx (pairIdx (m +ℕ i)))) N
  ≤ 2ℚ * pairCoefQ (cosIdx (pairIdx m)) * d
sumTo-budget m d 0≤d N =
  begin≤ sumTo (λ i → embed (pairCoef (m +ℕ i)) * d
           * invProd (cosIdx (pairIdx (m +ℕ i)))) N
  ≤⟨ ≤-reflexive (gapSum-eq m d N) ⟩
  sumTo (λ i → pairCoefQ (cosIdx (pairIdx (m +ℕ i))) * d) N
  ≤⟨ sumTo-mono
       (λ i → pairCoefQ (cosIdx (pairIdx (m +ℕ i))) * d)
       (λ i → powQ (half * half) i * pairCoefQ (cosIdx (pairIdx m)) * d)
       (λ i → *-monoʳ-≤-nonNeg d {{nonNegative 0≤d}}
         (≤-trans (≤-reflexive (cong pairCoefQ (cosIdx-pair-add m i)))
           (pairCoefQ-step-two (cosIdx (pairIdx m)) (J≥4 m) i))) N ⟩
  sumTo (λ i → powQ (half * half) i * pairCoefQ (cosIdx (pairIdx m)) * d) N
  ≈⟨ sumTo-scale (λ i → powQ (half * half) i * pairCoefQ (cosIdx (pairIdx m))) d N ⟩
  sumTo (λ i → powQ (half * half) i * pairCoefQ (cosIdx (pairIdx m))) N * d
  ≈⟨ cong (_* d) (sumTo-scale (λ i → powQ (half * half) i)
       (pairCoefQ (cosIdx (pairIdx m))) N) ⟩
  (sumTo (λ i → powQ (half * half) i) N
     * pairCoefQ (cosIdx (pairIdx m))) * d
  ≤⟨ *-monoʳ-≤-nonNeg d {{nonNegative 0≤d}}
       (*-monoʳ-≤-nonNeg (pairCoefQ (cosIdx (pairIdx m)))
         {{nonNegative (0≤pairCoefQ (cosIdx (pairIdx m)))}}
         (quarterSum-bound N)) ⟩
  (2ℚ * pairCoefQ (cosIdx (pairIdx m))) * d
  ≤∎

-- Absolute partial sums of cosine differences obey the block budget.
--
-- 余弦差部分和的绝对值满足块预算。
cosSum-budget : (x : RealI) (x2 : bound x ≤ 2ℚ)
                (y : RealI) (y2 : bound y ≤ 2ℚ)
                (m : ℕ) (d : ℚ) (0≤d : 0ℚ ≤ d) (N : ℕ)
              → ((i : ℕ) → ∣ centre x (m +ℕ i) - centre y (m +ℕ i) ∣ ≤ d)
              → ∣ sumTo (λ i → cosTerm x (m +ℕ i) - cosTerm y (m +ℕ i)) N ∣
              ≤ 2ℚ * pairCoefQ (cosIdx (pairIdx m)) * d
cosSum-budget x x2 y y2 m d 0≤d N h =
  ≤-trans (cosSum-abs-le x x2 y y2 m d N h) (sumTo-budget m d 0≤d N)

-- Sums of absolute cosine differences obey the block budget.
--
-- 余弦差绝对值之和满足块预算。
cosSum-budget-abs : (x : RealI) (x2 : bound x ≤ 2ℚ)
                    (y : RealI) (y2 : bound y ≤ 2ℚ)
                    (m : ℕ) (d : ℚ) (0≤d : 0ℚ ≤ d) (N : ℕ)
                  → ((i : ℕ) → ∣ centre x (m +ℕ i) - centre y (m +ℕ i) ∣ ≤ d)
                  → sumTo (λ i → ∣ cosTerm x (m +ℕ i) - cosTerm y (m +ℕ i) ∣) N
                  ≤ 2ℚ * pairCoefQ (cosIdx (pairIdx m)) * d
cosSum-budget-abs x x2 y y2 m d 0≤d N h =
  ≤-trans
    (sumTo-abs-bound (λ i → cosTerm x (m +ℕ i) - cosTerm y (m +ℕ i))
      (λ i → embed (pairCoef (m +ℕ i)) * d * invProd (cosIdx (pairIdx (m +ℕ i))))
      N (λ i → cosTerm-pair-gap x x2 y y2 (m +ℕ i) d (h i)))
    (sumTo-budget m d 0≤d N)

------------------------------------------------------------------------
-- Precision-level budget
--
-- 精度层的预算

-- The quarter power is dominated term by term by the dyadic power.
--
-- 四分之一幂逐项被二进幂压住。
powQ-halfSq-le-recipPow2 : (j : ℕ) → powQ (half * half) j ≤ recipPow2 j
powQ-halfSq-le-recipPow2 zero = ≤-refl
powQ-halfSq-le-recipPow2 (suc j) =
  begin≤ powQ (half * half) (suc j)
  ≈⟨ refl ⟩
  (half * half) * powQ (half * half) j
  ≈⟨ *-comm (half * half) (powQ (half * half) j) ⟩
  powQ (half * half) j * (half * half)
  ≤⟨ *-mono-≤-nonNeg (0≤powQ-gen (half * half) 0≤half² j)
       (powQ-halfSq-le-recipPow2 j) 0≤half² half*half≤half ⟩
  recipPow2 j * half
  ≈⟨ trans (*-comm (recipPow2 j) half) (half*recipPow2 j) ⟩
  recipPow2 (suc j)
  ≤∎

-- The pair coefficient decays at the rate of the dyadic factor.
--
-- 对系数按二进因子的速率衰减。
pairCoefQ-le-recipPow2 : (m : ℕ)
  → pairCoefQ (cosIdx (pairIdx m))
  ≤ recipPow2 m * pairCoefQ (cosIdx (pairIdx 0))
pairCoefQ-le-recipPow2 m =
  begin≤ pairCoefQ (cosIdx (pairIdx m))
  ≤⟨ ≤-reflexive (cong pairCoefQ (cosIdx-pair-add 0 m)) ⟩
  pairCoefQ (cosIdx (pairIdx 0) +ℕ (m +ℕ m))
  ≤⟨ pairCoefQ-step-two (cosIdx (pairIdx 0)) (J≥4 0) m ⟩
  powQ (half * half) m * pairCoefQ (cosIdx (pairIdx 0))
  ≤⟨ *-monoʳ-≤-nonNeg (pairCoefQ (cosIdx (pairIdx 0)))
       {{nonNegative (0≤pairCoefQ (cosIdx (pairIdx 0)))}} (powQ-halfSq-le-recipPow2 m) ⟩
  recipPow2 m * pairCoefQ (cosIdx (pairIdx 0))
  ≤∎

-- The coefficient tail scaled by the spacing is bounded by the dyadic tail.
--
-- 系数尾乘上间距被二进尾界界定。
pairCoefQ-budget-le : (M : ℕ) (d : ℚ) (0≤d : 0ℚ ≤ d)
  → (2ℚ * pairCoefQ (cosIdx (pairIdx M))) * d
  ≤ ((2ℚ * pairCoefQ (cosIdx (pairIdx 0))) * d) * recipPow2 M
pairCoefQ-budget-le M d 0≤d =
  begin≤ (2ℚ * pairCoefQ (cosIdx (pairIdx M))) * d
  ≤⟨ *-monoʳ-≤-nonNeg d {{nonNegative 0≤d}}
       (*-monoˡ-≤-nonNeg 2ℚ {{nonNegative 0≤2ℚ}} (pairCoefQ-le-recipPow2 M)) ⟩
  (2ℚ * (recipPow2 M * pairCoefQ (cosIdx (pairIdx 0)))) * d
  ≈⟨ cong (_* d)
       (trans (cong (2ℚ *_) (*-comm (recipPow2 M) (pairCoefQ (cosIdx (pairIdx 0)))))
              (sym (*-assoc 2ℚ (pairCoefQ (cosIdx (pairIdx 0))) (recipPow2 M)))) ⟩
  ((2ℚ * pairCoefQ (cosIdx (pairIdx 0))) * recipPow2 M) * d
  ≈⟨ flip3 (2ℚ * pairCoefQ (cosIdx (pairIdx 0))) (recipPow2 M) d ⟩
  ((2ℚ * pairCoefQ (cosIdx (pairIdx 0))) * d) * recipPow2 M
  ≤∎

-- Twice the leading coefficient scaled by the spacing is non-negative.
--
-- 前导系数的两倍乘以间距非负。
coef2-nonNeg : (d : ℚ) (0≤d : 0ℚ ≤ d)
  → 0ℚ ≤ (2ℚ * pairCoefQ (cosIdx (pairIdx 0))) * d
coef2-nonNeg d 0≤d =
  begin≤ 0ℚ
  ≤⟨ ≤-reflexive (sym (*-zeroˡ 0ℚ)) ⟩
  0ℚ * 0ℚ
  ≤⟨ *-mono-≤-nonNeg
       {a = 0ℚ} {a' = 2ℚ * pairCoefQ (cosIdx (pairIdx 0))} {b = 0ℚ} {b' = d}
       (≤-refl {0ℚ})
       (≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
         (*-mono-≤-nonNeg {a = 0ℚ} {a' = 2ℚ} {b = 0ℚ}
           {b' = pairCoefQ (cosIdx (pairIdx 0))}
           (≤-refl {0ℚ}) 0≤2ℚ (≤-refl {0ℚ}) (0≤pairCoefQ (cosIdx (pairIdx 0)))))
       (≤-refl {0ℚ}) 0≤d ⟩
  (2ℚ * pairCoefQ (cosIdx (pairIdx 0))) * d
  ≤∎

-- The dyadic witness for the scaled leading coefficient.
--
-- 缩放前导系数的二进见证。
budget-eps-wit : (d : ℚ) (0≤d : 0ℚ ≤ d) (k : ℕ)
  → Σ ℕ (λ m → ∀ n → m ≤ℕ n
      → ((2ℚ * pairCoefQ (cosIdx (pairIdx 0))) * d) * recipPow2 n < ε k)
budget-eps-wit d 0≤d k =
  recipPow2-bound ((2ℚ * pairCoefQ (cosIdx (pairIdx 0))) * d)
    (coef2-nonNeg d 0≤d) k

-- A pointwise bounded sum family falls below any precision.
--
-- 逐点有界的和族可被任意精度压住。
budget-eps-of-wit : (B : ℕ → ℕ → ℚ) (d : ℚ) (0≤d : 0ℚ ≤ d) (k : ℕ)
  → (∀ m n → B m n ≤ 2ℚ * pairCoefQ (cosIdx (pairIdx m)) * d)
  → Σ ℕ (λ m → ∀ n → m ≤ℕ n
      → ((2ℚ * pairCoefQ (cosIdx (pairIdx 0))) * d) * recipPow2 n < ε k)
  → Σ ℕ (λ m → ∀ n → B m n < ε k)
budget-eps-of-wit B d 0≤d k hb (M , w) =
  M , λ n →
    begin< B M n
      ≤⟨ hb M n ⟩≤⟨ pairCoefQ-budget-le M d 0≤d ⟩<[
    w M NP.≤-refl ]

-- A pointwise bounded sum family falls below any precision.
--
-- 逐点有界的和族可被任意精度压住。
budget-eps : (B : ℕ → ℕ → ℚ) (d : ℚ) (0≤d : 0ℚ ≤ d) (k : ℕ)
           → (∀ m n → B m n ≤ 2ℚ * pairCoefQ (cosIdx (pairIdx m)) * d)
           → Σ ℕ (λ m → ∀ n → B m n < ε k)
budget-eps B d 0≤d k hb =
  budget-eps-of-wit B d 0≤d k hb (budget-eps-wit d 0≤d k)

-- Absolute partial sums of cosine differences fall below any precision.
--
-- 余弦差部分和的绝对值可被任意精度压住。
cosSum-budget-eps : (x : RealI) (x2 : bound x ≤ 2ℚ)
                    (y : RealI) (y2 : bound y ≤ 2ℚ)
                    (d : ℚ) (0≤d : 0ℚ ≤ d) (k : ℕ)
                  → ((i : ℕ) → ∣ centre x i - centre y i ∣ ≤ d)
                  → Σ ℕ (λ m → ∀ n
                      → ∣ sumTo (λ i → cosTerm x (m +ℕ i) - cosTerm y (m +ℕ i)) n ∣
                        < ε k)
cosSum-budget-eps x x2 y y2 d 0≤d k h =
  budget-eps (λ m n → ∣ sumTo (λ i → cosTerm x (m +ℕ i) - cosTerm y (m +ℕ i)) n ∣)
    d 0≤d k (λ m n → cosSum-budget x x2 y y2 m d 0≤d n (λ i → h (m +ℕ i)))

-- Sums of absolute cosine differences fall below any precision.
--
-- 余弦差绝对值之和可被任意精度压住。
cosSum-budget-abs-eps : (x : RealI) (x2 : bound x ≤ 2ℚ)
                        (y : RealI) (y2 : bound y ≤ 2ℚ)
                        (d : ℚ) (0≤d : 0ℚ ≤ d) (k : ℕ)
                      → ((i : ℕ) → ∣ centre x i - centre y i ∣ ≤ d)
                      → Σ ℕ (λ m → ∀ n
                          → sumTo (λ i → ∣ cosTerm x (m +ℕ i) - cosTerm y (m +ℕ i) ∣) n
                            < ε k)
cosSum-budget-abs-eps x x2 y y2 d 0≤d k h =
  budget-eps (λ m n → sumTo (λ i → ∣ cosTerm x (m +ℕ i) - cosTerm y (m +ℕ i) ∣) n)
    d 0≤d k (λ m n → cosSum-budget-abs x x2 y y2 m d 0≤d n (λ i → h (m +ℕ i)))
