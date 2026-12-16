------------------------------------------------------------------------
-- Factorials dominate powers of four
--
-- 阶乘压过四的幂
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.FactDecay where

open import Data.Nat using (ℕ; zero; suc; _^_; _∸_; z≤n; s≤s)
  renaming (_≤_ to _≤ℕ_; _+_ to _+ℕ_; _*_ to _ℕ*_)
open import Data.Nat.Properties as NP using
  (≤-trans; ≤-reflexive; +-comm; m≤m+n; m≤n+m; n≤1+n)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _*_; _<_; _+_)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; <⇒≤; *-comm; positive⁻¹; _<?_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)

open import Real using (embed; embed-*-hom; embed-mono-≤; 0≤embed)
open import Real.Interval.Exp.Factorial using
  (prod; prod-suc; prod-pos; invProd; invProd-nonNeg; prod-invProd; prod-nonZero)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; pow2-ge-add2; coef-le-pow4)
open import Real.Interval.Reasoning

------------------------------------------------------------------------
-- The factorial is positive
--
-- 阶乘为正

-- The factorial never vanishes, read off its positivity.
--
-- 阶乘永不为零，由其正性读出。
prod-nonNeg : (k : ℕ) → 0ℚ ≤ prod k
prod-nonNeg k = <⇒≤ (positive⁻¹ (prod k) {{prod-pos k}})

------------------------------------------------------------------------
-- The base case
--
-- 基例

-- Eleven factorial already exceeds four to the eleventh.
--
-- 十一的阶乘已经超过四的十一次幂。
factorial-base : embed (4 ^ 11) ≤ prod 11
factorial-base = <⇒≤ (from-yes (embed (4 ^ 11) <? prod 11))

------------------------------------------------------------------------
-- Elementary naturals
--
-- 初等自然数

-- Four is below eleven.
--
-- 四低于十一。
four≤eleven : 4 ≤ℕ 11
four≤eleven = s≤s (s≤s (s≤s (s≤s z≤n)))

-- Eleven sits below every shifted copy of itself.
--
-- 十一低于它自己的每个平移。
eleven≤sum : (j : ℕ) → 11 ≤ℕ j +ℕ 11
eleven≤sum j =
  NP.≤-trans (NP.m≤m+n 11 j) (NP.≤-reflexive (NP.+-comm 11 j))

-- Four stays below every sufficiently late index.
--
-- 四始终低于每个足够靠后的下标。
four≤late : (j : ℕ) → 4 ≤ℕ suc (j +ℕ 11)
four≤late j =
  NP.≤-trans four≤eleven
    (NP.≤-trans (eleven≤sum j) (NP.n≤1+n (j +ℕ 11)))

------------------------------------------------------------------------
-- The induction
--
-- 归纳

-- Four to the power of the late index is dominated by the factorial there.
--
-- 四的晚下标次幂被该处的阶乘压住。
pow4-le-prod : (j : ℕ) → embed (4 ^ (j +ℕ 11)) ≤ prod (j +ℕ 11)
pow4-le-prod zero = factorial-base
pow4-le-prod (suc j) =
  begin≤ embed (4 ^ (suc j +ℕ 11))
    ≈⟨ embed-*-hom 4 (4 ^ (j +ℕ 11)) ⟩
  embed 4 * embed (4 ^ (j +ℕ 11))
    ≤⟨ *-mono-≤-nonNeg (0≤embed 4) (≤-refl {x = embed 4})
        (0≤embed (4 ^ (j +ℕ 11))) (pow4-le-prod j) ⟩
  embed 4 * prod (j +ℕ 11)
    ≤⟨ *-mono-≤-nonNeg (0≤embed 4) (embed-mono-≤ (four≤late j))
        (prod-nonNeg (j +ℕ 11)) (≤-refl {x = prod (j +ℕ 11)}) ⟩
  embed (suc (j +ℕ 11)) * prod (j +ℕ 11)
    ≈⟨ *-comm (embed (suc (j +ℕ 11))) (prod (j +ℕ 11)) ⟩
  prod (j +ℕ 11) * embed (suc (j +ℕ 11))
    ≈⟨ sym (prod-suc (j +ℕ 11)) ⟩
  prod (suc j +ℕ 11)
  ≤∎

-- The coefficient is below the factorial itself.
--
-- 系数低于阶乘本身。
coef-le-prod : (m : ℕ) → 11 ≤ℕ m
             → embed ((m +ℕ 2) ℕ* 2 ^ m) ≤ prod m
coef-le-prod m h =
  Data.Rational.Properties.≤-trans (embed-mono-≤ (coef-le-pow4 m (pow2-ge-add2 m (NP.≤-trans (s≤s (s≤s z≤n)) h))))
    (begin≤ embed (4 ^ m)
    ≈⟨ cong (λ z → embed (4 ^ z)) (sym (NP.m∸n+n≡m h)) ⟩
    embed (4 ^ ((m ∸ 11) +ℕ 11))
    ≤⟨ pow4-le-prod (m ∸ 11) ⟩
    prod ((m ∸ 11) +ℕ 11)
    ≤⟨ Data.Rational.Properties.≤-refl ⟩≈[ cong prod (NP.m∸n+n≡m h) ])

-- With the factorial reciprocal the coefficient is at most one.
--
-- 乘以阶乘倒数后系数至多为一。
coef-invProd≤1 : (m : ℕ) → 11 ≤ℕ m
               → embed ((m +ℕ 2) ℕ* 2 ^ m) * invProd m ≤ 1ℚ
coef-invProd≤1 m h =
  Data.Rational.Properties.≤-trans (*-mono-≤-nonNeg (0≤embed ((m +ℕ 2) ℕ* 2 ^ m)) (coef-le-prod m h)
             (invProd-nonNeg m) Data.Rational.Properties.≤-refl)
    (Data.Rational.Properties.≤-reflexive (prod-invProd m))
