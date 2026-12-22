------------------------------------------------------------------------
-- A bounded counterexample for the upper triangle
--
-- 上三角的有界反例
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.UpTermNoDecay where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; _∸_)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_; _<_ to _<ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _×_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _*_; _<_; -_; ∣_∣)
open import Data.Rational.Properties using
  (*-zeroˡ; *-zeroʳ; *-identityˡ; *-identityʳ; +-identityˡ; neg-distribˡ-*
  ; ∣-p∣≡∣p∣; <-respˡ-≡; <-asym)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; trans; sym; module ≡-Reasoning)
open ≡-Reasoning

open import Real.Interval.Atan.Core using (sign; sign-abs)
open import Real.Interval.Trig.Coeff using (nsumQ)
open import Real.Interval.Trig.Nsum using (delta₁; nsumQ-delta₁)
open import Real.Interval.Trig.Order using (suc-pred)
open import Real.Interval.Trig.SumShift using (nsumQ-cong)
open import Real.Interval.Trig.SumSquare using (altCoef; up-term)

------------------------------------------------------------------------
-- The bounded coefficients
--
-- 有界系数

-- The coefficient that is one at index one and vanishes elsewhere.
--
-- 在指标一处为一、其余为零的系数。
unit-one : ℕ → ℚ
unit-one zero = 0ℚ
unit-one (suc zero) = 1ℚ
unit-one (suc (suc k)) = 0ℚ

-- The constant unit coefficient.
--
-- 常数单位系数。
unit-all : ℕ → ℚ
unit-all _ = 1ℚ

-- A vanishing coefficient has vanishing signed coefficient.
--
-- 消失的系数其带符号系数也消失。
altCoef-zero : (k : ℕ) → unit-one k ≡ 0ℚ → altCoef unit-one k ≡ 0ℚ
altCoef-zero k h =
  trans (cong (λ z → sign k * z) h) (*-zeroʳ (sign k))

------------------------------------------------------------------------
-- The one-index row count
--
-- 单指标的行计数

-- A successor minus its predecessor is one.
--
-- 后继减去其前驱为一。
sub-self-suc : (k : ℕ) → suc k ∸ k ≡ 1
sub-self-suc zero = refl
sub-self-suc (suc k) = sub-self-suc k

-- The tail count at index one is one.
--
-- 指标一处的尾部计数为一。
one-count : (m : ℕ) → suc m ∸ (suc m ∸ 1) ≡ 1
one-count zero = refl
one-count (suc k) = sub-self-suc k

-- The inner summand at index one.
--
-- 指标一处的内层被加项。
inner-fn : (m : ℕ) → ℕ → ℚ
inner-fn m j = altCoef unit-all (suc (suc m ∸ 1) +ℕ j)

-- The inner count at index one.
--
-- 指标一处的内层计数。
inner-count : (m : ℕ) → ℕ
inner-count m = suc m ∸ (suc m ∸ 1)

-- The inner row at index one is the sign of the level.
--
-- 指标一处的内层行等于该层的符号。
inner-one : (m : ℕ) → nsumQ (inner-fn m) (inner-count m) ≡ sign (suc m)
inner-one m = begin
  nsumQ (inner-fn m) (inner-count m)
    ≡⟨ cong (nsumQ (inner-fn m)) (one-count m) ⟩
  nsumQ (inner-fn m) 1
    ≡⟨ +-identityˡ (inner-fn m 0) ⟩
  inner-fn m 0
    ≡⟨ cong (λ z → altCoef unit-all z)
             (NP.+-identityʳ (suc (suc m ∸ 1))) ⟩
  altCoef unit-all (suc (suc m ∸ 1))
    ≡⟨ *-identityʳ (sign (suc m)) ⟩
  sign (suc m)
  ∎

------------------------------------------------------------------------
-- The single surviving term
--
-- 唯一存活的项

-- The outer row agrees with a single supported summand.
--
-- 外层行与单点支撑的被加项一致。
row-at-zero : (m : ℕ)
  → altCoef unit-one zero
    * nsumQ (λ j → altCoef unit-all (suc (suc m ∸ 0) +ℕ j))
        (suc m ∸ (suc m ∸ 0))
    ≡ delta₁ (- sign (suc m)) zero
row-at-zero m =
  trans (cong (λ z → z * nsumQ (λ j → altCoef unit-all (suc (suc m ∸ 0) +ℕ j))
                              (suc m ∸ (suc m ∸ 0)))
              (altCoef-zero zero refl))
        (*-zeroˡ (nsumQ (λ j → altCoef unit-all (suc (suc m ∸ 0) +ℕ j))
                        (suc m ∸ (suc m ∸ 0))))

-- The row at index one is the negative sign of the level.
--
-- 指标一处的行等于该层符号的相反数。
row-one : (m : ℕ)
  → altCoef unit-one 1
    * nsumQ (inner-fn m) (inner-count m)
    ≡ delta₁ (- sign (suc m)) 1
row-one m =
  begin
    altCoef unit-one 1 * nsumQ (inner-fn m) (inner-count m)
      ≡⟨ cong (λ z → z * nsumQ (inner-fn m) (inner-count m))
             (*-identityʳ (sign 1)) ⟩
    sign 1 * nsumQ (inner-fn m) (inner-count m)
      ≡⟨ sym (neg-distribˡ-* 1ℚ (nsumQ (inner-fn m) (inner-count m))) ⟩
    - (1ℚ * nsumQ (inner-fn m) (inner-count m))
      ≡⟨ cong (λ z → - z) (*-identityˡ (nsumQ (inner-fn m) (inner-count m))) ⟩
    - nsumQ (inner-fn m) (inner-count m)
      ≡⟨ cong (λ z → - z) (inner-one m) ⟩
    - sign (suc m)
      ∎

-- The row beyond index one vanishes.
--
-- 指标一之后的行恒为零。
row-at-tail : (m k : ℕ)
  → altCoef unit-one (suc (suc k))
    * nsumQ (λ j → altCoef unit-all (suc (suc m ∸ suc (suc k)) +ℕ j))
        (suc m ∸ (suc m ∸ suc (suc k)))
    ≡ delta₁ (- sign (suc m)) (suc (suc k))
row-at-tail m k =
  trans (cong (λ z → z * nsumQ (λ j → altCoef unit-all (suc (suc m ∸ suc (suc k)) +ℕ j))
                              (suc m ∸ (suc m ∸ suc (suc k))))
              (altCoef-zero (suc (suc k)) refl))
        (*-zeroˡ (nsumQ (λ j → altCoef unit-all (suc (suc m ∸ suc (suc k)) +ℕ j))
                        (suc m ∸ (suc m ∸ suc (suc k)))))

-- Every row below the level is the point mass at that sign.
--
-- 层内每一行都是该符号处的点质量。
row-eq : (m k : ℕ) → k <ℕ suc (suc m)
  → altCoef unit-one k
    * nsumQ (λ j → altCoef unit-all (suc (suc m ∸ k) +ℕ j))
        (suc m ∸ (suc m ∸ k))
    ≡ delta₁ (- sign (suc m)) k
row-eq m zero _ = row-at-zero m
row-eq m (suc zero) _ = row-one m
row-eq m (suc (suc k)) _ = row-at-tail m k

------------------------------------------------------------------------
-- The value and its modulus
--
-- 取值与模

-- The upper triangle is the negative sign of the level.
--
-- 上三角等于该层符号的相反数。
up-term-value : (m : ℕ)
  → up-term unit-one unit-all (suc m) ≡ - sign (suc m)
up-term-value m =
  begin
    up-term unit-one unit-all (suc m)
      ≡⟨ nsumQ-cong
           (λ k → altCoef unit-one k
             * nsumQ (λ j → altCoef unit-all (suc (suc m ∸ k) +ℕ j))
                 (suc m ∸ (suc m ∸ k)))
           (delta₁ (- sign (suc m))) (suc (suc m)) (row-eq m) ⟩
    nsumQ (delta₁ (- sign (suc m))) (suc (suc m))
      ≡⟨ nsumQ-delta₁ (- sign (suc m)) m ⟩
    - sign (suc m)
      ∎

-- Every positive level has modulus one.
--
-- 每个正层级的模均为一。
up-term-abs : (m : ℕ)
  → ∣ up-term unit-one unit-all (suc m) ∣ ≡ 1ℚ
up-term-abs m = begin
  ∣ up-term unit-one unit-all (suc m) ∣
    ≡⟨ cong (λ z → ∣ z ∣) (up-term-value m) ⟩
  ∣ - sign (suc m) ∣
    ≡⟨ ∣-p∣≡∣p∣ (sign (suc m)) ⟩
  ∣ sign (suc m) ∣
    ≡⟨ sign-abs (suc m) ⟩
  1ℚ
  ∎

------------------------------------------------------------------------
-- Failure of the tail bound
--
-- 尾部界失效

-- No tail keeps the triangle below the unit tolerance.
--
-- 没有任何尾部能把上三角压到单位容差以下。
no-limit : (∀ N → Σ ℕ (λ n → 1 ≤ℕ n × ∣ up-term unit-one unit-all n ∣ < 1ℚ)) → ⊥
no-limit H =
  let
    n = proj₁ (H 1)
    ge = proj₁ (proj₂ (H 1))
    lt = proj₂ (proj₂ (H 1))
    eq : ∣ up-term unit-one unit-all (suc (n ∸ 1)) ∣
       ≡ ∣ up-term unit-one unit-all n ∣
    eq = cong (λ z → ∣ up-term unit-one unit-all z ∣) (suc-pred n ge)
    eq1 : ∣ up-term unit-one unit-all (suc (n ∸ 1)) ∣ ≡ 1ℚ
    eq1 = up-term-abs (n ∸ 1)
    bad : 1ℚ < 1ℚ
    bad = <-respˡ-≡ eq1 (<-respˡ-≡ (sym eq) lt)
  in <-asym bad bad
