------------------------------------------------------------------------
-- Rational coefficients of the cosine series
--
-- 余弦级数的有理系数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Coeff where

open import Data.Nat using (ℕ; zero; suc; _∸_)
open import Data.Rational using (ℚ; 1ℚ; _+_; _*_; 1/_)
open import Data.Rational.Base using (0ℚ)
open import Data.Rational.Properties using (+-identityˡ; *-identityˡ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂)

open import Real using (embed; embed-*-hom)
open import Real.Interval.DensityArch using (1/1≡1)
open import Real.Interval.Exp.Factorial using (prod; prod-suc; invProd)
open import Real.Interval.Trig.Fac using (nfac; nfac-suc)
open import Real.Interval.Trig.ParitySum using (dbl)

------------------------------------------------------------------------
-- The rational factorial is the embedded natural factorial
--
-- 有理阶乘是自然阶乘的嵌入

-- The embedding of one is the rational unit.
--
-- 一的嵌入是有理单位。
embed-one : embed (suc zero) ≡ 1ℚ
embed-one = refl

-- The factorial step, read through the embedding.
--
-- 阶乘的步进，透过嵌入读出。
prod-nfac-mid : (k : ℕ)
              → prod k ≡ embed (nfac k)
              → prod (suc k) ≡ embed (nfac k) * embed (suc k)
prod-nfac-mid k H =
  trans (prod-suc k) (cong (λ z → z * embed (suc k)) H)

-- The product of two embeddings is the embedding of the product.
--
-- 两个嵌入之积是乘积的嵌入。
prod-nfac-b : (k : ℕ)
            → embed (nfac k) * embed (suc k) ≡ embed (nfac (suc k))
prod-nfac-b k =
  trans (sym (embed-*-hom (nfac k) (suc k))) (sym (cong embed (nfac-suc k)))

-- The rational factorial reads the natural factorial under the embedding.
--
-- 有理阶乘读出自然阶乘在嵌入下的值。
prod-nfac : (k : ℕ) → prod k ≡ embed (nfac k)
prod-nfac zero = sym embed-one
prod-nfac (suc k) = trans (prod-nfac-mid k (prod-nfac k)) (prod-nfac-b k)

-- The zeroth reciprocal factorial is the rational unit.
--
-- 第零个倒数阶乘是有理单位。
invProd-one : invProd zero ≡ 1ℚ
invProd-one = 1/1≡1

------------------------------------------------------------------------
-- Rational sums and coefficients
--
-- 有理和与系数

-- Finite rational sum over the first `suc k` indices.
--
-- 前 `suc k` 个下标上的有限有理和。
nsumQ : (ℕ → ℚ) → ℕ → ℚ
nsumQ f zero = 0ℚ
nsumQ f (suc k) = nsumQ f k + f k

-- The coefficient attached to the pair of factorials.
--
-- 附着于一对阶乘的系数。
coef : ℕ → ℕ → ℚ
coef a b = invProd a * invProd b

-- The cosine convolution coefficient at level `n`.
--
-- 第 `n` 层的余弦卷积系数。
conv : ℕ → ℚ
conv n = nsumQ (λ i → coef (dbl i) (dbl (n ∸ i))) (suc n)

-- The diagonal coefficient is the rational unit.
--
-- 对角系数是有理单位。
coef-zero : coef zero zero ≡ 1ℚ
coef-zero =
  trans (cong₂ (λ u v → u * v) invProd-one invProd-one) (*-identityˡ 1ℚ)

-- The zeroth convolution coefficient is the rational unit.
--
-- 第零个卷积系数是有理单位。
conv-zero : conv zero ≡ 1ℚ
conv-zero = trans (+-identityˡ (coef zero zero)) coef-zero
