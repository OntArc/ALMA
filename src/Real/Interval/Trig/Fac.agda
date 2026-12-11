------------------------------------------------------------------------
-- Factorials and the binomial product identity
--
-- 阶乘与二项式乘积恒等式
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Fac where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using
  (≤-pred; *-identityˡ; *-identityʳ; *-comm; +-identityʳ; +-suc)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Real.Interval.Trig.ParitySum using (bc; bc-zero; bc-succ; bc-diag)

------------------------------------------------------------------------
-- Factorials
--
-- 阶乘

-- The factorial of a natural number, kept in ℕ so that the product
-- identity below needs no rational arithmetic.
--
-- 自然数的阶乘，留在 ℕ 内，使下面的乘积恒等式不需要有理数算术。
nfac : ℕ → ℕ
nfac zero = suc zero
nfac (suc k) = nfac k * suc k

-- The factorial step, read with the new factor on the right.
--
-- 阶乘的步进，新因子读在右侧。
nfac-suc : (k : ℕ) → nfac (suc k) ≡ nfac k * suc k
nfac-suc k = refl

-- The factorial of one is one.
--
-- 一的阶乘是一。
nfac-one : nfac (suc zero) ≡ suc zero
nfac-one = refl

------------------------------------------------------------------------
-- First column and diagonal of the row
--
-- 行的首列与对角

-- The first column of the binomial row reads the row index.
--
-- 二项式行的首列读出该行的指标。
bc-one : (n : ℕ) → bc n (suc zero) ≡ n
bc-one zero = refl
bc-one (suc k) =
  trans (cong (λ z → z + bc k (suc zero)) (bc-zero k))
        (cong (suc zero +_) (bc-one k))

-- The entry one past the diagonal of the row above is one.
--
-- 上一行越过对角线一步的项为一。
bc-diag-suc : (k : ℕ) → bc (suc k) (suc k) ≡ suc zero
bc-diag-suc k = trans (cong₂ _+_ (bc-diag k) (bc-succ k)) refl

-- The entry just below the diagonal of a row reads that row.
--
-- 一行对角线下方的项读出该行。
tail-arith : (k : ℕ) → suc k + suc zero ≡ suc (suc k)
tail-arith k =
  begin
    suc k + suc zero
  ≡⟨ cong suc (+-suc k zero) ⟩
    suc (suc (k + zero))
  ≡⟨ cong (λ z → suc (suc z)) (+-identityʳ k) ⟩
    suc (suc k)
  ∎

-- The below-diagonal entry merges with its row index.
--
-- 对角线下方的项与该行指标合并。
bc-pred-tail : (k : ℕ) → suc k + bc (suc k) (suc k) ≡ suc (suc k)
bc-pred-tail k = trans (cong (suc k +_) (bc-diag-suc k)) (tail-arith k)

-- The entry just below the diagonal is the row index plus one.
--
-- 对角线下方的项是行指标加一。
bc-pred : (m : ℕ) → bc (suc m) m ≡ suc m
bc-pred zero = refl
bc-pred (suc k) =
  trans (cong (λ z → z + bc (suc k) (suc k)) (bc-pred k))
        (bc-pred-tail k)

------------------------------------------------------------------------
-- Truncated subtraction below a bound
--
-- 界内的截断减法

-- Below a positive bound, subtracting one less leaves a successor.
--
-- 在正界之内，少减一剩下的结果是一个后继。
sub-step : (s m : ℕ) → suc m ≤ s → s ∸ m ≡ suc (s ∸ suc m)
sub-step zero m ()
sub-step (suc s) zero p = refl
sub-step (suc s) (suc m) p = sub-step s m (≤-pred p)

------------------------------------------------------------------------
-- The factorial product identity, base columns
--
-- 阶乘乘积恒等式的基列

-- Two leading units absorb into the value.
--
-- 两个前导单位被吸收进该值。
unit-mul : (x : ℕ) → suc zero * suc zero * x ≡ x
unit-mul x = trans (cong (λ z → z * x) (*-identityˡ (suc zero))) (*-identityˡ x)

-- The zeroth column of the split holds by unit absorption.
--
-- 分裂的第零列由单位吸收成立。
fac-split-zero : (n : ℕ) → nfac n ≡ bc n zero * nfac zero * nfac n
fac-split-zero n =
  sym (trans (cong (λ z → z * nfac zero * nfac n) (bc-zero n)) (unit-mul (nfac n)))

-- A product with one on the right is unchanged.
--
-- 右侧乘一的积不变。
mul-one : (x : ℕ) → x * suc zero ≡ x
mul-one x = *-identityʳ x

-- The first column turns the product into the next factorial.
--
-- 第一列把乘积转成下一个阶乘。
fac-split-one-tail-b : (n : ℕ) → suc n * nfac n ≡ nfac (suc n)
fac-split-one-tail-b n = trans (*-comm (suc n) (nfac n)) (sym (nfac-suc n))

-- The first column turns one factor aside and passes to the next factorial.
--
-- 第一列把一侧因子收掉，转到下一个阶乘。
fac-split-one-tail : (n : ℕ) → suc n * suc zero * nfac n ≡ nfac (suc n)
fac-split-one-tail n =
  trans (cong (λ z → z * nfac n) (mul-one (suc n))) (fac-split-one-tail-b n)

-- The first column of the split holds by the diagonal read.
--
-- 分裂的第一列由对角读数成立。
fac-split-one : (n : ℕ)
              → nfac (suc n) ≡ bc (suc n) (suc zero) * nfac (suc zero) * nfac n
fac-split-one n =
  sym (trans (cong (λ z → z * nfac (suc zero) * nfac n) (bc-one (suc n)))
             (fac-split-one-tail n))
