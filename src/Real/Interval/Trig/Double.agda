------------------------------------------------------------------------
-- Double-angle coefficients against the closed forms
--
-- 倍角系数对闭式
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Double where

open import Data.Nat using (ℕ; zero; suc; _∸_; _^_; _≤_)
  renaming (_*_ to _*ℕ_; _+_ to _+ℕ_)
open import Data.Nat.Properties using (+-suc)
open import Data.Rational using (ℚ; _+_; _*_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong)

open import Real using (embed; 2ℚ; embed-*-hom)
open import Real.Interval.Exp.Factorial using (prod)
open import Real.Interval.Trig.ParitySum using (E; O; dbl; even-odd; E-closed)
open import Real.Interval.Trig.Coeff using (conv)
open import Real.Interval.Trig.CosConv using (conv-prod; dbl-idx)

------------------------------------------------------------------------
-- Closed forms of the two halves
--
-- 两半的闭式

-- The odd half closes like the even half.
--
-- 奇半与偶半同形闭合。
O-closed : (n : ℕ) → O (suc n) ≡ suc (suc zero) ^ suc (dbl n)
O-closed n = trans (sym (even-odd n)) (E-closed n)

-- Twice the even half is the power of the doubled index.
--
-- 偶半的两倍是二倍指标的幂。
two-E : (n : ℕ) → suc (suc zero) *ℕ E (suc n) ≡ suc (suc zero) ^ dbl (suc n)
two-E n = cong (λ z → suc (suc zero) *ℕ z) (E-closed n)

------------------------------------------------------------------------
-- The double-angle coefficient
--
-- 倍角系数

-- Twice the convolution product enters the embedded even half.
--
-- 卷积积的两倍进入嵌入偶半。
two-conv-a : (n : ℕ)
           → 2ℚ * (conv (suc n) * prod (dbl (suc n)))
             ≡ embed (suc (suc zero) *ℕ E (suc n))
two-conv-a n =
  trans (cong (2ℚ *_) (conv-prod (suc n)))
        (sym (embed-*-hom (suc (suc zero)) (E (suc n))))

-- The embedded half moves onto the power form.
--
-- 嵌入半挪到幂形式。
two-conv-b : (n : ℕ)
           → embed (suc (suc zero) *ℕ E (suc n))
             ≡ embed (suc (suc zero) ^ dbl (suc n))
two-conv-b n = cong embed (two-E n)

-- Twice the convolution product is the embedded power of the doubled index.
--
-- 卷积积的两倍是二倍指标幂的嵌入。
two-conv : (n : ℕ)
         → 2ℚ * (conv (suc n) * prod (dbl (suc n)))
           ≡ embed (suc (suc zero) ^ dbl (suc n))
two-conv n = trans (two-conv-a n) (two-conv-b n)

------------------------------------------------------------------------
-- The odd index sum
--
-- 奇数指标和

-- The two shifted indices add up to the doubled successor.
--
-- 两个平移指标相加得后继的二倍。
odd-sum : (i n : ℕ) (b : i ≤ n)
        → suc (dbl i) +ℕ suc (dbl (n ∸ i)) ≡ dbl (suc n)
odd-sum i n b =
  trans (cong suc (+-suc (dbl i) (dbl (n ∸ i)))
        ) (cong (λ z → suc (suc z)) (dbl-idx i n b))
