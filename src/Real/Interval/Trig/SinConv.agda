------------------------------------------------------------------------
-- Convolution coefficients at the odd indices
--
-- 奇数指标上的卷积系数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinConv where

open import Data.Nat as NP using (ℕ; zero; suc; _∸_)
open import Data.Rational using (ℚ; _+_; _*_; 1/_; NonZero)
open import Data.Rational.Properties using (*-assoc)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong)

open import Real using (embed; embed-*-hom)
open import Real.Interval.Exp.Factorial using (prod; prod-nonZero)
open import Real.Interval.Trig.Fac using (nfac)
open import Real.Interval.Trig.ParitySum using (bc; dbl)
open import Real.Interval.Trig.Split using (fac-split)
open import Real.Interval.Trig.Coeff using (coef; prod-nfac)
open import Real.Interval.Trig.CosConv using (pair-cancel; prod-mul-nonZero)
open import Real.Interval.Trig.Double using (odd-sum)

------------------------------------------------------------------------
-- Splitting the embedded factorial at odd indices
--
-- 在奇数指标处切分嵌入阶乘

-- The embedded factorial lands on the odd index sum.
--
-- 嵌入阶乘落到奇数指标和上。
sp-1 : (i n : ℕ) (b : i NP.≤ n)
     → prod (dbl (suc n))
       ≡ embed (nfac (suc (dbl i) NP.+ suc (dbl (n ∸ i))))
sp-1 i n b =
  trans (prod-nfac (dbl (suc n))) (cong (λ z → embed (nfac z)) (sym (odd-sum i n b)))

-- The split reads the summands off the odd indices.
--
-- 切分把被加项读成两个奇数指标。
sp-2 : (i n : ℕ) (b : i NP.≤ n)
     → embed (nfac (suc (dbl i) NP.+ suc (dbl (n ∸ i))))
       ≡ embed (bc (suc (dbl i) NP.+ suc (dbl (n ∸ i))) (suc (dbl i))
                NP.* nfac (suc (dbl i)) NP.* nfac (suc (dbl (n ∸ i))))
sp-2 i n b = cong embed (fac-split (suc (dbl i)) (suc (dbl (n ∸ i))))

-- The two links assembled.
--
-- 两段装配。
sp-12 : (i n : ℕ) (b : i NP.≤ n)
      → prod (dbl (suc n))
        ≡ embed (bc (suc (dbl i) NP.+ suc (dbl (n ∸ i))) (suc (dbl i))
                 NP.* nfac (suc (dbl i)) NP.* nfac (suc (dbl (n ∸ i))))
sp-12 i n b = trans (sp-1 i n b) (sp-2 i n b)

-- The index reads back as the doubled successor.
--
-- 指标读回为后继的二倍。
sp-3 : (i n : ℕ) (b : i NP.≤ n)
     → embed (bc (suc (dbl i) NP.+ suc (dbl (n ∸ i))) (suc (dbl i))
              NP.* nfac (suc (dbl i)) NP.* nfac (suc (dbl (n ∸ i))))
       ≡ embed (bc (dbl (suc n)) (suc (dbl i))
                NP.* nfac (suc (dbl i)) NP.* nfac (suc (dbl (n ∸ i))))
sp-3 i n b =
  cong (λ J → embed (bc J (suc (dbl i)) NP.* nfac (suc (dbl i))
                         NP.* nfac (suc (dbl (n ∸ i)))))
       (odd-sum i n b)

-- The embedding enters the split product.
--
-- 嵌入进入切分之积。
sp-4 : (i n : ℕ) (b : i NP.≤ n)
     → embed (bc (dbl (suc n)) (suc (dbl i))
              NP.* nfac (suc (dbl i)) NP.* nfac (suc (dbl (n ∸ i))))
       ≡ embed (bc (dbl (suc n)) (suc (dbl i))) * embed (nfac (suc (dbl i)))
         * embed (nfac (suc (dbl (n ∸ i))))
sp-4 i n b =
  trans (embed-*-hom (bc (dbl (suc n)) (suc (dbl i)) NP.* nfac (suc (dbl i)))
                     (nfac (suc (dbl (n ∸ i)))))
        (cong (_* embed (nfac (suc (dbl (n ∸ i)))))
              (embed-*-hom (bc (dbl (suc n)) (suc (dbl i))) (nfac (suc (dbl i)))))

-- The first factorial turns rational.
--
-- 第一个阶乘换成有理阶乘。
sp-5-a : (i n : ℕ) (b : i NP.≤ n)
       → embed (bc (dbl (suc n)) (suc (dbl i))) * embed (nfac (suc (dbl i)))
         * embed (nfac (suc (dbl (n ∸ i))))
         ≡ (embed (bc (dbl (suc n)) (suc (dbl i))) * prod (suc (dbl i)))
           * embed (nfac (suc (dbl (n ∸ i))))
sp-5-a i n b =
  cong (λ z → z * embed (nfac (suc (dbl (n ∸ i)))))
       (cong (λ z → embed (bc (dbl (suc n)) (suc (dbl i))) * z)
             (sym (prod-nfac (suc (dbl i)))))

-- The tail factorial turns rational as well.
--
-- 尾阶乘也换成有理阶乘。
sp-5-b : (i n : ℕ) (b : i NP.≤ n)
       → (embed (bc (dbl (suc n)) (suc (dbl i))) * prod (suc (dbl i)))
         * embed (nfac (suc (dbl (n ∸ i))))
         ≡ (embed (bc (dbl (suc n)) (suc (dbl i))) * prod (suc (dbl i)))
           * prod (suc (dbl (n ∸ i)))
sp-5-b i n b =
  cong (λ z → (embed (bc (dbl (suc n)) (suc (dbl i))) * prod (suc (dbl i))) * z)
       (sym (prod-nfac (suc (dbl (n ∸ i)))))

-- The two embedded factorials become the rational factorials.
--
-- 两个嵌入阶乘换成有理阶乘。
sp-5 : (i n : ℕ) (b : i NP.≤ n)
     → embed (bc (dbl (suc n)) (suc (dbl i))) * embed (nfac (suc (dbl i)))
       * embed (nfac (suc (dbl (n ∸ i))))
       ≡ (embed (bc (dbl (suc n)) (suc (dbl i))) * prod (suc (dbl i)))
         * prod (suc (dbl (n ∸ i)))
sp-5 i n b = trans (sp-5-a i n b) (sp-5-b i n b)

-- The ordered form of the odd split.
--
-- 奇切分的有序形式。
sp-6 : (i n : ℕ) (b : i NP.≤ n)
     → (embed (bc (dbl (suc n)) (suc (dbl i))) * prod (suc (dbl i)))
       * prod (suc (dbl (n ∸ i)))
       ≡ embed (bc (dbl (suc n)) (suc (dbl i)))
         * (prod (suc (dbl i)) * prod (suc (dbl (n ∸ i))))
sp-6 i n b =
  *-assoc (embed (bc (dbl (suc n)) (suc (dbl i)))) (prod (suc (dbl i)))
          (prod (suc (dbl (n ∸ i))))

------------------------------------------------------------------------
-- The odd split in order
--
-- 奇数指标的切分

-- First half of the odd split.
--
-- 奇切分的前半。
pos-a : (i n : ℕ) (b : i NP.≤ n)
      → prod (dbl (suc n))
        ≡ embed (bc (dbl (suc n)) (suc (dbl i))
                 NP.* nfac (suc (dbl i)) NP.* nfac (suc (dbl (n ∸ i))))
pos-a i n b = trans (sp-12 i n b) (sp-3 i n b)

-- Second half of the odd split.
--
-- 奇切分的后半。
pos-b : (i n : ℕ) (b : i NP.≤ n)
      → embed (bc (dbl (suc n)) (suc (dbl i))
               NP.* nfac (suc (dbl i)) NP.* nfac (suc (dbl (n ∸ i))))
        ≡ (embed (bc (dbl (suc n)) (suc (dbl i))) * prod (suc (dbl i)))
          * prod (suc (dbl (n ∸ i)))
pos-b i n b = trans (sp-4 i n b) (sp-5 i n b)

-- The two halves assembled.
--
-- 两半装配。
pos-c : (i n : ℕ) (b : i NP.≤ n)
      → prod (dbl (suc n))
        ≡ (embed (bc (dbl (suc n)) (suc (dbl i))) * prod (suc (dbl i)))
          * prod (suc (dbl (n ∸ i)))
pos-c i n b = trans (pos-a i n b) (pos-b i n b)

-- The rational factorial splits at the odd indices.
--
-- 有理阶乘在奇数指标处切分。
prod-odd-split : (i n : ℕ) (b : i NP.≤ n)
               → prod (dbl (suc n))
                 ≡ embed (bc (dbl (suc n)) (suc (dbl i)))
                   * (prod (suc (dbl i)) * prod (suc (dbl (n ∸ i))))
prod-odd-split i n b = trans (pos-c i n b) (sp-6 i n b)

------------------------------------------------------------------------
-- Cancelling the pair of odd reciprocals
--
-- 消去一对奇数倒数

-- The coefficient at one odd index against the doubled factorial.
--
-- 单个奇数指标处的系数对加倍阶乘。
scoef-term : (i n : ℕ) (b : i NP.≤ n)
           → coef (suc (dbl i)) (suc (dbl (n ∸ i))) * prod (dbl (suc n))
             ≡ embed (bc (dbl (suc n)) (suc (dbl i)))
scoef-term i n b =
  trans (cong (λ z → coef (suc (dbl i)) (suc (dbl (n ∸ i))) * z)
              (prod-odd-split i n b))
        (pair-cancel (prod (suc (dbl i))) (prod (suc (dbl (n ∸ i))))
                     (embed (bc (dbl (suc n)) (suc (dbl i))))
                     ⦃ prod-nonZero (suc (dbl i)) ⦄
                     ⦃ prod-nonZero (suc (dbl (n ∸ i))) ⦄
                     ⦃ prod-mul-nonZero (suc (dbl i)) (suc (dbl (n ∸ i))) ⦄)
