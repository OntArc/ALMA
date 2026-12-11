------------------------------------------------------------------------
-- Convolution coefficients at arbitrary index pairs
--
-- 任意指标对上的卷积系数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.GenConv where

open import Data.Nat using (ℕ; _+_) renaming (_*_ to _*ℕ_)
open import Data.Rational using (ℚ; _*_; 1/_; NonZero)
open import Data.Rational.Properties using (*-assoc; *-comm)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong)

open import Real using (embed; embed-*-hom)
open import Real.Interval.Exp.Factorial using (prod; prod-nonZero)
open import Real.Interval.Trig.Fac using (nfac)
open import Real.Interval.Trig.ParitySum using (bc)
open import Real.Interval.Trig.Split using (fac-split)
open import Real.Interval.Trig.Coeff using (coef; prod-nfac)
open import Real.Interval.Trig.CosConv using (pair-cancel; prod-mul-nonZero)

------------------------------------------------------------------------
-- Splitting the embedded factorial at an arbitrary pair
--
-- 在任意指标对处切分嵌入阶乘

-- The sum factorial is the embedded rational factorial.
--
-- 和之阶乘是嵌入的有理阶乘。
prod-nfac-sum : (a b : ℕ) → prod (a + b) ≡ embed (nfac (a + b))
prod-nfac-sum a b = prod-nfac (a + b)

-- The factorial splits at the first addend.
--
-- 阶乘在首个加项处切分。
nfac-split : (a b : ℕ)
           → embed (nfac (a + b))
             ≡ embed (bc (a + b) a *ℕ nfac a *ℕ nfac b)
nfac-split a b = cong embed (fac-split a b)

-- The embedded product distributes over its three factors.
--
-- 嵌入乘积分配到三个因子。
embed-distrib : (a b : ℕ)
              → embed (bc (a + b) a *ℕ nfac a *ℕ nfac b)
                ≡ embed (bc (a + b) a) * embed (nfac a) * embed (nfac b)
embed-distrib a b =
  trans (embed-*-hom (bc (a + b) a *ℕ nfac a) (nfac b))
        (cong (λ z → z * embed (nfac b))
              (embed-*-hom (bc (a + b) a) (nfac a)))

-- Both embedded factorials become rational factorials.
--
-- 两个嵌入阶乘都换成有理阶乘。
distrib-prod : (a b : ℕ)
             → embed (bc (a + b) a) * embed (nfac a) * embed (nfac b)
               ≡ embed (bc (a + b) a) * prod a * prod b
distrib-prod a b =
  trans (cong (λ z → (embed (bc (a + b) a) * z) * embed (nfac b))
               (sym (prod-nfac a)))
        (cong (λ z → (embed (bc (a + b) a) * prod a) * z)
              (sym (prod-nfac b)))

-- The pair reassociates under the binomial factor.
--
-- 有序对在二项式因子下重新结合。
order-assoc : (a b : ℕ)
            → (embed (bc (a + b) a) * prod a) * prod b
              ≡ embed (bc (a + b) a) * (prod a * prod b)
order-assoc a b = *-assoc (embed (bc (a + b) a)) (prod a) (prod b)

-- The first half of the split.
--
-- 切分的前半段。
split-a : (a b : ℕ)
        → prod (a + b) ≡ embed (bc (a + b) a *ℕ nfac a *ℕ nfac b)
split-a a b = trans (prod-nfac-sum a b) (nfac-split a b)

-- The second half of the split.
--
-- 切分的后半段。
split-b : (a b : ℕ)
        → embed (bc (a + b) a *ℕ nfac a *ℕ nfac b)
          ≡ embed (bc (a + b) a) * prod a * prod b
split-b a b = trans (embed-distrib a b) (distrib-prod a b)

-- The split up to the three-factor form.
--
-- 切分直到三因子形式。
split-c : (a b : ℕ)
        → prod (a + b) ≡ embed (bc (a + b) a) * prod a * prod b
split-c a b = trans (split-a a b) (split-b a b)

-- The split reads the ordered form.
--
-- 切分到达有序形式。
split : (a b : ℕ)
      → prod (a + b) ≡ embed (bc (a + b) a) * (prod a * prod b)
split a b = trans (split-c a b) (order-assoc a b)

------------------------------------------------------------------------
-- Cancelling the pair at an arbitrary index pair
--
-- 在任意指标对处消去该对

-- The convolution coefficient at an arbitrary index pair.
--
-- 任意指标对处的卷积系数。
gen-coef-term : (a b : ℕ)
              → coef a b * prod (a + b) ≡ embed (bc (a + b) a)
gen-coef-term a b =
  trans (cong (λ z → coef a b * z) (split a b))
        (pair-cancel (prod a) (prod b) (embed (bc (a + b) a))
                     ⦃ prod-nonZero a ⦄
                     ⦃ prod-nonZero b ⦄
                     ⦃ prod-mul-nonZero a b ⦄)
