------------------------------------------------------------------------
-- Component bounds from an iterated maximum
--
-- 迭代最大值的分量界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Base.NatMax where

open import Data.Nat using (ℕ) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Base using (_⊔_)
open import Data.Nat.Properties as NP using (≤-trans; m≤m⊔n; m≤n⊔m)

-- The left component of a maximum stays below the bound of the maximum.
--
-- 最大值的左分量不超过最大值的界。
peak-left : (m n k : ℕ) → m ⊔ n ≤ℕ k → m ≤ℕ k
peak-left m n k H = NP.≤-trans (NP.m≤m⊔n m n) H

-- The right component of a maximum stays below the bound of the maximum.
--
-- 最大值的右分量不超过最大值的界。
peak-right : (m n k : ℕ) → m ⊔ n ≤ℕ k → n ≤ℕ k
peak-right m n k H = NP.≤-trans (NP.m≤n⊔m m n) H

-- The five-fold left-nested maximum of five numbers.
--
-- 五个数的五重左结合最大值。
nest5 : (a b c d e : ℕ) → ℕ
nest5 a b c d e = (((a ⊔ b) ⊔ c) ⊔ d) ⊔ e

-- The first component of the merged maximum stays below its bound.
--
-- 合并最大值的第一个分量不超过其界。
bound-a : (a b c d e f n : ℕ) → nest5 a b c d e ⊔ f ≤ℕ n → a ≤ℕ n
bound-a a b c d e f n H =
  peak-left a b n
    (peak-left (a ⊔ b) c n
      (peak-left ((a ⊔ b) ⊔ c) d n
        (peak-left (((a ⊔ b) ⊔ c) ⊔ d) e n
          (peak-left (nest5 a b c d e) f n H))))

-- The second component of the merged maximum stays below its bound.
--
-- 合并最大值的第二个分量不超过其界。
bound-b : (a b c d e f n : ℕ) → nest5 a b c d e ⊔ f ≤ℕ n → b ≤ℕ n
bound-b a b c d e f n H =
  peak-right a b n
    (peak-left (a ⊔ b) c n
      (peak-left ((a ⊔ b) ⊔ c) d n
        (peak-left (((a ⊔ b) ⊔ c) ⊔ d) e n
          (peak-left (nest5 a b c d e) f n H))))

-- The third component of the merged maximum stays below its bound.
--
-- 合并最大值的第三个分量不超过其界。
bound-c : (a b c d e f n : ℕ) → nest5 a b c d e ⊔ f ≤ℕ n → c ≤ℕ n
bound-c a b c d e f n H =
  peak-right (a ⊔ b) c n
    (peak-left ((a ⊔ b) ⊔ c) d n
      (peak-left (((a ⊔ b) ⊔ c) ⊔ d) e n
        (peak-left (nest5 a b c d e) f n H)))

-- The fourth component of the merged maximum stays below its bound.
--
-- 合并最大值的第四个分量不超过其界。
bound-d : (a b c d e f n : ℕ) → nest5 a b c d e ⊔ f ≤ℕ n → d ≤ℕ n
bound-d a b c d e f n H =
  peak-right ((a ⊔ b) ⊔ c) d n
    (peak-left (((a ⊔ b) ⊔ c) ⊔ d) e n
      (peak-left (nest5 a b c d e) f n H))

-- The fifth component of the merged maximum stays below its bound.
--
-- 合并最大值的第五个分量不超过其界。
bound-e : (a b c d e f n : ℕ) → nest5 a b c d e ⊔ f ≤ℕ n → e ≤ℕ n
bound-e a b c d e f n H =
  peak-right (((a ⊔ b) ⊔ c) ⊔ d) e n
    (peak-left (nest5 a b c d e) f n H)

-- The sixth component of the merged maximum stays below its bound.
--
-- 合并最大值的第六个分量不超过其界。
bound-f : (a b c d e f n : ℕ) → nest5 a b c d e ⊔ f ≤ℕ n → f ≤ℕ n
bound-f a b c d e f n H = peak-right (nest5 a b c d e) f n H
