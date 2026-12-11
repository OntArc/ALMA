------------------------------------------------------------------------
-- Sine and cosine series: the partial sums are Cauchy
--
-- 正弦与余弦级数：部分和为柯西列
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Series where

open import Data.Nat using (ℕ; zero; suc; _∸_) renaming (_+_ to _+ℕ_)
import Data.Nat.Base as NB
import Data.Nat.Properties as NP
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _-_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; <⇒≤; ∣-p∣≡∣p∣)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; subst)

open import Base.RationalRing using (neg-sub)
open import Real using (ε; CauchySeq)
open CauchySeq
open import Real.CauchyToInterval using (cauchy→realI)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using (altSum; altSum-tail; atanInv-lt-ε)
open import Real.Interval.Reasoning using (begin<_; _≤⟨_⟩<[_]; _≤⟨_⟩≤⟨_⟩<[_])
open import Real.Interval.Trig.Term using
  (sinAbs; cosAbs; sinAbs-dec; cosAbs-dec; sinAbs-nonNeg; cosAbs-nonNeg
  ; sinAbs-bound; cosAbs-bound)

------------------------------------------------------------------------
-- The tail of each series falls below the precision
--
-- 各序列的尾项落在精度之下

-- The sine coefficients fall below the precision as soon as the index
-- passes it, through the reciprocal of the odd index.
--
-- 正弦系数一旦下标越过精度即落在其下，经奇下标之倒数。
sinBoundAt : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (k n : ℕ)
           → suc k NB.≤ n → sinAbs q n < ε k
sinBoundAt q 0≤q q≤1 k n k≤n =
  begin< (sinAbs q n)
    ≤⟨ sinAbs-bound q 0≤q q≤1 n ⟩<[ atanInv-lt-ε k n k≤n ]

-- The cosine coefficients decrease, so below the precision it is enough
-- to bound the second successor of the precision.
--
-- 余弦系数递减，故在精度之下只需界住精度后两步的项。
cos-dec-iter : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (j d : ℕ)
             → cosAbs q (j +ℕ d) ≤ cosAbs q j
cos-dec-iter q 0≤q q≤1 j zero = ≤-reflexive (cong (cosAbs q) (NP.+-identityʳ j))
cos-dec-iter q 0≤q q≤1 j (suc d) =
  ≤-trans (subst (λ z → cosAbs q z ≤ cosAbs q (j +ℕ d))
                 (sym (NP.+-suc j d))
            (cosAbs-dec q 0≤q q≤1 (j +ℕ d)))
          (cos-dec-iter q 0≤q q≤1 j d)

-- Cosine coefficients pass below the precision once the index has
-- passed it by two steps, which the decrease reduces to the shifted
-- bound.
--
-- 余弦系数在下标越过精度两步之后落到其下，递减把这一步归约到错位的界。
cosBoundAt : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (k n : ℕ)
           → suc (suc k) NB.≤ n → cosAbs q n < ε k
cosBoundAt q 0≤q q≤1 k n N≤n =
  begin< (cosAbs q n)
    ≤⟨ subst (λ z → cosAbs q z ≤ cosAbs q (suc (suc k))) e
             (cos-dec-iter q 0≤q q≤1 (suc (suc k)) (n ∸ suc (suc k))) ⟩≤⟨
         cosAbs-bound q 0≤q q≤1 (suc k) ⟩<[ atanInv-lt-ε k (suc k) NP.≤-refl ]
  where
  e : suc (suc k) +ℕ (n ∸ suc (suc k)) ≡ n
  e = NP.m+[n∸m]≡n {suc (suc k)} {n} N≤n

------------------------------------------------------------------------
-- Any two partial sums far enough out are within one precision
--
-- 足够靠后的两个部分和落在同一精度之内

-- The tail estimate is applied at the smaller index; in the first case
-- the absolute value is symmetric, so the reverses difference is
-- recovered from the difference the estimate speaks about.
--
-- 尾差估计落在较小指标处；第一种情形用绝对值的对称性把估计所论的差
-- 换成其反向差。
sinPair : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (k n m : ℕ)
        → suc k NB.≤ n → suc k NB.≤ m
        → ∣ altSum (sinAbs q) n - altSum (sinAbs q) m ∣ < ε k
sinPair q 0≤q q≤1 k n m n≥ m≥ with NP.≤-total n m
... | inj₁ n≤m =
  let
    e : n +ℕ (m ∸ n) ≡ m
    e = NP.m+[n∸m]≡n {n} {m} n≤m
    tail : ∣ altSum (sinAbs q) (n +ℕ (m ∸ n)) - altSum (sinAbs q) n ∣
           ≤ sinAbs q n
    tail = altSum-tail (sinAbs q) (sinAbs-dec q 0≤q q≤1)
             (sinAbs-nonNeg q 0≤q) n (m ∸ n)
    atM : ∣ altSum (sinAbs q) m - altSum (sinAbs q) n ∣ ≤ sinAbs q n
    atM = subst (λ z → ∣ z - altSum (sinAbs q) n ∣ ≤ sinAbs q n)
            (cong (altSum (sinAbs q)) e) tail
    absSym : ∣ altSum (sinAbs q) m - altSum (sinAbs q) n ∣
             ≡ ∣ altSum (sinAbs q) n - altSum (sinAbs q) m ∣
    absSym = trans
               (cong ∣_∣
                 (sym (neg-sub (altSum (sinAbs q) n) (altSum (sinAbs q) m))))
               (∣-p∣≡∣p∣ (altSum (sinAbs q) n - altSum (sinAbs q) m))
  in subst (λ z → z < ε k) absSym
       (begin< (∣ altSum (sinAbs q) m - altSum (sinAbs q) n ∣)
          ≤⟨ atM ⟩<[ sinBoundAt q 0≤q q≤1 k n n≥ ])
... | inj₂ m≤n =
  let
    e : m +ℕ (n ∸ m) ≡ n
    e = NP.m+[n∸m]≡n {m} {n} m≤n
    tail : ∣ altSum (sinAbs q) (m +ℕ (n ∸ m)) - altSum (sinAbs q) m ∣
           ≤ sinAbs q m
    tail = altSum-tail (sinAbs q) (sinAbs-dec q 0≤q q≤1)
             (sinAbs-nonNeg q 0≤q) m (n ∸ m)
    atN : ∣ altSum (sinAbs q) n - altSum (sinAbs q) m ∣ ≤ sinAbs q m
    atN = subst (λ z → ∣ z - altSum (sinAbs q) m ∣ ≤ sinAbs q m)
            (cong (altSum (sinAbs q)) e) tail
  in begin< (∣ altSum (sinAbs q) n - altSum (sinAbs q) m ∣)
       ≤⟨ atN ⟩<[ sinBoundAt q 0≤q q≤1 k m m≥ ]

-- The cosine partial sums are within one precision far enough out, with
-- the same tail bound as on the sine side but two steps later.
--
-- 余弦部分和在足够远处互相落在一个精度之内，尾界与正弦一侧相同，只是
-- 落后两步。
cosPair : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (k n m : ℕ)
        → suc (suc k) NB.≤ n → suc (suc k) NB.≤ m
        → ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣ < ε k
cosPair q 0≤q q≤1 k n m n≥ m≥ with NP.≤-total n m
... | inj₁ n≤m =
  let
    e : n +ℕ (m ∸ n) ≡ m
    e = NP.m+[n∸m]≡n {n} {m} n≤m
    tail : ∣ altSum (cosAbs q) (n +ℕ (m ∸ n)) - altSum (cosAbs q) n ∣
           ≤ cosAbs q n
    tail = altSum-tail (cosAbs q) (cosAbs-dec q 0≤q q≤1)
             (cosAbs-nonNeg q 0≤q) n (m ∸ n)
    atM : ∣ altSum (cosAbs q) m - altSum (cosAbs q) n ∣ ≤ cosAbs q n
    atM = subst (λ z → ∣ z - altSum (cosAbs q) n ∣ ≤ cosAbs q n)
            (cong (altSum (cosAbs q)) e) tail
    absSym : ∣ altSum (cosAbs q) m - altSum (cosAbs q) n ∣
             ≡ ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣
    absSym = trans
               (cong ∣_∣
                 (sym (neg-sub (altSum (cosAbs q) n) (altSum (cosAbs q) m))))
               (∣-p∣≡∣p∣ (altSum (cosAbs q) n - altSum (cosAbs q) m))
  in subst (λ z → z < ε k) absSym
       (begin< (∣ altSum (cosAbs q) m - altSum (cosAbs q) n ∣)
          ≤⟨ atM ⟩<[ cosBoundAt q 0≤q q≤1 k n n≥ ])
... | inj₂ m≤n =
  let
    e : m +ℕ (n ∸ m) ≡ n
    e = NP.m+[n∸m]≡n {m} {n} m≤n
    tail : ∣ altSum (cosAbs q) (m +ℕ (n ∸ m)) - altSum (cosAbs q) m ∣
           ≤ cosAbs q m
    tail = altSum-tail (cosAbs q) (cosAbs-dec q 0≤q q≤1)
             (cosAbs-nonNeg q 0≤q) m (n ∸ m)
    atN : ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣ ≤ cosAbs q m
    atN = subst (λ z → ∣ z - altSum (cosAbs q) m ∣ ≤ cosAbs q m)
            (cong (altSum (cosAbs q)) e) tail
  in begin< (∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣)
       ≤⟨ atN ⟩<[ cosBoundAt q 0≤q q≤1 k m m≥ ]

------------------------------------------------------------------------
-- The series value of a coefficient sequence
--
-- 系数序列的级数值

-- The Cauchy sequence carried by a limit is the sequence of partial
-- sums, together with its pairwise estimate.
--
-- 极限承载的柯西序列就是部分和序列，连同其逐对估计。
altSeq : (a : ℕ → ℚ) (μ : ℕ → ℕ)
       → ((k n m : ℕ) → μ k NB.≤ n → μ k NB.≤ m
                        → ∣ altSum a n - altSum a m ∣ < ε k)
      → CauchySeq
altSeq a μ pair = record
  { f      = λ n → altSum a n
  ; μ      = μ
  ; cauchy = pair
  }

-- Sine and cosine differ only in the coefficients and the modulus, so
-- the completion bridge is applied once, to a sequence together with its
-- pairwise estimate. A caller supplies the coefficients, the modulus and
-- the estimate, and receives the real interval they determine.
--
-- 正弦与余弦只差系数与模数，故完备性桥只施加一次，作用于序列及其
-- 逐对估计。调用方给出系数、模数与估计，得到它们所决定的实区间。
altLimit : (a : ℕ → ℚ) (μ : ℕ → ℕ)
         → ((k n m : ℕ) → μ k NB.≤ n → μ k NB.≤ m
                          → ∣ altSum a n - altSum a m ∣ < ε k)
         → RealI
altLimit a μ pair = cauchy→realI (altSeq a μ pair)
