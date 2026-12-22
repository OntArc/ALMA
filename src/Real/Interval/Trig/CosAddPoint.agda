------------------------------------------------------------------------
-- Cosine angle-sum at the point layer
--
-- 点层余弦和角
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosAddPoint where

open import Data.Nat using (suc; ℕ)
open import Data.Rational using (-_; 0ℚ; _*_; _+_; _-_; _≤_; ℚ)
open import Data.Rational.Properties using (*-distribˡ-+; +-comm)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; module ≡-Reasoning; refl; sym; trans)
open ≡-Reasoning

open import Real using (2ℚ)
open import Real.Interval.Atan.Core using (altSum; altSum-cong; sign)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Rational using (add-then-drop)
open import Real.Interval.Trig.Coeff using (nsumQ)
open import Real.Interval.Trig.Limit using (altLimit-cong-eq)
open import Real.Interval.Trig.Order using (cosPairW; cosW-mod; cosqW)
open import Real.Interval.Trig.RowAlt using (altSum-convS)
open import Real.Interval.Trig.RowConv using (convId; convT)
open import Real.Interval.Trig.SinStepBound using (convS)
open import Real.Interval.Trig.SumShift using (nsumQ-add; nsumQ-cong)
open import Real.Interval.Trig.SumSquare using
  (altSum-mul-diag; altSum-nsumQ; convRow; up-term)
open import Real.Interval.Trig.Term using (cosAbs; sinAbs)

------------------------------------------------------------------------
-- Symmetry of the convolution kernel
--
-- 卷积核的对称性

-- Swapping the two arguments leaves the convolution kernel unchanged at
-- every index.
--
-- 交换两个参数后，卷积核在每个下标上保持不变。
convT-sym : (q r : ℚ) (j : ℕ) → convT q r j ≡ convT r q j
convT-sym q r j = begin
  convT q r j
    ≡⟨ sym (convId q r j) ⟩
  cosAbs (q + r) j
    ≡⟨ cong (λ z → cosAbs z j) (+-comm q r) ⟩
  cosAbs (r + q) j
    ≡⟨ convId r q j ⟩
  convT r q j
  ∎

------------------------------------------------------------------------
-- Symmetry of the convolution partial sums
--
-- 卷积部分和的对称性

-- Swapping the arguments leaves every convolution partial sum unchanged.
--
-- 交换参数后，每个卷积部分和保持不变。
cosAdd-partial-sym : (q r : ℚ) (n : ℕ)
  → altSum (convT q r) n ≡ altSum (convT r q) n
cosAdd-partial-sym q r n =
  altSum-cong (convT q r) (convT r q) (λ j → convT-sym q r j) n

------------------------------------------------------------------------
-- Commutation of the wide cosine at the limit
--
-- 极限层宽域余弦的加法交换

-- The wide cosine of a sum is symmetric in its two arguments.
--
-- 和式的宽域余弦关于两个参数对称。
cosqW-add-comm : (q r : ℚ) (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
                 (0≤rq : 0ℚ ≤ r + q) (rq≤2 : r + q ≤ 2ℚ)
               → cosqW (q + r) 0≤qr qr≤2 ≈ℝ cosqW (r + q) 0≤rq rq≤2
cosqW-add-comm q r 0≤qr qr≤2 0≤rq rq≤2 =
  altLimit-cong-eq (cosAbs (q + r)) (cosAbs (r + q))
    (λ k → suc (cosW-mod k)) (λ k → suc (cosW-mod k))
    (cosPairW (q + r) 0≤qr qr≤2) (cosPairW (r + q) 0≤rq rq≤2)
    (λ j → cong (λ z → cosAbs z j) (+-comm q r))

------------------------------------------------------------------------
-- Additivity of alternating partial sums
--
-- 交错部分和的加法性

-- Alternating partial sums distribute over pointwise sums.
--
-- 交错部分和对逐点和分配。
altSum-add : (a b : ℕ → ℚ) (n : ℕ)
  → altSum (λ j → a j + b j) n ≡ altSum a n + altSum b n
altSum-add a b n = begin
  altSum (λ j → a j + b j) n
    ≡⟨ altSum-nsumQ (λ j → a j + b j) n ⟩
  nsumQ (λ j → sign j * (a j + b j)) n
    ≡⟨ nsumQ-cong (λ j → sign j * (a j + b j))
                  (λ j → sign j * a j + sign j * b j) n
                  (λ j _ → *-distribˡ-+ (sign j) (a j) (b j)) ⟩
  nsumQ (λ j → sign j * a j + sign j * b j) n
    ≡⟨ nsumQ-add (λ j → sign j * a j) (λ j → sign j * b j) n ⟩
  nsumQ (λ j → sign j * a j) n + nsumQ (λ j → sign j * b j) n
    ≡⟨ cong₂ _+_ (sym (altSum-nsumQ a n)) (sym (altSum-nsumQ b n)) ⟩
  altSum a n + altSum b n
  ∎

------------------------------------------------------------------------
-- Split of the convolution partial sums
--
-- 卷积部分和的劈分

-- The convolution partial sum splits into its cosine row and sine part.
--
-- 卷积部分和劈成余弦行与正弦部分之和。
altSum-convT-split : (q r : ℚ) (n : ℕ)
  → altSum (convT q r) n
    ≡ altSum (convRow (cosAbs q) (cosAbs r)) n + altSum (convS q r) n
altSum-convT-split q r n =
  altSum-add (convRow (cosAbs q) (cosAbs r)) (convS q r) n

------------------------------------------------------------------------
-- Decomposition of the convolution at even lengths
--
-- 偶数长度上卷积的分解

-- At an even length the convolution partial sum splits into the cosine
-- row minus the sine row.
--
-- 在偶数长度上，卷积部分和劈成余弦行减去正弦行。
altSum-convT-even : (q r : ℚ) (n : ℕ)
  → altSum (convT q r) (suc (suc n))
    ≡ altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n))
      - altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
altSum-convT-even q r n = begin
  altSum (convT q r) (suc (suc n))
    ≡⟨ altSum-convT-split q r (suc (suc n)) ⟩
  altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n))
    + altSum (convS q r) (suc (suc n))
    ≡⟨ cong (λ z → altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n)) + z)
         (altSum-convS q r n) ⟩
  altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n))
    + (- altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
    ≡⟨ refl ⟩
  altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n))
    - altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
  ∎

-- At an even length the convolution partial sum is symmetric in its two
-- arguments.
--
-- 偶数长度上，卷积部分和对两个参数对称。
altSum-convT-even-sym : (q r : ℚ) (n : ℕ)
  → altSum (convT q r) (suc (suc n)) ≡ altSum (convT r q) (suc (suc n))
altSum-convT-even-sym q r n =
  altSum-cong (convT q r) (convT r q) (convT-sym q r) (suc (suc n))

-- The cosine of a sum splits into its cosine row and sine part.
--
-- 和角的余弦劈成余弦行与正弦部分。
altSum-cosAbs-add-split : (q r : ℚ) (n : ℕ)
  → altSum (cosAbs (q + r)) n
    ≡ altSum (convRow (cosAbs q) (cosAbs r)) n + altSum (convS q r) n
altSum-cosAbs-add-split q r n =
  trans (altSum-cong (cosAbs (q + r)) (convT q r) (convId q r) n)
    (altSum-convT-split q r n)

-- At an even length the cosine of a sum splits into its cosine row minus
-- its sine row.
--
-- 偶数长度上和角的余弦劈成余弦行减去正弦行。
altSum-cosAbs-add-even : (q r : ℚ) (n : ℕ)
  → altSum (cosAbs (q + r)) (suc (suc n))
    ≡ altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n))
      - altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
altSum-cosAbs-add-even q r n = begin
  altSum (cosAbs (q + r)) (suc (suc n))
    ≡⟨ altSum-cosAbs-add-split q r (suc (suc n)) ⟩
  altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n))
    + altSum (convS q r) (suc (suc n))
    ≡⟨ cong (λ z → altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n)) + z)
         (altSum-convS q r n) ⟩
  altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n))
    + (- altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
    ≡⟨ refl ⟩
  altSum (convRow (cosAbs q) (cosAbs r)) (suc (suc n))
    - altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
  ∎

-- The cosine row partial sum is the cosine product less its upper
-- triangle.
--
-- 余弦行部分和等于余弦积减去其上三角。
altSum-convRow-prod : (q r : ℚ) (n : ℕ)
  → altSum (convRow (cosAbs q) (cosAbs r)) (suc n)
    ≡ altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
      - up-term (cosAbs q) (cosAbs r) n
altSum-convRow-prod q r n = sym (begin
  altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
      - up-term (cosAbs q) (cosAbs r) n
    ≡⟨ cong (_- up-term (cosAbs q) (cosAbs r) n)
         (altSum-mul-diag (cosAbs q) (cosAbs r) n) ⟩
  (altSum (convRow (cosAbs q) (cosAbs r)) (suc n)
      + up-term (cosAbs q) (cosAbs r) n)
    - up-term (cosAbs q) (cosAbs r) n
    ≡⟨ trans (cong (λ z → z - up-term (cosAbs q) (cosAbs r) n)
                (+-comm (altSum (convRow (cosAbs q) (cosAbs r)) (suc n))
                        (up-term (cosAbs q) (cosAbs r) n)))
         (add-then-drop (up-term (cosAbs q) (cosAbs r) n)
                        (altSum (convRow (cosAbs q) (cosAbs r)) (suc n))) ⟩
  altSum (convRow (cosAbs q) (cosAbs r)) (suc n) ∎)
