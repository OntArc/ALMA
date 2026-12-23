------------------------------------------------------------------------
-- Additivity of the constructed real over sequence addition
--
-- 构造实数对序列加法的加性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.CauchyAdd where

open import Data.Nat using (ℕ; suc; _⊔_; s≤s)
  renaming (_≤_ to _≤ℕ_; _<_ to _<ℕ_; _*_ to _*ℕ_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; m≤n*m)
  renaming (≤-trans to ≤-transℕ; <-≤-trans to <-≤-transℕ)
open import Data.Product using (_,_)
open import Data.Rational using (ℚ; _+_; _-_; _≤_; _<_; ∣_∣)
open import Data.Rational.Properties using
  (≤-reflexive; ≤-trans; <⇒≤; ≤-<-trans; <-≤-trans; <-trans; +-mono-<; +-mono-≤
  ; ∣p+q∣≤∣p∣+∣q∣)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; trans)

open import Real using (CauchySeq; ε; ε-half)
open CauchySeq renaming (f to seq-f; μ to seq-μ; cauchy to seq-cauchy)
open import Real.CauchyConvergence using (_+s_; half-index)
open import Real.CauchyToInterval using
  (K; K-dom; M; μ≤M; cauchy→realI; centre-cauchy→realI; ε-lt-of-lt)
open import Real.Interval.Arith using (_+ℝ_)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Node using (centre-add)
open import Real.Interval.Rational using (abs-three; sub-add)
open import Real.IntervalEquiv using (centre)

------------------------------------------------------------------------
-- Tolerance budgets
--
-- 容差预算

-- Four copies at the sampled level sit below the target tolerance.
--
-- 采样层处的四份容差落在目标容差之下。
quad : ℕ → ℕ
quad k = suc (2 *ℕ suc (2 *ℕ k))

-- Four copies at the quad level make one target tolerance.
--
-- 四份 quad 层容差恰为一份目标容差。
quad-sum : (k : ℕ)
  → (ε (quad k) + ε (quad k)) + (ε (quad k) + ε (quad k)) ≡ ε k
quad-sum k =
  trans (cong₂ _+_ (ε-half (suc (2 *ℕ k))) (ε-half (suc (2 *ℕ k))))
        (ε-half k)

-- Taking four copies preserves strict inequality.
--
-- 取四份保持严格不等。
four-lt : (a b : ℚ) → a < b → (a + a) + (a + a) < (b + b) + (b + b)
four-lt a b a<b = +-mono-< (+-mono-< a<b a<b) (+-mono-< a<b a<b)

------------------------------------------------------------------------
-- Elementary rational bounds
--
-- 初等有理界

-- A difference of sums splits into the two summand differences.
--
-- 和之差劈成两个加项之差。
pair : (a b c d : ℚ) → ∣ (a + b) - (c + d) ∣ ≤ ∣ a - c ∣ + ∣ b - d ∣
pair a b c d =
  ≤-trans (≤-reflexive (cong (λ z → ∣ z ∣) (sub-add a b c d)))
          (∣p+q∣≤∣p∣+∣q∣ (a - c) (b - d))

------------------------------------------------------------------------
-- Additivity
--
-- 加性

-- The real of a pointwise sum is the sum of the two reals.
--
-- 逐点和所构造的实数等于两构造实数之和。
cauchy→realI-add : (x y : CauchySeq)
  → cauchy→realI (x +s y) ≈ℝ (cauchy→realI x +ℝ cauchy→realI y)
cauchy→realI-add x y k = suc (quad k) , body
  where
  body : (n : ℕ) → suc (quad k) ≤ℕ n
       → ∣ centre (cauchy→realI (x +s y)) n
           - centre (cauchy→realI x +ℝ cauchy→realI y) n ∣ < ε k
  body n n≥N =
    let
      p = M (x +s y) n
      q = M x n
      r = M y n
      c = (p ⊔ q) ⊔ r
      jh = half-index (K n)
      eH = ε jh
      eK = ε (K n)
      eQ = ε (quad k)

      quad<n : quad k <ℕ n
      quad<n = n≥N

      quad<K : quad k <ℕ K n
      quad<K = <-≤-transℕ quad<n (K-dom n)

      p≤c : p ≤ℕ c
      p≤c = ≤-transℕ (m≤m⊔n p q) (m≤m⊔n (p ⊔ q) r)

      q≤c : q ≤ℕ c
      q≤c = ≤-transℕ (m≤n⊔m p q) (m≤m⊔n (p ⊔ q) r)

      r≤c : r ≤ℕ c
      r≤c = m≤n⊔m (p ⊔ q) r

      μx-h≤p : seq-μ x jh ≤ℕ p
      μx-h≤p =
        ≤-transℕ (m≤m⊔n (seq-μ x jh) (seq-μ y jh)) (μ≤M (x +s y) n)

      μy-h≤p : seq-μ y jh ≤ℕ p
      μy-h≤p =
        ≤-transℕ (m≤n⊔m (seq-μ x jh) (seq-μ y jh)) (μ≤M (x +s y) n)

      μx-h≤c : seq-μ x jh ≤ℕ c
      μx-h≤c = ≤-transℕ μx-h≤p p≤c

      μy-h≤c : seq-μ y jh ≤ℕ c
      μy-h≤c = ≤-transℕ μy-h≤p p≤c

      μx-K≤q : seq-μ x (K n) ≤ℕ q
      μx-K≤q = μ≤M x n

      μx-K≤c : seq-μ x (K n) ≤ℕ c
      μx-K≤c = ≤-transℕ μx-K≤q q≤c

      μy-K≤r : seq-μ y (K n) ≤ℕ r
      μy-K≤r = μ≤M y n

      μy-K≤c : seq-μ y (K n) ≤ℕ c
      μy-K≤c = ≤-transℕ μy-K≤r r≤c

      legA : ∣ seq-f x p - seq-f x c ∣ < eH
      legA = seq-cauchy x jh p c μx-h≤p μx-h≤c

      legB : ∣ seq-f x c - seq-f x q ∣ < eK
      legB = seq-cauchy x (K n) c q μx-K≤c μx-K≤q

      legC : ∣ seq-f y p - seq-f y c ∣ < eH
      legC = seq-cauchy y jh p c μy-h≤p μy-h≤c

      legD : ∣ seq-f y c - seq-f y r ∣ < eK
      legD = seq-cauchy y (K n) c r μy-K≤c μy-K≤r

      absx : ∣ seq-f x p - seq-f x q ∣ < eH + eK
      absx = ≤-<-trans (abs-three (seq-f x p) (seq-f x c) (seq-f x q))
                       (+-mono-< legA legB)

      absy : ∣ seq-f y p - seq-f y r ∣ < eH + eK
      absy = ≤-<-trans (abs-three (seq-f y p) (seq-f y c) (seq-f y r))
                       (+-mono-< legC legD)

      absSum : ∣ (seq-f x p + seq-f y p) - (seq-f x q + seq-f y r) ∣
             < (eH + eK) + (eH + eK)
      absSum = ≤-<-trans
                 (pair (seq-f x p) (seq-f y p) (seq-f x q) (seq-f y r))
                 (+-mono-< absx absy)

      K<half : K n <ℕ jh
      K<half = s≤s (m≤n*m (K n) 2)

      eH<eK : eH < eK
      eH<eK = ε-lt-of-lt (K n) jh K<half

      eK<eQ : eK < eQ
      eK<eQ = ε-lt-of-lt (quad k) (K n) quad<K

      four : (eK + eK) + (eK + eK) < ε k
      four = <-≤-trans (four-lt eK eQ eK<eQ) (≤-reflexive (quad-sum k))

      two1 : eH + eK ≤ eK + eK
      two1 = +-mono-≤ (<⇒≤ eH<eK) (≤-reflexive (refl {x = eK}))

      budget : (eH + eK) + (eH + eK) < ε k
      budget = ≤-<-trans (+-mono-≤ two1 two1) four

      left-eq : centre (cauchy→realI (x +s y)) n
              ≡ seq-f x p + seq-f y p
      left-eq = centre-cauchy→realI (x +s y) n

      right-eq : centre (cauchy→realI x +ℝ cauchy→realI y) n
               ≡ seq-f x q + seq-f y r
      right-eq =
        trans (centre-add (cauchy→realI x) (cauchy→realI y) n)
              (cong₂ _+_ (centre-cauchy→realI x n)
                         (centre-cauchy→realI y n))

      gap-eq : ∣ centre (cauchy→realI (x +s y)) n
                 - centre (cauchy→realI x +ℝ cauchy→realI y) n ∣
             ≡ ∣ (seq-f x p + seq-f y p) - (seq-f x q + seq-f y r) ∣
      gap-eq = cong₂ (λ a b → ∣ a - b ∣) left-eq right-eq

      start : ∣ centre (cauchy→realI (x +s y)) n
                - centre (cauchy→realI x +ℝ cauchy→realI y) n ∣
            < (eH + eK) + (eH + eK)
      start = ≤-<-trans (≤-reflexive gap-eq) absSum
    in <-trans start budget
