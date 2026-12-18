------------------------------------------------------------------------
-- Comparing two cosine series
--
-- 两条余弦级数的比较
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosCompare where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; _∸_; NonZero; pred; ≢-nonZero)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; proj₁; proj₂; _,_)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; -_; _*_; _≤_; _<_; ∣_∣; nonNegative)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-<-trans; ≤-reflexive; ≤-total; <⇒≤; +-mono-≤; +-identityˡ
  ; +-assoc; +-identityʳ; *-assoc; *-identityˡ; *-identityʳ; *-zeroˡ; *-zeroʳ
  ; *-comm; *-distribʳ-+; *-distribˡ-+; +-comm; neg-antimono-≤; ∣p∣≡p∨∣p∣≡-p
  ; ∣p+q∣≤∣p∣+∣q∣; ∣p*q∣≡∣p∣*∣q∣; +-inverseʳ; ∣-p∣≡∣p∣; <-irrefl
  ; 0≤p⇒∣p∣≡p; 0≤∣p∣; *-monoˡ-≤-nonNeg; *-cancelˡ-≤-pos; <-≤-trans
  ; neg-distribˡ-*; neg-distrib-+; ⊔-lub)
open import Data.Sum.Base using ([_,_])
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using
  (0≤1; 0<1; neg-sub; sub-shift-cancel; swap-mid; flip3; sub-add-split
  ; neg-involutive; neg-0)
open import Real using
  (CauchySeq; ε; 0<ε; embed; 0≤embed; 2ℚ; 2ℚ≡1+1; half; _≈_; _s≈_; embed-*-hom
  ; embed-+-hom; embed-mono-≤; embed-suc-pos)
open import Real.Archimedean using (ε-≤-1)
open import Real.IntervalEquiv using (centre; recipPow2)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using
  (altSum; altSum-diff; shift; sign; altSum-suc)
open import Real.Interval.Bounded using (bound; m≤m+nℚ)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using
  (recipPow2-bound; two-half; *-mono-≤-nonNeg; 2ℚ*half≡1; 0≤half; 1-half≡half
  ; half+half≡1; abs-swap; abs-self-diff)
open import Real.Interval.Reasoning using
  (begin<_; _≤⟨_⟩≈[_]; _≤⟨_⟩<[_]; _≤⟨_⟩≤⟨_⟩<[_])
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Series.SumTools
open import Real.Interval.Trig.Term using
  (cosAbs; cosIdx; cosAbs-nonNeg; cosAbs-geo-three)
open import Real.Interval.Trig.CosBase using (abs-centre≤two)
open import Real.Interval.Trig.Series using (altLimit; altSeq)
open import Real.Interval.Trig.CosSeqCore
open import Real.Interval.Trig.CosRep
open import Real.Interval.Trig.CosCoeff
open import Real.Interval.Trig.CosCauchy

------------------------------------------------------------------------
-- The difference of two cosine series
--
-- 两条余弦级数之差

-- The difference of the two term sequences.
--
-- 两条通项序列之差。
cosDiffTerm : RealI → RealI → ℕ → ℚ
cosDiffTerm x y t = cosTerm x t - cosTerm y t

-- Uniform width bound for two centres within the window of radius two.
--
-- 双中心在半径二的窗内的统一宽度界。
cosDiffD : ℚ
cosDiffD = 2ℚ + 2ℚ

-- The width bound is non-negative.
--
-- 宽度界非负。
0≤cosDiffD : 0ℚ ≤ cosDiffD
0≤cosDiffD = +-mono-≤ 0≤2ℚ 0≤2ℚ

-- Two centres within radius two differ by at most the width bound.
--
-- 半径二窗内的两个中心之差不超过宽度界。
abs-centre-diff-le : (x : RealI) (y : RealI) (n : ℕ)
                   → bound x ≤ 2ℚ → bound y ≤ 2ℚ
                   → ∣ centre x n - centre y n ∣ ≤ cosDiffD
abs-centre-diff-le x y n xb yb =
  ≤-trans (∣p+q∣≤∣p∣+∣q∣ (centre x n) (- centre y n))
    (+-mono-≤ (abs-centre≤two x n xb)
      (≤-trans (≤-reflexive (∣-p∣≡∣p∣ (centre y n)))
        (abs-centre≤two y n yb)))

-- The uniform constant multiplying the dyadic scale.
--
-- 乘在二进刻度上的统一常数。
cosDiffC : ℚ
cosDiffC = (2ℚ * pairCoefQ (cosIdx (pairIdx 0))) * cosDiffD

-- The constant is non-negative.
--
-- 该常数非负。
0≤cosDiffC : 0ℚ ≤ cosDiffC
0≤cosDiffC =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg
      {a = 0ℚ} {a' = 2ℚ * pairCoefQ (cosIdx (pairIdx 0))}
      {b = 0ℚ} {b' = cosDiffD}
      (≤-refl {0ℚ})
      (*-mono-≤-nonNeg
        {a = 0ℚ} {a' = 2ℚ}
        {b = 0ℚ} {b' = pairCoefQ (cosIdx (pairIdx 0))}
        (≤-refl {0ℚ}) 0≤2ℚ (≤-refl {0ℚ})
        (0≤pairCoefQ (cosIdx (pairIdx 0))))
      (≤-refl {0ℚ}) 0≤cosDiffD)

-- The modulus of the difference series.
--
-- 差序列的模数。
cosDiffM : ℕ → ℕ
cosDiffM k = proj₁ (recipPow2-bound cosDiffC 0≤cosDiffC k)

-- A difference of alternating sums at equal indices is zero.
--
-- 同下标处的交错和之差为零。
cosDiffTerm-zero : (x : RealI) (y : RealI) (m : ℕ)
             → ∣ altSum (cosDiffTerm x y) (m +ℕ 0)
                 - altSum (cosDiffTerm x y) m ∣ ≡ 0ℚ
cosDiffTerm-zero x y m =
  begin
    ∣ altSum (cosDiffTerm x y) (m +ℕ 0) - altSum (cosDiffTerm x y) m ∣
      ≡⟨ cong (λ z → ∣ altSum (cosDiffTerm x y) z
                       - altSum (cosDiffTerm x y) m ∣) (NP.+-identityʳ m) ⟩
    ∣ altSum (cosDiffTerm x y) m - altSum (cosDiffTerm x y) m ∣
      ≡⟨ abs-self-diff (altSum (cosDiffTerm x y) m) ⟩
    0ℚ
  ∎

-- A tail of the difference of alternating sums is below the tolerance.
--
-- 交错和之差的尾部落在容差之下。
cosDiffTerm-tail-le : (x : RealI) (x2 : bound x ≤ 2ℚ)
                  (y : RealI) (y2 : bound y ≤ 2ℚ)
                  (k m : ℕ)
                  (Mk : Σ ℕ (λ M → ∀ n → M ≤ℕ n
                      → cosDiffC * recipPow2 n < ε k))
                → proj₁ Mk ≤ℕ m → (j : ℕ)
                → ∣ altSum (cosDiffTerm x y) (m +ℕ j)
                    - altSum (cosDiffTerm x y) m ∣ < ε k

-- The width budget for a tail of the difference coefficients.
--
-- 差系数尾段的宽度预算。
cosDiff-budget : (x : RealI) (x2 : bound x ≤ 2ℚ)
                 (y : RealI) (y2 : bound y ≤ 2ℚ)
                 (k m j : ℕ)
                 (Mk : Σ ℕ (λ M → ∀ n → M ≤ℕ n
                     → cosDiffC * recipPow2 n < ε k))
               → proj₁ Mk ≤ℕ m
               → sumTo (λ i → ∣ cosDiffTerm x y (m +ℕ i) ∣) j < ε k
cosDiff-budget x x2 y y2 k m j Mk M≤m =
  begin< sumTo (λ i → ∣ cosDiffTerm x y (m +ℕ i) ∣) j
    ≤⟨ cosSum-budget-abs x x2 y y2 m cosDiffD 0≤cosDiffD j
         (λ i → abs-centre-diff-le x y (m +ℕ i) x2 y2) ⟩≤⟨
    pairCoefQ-budget-le m cosDiffD 0≤cosDiffD ⟩<[ proj₂ Mk m M≤m ]

cosDiffTerm-tail-le x x2 y y2 k m Mk M≤m zero =
  ≤-<-trans (≤-reflexive (cosDiffTerm-zero x y m)) (0<ε k)
cosDiffTerm-tail-le x x2 y y2 k m Mk M≤m (suc j) =
  begin< ∣ altSum (cosDiffTerm x y) (m +ℕ suc j)
      - altSum (cosDiffTerm x y) m ∣
    ≤⟨ altSum-tail-abs-at (cosDiffTerm x y) m (suc j) ⟩≤⟨
    ≤-reflexive (sumFrom-suc-sumTo (λ t → ∣ cosDiffTerm x y t ∣) m j) ⟩<[
    cosDiff-budget x x2 y y2 k m j Mk M≤m ]

-- The difference of alternating sums is below the tolerance at ordered
-- indices.
--
-- 有序下标处交错和之差落在容差之下。
cosDiff-dist-le : (x : RealI) (x2 : bound x ≤ 2ℚ)
                  (y : RealI) (y2 : bound y ≤ 2ℚ)
                  (k p q : ℕ)
                  (Mk : Σ ℕ (λ M → ∀ n → M ≤ℕ n
                      → cosDiffC * recipPow2 n < ε k))
                → proj₁ Mk ≤ℕ p → p ≤ℕ q
                → ∣ altSum (cosDiffTerm x y) q
                    - altSum (cosDiffTerm x y) p ∣ < ε k
cosDiff-dist-le x x2 y y2 k p q Mk M≤p p≤q =
  ≤-<-trans
    (≤-reflexive (cong (λ z → ∣ z - altSum (cosDiffTerm x y) p ∣)
      (sym (cong (altSum (cosDiffTerm x y)) (NP.m+[n∸m]≡n {p} {q} p≤q)))))
    (cosDiffTerm-tail-le x x2 y y2 k p Mk M≤p (q ∸ p))

-- The reversed order of the two indices keeps the tolerance.
--
-- 两个下标反序时容差仍成立。
cosDiff-swap-le : (x : RealI) (x2 : bound x ≤ 2ℚ)
                  (y : RealI) (y2 : bound y ≤ 2ℚ)
                  (k n m : ℕ)
                  (Mk : Σ ℕ (λ M → ∀ n → M ≤ℕ n
                      → cosDiffC * recipPow2 n < ε k))
                → proj₁ Mk ≤ℕ n → n ≤ℕ m
                → ∣ altSum (cosDiffTerm x y) n
                    - altSum (cosDiffTerm x y) m ∣ < ε k
cosDiff-swap-le x x2 y y2 k n m Mk M≤n n≤m =
  ≤-<-trans
    (≤-reflexive (abs-swap (altSum (cosDiffTerm x y) n)
      (altSum (cosDiffTerm x y) m)))
    (cosDiff-dist-le x x2 y y2 k n m Mk M≤n n≤m)

-- The difference series is Cauchy.
--
-- 差序列是柯西序列。
cosDiff-cauchy : (x : RealI) (x2 : bound x ≤ 2ℚ)
                 (y : RealI) (y2 : bound y ≤ 2ℚ) (k n m : ℕ)
               → cosDiffM k ≤ℕ n → cosDiffM k ≤ℕ m
               → ∣ altSum (cosDiffTerm x y) n
                   - altSum (cosDiffTerm x y) m ∣ < ε k
cosDiff-cauchy x x2 y y2 k n m n≤ m≤ =
  [_,_] {C = λ _ → ∣ altSum (cosDiffTerm x y) n
                    - altSum (cosDiffTerm x y) m ∣ < ε k}
    (cosDiff-swap-le x x2 y y2 k n m
      (recipPow2-bound cosDiffC 0≤cosDiffC k) n≤)
    (cosDiff-dist-le x x2 y y2 k m n
      (recipPow2-bound cosDiffC 0≤cosDiffC k) m≤)
    (NP.≤-total n m)

-- The difference of the two cosine series as a Cauchy sequence.
--
-- 两条余弦级数之差作为柯西序列。
cosDiffSeq : (x : RealI) (x2 : bound x ≤ 2ℚ)
          (y : RealI) (y2 : bound y ≤ 2ℚ) → CauchySeq
cosDiffSeq x x2 y y2 = record
  { f = altSum (cosDiffTerm x y)
  ; μ = cosDiffM
  ; cauchy = cosDiff-cauchy x x2 y y2
  }

------------------------------------------------------------------------
-- Comparing the two cosine series
--
-- 两条余弦级数的比较

-- The difference term sequence sums to the difference of the sums.
--
-- 差通项序列的部分和等于两个部分和之差。
cosDiff-sum-diff : (x : RealI) (y : RealI) (n : ℕ)
                 → altSum (cosDiffTerm x y) n
                   ≡ altSum (cosTerm x) n - altSum (cosTerm y) n
cosDiff-sum-diff x y n = sym (altSum-diff (cosTerm x) (cosTerm y) n)

-- The forward comparison term rewritten through the difference sequence.
--
-- 差序列写法下的正向比较项。
cosDiff-add-eq : (x : RealI) (y : RealI) (n : ℕ)
               → altSum (cosDiffTerm x y) n + - 0ℚ
                 ≡ altSum (cosTerm x) n - altSum (cosTerm y) n
cosDiff-add-eq x y n =
  begin
    altSum (cosDiffTerm x y) n + - 0ℚ
      ≡⟨ cong (_+ - 0ℚ) (cosDiff-sum-diff x y n) ⟩
    (altSum (cosTerm x) n - altSum (cosTerm y) n) + - 0ℚ
      ≡⟨ cong ((altSum (cosTerm x) n - altSum (cosTerm y) n) +_) neg-0 ⟩
    (altSum (cosTerm x) n - altSum (cosTerm y) n) + 0ℚ
      ≡⟨ +-identityʳ (altSum (cosTerm x) n - altSum (cosTerm y) n) ⟩
    altSum (cosTerm x) n - altSum (cosTerm y) n
  ∎

-- The backward comparison term rewritten through the difference sequence.
--
-- 差序列写法下的反向比较项。
cosDiff-neg-eq : (x : RealI) (y : RealI) (n : ℕ)
               → 0ℚ + - altSum (cosDiffTerm x y) n
                 ≡ altSum (cosTerm y) n - altSum (cosTerm x) n
cosDiff-neg-eq x y n =
  begin
    0ℚ + - altSum (cosDiffTerm x y) n
      ≡⟨ +-identityˡ (- altSum (cosDiffTerm x y) n) ⟩
    - altSum (cosDiffTerm x y) n
      ≡⟨ cong -_ (cosDiff-sum-diff x y n) ⟩
    - (altSum (cosTerm x) n - altSum (cosTerm y) n)
      ≡⟨ neg-sub (altSum (cosTerm x) n) (altSum (cosTerm y) n) ⟩
    altSum (cosTerm y) n - altSum (cosTerm x) n
  ∎

-- A vanishing difference sequence makes the two cosine series equal.
--
-- 差序列趋于零使两条余弦级数相等。
cosAlt-eq-of-diff : (x : RealI) (xb : bound x ≤ embed 3)
                    (y : RealI) (yb : bound y ≤ embed 3)
                    (x2 : bound x ≤ 2ℚ) (y2 : bound y ≤ 2ℚ)
                  → cosDiffSeq x x2 y y2 ≈ zeroSeq
                  → cosAltSeq x xb ≈ cosAltSeq y yb
cosAlt-eq-of-diff x xb y yb x2 y2 h k =
  proj₁ (h k) , λ n N≤n →
    ( ≤-<-trans (≤-reflexive (sym (cosDiff-add-eq x y n)))
        (proj₁ (proj₂ (h k) n N≤n))
    , ≤-<-trans (≤-reflexive (sym (cosDiff-neg-eq x y n)))
        (proj₂ (proj₂ (h k) n N≤n)) )

-- A vanishing difference sequence makes the cosine limits equal.
--
-- 差序列趋于零使余弦极限相等。
cosLimit-eq-of-diff : (x : RealI) (xb : bound x ≤ embed 3)
                      (y : RealI) (yb : bound y ≤ embed 3)
                      (x2 : bound x ≤ 2ℚ) (y2 : bound y ≤ 2ℚ)
                    → cosDiffSeq x x2 y y2 ≈ zeroSeq
                    → cosLimit x xb ≈ℝ cosLimit y yb
cosLimit-eq-of-diff x xb y yb x2 y2 h =
  cosLimit-eq-of-alt x xb y yb (cosAlt-eq-of-diff x xb y yb x2 y2 h)

------------------------------------------------------------------------
-- Term-level equality does not lift to alternating sums
--
-- 通项层相等不会提升为交错和相等

-- The zero series has zero partial sums.
--
-- 零级数的部分和为零。
altSum-zero : (n : ℕ) → altSum (λ _ → 0ℚ) n ≡ 0ℚ
altSum-zero zero =
  trans (cong (0ℚ +_) (*-zeroʳ 1ℚ)) (+-identityˡ 0ℚ)
altSum-zero (suc n) =
  trans (cong₂ _+_ (altSum-zero n) (*-zeroʳ (sign n))) (+-identityˡ 0ℚ)

-- The zero difference lies below every tolerance.
--
-- 零差落在每一层精度之下。
zero-neg-lt : (k : ℕ) → 0ℚ + - 0ℚ < ε k
zero-neg-lt k =
  ≤-<-trans (≤-reflexive (trans (+-identityˡ (- 0ℚ)) neg-0)) (0<ε k)

-- One is not below zero.
--
-- 一不在零之下。
one≰zero : suc zero ≤ℕ zero → ⊥
one≰zero ()

-- A positive index is nonzero.
--
-- 正下标非零。
nonZero-of-one≤ : (n : ℕ) → suc zero ≤ℕ n → NonZero n
nonZero-of-one≤ n h =
  ≢-nonZero (λ e → one≰zero (NP.≤-trans h (NP.≤-reflexive e)))

-- Every positive index meets the spike at zero.
--
-- 每个正下标处的尖峰值都是零。
spike-zero-of-one : (n : ℕ) → suc zero ≤ℕ n → spike n ≡ 0ℚ
spike-zero-of-one n h =
  trans (cong spike (sym (NP.suc-pred n {{nonZero-of-one≤ n h}}))) refl

-- The spike is a Cauchy sequence of terms.
--
-- 尖峰是通项层的柯西序列。
spike-cauchy : (k n m : ℕ) → suc zero ≤ℕ n → suc zero ≤ℕ m
             → ∣ spike n - spike m ∣ < ε k
spike-cauchy k n m h1 h2 =
  ≤-<-trans
    (≤-reflexive
      (trans (cong ∣_∣ (cong₂ _-_ (spike-zero-of-one n h1)
                                   (spike-zero-of-one m h2)))
             (abs-self-diff 0ℚ)))
    (0<ε k)

-- The spike as a Cauchy sequence.
--
-- 尖峰作为柯西序列。
spikeSeq : CauchySeq
spikeSeq = record
  { f = spike
  ; μ = λ _ → suc zero
  ; cauchy = spike-cauchy
  }

-- The spike and the zero sequence agree as term sequences.
--
-- 尖峰与零序列作为通项序列相等。
spikeSeq-zero-eq : spikeSeq ≈ zeroSeq
spikeSeq-zero-eq k =
  suc zero , λ { (suc n) _ → zero-neg-lt k , zero-neg-lt k }

-- The zero term sequence has Cauchy alternating sums.
--
-- 零通项序列的交错和是柯西的。
zero-alt-pair : (k n m : ℕ) → 0 ≤ℕ n → 0 ≤ℕ m
              → ∣ altSum (λ _ → 0ℚ) n - altSum (λ _ → 0ℚ) m ∣ < ε k
zero-alt-pair k n m _ _ =
  ≤-<-trans
    (≤-reflexive
      (trans (cong ∣_∣ (cong₂ _-_ (altSum-zero n) (altSum-zero m)))
             (abs-self-diff 0ℚ)))
    (0<ε k)

-- The zero series as a Cauchy sequence of alternating sums.
--
-- 零级数作为交错和的柯西序列。
zeroAltSeq : CauchySeq
zeroAltSeq = altSeq (λ _ → 0ℚ) (λ _ → 0) zero-alt-pair

-- Every positive index gives the spike partial sum one.
--
-- 每个正下标处尖峰的部分和都是一。
spike-altSum-of-one : (n : ℕ) → suc zero ≤ℕ n → altSum spike n ≡ 1ℚ
spike-altSum-of-one n h =
  trans (cong (altSum spike) (sym (NP.suc-pred n {{nonZero-of-one≤ n h}})))
        (spike-altSum-one (pred n))

-- The spike's alternating sums are Cauchy.
--
-- 尖峰的交错和是柯西的。
spike-alt-pair : (k n m : ℕ) → suc zero ≤ℕ n → suc zero ≤ℕ m
               → ∣ altSum spike n - altSum spike m ∣ < ε k
spike-alt-pair k n m h1 h2 =
  ≤-<-trans
    (≤-reflexive
      (trans (cong ∣_∣ (cong₂ _-_ (spike-altSum-of-one n h1)
                                   (spike-altSum-of-one m h2)))
             (abs-self-diff 1ℚ)))
    (0<ε k)

-- The spike series as a Cauchy sequence of alternating sums.
--
-- 尖峰级数作为交错和的柯西序列。
spikeAltSeq : CauchySeq
spikeAltSeq = altSeq spike (λ _ → suc zero) spike-alt-pair

-- The difference of the two alternating sums at every index is one.
--
-- 两条交错和在每个下标处的差都等于一。
spikeAlt-diff : (N : ℕ)
             → CauchySeq.f spikeAltSeq (suc N) + - CauchySeq.f zeroAltSeq (suc N)
               ≡ 1ℚ
spikeAlt-diff N =
  begin
    CauchySeq.f spikeAltSeq (suc N) + - CauchySeq.f zeroAltSeq (suc N)
      ≡⟨ cong₂ (λ p q → p + - q) (spike-altSum-one N) (altSum-zero (suc N)) ⟩
    1ℚ + - 0ℚ
      ≡⟨ cong (1ℚ +_) neg-0 ⟩
    1ℚ + 0ℚ
      ≡⟨ +-identityʳ 1ℚ ⟩
    1ℚ
  ∎

-- One cannot fall below the zeroth precision.
--
-- 一不能落在第零层精度之下。
lt-one-impossible : 1ℚ < ε 0 → ⊥
lt-one-impossible h1 = <-irrefl refl (<-≤-trans h1 (ε-≤-1 0))

-- The two alternating-sum limits are never close.
--
-- 两条交错和极限永不接近。
spikeAlt-not-zeroAlt : (spikeAltSeq ≈ zeroAltSeq) → ⊥
spikeAlt-not-zeroAlt h =
  lt-one-impossible
    (≤-<-trans
      (≤-reflexive (sym (spikeAlt-diff (proj₁ (h 0)))))
      (proj₁ (proj₂ (h 0) (suc (proj₁ (h 0))) (NP.m≤n⇒m≤1+n (NP.≤-refl {proj₁ (h 0)})))))

-- Term-level equality therefore does not lift to theta-limiting windows.
--
-- 通项层相等因此不会提升为交错和极限的相等。
alt-lift-not-invariant : Σ (spikeSeq ≈ zeroSeq) (λ _ → (spikeAltSeq ≈ zeroAltSeq) → ⊥)
alt-lift-not-invariant = spikeSeq-zero-eq , spikeAlt-not-zeroAlt
