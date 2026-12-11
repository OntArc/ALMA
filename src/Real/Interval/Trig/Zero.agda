------------------------------------------------------------------------
-- The cosine at zero is one
--
-- 零处的余弦为一
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Zero where

open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s) renaming (_≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ∣_∣; _*_; _÷_; _≤_; _<_; _-_; _+_)
open import Data.Rational.Base using (NonZero; 1/_)
import Data.Rational.Properties as RP
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (embed; ε; 0<ε; 2ℚ)
open import Real.CauchyToInterval using (M; centre-cauchy→realI)
open import Real.IntervalEquiv using (centre)
open import Real.Interval.Arith using (1ℝ)
open import Real.Interval.Atan.Core using (altSum; sign)
open import Real.Interval.Exp.Core using (term; term-suc)
open import Real.Interval.Embed using (centre-embedℚ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl)
open import Real.Interval.OrderLe using (≤ℝ-resp-≈)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Trig.Term using (cosAbs; cosIdx)
open import Real.Interval.Trig.Order using (cosqW; cosW-mod)
open import Real.Interval.Trig.WideMono using (cosSeqW; cosqW-antitone)

------------------------------------------------------------------------
-- The coefficients at zero
--
-- 零处的系数

-- Dividing zero by a nonzero rational gives zero.
--
-- 零除以非零有理数得零。
0÷-zero : (q : ℚ) {{_ : NonZero q}} → 0ℚ ÷ q ≡ 0ℚ
0÷-zero q = RP.*-zeroˡ (1/ q)

-- From the first index on, the series term at zero vanishes.
--
-- 从第一下标起，零处的级数项消失。
term-zero-suc : (k : ℕ) → term 0ℚ (suc k) ≡ 0ℚ
term-zero-suc zero =
  trans (RP.*-identityˡ (0ℚ ÷ embed 1)) (0÷-zero (embed 1))
term-zero-suc (suc k) =
  begin
    term 0ℚ (suc (suc k))
  ≡⟨ term-suc 0ℚ (suc k) ⟩
    term 0ℚ (suc k) * (0ℚ ÷ embed (suc (suc k)))
  ≡⟨ cong (λ z → z * (0ℚ ÷ embed (suc (suc k)))) (term-zero-suc k) ⟩
    0ℚ * (0ℚ ÷ embed (suc (suc k)))
  ≡⟨ RP.*-zeroˡ (0ℚ ÷ embed (suc (suc k))) ⟩
    0ℚ
  ∎

-- The first cosine coefficient at zero is one.
--
-- 零处的第一个余弦系数为一。
cosAbs-zero-head : cosAbs 0ℚ 0 ≡ 1ℚ
cosAbs-zero-head = refl

-- From the first index on, the cosine coefficients at zero vanish.
--
-- 从第一下标起，零处的余弦系数消失。
cosAbs-zero-suc : (j : ℕ) → cosAbs 0ℚ (suc j) ≡ 0ℚ
cosAbs-zero-suc j = term-zero-suc (suc (cosIdx j))

------------------------------------------------------------------------
-- The partial sum at zero
--
-- 零处的部分和

-- A series whose head is one and whose tail vanishes sums to one from the
-- first index on.
--
-- 首项为一、尾部消失的级数，从第一下标起部分和为一。
altSum-suc-tail : (a : ℕ → ℚ) (a0 : a 0 ≡ 1ℚ)
                  (z : ∀ j → a (suc j) ≡ 0ℚ) (k : ℕ)
                → altSum a (suc k) ≡ 1ℚ
altSum-suc-tail a a0 z zero =
  begin
    altSum a 1
  ≡⟨ cong (λ v → 0ℚ + v) (RP.*-identityˡ (a 0)) ⟩
    0ℚ + a 0
  ≡⟨ RP.+-identityˡ (a 0) ⟩
    a 0
  ≡⟨ a0 ⟩
    1ℚ
  ∎
altSum-suc-tail a a0 z (suc k) =
  begin
    altSum a (suc (suc k))
  ≡⟨ cong (λ v → altSum a (suc k) + sign (suc k) * v) (z k) ⟩
    altSum a (suc k) + sign (suc k) * 0ℚ
  ≡⟨ cong (λ v → v + sign (suc k) * 0ℚ) (altSum-suc-tail a a0 z k) ⟩
    1ℚ + sign (suc k) * 0ℚ
  ≡⟨ cong (1ℚ +_) (RP.*-zeroʳ (sign (suc k))) ⟩
    1ℚ + 0ℚ
  ≡⟨ RP.+-identityʳ 1ℚ ⟩
    1ℚ
  ∎

-- Every positive partial sum index of such a series gives one.
--
-- 此类级数在一切正下标处的部分和都为一。
altSum-one : (a : ℕ → ℚ) (a0 : a 0 ≡ 1ℚ)
             (z : ∀ j → a (suc j) ≡ 0ℚ) (m : ℕ)
           → 1 ≤ℕ m → altSum a m ≡ 1ℚ
altSum-one a a0 z zero ()
altSum-one a a0 z (suc k) _ = altSum-suc-tail a a0 z k

------------------------------------------------------------------------
-- The centre at zero
--
-- 零处的中心

-- The sampling index of the wide cosine sequence at zero is positive.
--
-- 零处宽域余弦序列的采样下标为正。
one≤M-cos : (h : 0ℚ ≤ 2ℚ) (n : ℕ)
          → 1 ≤ℕ M (cosSeqW 0ℚ RP.≤-refl h) n
one≤M-cos h zero = s≤s z≤n
one≤M-cos h (suc n) =
  NP.≤-trans (one≤M-cos h n) (NP.m≤m⊔n (M (cosSeqW 0ℚ RP.≤-refl h) n) _)

-- Every centre of the cosine at zero is one.
--
-- 零处余弦的每一层中心都为一。
cos-zero-centre : (h : 0ℚ ≤ 2ℚ) (n : ℕ)
                → centre (cosqW 0ℚ RP.≤-refl h) n ≡ 1ℚ
cos-zero-centre h n =
  begin
    centre (cosqW 0ℚ RP.≤-refl h) n
  ≡⟨ centre-cauchy→realI (cosSeqW 0ℚ RP.≤-refl h) n ⟩
    altSum (cosAbs 0ℚ) (M (cosSeqW 0ℚ RP.≤-refl h) n)
  ≡⟨ altSum-one (cosAbs 0ℚ) cosAbs-zero-head cosAbs-zero-suc
       (M (cosSeqW 0ℚ RP.≤-refl h) n) (one≤M-cos h n) ⟩
    1ℚ
  ∎

------------------------------------------------------------------------
-- The cosine at zero is one
--
-- 零处的余弦为一

-- The difference of the two centres at zero vanishes.
--
-- 零处两层中心之差消失。
cos-zero-diff : (h : 0ℚ ≤ 2ℚ) (n : ℕ)
              → centre (cosqW 0ℚ RP.≤-refl h) n - centre 1ℝ n ≡ 0ℚ
cos-zero-diff h n =
  begin
    centre (cosqW 0ℚ RP.≤-refl h) n - centre 1ℝ n
  ≡⟨ cong (λ z → centre (cosqW 0ℚ RP.≤-refl h) n - z) (centre-embedℚ 1ℚ n) ⟩
    centre (cosqW 0ℚ RP.≤-refl h) n - 1ℚ
  ≡⟨ cong (λ z → z - 1ℚ) (cos-zero-centre h n) ⟩
    1ℚ - 1ℚ
  ≡⟨ RP.+-inverseʳ 1ℚ ⟩
    0ℚ
  ∎

-- The cosine at zero is equivalent to the real one.
--
-- 零处余弦等价于实数一。
cos-zero-approx : (h : 0ℚ ≤ 2ℚ) → cosqW 0ℚ RP.≤-refl h ≈ℝ 1ℝ
cos-zero-approx h k = 0 , λ n _ →
  subst (λ z → ∣ z ∣ < ε k)
    {x = 0ℚ}
    {y = centre (cosqW 0ℚ RP.≤-refl h) n - centre 1ℝ n}
    (sym (cos-zero-diff h n))
    (subst (λ z → z < ε k) {x = 0ℚ} {y = ∣ 0ℚ ∣}
      (sym (RP.0≤p⇒∣p∣≡p {0ℚ} RP.≤-refl)) (0<ε k))

------------------------------------------------------------------------
-- The cosine is at most one on the whole interval
--
-- 余弦在整个区间上不超过一

-- Cosine is at most one from zero to two.
--
-- 余弦在零到二上不超过一。
cosqW≤one : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
          → cosqW q 0≤q q≤2 ≤ℝ 1ℝ
cosqW≤one q 0≤q q≤2 =
  ≤ℝ-resp-≈ {x = cosqW q 0≤q q≤2} {x' = cosqW q 0≤q q≤2}
    {y = cosqW 0ℚ RP.≤-refl (RP.≤-trans 0≤q q≤2)} {y' = 1ℝ}
    ≈ℝ-refl
    (cos-zero-approx (RP.≤-trans 0≤q q≤2))
    (cosqW-antitone 0ℚ q RP.≤-refl 0≤q 0≤q q≤2)
