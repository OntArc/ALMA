------------------------------------------------------------------------
-- The sine step factor and its cross-multiplied form
--
-- 正弦步因子及其叉乘形式
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinStep where

open import Data.Nat using (ℕ; zero; suc; s≤s; z≤n)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _*_; _-_; _+_; Positive)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; *-comm; *-assoc; *-identityˡ; *-distribʳ-+
  ; +-identityʳ; +-mono-≤; +-comm; pos*pos⇒pos; positive⁻¹)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; subst₂; sym; subst; trans; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (swap-mid; sub-add-split; sub-cancel-common)
open import Real using
  (embed; embed-*-hom; embed-mono-≤; embed-suc-pos; 2ℚ; 2ℚ≡1+1; 0≤embed)
open import Real.Interval.Atan.Core using (idx; idx-suc)
open import Real.Interval.Exp.Core using (term; term-suc; sub-nonNeg)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Rational using (powQ; powQ-suc)
open import Real.Interval.Trig.Term using (sinAbs; powQ-nonNeg)
open import Real.Interval.Trig.Step using
  (cosStepDiv; div-cancel-step; four≤; cosFact; cosFact-pos; mul-subʳ; mul-subˡ
  ; mul-nonNeg; powQ-base-mono; sub4; le-of-nonNeg-diff; le-cancel-pos
  ; stepA-diff; term-pow-fact; triple-assoc; mul-rotate)

------------------------------------------------------------------------
-- The sine step factor
--
-- 正弦步因子

-- The sine step multiplies by the two quotients at the odd index one
-- step past the sine index.
--
-- 正弦步按正弦下标后一位的奇下标处的两个商相乘。
sinStepA : ℚ → ℕ → ℚ
sinStepA x j =
  cosStepDiv x (idx (suc j)) * cosStepDiv x (suc (idx (suc j)))

-- The two denominator increments of one sine step.
--
-- 一次正弦步的两个分母增量。
sinK1 : ℕ → ℕ
sinK1 j = suc (idx (suc j))

-- The second denominator increment, one past the first.
--
-- 第二个分母增量，比第一个再进一位。
sinK2 : ℕ → ℕ
sinK2 j = suc (suc (idx (suc j)))

-- The product of those two denominators.
--
-- 该两个分母之积。
sinStepK : ℕ → ℚ
sinStepK j = embed (sinK1 j) * embed (sinK2 j)

------------------------------------------------------------------------
-- Cross-multiplying the sine step factor
--
-- 正弦步因子的叉乘

-- The sine step factor times the denominator product is the square of
-- the base.
--
-- 正弦步因子与分母之积相乘等于底数的平方。
sinStepA-den : (x : ℚ) (j : ℕ) → sinStepA x j * sinStepK j ≡ x * x
sinStepA-den x j = begin
  sinStepA x j * sinStepK j
    ≡⟨⟩
  (cosStepDiv x (idx (suc j)) * cosStepDiv x (suc (idx (suc j))))
    * (embed (sinK1 j) * embed (sinK2 j))
    ≡⟨ swap-mid (cosStepDiv x (idx (suc j)))
         (cosStepDiv x (suc (idx (suc j))))
         (embed (sinK1 j)) (embed (sinK2 j)) ⟩
  (cosStepDiv x (idx (suc j)) * embed (sinK1 j))
    * (cosStepDiv x (suc (idx (suc j))) * embed (sinK2 j))
    ≡⟨ cong₂ _*_ (div-cancel-step x (idx (suc j)))
         (div-cancel-step x (suc (idx (suc j)))) ⟩
  x * x ∎

-- The sine step denominator product is positive.
--
-- 正弦步的分母之积为正。
sinStepK-pos : (j : ℕ) → Positive (sinStepK j)
sinStepK-pos j =
  pos*pos⇒pos (embed (sinK1 j)) {{embed-suc-pos}}
    (embed (sinK2 j)) {{embed-suc-pos}}

-- The odd index 2n+1 keeps its successor form under one addition law.
--
-- 奇下标 2n+1 在一次加法律下保持其后继形状。
idxSucForm : (j : ℕ) → idx (suc j) ≡ suc (suc (suc (j +ℕ j)))
idxSucForm j = begin
  idx (suc j)
    ≡⟨⟩
  suc ((suc j) +ℕ (suc j))
    ≡⟨ cong suc (NP.+-suc (suc j) j) ⟩
  suc (suc ((suc j) +ℕ j))
    ≡⟨ cong (λ z → suc (suc z))
         (trans (NP.+-comm (suc j) j) (NP.+-suc j j)) ⟩
  suc (suc (suc (j +ℕ j))) ∎

-- The first denominator increment is at least four.
--
-- 第一个分母增量不小于四。
sinK1-lower : (j : ℕ) → 4 ≤ℕ sinK1 j
sinK1-lower j =
  subst (λ z → 4 ≤ℕ z) (sym (cong suc (idxSucForm j)))
    (four≤ (j +ℕ j))

-- The second denominator increment is at least five.
--
-- 第二个分母增量不小于五。
sinK2-lower : (j : ℕ) → 5 ≤ℕ sinK2 j
sinK2-lower j =
  subst (λ z → 5 ≤ℕ z)
    (sym (cong (λ z → suc (suc z)) (idxSucForm j)))
    (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))

-- The sine denominator product is at least eight.
--
-- 正弦分母之积不小于八。
sinStepK-lower : (j : ℕ) → embed 8 ≤ sinStepK j
sinStepK-lower j =
  subst (λ z → embed 8 ≤ z) (embed-*-hom (sinK1 j) (sinK2 j))
    (embed-mono-≤ (NP.≤-trans (NP.m≤m+n 8 12)
      (NP.*-mono-≤ (sinK1-lower j) (sinK2-lower j))))

------------------------------------------------------------------------
-- The sine coefficient advances by the step factor
--
-- 正弦系数按步因子前进

-- The sine coefficient at the next odd index is the one before it
-- multiplied by the sine step factor.
--
-- 正弦系数在下一个奇下标处等于前一个乘正弦步因子。
sinAbs-pair : (x : ℚ) (j : ℕ)
            → sinAbs x (suc (suc j)) ≡ sinAbs x (suc j) * sinStepA x j
sinAbs-pair x j = begin
  sinAbs x (suc (suc j))
    ≡⟨ cong (term x) (idx-suc (suc j)) ⟩
  term x (suc (suc (idx (suc j))))
    ≡⟨ sym (term-suc x (suc (idx (suc j)))) ⟩
  term x (suc (idx (suc j))) * cosStepDiv x (suc (idx (suc j)))
    ≡⟨ cong (λ z → z * cosStepDiv x (suc (idx (suc j))))
         (sym (term-suc x (idx (suc j)))) ⟩
  (term x (idx (suc j)) * cosStepDiv x (idx (suc j)))
    * cosStepDiv x (suc (idx (suc j)))
    ≡⟨ *-assoc (term x (idx (suc j))) (cosStepDiv x (idx (suc j)))
         (cosStepDiv x (suc (idx (suc j)))) ⟩
  term x (idx (suc j))
    * (cosStepDiv x (idx (suc j)) * cosStepDiv x (suc (idx (suc j))))
    ≡⟨⟩
  sinAbs x (suc j) * sinStepA x j ∎

------------------------------------------------------------------------
-- Clearing the sine step by the factorial denominator
--
-- 用阶乘分母消去正弦步

-- One minus the sine step factor times the denominator product is the
-- gap between the denominator product and the squared base.
--
-- 一减去正弦步因子再乘以分母之积，等于分母之积与底数平方之差。
one-sub-sinStepA : (x : ℚ) (j : ℕ)
                 → (1ℚ - sinStepA x j) * sinStepK j ≡ sinStepK j - x * x
one-sub-sinStepA x j = begin
  (1ℚ - sinStepA x j) * sinStepK j
    ≡⟨ mul-subʳ (sinStepK j) 1ℚ (sinStepA x j) ⟩
  1ℚ * sinStepK j - sinStepA x j * sinStepK j
    ≡⟨ cong₂ (λ u v → u - v) (*-identityˡ (sinStepK j))
         (sinStepA-den x j) ⟩
  sinStepK j - x * x ∎

-- Clearing the sine tail by the common positive factor turns it into
-- the cleared power gap.
--
-- 用公共正因子消去正弦尾部，即得消分母后的幂间隙。
sinStep-cleared : (x : ℚ) (j : ℕ)
  → ((1ℚ - sinStepA x j) * sinAbs x (suc j))
    * (cosFact (idx (suc j)) * sinStepK j)
  ≡ powQ x (idx (suc j)) * (sinStepK j - x * x)
sinStep-cleared x j = begin
  ((1ℚ - sinStepA x j) * sinAbs x (suc j))
    * (cosFact (idx (suc j)) * sinStepK j)
    ≡⟨ triple-assoc (1ℚ - sinStepA x j) (sinAbs x (suc j))
         (cosFact (idx (suc j))) (sinStepK j) ⟩
  ((1ℚ - sinStepA x j)
    * (sinAbs x (suc j) * cosFact (idx (suc j))))
    * sinStepK j
    ≡⟨ cong (λ z → z * sinStepK j)
         (cong (λ w → (1ℚ - sinStepA x j) * w)
           (term-pow-fact x (idx (suc j)))) ⟩
  ((1ℚ - sinStepA x j) * powQ x (idx (suc j))) * sinStepK j
    ≡⟨ mul-rotate (1ℚ - sinStepA x j) (powQ x (idx (suc j)))
         (sinStepK j) ⟩
  powQ x (idx (suc j)) * ((1ℚ - sinStepA x j) * sinStepK j)
    ≡⟨ cong (powQ x (idx (suc j)) *_) (one-sub-sinStepA x j) ⟩
  powQ x (idx (suc j)) * (sinStepK j - x * x) ∎

-- The common clearing factor of one sine step is positive.
--
-- 一次正弦步的公共消分母因子为正。
cosFact-sinStepK-pos : (j : ℕ)
  → 0ℚ < cosFact (idx (suc j)) * sinStepK j
cosFact-sinStepK-pos j =
  positive⁻¹ (cosFact (idx (suc j)) * sinStepK j)
    {{pos*pos⇒pos (cosFact (idx (suc j)))
       {{cosFact-pos (idx (suc j))}} (sinStepK j) {{sinStepK-pos j}}}}

------------------------------------------------------------------------
-- Splitting the difference of adjacent powers
--
-- 相邻幂之差的拆分

-- The difference of two adjacent powers splits into a leading term and a
-- shifted difference, with the crossing terms cancelled.
--
-- 相邻两幂之差拆成首项与平移差，交叉项相互抵掉。
pow-diff-split : (r q : ℚ) (m : ℕ)
  → powQ r m * (r - q) + q * (powQ r m - powQ q m)
  ≡ powQ r (suc m) - powQ q (suc m)
pow-diff-split r q m = begin
  powQ r m * (r - q) + q * (powQ r m - powQ q m)
    ≡⟨ cong₂ _+_ (mul-subˡ (powQ r m) r q)
         (mul-subˡ q (powQ r m) (powQ q m)) ⟩
  (powQ r m * r - powQ r m * q) + (q * powQ r m - q * powQ q m)
    ≡⟨ sym (sub-add-split (powQ r m * r) (powQ r m * q)
         (q * powQ r m) (q * powQ q m)) ⟩
  (powQ r m * r + q * powQ r m) - (powQ r m * q + q * powQ q m)
    ≡⟨ cong₂ _-_ (cong₂ _+_ (refl {x = powQ r m * r}) (*-comm q (powQ r m))) (refl {x = powQ r m * q + q * powQ q m}) ⟩
  (powQ r m * r + powQ r m * q) - (powQ r m * q + q * powQ q m)
    ≡⟨ cong₂ _-_ (+-comm (powQ r m * r) (powQ r m * q)) (refl {x = powQ r m * q + q * powQ q m}) ⟩
  (powQ r m * q + powQ r m * r) - (powQ r m * q + q * powQ q m)
    ≡⟨ sub-cancel-common (powQ r m * q) (powQ r m * r) (q * powQ q m) ⟩
  powQ r m * r - q * powQ q m
    ≡⟨ cong₂ _-_
         (trans (*-comm (powQ r m) r) (sym (powQ-suc r m)))
         (sym (powQ-suc q m)) ⟩
  powQ r (suc m) - powQ q (suc m) ∎

------------------------------------------------------------------------
-- Monotonicity of the odd power polynomial
--
-- 奇次幂多项式的单调性

-- One more power factor splits off the squared base.
--
-- 再乘一个底数因子，可从平方底数中分出。
powQ-step2 : (x : ℚ) (n : ℕ) → powQ x (suc (suc n)) ≡ powQ x n * (x * x)
powQ-step2 x n = begin
  powQ x (suc (suc n))
    ≡⟨ powQ-suc x (suc n) ⟩
  x * powQ x (suc n)
    ≡⟨ cong (x *_) (powQ-suc x n) ⟩
  x * (x * powQ x n)
    ≡⟨ sym (*-assoc x x (powQ x n)) ⟩
  (x * x) * powQ x n
    ≡⟨ *-comm (x * x) (powQ x n) ⟩
  powQ x n * (x * x) ∎

-- A non-negative difference absorbs any factor of at least two.
--
-- 非负差可被任何不小于二的因子吸收。
two-diff-le : (d K : ℚ) → 0ℚ ≤ d → 2ℚ ≤ K → d + d ≤ K * d
two-diff-le d K 0≤d 2≤K = begin≤ d + d
  ≈⟨ cong₂ _+_ (sym (*-identityˡ d)) (sym (*-identityˡ d)) ⟩
  1ℚ * d + 1ℚ * d
  ≈⟨ sym (*-distribʳ-+ d 1ℚ 1ℚ) ⟩
  (1ℚ + 1ℚ) * d
  ≈⟨ cong (_* d) (sym 2ℚ≡1+1) ⟩
  2ℚ * d
  ≤⟨ *-mono-≤-nonNeg {a = 2ℚ} {a' = K} {b = d} {b' = d}
       (0≤embed 2) 2≤K 0≤d (≤-refl {d}) ⟩
  K * d
  ≤∎

-- The leading term of a power gap stays below the gap itself.
--
-- 幂间隙的首项不超过间隙本身。
pow-diff-term1 : (r q : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
                 (k : ℕ)
               → powQ r (suc k) * (r - q)
                 ≤ powQ r (suc k) - powQ q (suc k)
pow-diff-term1 r q 0≤q q≤r r≤1 k = begin≤ powQ r (suc k) * (r - q)
  ≈⟨ cong (_* (r - q)) (powQ-suc r k) ⟩
  (r * powQ r k) * (r - q)
  ≈⟨ *-assoc r (powQ r k) (r - q) ⟩
  r * (powQ r k * (r - q))
  ≤⟨ *-mono-≤-nonNeg {a = r} {a' = 1ℚ} {b = powQ r k * (r - q)}
       {b' = powQ r k * (r - q)} (≤-trans 0≤q q≤r) r≤1
       (mul-nonNeg (powQ r k) (r - q)
         (powQ-nonNeg r (≤-trans 0≤q q≤r) k) (sub-nonNeg q r q≤r))
       (≤-refl {powQ r k * (r - q)}) ⟩
  1ℚ * (powQ r k * (r - q))
  ≈⟨ *-identityˡ (powQ r k * (r - q)) ⟩
  powQ r k * (r - q)
  ≤⟨ subst (λ z → z ≤ powQ r k * (r - q)
                    + q * (powQ r k - powQ q k))
       (+-identityʳ (powQ r k * (r - q)))
       (+-mono-≤ (≤-refl {powQ r k * (r - q)})
         (mul-nonNeg q (powQ r k - powQ q k) 0≤q
           (sub-nonNeg (powQ q k) (powQ r k) (powQ-base-mono q r 0≤q q≤r k)))) ⟩
  powQ r k * (r - q) + q * (powQ r k - powQ q k)
  ≤⟨ ≤-reflexive (pow-diff-split r q k) ⟩
  (powQ r (suc k) - powQ q (suc k))
  ≤∎

-- The shifted term of a power gap stays below the gap itself.
--
-- 幂间隙的平移项不超过间隙本身。
pow-diff-term2 : (r q : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (q≤1 : q ≤ 1ℚ)
                 (k : ℕ)
               → q * (powQ r (suc k) - powQ q (suc k))
                 ≤ powQ r (suc k) - powQ q (suc k)
pow-diff-term2 r q 0≤q q≤r q≤1 k =
  begin≤ q * (powQ r (suc k) - powQ q (suc k))
    ≤⟨ *-mono-≤-nonNeg {a = q} {a' = 1ℚ}
         {b = powQ r (suc k) - powQ q (suc k)}
         {b' = powQ r (suc k) - powQ q (suc k)}
         0≤q q≤1
         (sub-nonNeg (powQ q (suc k)) (powQ r (suc k))
           (powQ-base-mono q r 0≤q q≤r (suc k)))
         (≤-refl {powQ r (suc k) - powQ q (suc k)}) ⟩
    1ℚ * (powQ r (suc k) - powQ q (suc k))
    ≈⟨ *-identityˡ (powQ r (suc k) - powQ q (suc k)) ⟩
    powQ r (suc k) - powQ q (suc k)
    ≤∎

-- One power step raises the gap by no more than a factor of at least three.
--
-- 一次幂步使间隙增长的倍数不超过任何不小于三的因子。
powDiff-le : (r q : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
             (K : ℚ) (3≤K : embed 3 ≤ K) (k : ℕ)
           → powQ r (suc (suc k)) - powQ q (suc (suc k))
             ≤ K * (powQ r (suc k) - powQ q (suc k))
powDiff-le r q 0≤q q≤r r≤1 K 3≤K k =
  begin≤ powQ r (suc (suc k)) - powQ q (suc (suc k))
    ≈⟨ sym (pow-diff-split r q (suc k)) ⟩
    powQ r (suc k) * (r - q) + q * (powQ r (suc k) - powQ q (suc k))
    ≤⟨ +-mono-≤ (pow-diff-term1 r q 0≤q q≤r r≤1 k)
         (pow-diff-term2 r q 0≤q q≤r (≤-trans q≤r r≤1) k) ⟩
    (powQ r (suc k) - powQ q (suc k)) + (powQ r (suc k) - powQ q (suc k))
    ≤⟨ two-diff-le (powQ r (suc k) - powQ q (suc k)) K
         (sub-nonNeg (powQ q (suc k)) (powQ r (suc k))
           (powQ-base-mono q r 0≤q q≤r (suc k)))
         (≤-trans (embed-mono-≤ {2} {3} (s≤s (s≤s z≤n))) 3≤K) ⟩
    K * (powQ r (suc k) - powQ q (suc k))
    ≤∎

-- Two power steps of a gap cost at most the fixed factor nine.
--
-- 幂间隙走两步，代价不超过固定因子九。
pow-gap9 : (r q : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
           (m : ℕ)
         → powQ r (suc (suc (suc m))) - powQ q (suc (suc (suc m)))
           ≤ embed 9 * (powQ r (suc m) - powQ q (suc m))
pow-gap9 r q 0≤q q≤r r≤1 m =
  begin≤ powQ r (suc (suc (suc m))) - powQ q (suc (suc (suc m)))
    ≤⟨ powDiff-le r q 0≤q q≤r r≤1 (embed 3) (≤-refl {embed 3}) (suc m) ⟩
    embed 3 * (powQ r (suc (suc m)) - powQ q (suc (suc m)))
    ≤⟨ *-mono-≤-nonNeg {a = embed 3} {a' = embed 3}
         {b = powQ r (suc (suc m)) - powQ q (suc (suc m))}
         {b' = embed 3 * (powQ r (suc m) - powQ q (suc m))}
         (0≤embed 3) (≤-refl {embed 3})
         (sub-nonNeg (powQ q (suc (suc m))) (powQ r (suc (suc m)))
           (powQ-base-mono q r 0≤q q≤r (suc (suc m))))
         (powDiff-le r q 0≤q q≤r r≤1 (embed 3) (≤-refl {embed 3}) m) ⟩
    embed 3 * (embed 3 * (powQ r (suc m) - powQ q (suc m)))
    ≈⟨ sym (*-assoc (embed 3) (embed 3)
         (powQ r (suc m) - powQ q (suc m))) ⟩
    (embed 3 * embed 3) * (powQ r (suc m) - powQ q (suc m))
    ≈⟨ cong (_* (powQ r (suc m) - powQ q (suc m)))
         (sym (embed-*-hom 3 3)) ⟩
    embed 9 * (powQ r (suc m) - powQ q (suc m))
    ≤∎

-- Moving one squared base factor yields the power three steps up.
--
-- 平方底数因子相乘等于幂次高三位。
sq-mul-suc : (x : ℚ) (m : ℕ)
  → powQ x (suc m) * (x * x) ≡ powQ x (suc (suc (suc m)))
sq-mul-suc x m = sym (powQ-step2 x (suc m))

-- The squared-base gap is the plain power gap three steps up.
--
-- 平方底数间隙即高三位之幂间隙。
sq-gap9 : (r q : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
          (m : ℕ)
        → powQ r (suc m) * (r * r) - powQ q (suc m) * (q * q)
          ≤ embed 9 * (powQ r (suc m) - powQ q (suc m))
sq-gap9 r q 0≤q q≤r r≤1 m =
  begin≤ powQ r (suc m) * (r * r) - powQ q (suc m) * (q * q)
    ≈⟨ cong₂ _-_ (sq-mul-suc r m) (sq-mul-suc q m) ⟩
    powQ r (suc (suc (suc m))) - powQ q (suc (suc (suc m)))
    ≤⟨ pow-gap9 r q 0≤q q≤r r≤1 m ⟩
    embed 9 * (powQ r (suc m) - powQ q (suc m))
    ≤∎

-- A factor of nine is absorbed by any larger factor.
--
-- 因子九可被任何更大的因子吸收。
nine-absorb : (d K : ℚ) → 0ℚ ≤ d → embed 9 ≤ K → embed 9 * d ≤ K * d
nine-absorb d K 0≤d 9≤K =
  *-mono-≤-nonNeg {a = embed 9} {a' = K} {b = d} {b' = d}
    (0≤embed 9) 9≤K 0≤d (≤-refl {d})

-- A common factor on the right distributes into the gap.
--
-- 右侧公因子乘进间隙，得到两端乘式之差。
factor-gap : (K Ar Aq : ℚ) → K * (Ar - Aq) ≡ Ar * K - Aq * K
factor-gap K Ar Aq =
  trans (mul-subˡ K Ar Aq) (cong₂ _-_ (*-comm K Ar) (*-comm K Aq))

-- The squared-base gap is dominated by the same gap times the factor.
--
-- 平方底数间隙被同间隙乘因子压住。
poly-gap-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
              (K : ℚ) (9≤K : embed 9 ≤ K) (m : ℕ)
            → powQ r (suc m) * (r * r) - powQ q (suc m) * (q * q)
              ≤ powQ r (suc m) * K - powQ q (suc m) * K
poly-gap-le q r 0≤q q≤r r≤1 K 9≤K m =
  begin≤ powQ r (suc m) * (r * r) - powQ q (suc m) * (q * q)
    ≈⟨ cong₂ _-_ (sq-mul-suc r m) (sq-mul-suc q m) ⟩
    powQ r (suc (suc (suc m))) - powQ q (suc (suc (suc m)))
    ≤⟨ pow-gap9 r q 0≤q q≤r r≤1 m ⟩
    embed 9 * (powQ r (suc m) - powQ q (suc m))
    ≤⟨ nine-absorb (powQ r (suc m) - powQ q (suc m)) K
         (sub-nonNeg (powQ q (suc m)) (powQ r (suc m))
           (powQ-base-mono q r 0≤q q≤r (suc m))) 9≤K ⟩
    K * (powQ r (suc m) - powQ q (suc m))
    ≈⟨ factor-gap K (powQ r (suc m)) (powQ q (suc m)) ⟩
    powQ r (suc m) * K - powQ q (suc m) * K
    ≤∎

-- The difference of the two gap forms is non-negative.
--
-- 两种间隙写法之差非负。
poly-tail-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
                   (K : ℚ) (9≤K : embed 9 ≤ K) (m : ℕ)
                 → 0ℚ ≤ (powQ r (suc m) * K - powQ q (suc m) * K)
                          - (powQ r (suc m) * (r * r)
                             - powQ q (suc m) * (q * q))
poly-tail-nonNeg q r 0≤q q≤r r≤1 K 9≤K m =
  sub-nonNeg (powQ r (suc m) * (r * r) - powQ q (suc m) * (q * q))
    (powQ r (suc m) * K - powQ q (suc m) * K)
    (poly-gap-le q r 0≤q q≤r r≤1 K 9≤K m)

-- Regrouping both differences keeps the sign.
--
-- 两处差式重新配组，符号不变。
poly-shift : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
             (K : ℚ) (9≤K : embed 9 ≤ K) (m : ℕ)
           → 0ℚ ≤ (powQ r (suc m) * K + powQ q (suc m) * (q * q))
                    - (powQ q (suc m) * K + powQ r (suc m) * (r * r))
poly-shift q r 0≤q q≤r r≤1 K 9≤K m =
  subst (λ z → 0ℚ ≤ z)
    (sub4 (powQ r (suc m) * K) (powQ q (suc m) * K)
      (powQ r (suc m) * (r * r)) (powQ q (suc m) * (q * q)))
    (poly-tail-nonNeg q r 0≤q q≤r r≤1 K 9≤K m)

-- Interchanging the second summand preserves the sign.
--
-- 第二个加项交换次序，符号不变。
poly-comm : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
            (K : ℚ) (9≤K : embed 9 ≤ K) (m : ℕ)
          → 0ℚ ≤ (powQ r (suc m) * K + powQ q (suc m) * (q * q))
                   - (powQ r (suc m) * (r * r) + powQ q (suc m) * K)
poly-comm q r 0≤q q≤r r≤1 K 9≤K m =
  subst (λ z → 0ℚ ≤ z)
    (cong₂ _-_ (refl {x = powQ r (suc m) * K + powQ q (suc m) * (q * q)})
      (+-comm (powQ q (suc m) * K) (powQ r (suc m) * (r * r))))
    (poly-shift q r 0≤q q≤r r≤1 K 9≤K m)

-- The normalised polynomial difference is non-negative.
--
-- 规范化后的多项式差非负。
poly-core : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
            (K : ℚ) (9≤K : embed 9 ≤ K) (m : ℕ)
          → 0ℚ ≤ (powQ r (suc m) * K - powQ r (suc m) * (r * r))
                   - (powQ q (suc m) * K - powQ q (suc m) * (q * q))
poly-core q r 0≤q q≤r r≤1 K 9≤K m =
  subst (λ z → 0ℚ ≤ z)
    (sym (sub4 (powQ r (suc m) * K) (powQ r (suc m) * (r * r))
      (powQ q (suc m) * K) (powQ q (suc m) * (q * q))))
    (poly-comm q r 0≤q q≤r r≤1 K 9≤K m)

-- The odd power polynomial with a squared base is monotone.
--
-- 带平方底数的奇次幂多项式按底数单调。
sq-poly-mono : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
               (K : ℚ) (9≤K : embed 9 ≤ K) (m : ℕ)
             → powQ q (suc m) * (K - q * q)
               ≤ powQ r (suc m) * (K - r * r)
sq-poly-mono q r 0≤q q≤r r≤1 K 9≤K m =
  subst₂ _≤_
    (sym (mul-subˡ (powQ q (suc m)) K (q * q)))
    (sym (mul-subˡ (powQ r (suc m)) K (r * r)))
    (le-of-nonNeg-diff (powQ q (suc m) * K - powQ q (suc m) * (q * q))
      (powQ r (suc m) * K - powQ r (suc m) * (r * r))
      (poly-core q r 0≤q q≤r r≤1 K 9≤K m))

-- The sine denominator product is at least nine.
--
-- 正弦分母之积不小于九。
sinStepK-nine : (j : ℕ) → embed 9 ≤ sinStepK j
sinStepK-nine j =
  subst (λ z → embed 9 ≤ z) (embed-*-hom (sinK1 j) (sinK2 j))
    (embed-mono-≤ (NP.≤-trans (NP.m≤m+n 9 11)
      (NP.*-mono-≤ (sinK1-lower j) (sinK2-lower j))))

-- The sine power gap is monotone in the base at its own index.
--
-- 正弦幂间隙在其本下标处关于底数单调。
sinPoly-mono : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
               (K : ℚ) (9≤K : embed 9 ≤ K) (j : ℕ)
             → powQ q (idx (suc j)) * (K - q * q)
               ≤ powQ r (idx (suc j)) * (K - r * r)
sinPoly-mono q r 0≤q q≤r r≤1 K 9≤K j =
  subst₂ _≤_
    (sym (cong (λ z → powQ q z * (K - q * q)) (idx-suc j)))
    (sym (cong (λ z → powQ r z * (K - r * r)) (idx-suc j)))
    (sq-poly-mono q r 0≤q q≤r r≤1 K 9≤K (suc (idx j)))

-- The cleared gap is monotone in the base across one sine step.
--
-- 跨一步正弦，消分母间隙关于底数单调。
sinDiff-gap : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
              (j : ℕ)
            → (1ℚ - sinStepA q j) * sinAbs q (suc j)
              ≤ (1ℚ - sinStepA r j) * sinAbs r (suc j)
sinDiff-gap q r 0≤q q≤r r≤1 j =
  le-cancel-pos ((1ℚ - sinStepA q j) * sinAbs q (suc j))
    ((1ℚ - sinStepA r j) * sinAbs r (suc j))
    (cosFact (idx (suc j)) * sinStepK j)
    (cosFact-sinStepK-pos j)
    (subst₂ _≤_ (sym (sinStep-cleared q j)) (sym (sinStep-cleared r j))
      (sinPoly-mono q r 0≤q q≤r r≤1 (sinStepK j) (sinStepK-nine j) j))

-- The sine terms decrease in the index, uniformly in the base pair.
--
-- 正弦通项关于下标递减，且对底数对一致。
sinDiff-dec : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤1 : r ≤ 1ℚ)
              (j : ℕ)
            → sinAbs r (suc (suc j)) - sinAbs q (suc (suc j))
              ≤ sinAbs r (suc j) - sinAbs q (suc j)
sinDiff-dec q r 0≤q q≤r r≤1 j =
  subst (λ z → z - sinAbs q (suc (suc j))
          ≤ sinAbs r (suc j) - sinAbs q (suc j))
    (sym (sinAbs-pair r j))
    (subst (λ z → (sinAbs r (suc j) * sinStepA r j) - z
             ≤ sinAbs r (suc j) - sinAbs q (suc j))
      (sym (sinAbs-pair q j))
      (stepA-diff (sinAbs r (suc j)) (sinAbs q (suc j))
        (sinStepA r j) (sinStepA q j)
        (sinDiff-gap q r 0≤q q≤r r≤1 j)))
