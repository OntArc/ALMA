------------------------------------------------------------------------
-- Total cosine: wide bounds and Cauchy sequence
--
-- 全域余弦：宽界与柯西序列
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosTotal where

open import Data.Nat using (_∸_; suc; zero; ℕ)
  renaming (_*_ to _*ℕ_; _+_ to _+ℕ_; _^_ to _^ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (proj₁; proj₂)
open import Data.Rational using (0ℚ; 1ℚ; _*_; _-_; _<_; _÷_; _≤_; ℚ; ∣_∣)
open import Data.Rational.Properties using
  (*-assoc; *-cancelˡ-≤-pos; *-comm; *-identityʳ; *-identityˡ; *-inverseʳ
  ; *-zeroˡ; 0≤p⇒∣p∣≡p; 0≤∣p∣; ≤-<-trans; ≤-refl; ≤-reflexive; ≤-trans)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; module ≡-Reasoning; refl; sym; trans)
open ≡-Reasoning
open import Relation.Nullary.Negation using (¬_)

open import Real using
  (0≤embed; 2ℚ; CauchySeq; embed; embed-*-hom; embed-mono-≤; embed-suc-pos
  ; embed1≡1; half; ε)
open import Real.Archimedean using (rat-under-nat)
open import Real.CauchyToInterval using (cauchy→realI; centre-point; point)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Atan.Core using (altSum; qpow; qpow-suc)
open import Real.Interval.Atan.PowBridge using (powQ-qpow)
open import Real.Interval.Bounded using (0≤bound; bound)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.Core using
  (div-suc-nonNeg; sucNonZero; term; term-nonNeg; term-suc)
open import Real.Interval.Exp.Factorial using
  (invProd; invProd-nonNeg; invProd≤1; term-factorial)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; 0≤half; 0≤recipPow2; 2ℚ*half≡1; powQ-mono; powQ-nonNeg
  ; recipPow2-bound)
open import Real.Interval.Rational using (powQ)
open import Real.Interval.Reasoning using
  (_≈⟨_⟩_; _≤∎; _≤⟨_⟩_; _≤⟨_⟩≤⟨_⟩<[_]; begin<_; begin≤_)
open import Real.Interval.Reasoning.Nat using (_≤ℕ∎; _≤ℕ⟨_⟩_; beginℕ≤_)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Series.SumTools using
  (abs-alt-swap; altSum-tail-abs≤totSum; rSum; rSum-nonNeg; rSum≤; totSum
  ; totSum-mono; totSum-scale)
open import Real.Interval.Trig.CosZeroRange using (cosqW-no-zero-outside)
open import Real.Interval.Trig.Limit using (altLimit-cong-eq)
open import Real.Interval.Trig.Order using
  (cosPairW; cosW-mod; cosq; cosq-nonzero; cosqW)
open import Real.Interval.Trig.RepBound using (centre-abs≤bound)
open import Real.Interval.Trig.Series using (altLimit; altSeq; cosPair)
open import Real.Interval.Trig.Term using
  (cosAbs; cosAbs-nonNeg; cosIdx; cosIdx-eq; fold-step; incRecip
  ; recip-suc-nonNeg)
open import Real.Interval.Trig.ZeroBound using (q-hi2; q-lo2)
open import Real.Interval.WeakArith using (half*recipPow2)
open import Real.IntervalEquiv using (centre; recipPow2)

------------------------------------------------------------------------
-- Index arithmetic below the cosine index
--
-- 余弦下标之下的下标算术

-- The cosine index dominates its argument.
--
-- 余弦下标支配其自变量。
cosIdx≥ : (n : ℕ) → n ≤ℕ cosIdx n
cosIdx≥ n =
  beginℕ≤ n
    ≤ℕ⟨ NP.m≤m+n n n ⟩
    n +ℕ n
    ≤ℕ⟨ NP.≤-reflexive (sym (cosIdx-eq n)) ⟩
    cosIdx n
  ≤ℕ∎

-- Doubling a natural number is adding it to itself.
--
-- 把一个自然数加倍即把它与自身相加。
two-mul-eq : (n : ℕ) → 2 *ℕ n ≡ n +ℕ n
two-mul-eq n =
  begin
    2 *ℕ n
      ≡⟨ NP.*-comm 2 n ⟩
    n *ℕ 2
      ≡⟨ NP.*-suc n 1 ⟩
    n +ℕ n *ℕ 1
      ≡⟨ cong (n +ℕ_) (NP.*-identityʳ n) ⟩
    n +ℕ n
  ∎

-- A doubled natural index is the cosine index.
--
-- 加倍的自然下标即余弦下标。
double≡cosIdx : (n : ℕ) → n *ℕ 2 ≡ cosIdx n
double≡cosIdx n =
  begin
    n *ℕ 2
      ≡⟨ NP.*-comm n 2 ⟩
    2 *ℕ n
      ≡⟨ two-mul-eq n ⟩
    n +ℕ n
      ≡⟨ sym (cosIdx-eq n) ⟩
    cosIdx n
  ∎

-- A bound below the argument stays below the first cosine denominator.
--
-- 不超过自变量的界落在第一个余弦分母之下。
N≤cosIdx-suc : (N n : ℕ) → N ≤ℕ n → N ≤ℕ suc (cosIdx n)
N≤cosIdx-suc N n N≤n =
  NP.m≤n⇒m≤1+n (NP.≤-trans N≤n (cosIdx≥ n))

-- Doubling a bound below the argument stays below the doubled index.
--
-- 把不超过自变量的界加倍，仍落在加倍后的下标之下。
two-mul≤cosIdx-suc : (N n : ℕ) → N ≤ℕ n → 2 *ℕ N ≤ℕ suc (suc (cosIdx n))
two-mul≤cosIdx-suc N n N≤n =
  NP.≤-trans (NP.≤-reflexive (two-mul-eq N))
    (NP.≤-trans (NP.+-mono-≤ N≤n N≤n)
      (NP.≤-trans (NP.≤-reflexive (sym (cosIdx-eq n)))
        (NP.≤-trans (NP.m≤n⇒m≤1+n (NP.≤-refl {cosIdx n}))
          (NP.m≤n⇒m≤1+n {m = suc (cosIdx n)} (NP.≤-refl {suc (cosIdx n)})))))

------------------------------------------------------------------------
-- Quotients by a positive increment
--
-- 以正增量作除数之商

-- The product of two non-negative numbers with a doubled left factor is
-- non-negative.
--
-- 左因子加倍后的两个非负数之积非负。
0≤2q : (q : ℚ) → 0ℚ ≤ q → 0ℚ ≤ embed 2 * q
0≤2q q 0≤q =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = embed 2} {b = 0ℚ} {b' = q}
      (≤-refl {0ℚ}) (0≤embed 2) (≤-refl {0ℚ}) 0≤q)

-- A quotient whose numerator stays below its denominator is at most one.
--
-- 分子不越其分母的商至多为一。
div-by-suc-le-one : (x : ℚ) (k : ℕ) → 0ℚ ≤ x → x ≤ embed (suc k)
  → _÷_ x (embed (suc k)) {{sucNonZero k}} ≤ 1ℚ
div-by-suc-le-one x k 0≤x x≤d =
  begin≤ (_÷_ x (embed (suc k)) {{sucNonZero k}})
    ≤⟨ *-mono-≤-nonNeg {a = x} {a' = embed (suc k)}
         {b = incRecip k} {b' = incRecip k}
        0≤x x≤d (recip-suc-nonNeg k) (≤-refl) ⟩
       embed (suc k) * incRecip k
    ≈⟨ *-inverseʳ (embed (suc k)) {{sucNonZero k}} ⟩
       1ℚ
  ≤∎

-- A quotient whose doubled numerator stays below its denominator is at
-- most one half.
--
-- 分子加倍后仍不越其分母的商至多为二分之一。
div-by-suc-le-half : (x : ℚ) (k : ℕ) → 0ℚ ≤ x → embed 2 * x ≤ embed (suc k)
  → _÷_ x (embed (suc k)) {{sucNonZero k}} ≤ half
div-by-suc-le-half x k 0≤x 2x≤d =
  *-cancelˡ-≤-pos (embed 2) {{embed-suc-pos {1}}}
    (begin≤ (embed 2 * _÷_ x (embed (suc k)) {{sucNonZero k}})
      ≈⟨ sym (*-assoc (embed 2) x (incRecip k)) ⟩
           (embed 2 * x) * incRecip k
      ≤⟨ *-mono-≤-nonNeg {a = embed 2 * x} {a' = embed (suc k)}
           {b = incRecip k} {b' = incRecip k}
           (0≤2q x 0≤x) 2x≤d (recip-suc-nonNeg k) (≤-refl) ⟩
           embed (suc k) * incRecip k
      ≈⟨ *-inverseʳ (embed (suc k)) {{sucNonZero k}} ⟩
           1ℚ
      ≈⟨ sym (2ℚ*half≡1) ⟩
           embed 2 * half
      ≤∎)

------------------------------------------------------------------------
-- The cosine step contracts by one half above the wide threshold
--
-- 越过宽界阈值后余弦单步按二分之一收缩

-- Doubling a numerator below the argument's bound stays below the second
-- cosine denominator.
--
-- 把不超过自变量界的分子加倍，仍落在第二个余弦分母之下。
two-q≤cos-den : (q : ℚ) (N n : ℕ) → 0ℚ ≤ q → q ≤ embed N → N ≤ℕ n
  → embed 2 * q ≤ embed (suc (suc (cosIdx n)))
two-q≤cos-den q N n 0≤q q≤N N≤n =
  begin≤ (embed 2 * q)
    ≤⟨ *-mono-≤-nonNeg {a = embed 2} {a' = embed 2} {b = q} {b' = embed N}
         (0≤embed 2) (≤-refl) 0≤q q≤N ⟩
    embed 2 * embed N
    ≤⟨ ≤-reflexive (sym (embed-*-hom 2 N)) ⟩
    embed (2 *ℕ N)
    ≤⟨ embed-mono-≤ (two-mul≤cosIdx-suc N n N≤n) ⟩
    embed (suc (suc (cosIdx n)))
  ≤∎

-- Both quotients of one step multiply to at most one half.
--
-- 一步中的两个商相乘至多为二分之一。
cos-step-prod-half : (q : ℚ) (0≤q : 0ℚ ≤ q) (N : ℕ) (q≤N : q ≤ embed N)
  (n : ℕ) (N≤n : N ≤ℕ n)
  → _÷_ q (embed (suc (cosIdx n))) {{sucNonZero (cosIdx n)}}
    * _÷_ q (embed (suc (suc (cosIdx n)))) {{sucNonZero (suc (cosIdx n))}}
    ≤ half
cos-step-prod-half q 0≤q N q≤N n N≤n =
  begin≤ (_÷_ q (embed (suc (cosIdx n))) {{sucNonZero (cosIdx n)}}
          * _÷_ q (embed (suc (suc (cosIdx n)))) {{sucNonZero (suc (cosIdx n))}})
    ≤⟨ *-mono-≤-nonNeg
         {a = _÷_ q (embed (suc (cosIdx n))) {{sucNonZero (cosIdx n)}}}
         {a' = 1ℚ}
         {b = _÷_ q (embed (suc (suc (cosIdx n)))) {{sucNonZero (suc (cosIdx n))}}}
         {b' = half}
         (div-suc-nonNeg q 0≤q (cosIdx n))
         (div-by-suc-le-one q (cosIdx n) 0≤q
           (≤-trans q≤N (embed-mono-≤ (N≤cosIdx-suc N n N≤n))))
         (div-suc-nonNeg q 0≤q (suc (cosIdx n)))
         (div-by-suc-le-half q (suc (cosIdx n)) 0≤q
           (two-q≤cos-den q N n 0≤q q≤N N≤n)) ⟩
       1ℚ * half
    ≈⟨ *-identityˡ half ⟩
       half
  ≤∎

-- The quotient product of one step is non-negative.
--
-- 一步的商积非负。
0≤cos-step-prod : (q : ℚ) (0≤q : 0ℚ ≤ q) (n : ℕ)
  → 0ℚ ≤ _÷_ q (embed (suc (cosIdx n))) {{sucNonZero (cosIdx n)}}
      * _÷_ q (embed (suc (suc (cosIdx n)))) {{sucNonZero (suc (cosIdx n))}}
0≤cos-step-prod q 0≤q n =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg
      {a = 0ℚ} {a' = _÷_ q (embed (suc (cosIdx n))) {{sucNonZero (cosIdx n)}}}
      {b = 0ℚ} {b' = _÷_ q (embed (suc (suc (cosIdx n)))) {{sucNonZero (suc (cosIdx n))}}}
      (≤-refl {0ℚ}) (div-suc-nonNeg q 0≤q (cosIdx n))
      (≤-refl {0ℚ}) (div-suc-nonNeg q 0≤q (suc (cosIdx n))))

-- Above the wide threshold one cosine step contracts by one half.
--
-- 越过宽界阈值后，余弦单步按二分之一收缩。
cosAbs-step-half : (q : ℚ) (0≤q : 0ℚ ≤ q) (N : ℕ) (q≤N : q ≤ embed N)
  (n : ℕ) → N ≤ℕ n → cosAbs q (suc n) ≤ cosAbs q n * half
cosAbs-step-half q 0≤q N q≤N n N≤n =
  begin≤ (cosAbs q (suc n))
    ≈⟨ term-suc q (suc (cosIdx n)) ⟩
         term q (suc (cosIdx n)) * _÷_ q (embed (suc (suc (cosIdx n)))) {{sucNonZero (suc (cosIdx n))}}
    ≈⟨ cong (λ z → z * _÷_ q (embed (suc (suc (cosIdx n)))) {{sucNonZero (suc (cosIdx n))}})
         (term-suc q (cosIdx n)) ⟩
         (term q (cosIdx n) * _÷_ q (embed (suc (cosIdx n))) {{sucNonZero (cosIdx n)}})
           * _÷_ q (embed (suc (suc (cosIdx n)))) {{sucNonZero (suc (cosIdx n))}}
    ≈⟨ *-assoc (term q (cosIdx n))
         (_÷_ q (embed (suc (cosIdx n))) {{sucNonZero (cosIdx n)}})
         (_÷_ q (embed (suc (suc (cosIdx n)))) {{sucNonZero (suc (cosIdx n))}}) ⟩
         term q (cosIdx n)
           * (_÷_ q (embed (suc (cosIdx n))) {{sucNonZero (cosIdx n)}}
             * _÷_ q (embed (suc (suc (cosIdx n)))) {{sucNonZero (suc (cosIdx n))}})
    ≤⟨ *-mono-≤-nonNeg {a = term q (cosIdx n)} {a' = term q (cosIdx n)}
         {b = _÷_ q (embed (suc (cosIdx n))) {{sucNonZero (cosIdx n)}}
             * _÷_ q (embed (suc (suc (cosIdx n)))) {{sucNonZero (suc (cosIdx n))}}}
         {b' = half}
         (term-nonNeg q 0≤q (cosIdx n)) (≤-refl)
         (0≤cos-step-prod q 0≤q n)
         (cos-step-prod-half q 0≤q N q≤N n N≤n) ⟩
         term q (cosIdx n) * half
  ≤∎

------------------------------------------------------------------------
-- Powers over the wide bound
--
-- 宽界之下的幂

-- A term is bounded by the power of the same index.
--
-- 通项被同下标的幂界定。
term≤powQ : (q : ℚ) (0≤q : 0ℚ ≤ q) (k : ℕ) → term q k ≤ powQ q k
term≤powQ q 0≤q k =
  begin≤ (term q k)
    ≤⟨ ≤-reflexive (term-factorial q k) ⟩
         powQ q k * invProd k
    ≤⟨ *-mono-≤-nonNeg {a = powQ q k} {a' = powQ q k} {b = invProd k} {b' = 1ℚ}
         (powQ-nonNeg q 0≤q k) (≤-refl) (invProd-nonNeg k) (invProd≤1 k) ⟩
         powQ q k * 1ℚ
    ≈⟨ *-identityʳ (powQ q k) ⟩
         powQ q k
  ≤∎

-- Multiplying a power by its base advances the exponent.
--
-- 幂乘以其底数即推进一次指数。
pow-suc-eq : (N k : ℕ) → N *ℕ (N ^ℕ k) ≡ N ^ℕ suc k
pow-suc-eq N k =
  trans (cong (λ z → z *ℕ (N ^ℕ k)) (sym (NP.^-identityʳ N)))
    (sym (NP.^-distribˡ-+-* N 1 k))

-- The power of an embedded natural number is the embedding of its power.
--
-- 嵌入的自然数之幂即其幂的嵌入。
qpow-embed : (N k : ℕ) → qpow (embed N) k ≡ embed (N ^ℕ k)
qpow-embed N zero = sym embed1≡1
qpow-embed N (suc k) =
  begin
    qpow (embed N) (suc k)
      ≡⟨ qpow-suc (embed N) k ⟩
    qpow (embed N) k * embed N
      ≡⟨ *-comm (qpow (embed N) k) (embed N) ⟩
    embed N * qpow (embed N) k
      ≡⟨ cong (embed N *_) (qpow-embed N k) ⟩
    embed N * embed (N ^ℕ k)
      ≡⟨ sym (embed-*-hom N (N ^ℕ k)) ⟩
    embed (N *ℕ N ^ℕ k)
      ≡⟨ cong embed (pow-suc-eq N k) ⟩
    embed (N ^ℕ suc k)
  ∎

-- The exponent two times the pair index is the cosine index.
--
-- 二乘以对下标即余弦下标。
exp-eq : (j : ℕ) → 2 *ℕ j ≡ cosIdx j
exp-eq j = trans (NP.*-comm 2 j) (double≡cosIdx j)

-- The cosine coefficient is bounded by the power of its doubled index.
--
-- 余弦系数被其加倍下标的幂界定。
cosAbs≤pow : (q : ℚ) (0≤q : 0ℚ ≤ q) (N : ℕ) (q≤N : q ≤ embed N) (j : ℕ)
  → cosAbs q j ≤ embed (N ^ℕ (2 *ℕ j))
cosAbs≤pow q 0≤q N q≤N j =
  begin≤ (cosAbs q j)
    ≤⟨ term≤powQ q 0≤q (cosIdx j) ⟩
         powQ q (cosIdx j)
    ≤⟨ powQ-mono q (embed N) 0≤q q≤N (cosIdx j) ⟩
         powQ (embed N) (cosIdx j)
    ≈⟨ powQ-qpow (embed N) (cosIdx j) ⟩
         qpow (embed N) (cosIdx j)
    ≈⟨ qpow-embed N (cosIdx j) ⟩
         embed (N ^ℕ cosIdx j)
    ≤⟨ ≤-reflexive (cong (λ z → embed (N ^ℕ z)) (sym (exp-eq j))) ⟩
         embed (N ^ℕ (2 *ℕ j))
  ≤∎

------------------------------------------------------------------------
-- Geometric decay above the wide bound
--
-- 宽界之上的几何衰减

-- The wide constant of a bound.
--
-- 一个界的宽常数。
cosGeo-const : (N : ℕ) → ℚ
cosGeo-const N = embed (N ^ℕ (2 *ℕ (3 +ℕ N)))

-- The wide constant is non-negative.
--
-- 宽常数非负。
0≤cosGeo-const : (N : ℕ) → 0ℚ ≤ cosGeo-const N
0≤cosGeo-const N = 0≤embed (N ^ℕ (2 *ℕ (3 +ℕ N)))

-- A scaled reciprocal of the dyadic sequence is non-negative.
--
-- 缩放后的二进倒数量非负。
0≤cosGeo-acc : (C : ℚ) (0≤C : 0ℚ ≤ C) (d : ℕ) → 0ℚ ≤ C * recipPow2 d
0≤cosGeo-acc C 0≤C d =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = C} {b = 0ℚ} {b' = recipPow2 d}
      (≤-refl {0ℚ}) 0≤C (≤-refl {0ℚ}) (0≤recipPow2 d))

-- A bound below a sum stays below the same sum with three on the left.
--
-- 不超过和的界，仍不超过左端加三的同一个和。
N≤3+N+d : (N d : ℕ) → N ≤ℕ 3 +ℕ (N +ℕ d)
N≤3+N+d N d =
  beginℕ≤ N
    ≤ℕ⟨ NP.m≤m+n N d ⟩
    N +ℕ d
    ≤ℕ⟨ NP.m≤n⇒m≤1+n {N +ℕ d} (NP.≤-refl) ⟩
    suc (N +ℕ d)
    ≤ℕ⟨ NP.m≤n⇒m≤1+n {suc (N +ℕ d)} (NP.≤-refl) ⟩
    suc (suc (N +ℕ d))
    ≤ℕ⟨ NP.m≤n⇒m≤1+n {suc (suc (N +ℕ d))} (NP.≤-refl) ⟩
    3 +ℕ (N +ℕ d)
  ≤ℕ∎

-- Iterating the contraction gives the geometric bound above the wide
-- bound, anchored at the third coefficient.
--
-- 迭代收缩给出宽界之上的几何界，锚在第三个系数上。
cosTerm-geo : (q : ℚ) (0≤q : 0ℚ ≤ q) (N : ℕ) (q≤N : q ≤ embed N) (d : ℕ)
  → cosAbs q (3 +ℕ (N +ℕ d)) ≤ cosGeo-const N * recipPow2 d
cosTerm-geo q 0≤q N q≤N zero =
  begin≤ (cosAbs q (3 +ℕ (N +ℕ zero)))
    ≤⟨ ≤-reflexive (cong (λ z → cosAbs q (3 +ℕ z)) (NP.+-identityʳ N)) ⟩
    cosAbs q (3 +ℕ N)
    ≤⟨ cosAbs≤pow q 0≤q N q≤N (3 +ℕ N) ⟩
    cosGeo-const N
    ≤⟨ ≤-reflexive (sym (*-identityʳ (cosGeo-const N))) ⟩
    cosGeo-const N * recipPow2 zero
  ≤∎
cosTerm-geo q 0≤q N q≤N (suc d) =
  begin≤ (cosAbs q (3 +ℕ (N +ℕ suc d)))
    ≤⟨ ≤-reflexive (cong (cosAbs q)
         (trans (cong (3 +ℕ_) (NP.+-suc N d)) (NP.+-suc 3 (N +ℕ d))) ) ⟩
         cosAbs q (suc (3 +ℕ (N +ℕ d)))
    ≤⟨ cosAbs-step-half q 0≤q N q≤N (3 +ℕ (N +ℕ d)) (N≤3+N+d N d) ⟩
         cosAbs q (3 +ℕ (N +ℕ d)) * half
    ≤⟨ *-mono-≤-nonNeg (cosAbs-nonNeg q 0≤q (3 +ℕ (N +ℕ d)))
         (cosTerm-geo q 0≤q N q≤N d) 0≤half (≤-refl) ⟩
         (cosGeo-const N * recipPow2 d) * half
    ≈⟨ fold-step (cosGeo-const N) half recipPow2
         (λ e → trans (*-comm (recipPow2 e) half) (half*recipPow2 e)) d ⟩
         cosGeo-const N * recipPow2 (suc d)
  ≤∎

------------------------------------------------------------------------
-- Subtracting a fixed prefix
--
-- 减去固定前缀

-- Discarding a fixed prefix shifts a summand index by the rest.
--
-- 去掉固定前缀把求和下标平移为余项。
∸-shift : (a m i : ℕ) → ((a +ℕ m) +ℕ i) ∸ a ≡ m +ℕ i
∸-shift a m i =
  begin
    ((a +ℕ m) +ℕ i) ∸ a
      ≡⟨ cong (_∸ a) (NP.+-assoc a m i) ⟩
    (a +ℕ (m +ℕ i)) ∸ a
      ≡⟨ cong (_∸ a) (NP.+-comm a (m +ℕ i)) ⟩
    ((m +ℕ i) +ℕ a) ∸ a
      ≡⟨ NP.m+n∸n≡m (m +ℕ i) a ⟩
    m +ℕ i
  ∎

------------------------------------------------------------------------
-- Cosine coefficients from the zeroth term
--
-- 从零项起的余弦系数

-- The cosine coefficient of the j-th centre at the j-th term.
--
-- 第 j 个中心在第 j 项上的余弦系数。
cosTermG : (x : RealI) (j : ℕ) → ℚ
cosTermG x j = cosAbs ∣ centre x j ∣ j

-- The full cosine coefficient is non-negative.
--
-- 全序列余弦系数非负。
cosTermG-nonNeg : (x : RealI) (j : ℕ) → 0ℚ ≤ cosTermG x j
cosTermG-nonNeg x j = cosAbs-nonNeg ∣ centre x j ∣ (0≤∣p∣ (centre x j)) j

-- Past three plus the bound the coefficient decays from that anchor.
--
-- 越过三加界之后系数自该锚点起衰减。
cosTermG≤geo : (x : RealI) (N : ℕ)
  (q≤N : (j : ℕ) → ∣ centre x j ∣ ≤ embed N) (n : ℕ)
  → 3 +ℕ N ≤ℕ n
  → cosTermG x n ≤ cosGeo-const N * recipPow2 (n ∸ (3 +ℕ N))
cosTermG≤geo x N q≤N n h =
  ≤-trans
    (≤-reflexive (cong (λ z → cosAbs ∣ centre x n ∣ z)
      (sym (NP.m+[n∸m]≡n {3 +ℕ N} {n} h))))
    (cosTerm-geo ∣ centre x n ∣ (0≤∣p∣ (centre x n)) N (q≤N n) (n ∸ (3 +ℕ N)))

-- The prefix index is recovered by adding the discarded part.
--
-- 加上被去掉的部分即还原前缀下标。
∸-idx : (N n i : ℕ) → 3 +ℕ N ≤ℕ n
  → (n +ℕ i) ∸ (3 +ℕ N) ≡ (n ∸ (3 +ℕ N)) +ℕ i
∸-idx N n i h =
  trans (cong (λ z → z ∸ (3 +ℕ N))
    (cong (_+ℕ i) (sym (NP.m+[n∸m]≡n {3 +ℕ N} {n} h))))
    (∸-shift (3 +ℕ N) (n ∸ (3 +ℕ N)) i)

-- Each shifted coefficient falls below the shifted geometric scale.
--
-- 每个平移系数落在平移几何量标之下。
cosTermG-tail : (x : RealI) (N : ℕ)
  (q≤N : (j : ℕ) → ∣ centre x j ∣ ≤ embed N) (n i : ℕ)
  → 3 +ℕ N ≤ℕ n
  → cosTermG x (n +ℕ i)
    ≤ cosGeo-const N * recipPow2 ((n ∸ (3 +ℕ N)) +ℕ i)
cosTermG-tail x N q≤N n i h =
  ≤-trans
    (cosTermG≤geo x N q≤N (n +ℕ i) (NP.≤-trans h (NP.m≤m+n n i)))
    (≤-reflexive (cong (λ z → cosGeo-const N * recipPow2 z) (∸-idx N n i h)))

-- A shifted tail is dominated termwise by the shifted geometric scale.
--
-- 平移的尾部逐项由平移几何量标优控。
cosShiftG≤geo : (x : RealI) (N : ℕ)
  (q≤N : (j : ℕ) → ∣ centre x j ∣ ≤ embed N) (n d : ℕ)
  → 3 +ℕ N ≤ℕ n
  → totSum (λ i → cosTermG x (n +ℕ i)) d
    ≤ totSum (λ i → cosGeo-const N * recipPow2 ((n ∸ (3 +ℕ N)) +ℕ i)) d
cosShiftG≤geo x N q≤N n d h =
  totSum-mono (λ i → cosTermG x (n +ℕ i))
    (λ i → cosGeo-const N * recipPow2 ((n ∸ (3 +ℕ N)) +ℕ i))
    (λ i → cosTermG-tail x N q≤N n i h) d

-- The shifted tail collapses to the shifted geometric sum.
--
-- 平移的尾部收成平移的几何和。
cosShiftG : (x : RealI) (N : ℕ)
  (q≤N : (j : ℕ) → ∣ centre x j ∣ ≤ embed N) (n d : ℕ)
  → 3 +ℕ N ≤ℕ n
  → totSum (λ i → cosTermG x (n +ℕ i)) d
    ≤ cosGeo-const N * rSum (n ∸ (3 +ℕ N)) d
cosShiftG x N q≤N n d h =
  begin≤ totSum (λ i → cosTermG x (n +ℕ i)) d
    ≤⟨ cosShiftG≤geo x N q≤N n d h ⟩
    totSum (λ i → cosGeo-const N * recipPow2 ((n ∸ (3 +ℕ N)) +ℕ i)) d
    ≤⟨ ≤-reflexive (totSum-scale (cosGeo-const N)
         (λ i → recipPow2 ((n ∸ (3 +ℕ N)) +ℕ i)) d) ⟩
    cosGeo-const N * rSum (n ∸ (3 +ℕ N)) d
  ≤∎

-- The doubled wide constant is non-negative.
--
-- 二倍的宽常数非负。
0≤cosGeo-double : (N : ℕ) → 0ℚ ≤ cosGeo-const N * 2ℚ
0≤cosGeo-double N =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = cosGeo-const N} {b = 0ℚ} {b' = 2ℚ}
      (≤-refl {0ℚ}) (0≤cosGeo-const N) (≤-refl {0ℚ}) 0≤2ℚ)

-- The shifted geometric sum stays below the doubled scale.
--
-- 平移的几何和保持在二倍量标之下。
cosRSumG : (N m d : ℕ)
  → cosGeo-const N * rSum m d ≤ (cosGeo-const N * 2ℚ) * recipPow2 m
cosRSumG N m d =
  begin≤ cosGeo-const N * rSum m d
    ≤⟨ *-mono-≤-nonNeg (0≤cosGeo-const N) (≤-refl) (rSum-nonNeg m d) (rSum≤ m d) ⟩
    cosGeo-const N * (2ℚ * recipPow2 m)
    ≤⟨ ≤-reflexive (sym (*-assoc (cosGeo-const N) 2ℚ (recipPow2 m))) ⟩
    (cosGeo-const N * 2ℚ) * recipPow2 m
  ≤∎

-- A shifted tail of cosine coefficients is bounded by the doubled scale.
--
-- 余弦系数平移尾部的界为二倍量标。
sumBoundG : (x : RealI) (N : ℕ)
  (q≤N : (j : ℕ) → ∣ centre x j ∣ ≤ embed N) (n d : ℕ)
  → 3 +ℕ N ≤ℕ n
  → totSum (λ i → cosTermG x (n +ℕ i)) d
    ≤ (cosGeo-const N * 2ℚ) * recipPow2 (n ∸ (3 +ℕ N))
sumBoundG x N q≤N n d h =
  begin≤ totSum (λ i → cosTermG x (n +ℕ i)) d
    ≤⟨ cosShiftG x N q≤N n d h ⟩
    cosGeo-const N * rSum (n ∸ (3 +ℕ N)) d
    ≤⟨ cosRSumG N (n ∸ (3 +ℕ N)) d ⟩
    (cosGeo-const N * 2ℚ) * recipPow2 (n ∸ (3 +ℕ N))
  ≤∎

------------------------------------------------------------------------
-- The natural bound and the wide modulus
--
-- 自然界与宽模数

-- The natural bound attached to a representative.
--
-- 附在代表元上的自然界。
cosBoundN : (x : RealI) → ℕ
cosBoundN x = suc (proj₁ (rat-under-nat (bound x) (0≤bound x)))

-- The centre of the representative stays below the natural bound.
--
-- 代表元的中心保持在该自然界之下。
centre≤cosBoundN : (x : RealI) (n : ℕ) → ∣ centre x n ∣ ≤ embed (cosBoundN x)
centre≤cosBoundN x n =
  ≤-trans (centre-abs≤bound x n) (proj₂ (rat-under-nat (bound x) (0≤bound x)))

-- The first part of the wide modulus comes from the plain geometric scale.
--
-- 宽模数的第一部分来自纯几何量标。
cosModC : (x : RealI) (k : ℕ) → ℕ
cosModC x k =
  proj₁ (recipPow2-bound (cosGeo-const (cosBoundN x))
    (0≤cosGeo-const (cosBoundN x)) k)

-- The second part of the wide modulus comes from the doubled scale.
--
-- 宽模数的第二部分来自二倍量标。
cosModH : (x : RealI) (k : ℕ) → ℕ
cosModH x k =
  proj₁ (recipPow2-bound (cosGeo-const (cosBoundN x) * 2ℚ)
    (0≤cosGeo-double (cosBoundN x)) k)

-- The wide modulus sums the anchor, the bound and both thresholds.
--
-- 宽模数把锚点、界与两个阈值相加。
cosModG : (x : RealI) (k : ℕ) → ℕ
cosModG x k = ((3 +ℕ cosBoundN x) +ℕ cosModC x k) +ℕ cosModH x k

-- The decay anchor lies below the wide modulus.
--
-- 衰减锚点在宽模数之下。
anchor≤modG : (x : RealI) (k : ℕ) → 3 +ℕ cosBoundN x ≤ℕ cosModG x k
anchor≤modG x k =
  NP.≤-trans (NP.m≤m+n (3 +ℕ cosBoundN x) (cosModC x k))
    (NP.m≤m+n ((3 +ℕ cosBoundN x) +ℕ cosModC x k) (cosModH x k))

-- The first threshold stays below the shifted index.
--
-- 第一个阈值在平移下标之下。
cosModC≤shift : (x : RealI) (k n : ℕ) → cosModG x k ≤ℕ n
  → cosModC x k ≤ℕ n ∸ (3 +ℕ cosBoundN x)
cosModC≤shift x k n h =
  beginℕ≤ cosModC x k
    ≤ℕ⟨ NP.m≤m+n (cosModC x k) (cosModH x k) ⟩
    cosModC x k +ℕ cosModH x k
    ≤ℕ⟨ NP.≤-reflexive (sym (∸-shift (3 +ℕ cosBoundN x) (cosModC x k) (cosModH x k))) ⟩
    cosModG x k ∸ (3 +ℕ cosBoundN x)
    ≤ℕ⟨ NP.∸-mono h (NP.≤-refl {3 +ℕ cosBoundN x}) ⟩
    n ∸ (3 +ℕ cosBoundN x)
  ≤ℕ∎

-- The second threshold stays below the shifted index.
--
-- 第二个阈值在平移下标之下。
cosModH≤shift : (x : RealI) (k n : ℕ) → cosModG x k ≤ℕ n
  → cosModH x k ≤ℕ n ∸ (3 +ℕ cosBoundN x)
cosModH≤shift x k n h =
  beginℕ≤ cosModH x k
    ≤ℕ⟨ NP.m≤n+m (cosModH x k) (cosModC x k) ⟩
    cosModC x k +ℕ cosModH x k
    ≤ℕ⟨ NP.≤-reflexive (sym (∸-shift (3 +ℕ cosBoundN x) (cosModC x k) (cosModH x k))) ⟩
    cosModG x k ∸ (3 +ℕ cosBoundN x)
    ≤ℕ⟨ NP.∸-mono h (NP.≤-refl {3 +ℕ cosBoundN x}) ⟩
    n ∸ (3 +ℕ cosBoundN x)
  ≤ℕ∎

------------------------------------------------------------------------
-- The Cauchy estimate and the total cosine
--
-- 柯西估计与全域余弦

-- From the wide modulus on, the partial sums differ by less than the k-th
-- precision.
--
-- 自宽模数起，部分和相差不足第 k 层精度。
partial-ltG : (x : RealI) (k n d : ℕ) → cosModG x k ≤ℕ n
  → ∣ altSum (cosTermG x) (n +ℕ d) - altSum (cosTermG x) n ∣ < ε k
partial-ltG x k n d N≤n =
  begin< ∣ altSum (cosTermG x) (n +ℕ d) - altSum (cosTermG x) n ∣
    ≤⟨ altSum-tail-abs≤totSum (cosTermG x) (cosTermG-nonNeg x) n d ⟩≤⟨
    sumBoundG x (cosBoundN x) (centre≤cosBoundN x) n d
      (NP.≤-trans (anchor≤modG x k) N≤n) ⟩<[
    proj₂ (recipPow2-bound (cosGeo-const (cosBoundN x) * 2ℚ)
      (0≤cosGeo-double (cosBoundN x)) k) (n ∸ (3 +ℕ cosBoundN x))
      (cosModH≤shift x k n N≤n) ]

-- The Cauchy estimate on the two possible orders of the indices.
--
-- 在两种下标次序上的柯西估计。
cosPairBothG : (x : RealI) (k n m : ℕ)
  → cosModG x k ≤ℕ n → cosModG x k ≤ℕ m → (n ≤ℕ m) ⊎ (m ≤ℕ n)
  → ∣ altSum (cosTermG x) n - altSum (cosTermG x) m ∣ < ε k
cosPairBothG x k n m N≤n N≤m (inj₁ n≤m) =
  ≤-<-trans
    (≤-reflexive
      (trans (cong (λ z → ∣ altSum (cosTermG x) n - z ∣)
               (sym (cong (altSum (cosTermG x)) (NP.m+[n∸m]≡n {n} {m} n≤m))))
             (abs-alt-swap (cosTermG x) n (n +ℕ (m ∸ n)))))
    (partial-ltG x k n (m ∸ n) N≤n)
cosPairBothG x k n m N≤n N≤m (inj₂ m≤n) =
  ≤-<-trans
    (≤-reflexive (cong (λ z → ∣ z - altSum (cosTermG x) m ∣)
      (sym (cong (altSum (cosTermG x)) (NP.m+[n∸m]≡n {m} {n} m≤n)))))
    (partial-ltG x k m (n ∸ m) N≤m)

-- The Cauchy estimate for the full cosine coefficients.
--
-- 全序列余弦系数的柯西估计。
cosPairG : (x : RealI) (k n m : ℕ)
  → cosModG x k ≤ℕ n → cosModG x k ≤ℕ m
  → ∣ altSum (cosTermG x) n - altSum (cosTermG x) m ∣ < ε k
cosPairG x k n m N≤n N≤m =
  cosPairBothG x k n m N≤n N≤m (NP.≤-total n m)

-- The total cosine of a representative.
--
-- 代表元上的全域余弦。
cosRep : RealI → RealI
cosRep x = altLimit (cosTermG x) (cosModG x) (cosPairG x)

-- The total cosine series as a Cauchy sequence.
--
-- 全域余弦级数作为柯西序列。
cosSeqG : (x : RealI) → CauchySeq
cosSeqG x = altSeq (cosTermG x) (cosModG x) (cosPairG x)

-- The total cosine is the real number of its own series.
--
-- 全域余弦就是其自身级数对应的实数。
cosRep-alt : (x : RealI) → cosRep x ≡ cauchy→realI (cosSeqG x)
cosRep-alt x = refl

------------------------------------------------------------------------
-- Coefficients of the point cosine
--
-- 点余弦的系数

-- At an embedded rational the full cosine series reads the same
-- coefficients as the point cosine.
--
-- 在嵌入的有理点上，全域余弦级数读出与点余弦相同的系数。
cosTermG-point : (r : ℚ) (0≤r : 0ℚ ≤ r) (j : ℕ)
  → cosTermG (point r) j ≡ cosAbs r j
cosTermG-point r 0≤r j =
  trans (cong (λ z → cosAbs ∣ z ∣ j) (centre-point r j))
        (cong (λ z → cosAbs z j) (0≤p⇒∣p∣≡p {r} 0≤r))

------------------------------------------------------------------------
-- Agreement at embedded rationals
--
-- 嵌入有理点上的一致

-- On an embedded rational of the unit interval the total cosine is the
-- point cosine. The two series differ only in their moduli and in the
-- absolute value around the centre, so the coefficient equality settles
-- the limit.
--
-- 在单位区间的嵌入有理点上，全域余弦就是点余弦。两个级数只差模数与
-- 中心处的绝对值，故系数相等即定极限。
cosRep-point≈cosq : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → cosRep (point r) ≈ℝ cosq r 0≤r r≤1
cosRep-point≈cosq r 0≤r r≤1 =
  altLimit-cong-eq (cosTermG (point r)) (cosAbs r)
    (cosModG (point r)) (λ k → suc (suc k))
    (cosPairG (point r)) (cosPair r 0≤r r≤1)
    (cosTermG-point r 0≤r)

------------------------------------------------------------------------
-- Non-vanishing at embedded rationals
--
-- 嵌入有理点上的非零性

-- On an embedded point of the unit interval the total cosine is not
-- zero, because the point cosine is positive there.
--
-- 在单位区间的嵌入点上，全域余弦不为零，因为点余弦在该处为正。
cosRep-point-nonzero : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → ¬_ (cosRep (point r) ≈ℝ 0ℝ)
cosRep-point-nonzero r 0≤r r≤1 c≈0 =
  cosq-nonzero r 0≤r r≤1
    (≈ℝ-trans (≈ℝ-sym (cosRep-point≈cosq r 0≤r r≤1)) c≈0)

------------------------------------------------------------------------
-- Agreement with the wide cosine at embedded rationals
--
-- 嵌入有理点上与宽域余弦的一致

-- Below two an embedded rational carries non-negative centres, so the
-- total cosine agrees with the wide cosine as well.
--
-- 二以下的嵌入有理点中心非负，故全域余弦也与宽域余弦一致。
cosRep-point≈cosqW : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → cosRep (point q) ≈ℝ cosqW q 0≤q q≤2
cosRep-point≈cosqW q 0≤q q≤2 =
  altLimit-cong-eq (cosTermG (point q)) (cosAbs q)
    (cosModG (point q)) (λ k → suc (cosW-mod k))
    (cosPairG (point q)) (cosPairW q 0≤q q≤2)
    (cosTermG-point q 0≤q)

------------------------------------------------------------------------
-- No zero of the total cosine outside the fine window
--
-- 全域余弦在细带之外没有零点

-- The bracket that confines the zero of the wide cosine transfers to the
-- total cosine at embedded rationals.
--
-- 约束宽域余弦零点的细带转移到嵌入有理点上的全域余弦。
cosRep-point-no-zero-outside : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → (q ≤ q-lo2) ⊎ (q-hi2 ≤ q)
  → ¬_ (cosRep (point q) ≈ℝ 0ℝ)
cosRep-point-no-zero-outside q 0≤q q≤2 outside c≈0 =
  cosqW-no-zero-outside q 0≤q q≤2 outside
    (≈ℝ-trans (≈ℝ-sym (cosRep-point≈cosqW q 0≤q q≤2)) c≈0)
