------------------------------------------------------------------------
-- Finite geometric sum of the atan slope series and its pointwise bracket
--
-- atan 斜率级数的有限几何和及其逐点夹逼
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.SlopeGeom where

open import Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _≤_)
open import Data.Rational.Properties using
  ( ≤-refl; ≤-trans; ≤-reflexive; *-assoc; *-comm; *-identityˡ; *-identityʳ
  ; *-zeroʳ; +-assoc; +-identityʳ; +-inverseˡ; +-inverseʳ; *-distribˡ-+
  ; *-distribʳ-+; neg-distribˡ-*; neg-distribʳ-*)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive)
open import Real using (embed; 0≤embed)
open import Real.Interval.Atan.Core using
  (qpow; qpow-add; qpow-nonNeg; sign; altSum; altSum-suc; idx; idx·inv≡1; atanInv
  ; atanInv-nonNeg; atanTerm)
open import Real.Interval.Atan.DiffDec using
  (geomDiff; geomDiff-lower; geomDiff-nonNeg)
open import Real.Interval.Atan.DiffUpper using (geomDiff-upper)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Node using (mul-nonNeg)

------------------------------------------------------------------------
-- Moving the sign inside a product
--
-- 把符号移进乘积

-- One factor of -1 may be moved from the left to the right of a triple
-- product. This is the only rearranging the sign lemma needs.
--
-- 三元乘积中的 -1 因子可由左端移到右端。符号引理只需这一处移位。
slopeMulStep : (s x u : ℚ) → (- s) * (x * u) ≡ (s * x) * - u
slopeMulStep s x u = begin
  (- s) * (x * u)
    ≡⟨ sym (neg-distribˡ-* s (x * u)) ⟩
  - (s * (x * u))
    ≡⟨ cong -_ (sym (*-assoc s x u)) ⟩
  - ((s * x) * u)
    ≡⟨ neg-distribʳ-* (s * x) u ⟩
  (s * x) * - u
  ∎

------------------------------------------------------------------------
-- The sign of a power
--
-- 幂的符号

-- An alternating sign times a power equals the power of the negated base.
-- This is what lets the slope series be read as a geometric series with
-- ratio -u.
--
-- 交替符号乘幂等于取负底数的同次幂。斜率级数正是靠它读成公比为 -u 的
-- 几何级数。
sign-mul-qpow : (u : ℚ) (n : ℕ) → sign n * qpow u n ≡ qpow (- u) n
sign-mul-qpow u zero = *-identityˡ 1ℚ
sign-mul-qpow u (suc n) = begin
  sign (suc n) * qpow u (suc n)
    ≡⟨⟩
  (- sign n) * (qpow u n * u)
    ≡⟨ slopeMulStep (sign n) (qpow u n) u ⟩
  (sign n * qpow u n) * - u
    ≡⟨ cong (_* - u) (sign-mul-qpow u n) ⟩
  qpow (- u) n * - u
    ≡⟨⟩
  qpow (- u) (suc n)
  ∎

------------------------------------------------------------------------
-- One geometric step
--
-- 几何级数的一步

-- The recurrence behind the closed form: the difference of the running
-- total from 1, plus one further term, reproduces the next term with the
-- opposite sign.
--
-- 闭式的递推：总和与 1 之差再加上下一项，等于下一项取负号的同一结果。
slopeStep : (u v : ℚ) → (1ℚ + - v) + ((1ℚ + u) * v) ≡ 1ℚ + v * u
slopeStep u v = begin
  (1ℚ + - v) + ((1ℚ + u) * v)
    ≡⟨ cong (λ z → (1ℚ + - v) + z) (*-distribʳ-+ v 1ℚ u) ⟩
  (1ℚ + - v) + (1ℚ * v + u * v)
    ≡⟨ cong (λ z → (1ℚ + - v) + (z + u * v)) (*-identityˡ v) ⟩
  (1ℚ + - v) + (v + u * v)
    ≡⟨ sym (+-assoc (1ℚ + - v) v (u * v)) ⟩
  ((1ℚ + - v) + v) + u * v
    ≡⟨ cong (λ z → z + u * v) (+-assoc 1ℚ (- v) v) ⟩
  (1ℚ + ((- v) + v)) + u * v
    ≡⟨ cong (λ z → (1ℚ + z) + u * v) (+-inverseˡ v) ⟩
  (1ℚ + 0ℚ) + u * v
    ≡⟨ cong (λ z → z + u * v) (+-identityʳ 1ℚ) ⟩
  1ℚ + u * v
    ≡⟨ cong (1ℚ +_) (*-comm u v) ⟩
  1ℚ + v * u
  ∎

------------------------------------------------------------------------
-- The closed form
--
-- 闭式

-- The finite alternating geometric sum, cross multiplied by the
-- denominator 1 + u so that no division is needed.
--
-- 有限交替几何和，与分母 1 + u 交叉相乘，以避开除法。
altGeom : (u : ℚ) (N : ℕ)
  → (1ℚ + u) * altSum (λ n → qpow u n) N ≡ 1ℚ + - (qpow (- u) N)
altGeom u zero = trans (*-zeroʳ (1ℚ + u)) (sym (+-inverseʳ 1ℚ))
altGeom u (suc N) = begin
  (1ℚ + u) * altSum (λ n → qpow u n) (suc N)
    ≡⟨ cong ((1ℚ + u) *_) (altSum-suc (λ n → qpow u n) N) ⟩
  (1ℚ + u) * (altSum (λ n → qpow u n) N + sign N * qpow u N)
    ≡⟨ *-distribˡ-+ (1ℚ + u) (altSum (λ n → qpow u n) N) (sign N * qpow u N) ⟩
  (1ℚ + u) * altSum (λ n → qpow u n) N + (1ℚ + u) * (sign N * qpow u N)
    ≡⟨ cong₂ _+_ (altGeom u N)
         (cong ((1ℚ + u) *_) (sign-mul-qpow u N)) ⟩
  (1ℚ + - (qpow (- u) N)) + ((1ℚ + u) * qpow (- u) N)
    ≡⟨ slopeStep u (qpow (- u) N) ⟩
  1ℚ + qpow (- u) N * u
    ≡⟨ cong (1ℚ +_)
         (sym (trans (neg-distribʳ-* (qpow (- u) N) (- u))
           (cong (qpow (- u) N *_) (neg-involutive u)))) ⟩
  1ℚ + - (qpow (- u) N * - u)
    ≡⟨⟩
  1ℚ + - (qpow (- u) (suc N))
  ∎

------------------------------------------------------------------------
-- The power of a product
--
-- 乘积的幂

-- A power of a product splits into the product of the two powers.
--
-- 乘积的幂分解为两个幂之积。
qpow-mul : (x y : ℚ) (n : ℕ) → qpow (x * y) n ≡ qpow x n * qpow y n
qpow-mul x y zero = sym (*-identityʳ 1ℚ)
qpow-mul x y (suc n) = begin
  qpow (x * y) (suc n)
    ≡⟨⟩
  qpow (x * y) n * (x * y)
    ≡⟨ cong (_* (x * y)) (qpow-mul x y n) ⟩
  (qpow x n * qpow y n) * (x * y)
    ≡⟨ sym (*-assoc (qpow x n * qpow y n) x y) ⟩
  ((qpow x n * qpow y n) * x) * y
    ≡⟨ cong (_* y) (*-assoc (qpow x n) (qpow y n) x) ⟩
  (qpow x n * (qpow y n * x)) * y
    ≡⟨ cong (λ z → (qpow x n * z) * y) (*-comm (qpow y n) x) ⟩
  (qpow x n * (x * qpow y n)) * y
    ≡⟨ cong (_* y) (sym (*-assoc (qpow x n) x (qpow y n))) ⟩
  ((qpow x n * x) * qpow y n) * y
    ≡⟨ *-assoc (qpow x n * x) (qpow y n) y ⟩
  (qpow x n * x) * (qpow y n * y)
    ≡⟨⟩
  qpow x (suc n) * qpow y (suc n)
  ∎

------------------------------------------------------------------------
-- Even exponents
--
-- 偶次幂

-- An even power of the base is the power of the square; this is the step
-- that turns the odd-indexed arctangent terms into a geometric series.
--
-- 底数的偶次幂等于平方的幂，正是把奇下标反正切项化为几何级数的那一步。
qpow-even : (q : ℚ) (n : ℕ) → qpow q (n +ℕ n) ≡ qpow (q * q) n
qpow-even q n = trans (qpow-add q n n) (sym (qpow-mul q q n))

------------------------------------------------------------------------
-- The atan slope ratio
--
-- atan 斜率比

-- The finite geometric closed form for the alternating even powers, with
-- the denominator 1 + q² multiplied through. The series is the truncation
-- of the atan slope series, so the right hand side is its exact remainder.
--
-- 交替偶次幂的有限几何闭式，乘过分母 1 + q²。该级数就是 atan 斜率级数的
-- 截断，故右端是其精确余项。
atanGeom : (q : ℚ) (N : ℕ)
  → (1ℚ + q * q) * altSum (λ n → qpow (q * q) n) N ≡ 1ℚ + - (qpow (- (q * q)) N)
atanGeom q N = altGeom (q * q) N

------------------------------------------------------------------------
-- The odd power with the sign absorbed
--
-- 吸收符号的奇次幂

-- The alternating odd power is the geometric power of ratio -q² times one
-- factor of q. This separates the geometric factor from the odd
-- reciprocal, which is exactly what an arctangent tail estimate needs.
--
-- 交替奇次幂等于公比 -q² 的几何幂乘一个 q 因子。这一步把几何因子与奇下标
-- 倒数分离，正是反正切尾界所需。
atanPow : (q : ℚ) (n : ℕ) → sign n * qpow q (idx n) ≡ q * qpow (- (q * q)) n
atanPow q n = begin
  sign n * qpow q (idx n)
    ≡⟨⟩
  sign n * (qpow q (n +ℕ n) * q)
    ≡⟨ cong (λ z → sign n * (z * q)) (qpow-even q n) ⟩
  sign n * (qpow (q * q) n * q)
    ≡⟨ sym (*-assoc (sign n) (qpow (q * q) n) q) ⟩
  (sign n * qpow (q * q) n) * q
    ≡⟨ cong (_* q) (sign-mul-qpow (q * q) n) ⟩
  qpow (- (q * q)) n * q
    ≡⟨ *-comm (qpow (- (q * q)) n) q ⟩
  q * qpow (- (q * q)) n
  ∎

------------------------------------------------------------------------
-- The arctangent term with the sign absorbed
--
-- 吸收符号的反正切通项

-- The signed arctangent term is q times the geometric power times the odd
-- reciprocal, so a finite alternating sum of terms is q times a finite
-- geometric-weighted sum.
--
-- 带符号的反正切通项等于 q 乘几何幂再乘奇下标倒数；故通项的有限交替和就是
-- q 乘一个有限几何加权和。
atanTerm-sign : (q : ℚ) (n : ℕ)
  → sign n * atanTerm q n ≡ (q * qpow (- (q * q)) n) * atanInv n
atanTerm-sign q n = begin
  sign n * atanTerm q n
    ≡⟨⟩
  sign n * (qpow q (idx n) * atanInv n)
    ≡⟨ sym (*-assoc (sign n) (qpow q (idx n)) (atanInv n)) ⟩
  (sign n * qpow q (idx n)) * atanInv n
    ≡⟨ cong (_* atanInv n) (atanPow q n) ⟩
  (q * qpow (- (q * q)) n) * atanInv n
  ∎

------------------------------------------------------------------------
-- Factoring one alternating term
--
-- 交替通项的因式分解

-- The signed arctangent term is q times the signed geometric term. The
-- factor q is pulled out and the sign is put back in front, so that a
-- finite alternating sum of terms factors by q.
--
-- 带符号的反正切通项等于 q 乘带符号几何项。提出q因子并把符号放回前面，
-- 从而通项的有限交替和可以提出 q。
atanTerm-factor : (q : ℚ) (n : ℕ)
  → sign n * atanTerm q n ≡ q * (sign n * (qpow (q * q) n * atanInv n))
atanTerm-factor q n = begin
  sign n * atanTerm q n
    ≡⟨⟩
  sign n * (qpow q (idx n) * atanInv n)
    ≡⟨ sym (*-assoc (sign n) (qpow q (idx n)) (atanInv n)) ⟩
  (sign n * qpow q (idx n)) * atanInv n
    ≡⟨ cong (_* atanInv n) (atanPow q n) ⟩
  (q * qpow (- (q * q)) n) * atanInv n
    ≡⟨ cong (λ z → (q * z) * atanInv n) (sym (sign-mul-qpow (q * q) n)) ⟩
  (q * (sign n * qpow (q * q) n)) * atanInv n
    ≡⟨ *-assoc q (sign n * qpow (q * q) n) (atanInv n) ⟩
  q * ((sign n * qpow (q * q) n) * atanInv n)
    ≡⟨ cong (q *_) (*-assoc (sign n) (qpow (q * q) n) (atanInv n)) ⟩
  q * (sign n * (qpow (q * q) n * atanInv n))
  ∎

------------------------------------------------------------------------
-- The arctangent partial sum factors by q
--
-- 反正切部分和提出 q 因子

-- The finite alternating sum of arctangent terms is q times the finite
-- alternating sum of the geometric powers weighted by the odd reciprocals.
--
-- 反正切通项的有限交替和等于 q 乘「几何幂加权奇倒数」的有限交替和。
atanSum-sign : (q : ℚ) (N : ℕ)
  → altSum (λ n → atanTerm q n) N
  ≡ q * altSum (λ n → qpow (q * q) n * atanInv n) N
atanSum-sign q zero = sym (*-zeroʳ q)
atanSum-sign q (suc N) = begin
  altSum (λ n → atanTerm q n) (suc N)
    ≡⟨⟩
  altSum (λ n → atanTerm q n) N + sign N * atanTerm q N
    ≡⟨ cong₂ _+_ (atanSum-sign q N) (atanTerm-factor q N) ⟩
  q * altSum (λ n → qpow (q * q) n * atanInv n) N
    + q * (sign N * (qpow (q * q) N * atanInv N))
    ≡⟨ sym (*-distribˡ-+ q (altSum (λ n → qpow (q * q) n * atanInv n) N)
                                (sign N * (qpow (q * q) N * atanInv N))) ⟩
  q * (altSum (λ n → qpow (q * q) n * atanInv n) N
       + sign N * (qpow (q * q) N * atanInv N))
    ≡⟨⟩
  q * altSum (λ n → qpow (q * q) n * atanInv n) (suc N)
  ∎

------------------------------------------------------------------------
-- Rescaling by the odd reciprocal
--
-- 用奇倒数重标

-- The length factor times the even power, weighted by the odd reciprocal,
-- is exactly the power of the square: the length cancels its own
-- reciprocal and the even power becomes a power of the square.
--
-- 长度因子乘偶次幂、再乘奇倒数，恰为平方的幂：长度与其倒数相消，偶次幂化为
-- 平方的幂。
idx-scale : (r : ℚ) (k : ℕ)
          → (embed (idx k) * qpow r (k +ℕ k)) * atanInv k ≡ qpow (r * r) k
idx-scale r k = begin
  (embed (idx k) * qpow r (k +ℕ k)) * atanInv k
    ≡⟨ *-assoc (embed (idx k)) (qpow r (k +ℕ k)) (atanInv k) ⟩
  embed (idx k) * (qpow r (k +ℕ k) * atanInv k)
    ≡⟨ cong (embed (idx k) *_) (*-comm (qpow r (k +ℕ k)) (atanInv k)) ⟩
  embed (idx k) * (atanInv k * qpow r (k +ℕ k))
    ≡⟨ sym (*-assoc (embed (idx k)) (atanInv k) (qpow r (k +ℕ k))) ⟩
  (embed (idx k) * atanInv k) * qpow r (k +ℕ k)
    ≡⟨ cong (_* qpow r (k +ℕ k)) (idx·inv≡1 k) ⟩
  1ℚ * qpow r (k +ℕ k)
    ≡⟨ *-identityˡ (qpow r (k +ℕ k)) ⟩
  qpow r (k +ℕ k)
    ≡⟨ qpow-even r k ⟩
  qpow (r * r) k
  ∎

------------------------------------------------------------------------
-- The two halves of the bracket
--
-- 夹逼的两侧

-- The smaller base's geometric power bounds the slope term from below.
--
-- 较小底的几何幂从下方界住斜率项。
dq-term-lo : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (k : ℕ)
           → qpow (q * q) k ≤ geomDiff q' q (idx k) * atanInv k
dq-term-lo q q' 0≤q q≤q' k =
  ≤-trans (≤-reflexive (sym (idx-scale q k)))
    (*-mono-≤-nonNeg {a = embed (idx k) * qpow q (k +ℕ k)}
                     {a' = geomDiff q' q (idx k)}
                     {b = atanInv k} {b' = atanInv k}
      (mul-nonNeg (0≤embed (idx k)) (qpow-nonNeg q 0≤q (k +ℕ k)))
      (geomDiff-lower q q' 0≤q q≤q' (k +ℕ k))
      (atanInv-nonNeg k)
      (≤-refl {atanInv k}))

-- The larger base's geometric power bounds the slope term from above.
--
-- 较大底的几何幂从上方界住斜率项。
dq-term-hi : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (k : ℕ)
           → geomDiff q' q (idx k) * atanInv k ≤ qpow (q' * q') k
dq-term-hi q q' 0≤q q≤q' k =
  ≤-trans
    (*-mono-≤-nonNeg {a = geomDiff q' q (idx k)}
                     {a' = embed (idx k) * qpow q' (k +ℕ k)}
                     {b = atanInv k} {b' = atanInv k}
      (geomDiff-nonNeg q q' 0≤q (≤-trans 0≤q q≤q') (idx k))
      (geomDiff-upper q q' 0≤q q≤q' (k +ℕ k))
      (atanInv-nonNeg k)
      (≤-refl {atanInv k}))
    (≤-reflexive (idx-scale q' k))
