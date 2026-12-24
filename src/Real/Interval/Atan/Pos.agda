------------------------------------------------------------------------
-- Strict positivity of atanq on (0, 1)
--
-- atanq 在 (0, 1) 上的严格正性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.Pos where

open import Data.Integer.Base using (+<+)
open import Data.Nat using (ℕ; zero; suc; _∸_; z≤n; s≤s; z<s; s<s)
  renaming (_+_ to _+ℕ_; _≤_ to _≤N_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _*_; _-_)
  renaming (-_ to neg)
open import Data.Rational.Base using (1/_; positive; *≡*; *<*)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; ≤-<-trans; <-≤-trans; <⇒≤; *-identityˡ
  ; *-identityʳ; *-monoʳ-<-pos; +-identityʳ; +-mono-≤; neg-distribˡ-*
  ; neg-antimono-≤; pos⇒nonZero; 1/pos⇒pos; positive⁻¹; ≃⇒≡; <-irrefl
  ; +-comm; +-monoˡ-<; +-monoʳ-<; neg-antimono-<; <-asym)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; subst; subst₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive; 0<1; lt-shift; neg-0)
open import Real using (CauchySeq; embed; embed-mono-<)
open CauchySeq using (f)
open import Real.CauchyToInterval using (M; M-mono; μ≤M; node-go; cauchy→realI)
open import Real.IntervalEquiv using (l; u)
open import Real.Interval using (RealI; δ; δ-pos; embedℚ)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Atan.Core using
  (qpow; qpow-nonNeg; qpow-le-one; idx; atanInv; atanInv-nonNeg; atanTerm
  ; atanTerm-zero; atanTerm-nonNeg; atanTerm-dec; sign; altSum; altSum-bounds
  ; shift; atanSeq; atanq; altSum-one; altSum-suc)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; strict-recip; recip-antitone; 0<embed2)
open import Real.Interval.Node using (width-dyadic; u-zero; u-dyadic; l-dyadic)
open import Real.Interval.OrderLaws using (width-below)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Rational using (pos-diff)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)

------------------------------------------------------------------------
-- Elementary partial sums
--
-- 初等部分和

-- The second sign is plus one, written out for the rewrite below.
--
-- 第二个符号为 +1，单独写出以便下方改写。
sign-two : sign 2 ≡ 1ℚ
sign-two = neg-involutive 1ℚ

-- Negating a factor on the left equals negating the product.
--
-- 左因子取负等于乘积取负。
neg-mul-left : (x : ℚ) → (neg 1ℚ) * x ≡ neg x
neg-mul-left x =
  trans (sym (neg-distribˡ-* 1ℚ x)) (cong neg (*-identityˡ x))

-- The two-term alternating sum is the first term minus the second.
--
-- 两项交错和等于首项减次项。
altSum-two : (a : ℕ → ℚ) → altSum a 2 ≡ a 0 + neg (a 1)
altSum-two a = begin
  altSum a 2
    ≡⟨⟩
  altSum a 1 + (neg 1ℚ) * a 1
    ≡⟨ cong (altSum a 1 +_) (neg-mul-left (a 1)) ⟩
  altSum a 1 + neg (a 1)
    ≡⟨ cong (_+ neg (a 1)) (altSum-one a) ⟩
  a 0 + neg (a 1)
    ∎

------------------------------------------------------------------------
-- The two-term value of the atan series
--
-- atan 级数的二项值

-- The first term is q, so the two-term partial sum is q - atanTerm q 1.
-- This is the positive lower bound that the whole argument rests on.
--
-- 首项即 q，故二项部分和为 q - atanTerm q 1。整条论证所依赖的正下界就是它。
atanSum-two : (q : ℚ) → altSum (atanTerm q) 2 ≡ q - atanTerm q 1
atanSum-two q =
  trans (altSum-two (atanTerm q))
    (cong (λ z → z + neg (atanTerm q 1)) (atanTerm-zero q))

------------------------------------------------------------------------
-- The second term is strictly below the first
--
-- 第二项严格小于首项

-- 1/3 < 1 is strict reciprocal antitonicity at 1 and 3.
--
-- 1/3 < 1 是 1 与 3 处的严格倒数反单调性。
atanInv-one<one : atanInv 1 < 1ℚ
atanInv-one<one = strict-recip 1ℚ (embed 3) 0<1 (embed-mono-< (s<s z<s))

-- q^3 ≤ q on [0,1]: the cube is a square times q, and q^2 ≤ 1.
--
-- [0,1] 上 q^3 ≤ q：三次方是平方乘 q，而 q^2 ≤ 1。
qpow-three≤q : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) → qpow q (idx 1) ≤ q
qpow-three≤q q 0≤q q≤1 =
  subst (λ z → qpow q 2 * q ≤ z) (*-identityˡ q)
    (*-mono-≤-nonNeg {a = qpow q 2} {a' = 1ℚ} {b = q} {b' = q}
      (qpow-nonNeg q 0≤q 2) (qpow-le-one q 0≤q q≤1 2)
      0≤q (≤-refl {q}))

-- atanTerm q 1 = q^3/3 < q, by monotonicity of multiplication with a
-- positive left factor and 1/3 < 1.
--
-- 由正左因子的乘法单调性与 1/3 < 1 得 atanTerm q 1 = q^3/3 < q。
atanTerm-one<q : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (0<q : 0ℚ < q)
               → atanTerm q 1 < q
atanTerm-one<q q 0≤q q≤1 0<q =
  ≤-<-trans
    (*-mono-≤-nonNeg {a = qpow q (idx 1)} {a' = q}
      {b = atanInv 1} {b' = atanInv 1}
      (qpow-nonNeg q 0≤q (idx 1)) (qpow-three≤q q 0≤q q≤1)
      (atanInv-nonNeg 1) (≤-refl {atanInv 1}))
    (subst (λ z → q * atanInv 1 < z) (*-identityʳ q)
      (*-monoʳ-<-pos q {{positive 0<q}} atanInv-one<one))

------------------------------------------------------------------------
-- Splitting a partial sum at the second index
--
-- 在第二个下标处拆分部分和

-- shift turns the tail beyond index 2 into a fresh alternating sum; the
-- sign at 2 is plus one, so the split is a plain addition.
--
-- shift 把下标 2 之后的尾部化成新的交错和；2 处的符号为 +1，
-- 因此拆分就是一次纯加法。
split-two : (a : ℕ → ℚ) (d : ℕ)
          → altSum a (2 +ℕ d) ≡ altSum a 2 + altSum (λ j → a (2 +ℕ j)) d
split-two a d =
  trans (shift a 2 d)
    (cong (altSum a 2 +_)
      (trans (cong (λ z → z * altSum (λ j → a (2 +ℕ j)) d) sign-two)
             (*-identityˡ (altSum (λ j → a (2 +ℕ j)) d))))

-- The tail sequence of the atan series is again non-negative and
-- decreasing, so its alternating sum stays non-negative.
--
-- atan 级数的尾序列仍非负、递减，故其交错和非负。
tail-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (j : ℕ)
         → atanTerm q (2 +ℕ suc j) ≤ atanTerm q (2 +ℕ j)
tail-dec q 0≤q q≤1 j =
  subst (λ k → atanTerm q k ≤ atanTerm q (2 +ℕ j))
    (NP.+-suc 2 j) (atanTerm-dec q 0≤q q≤1 (2 +ℕ j))

-- Every tail term of the arctangent series is non negative.
--
-- 反正切级数的每个尾部项非负。
tail-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (j : ℕ)
            → 0ℚ ≤ atanTerm q (2 +ℕ j)
tail-nonNeg q 0≤q j = atanTerm-nonNeg q 0≤q (2 +ℕ j)

-- The alternating sum of the tail terms is non negative.
--
-- 尾部项的交错和非负。
tail-zero : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (d : ℕ)
          → 0ℚ ≤ altSum (λ j → atanTerm q (2 +ℕ j)) d
tail-zero q 0≤q q≤1 d =
  proj₁ (altSum-bounds (λ j → atanTerm q (2 +ℕ j))
    (tail-dec q 0≤q q≤1) (tail-nonNeg q 0≤q) d)

------------------------------------------------------------------------
-- The lower bound at every level past two
--
-- 每个二层以上层级的下界

-- Beyond index two the sum never falls back below its two-term value,
-- because the tail contributes a non-negative amount. The outer
-- inequalities are reflexive rewrites, so no arithmetic is asked of Agda.
--
-- 下标二以后和式不会落回二项值之下，因为尾部贡献非负。两端不等式都是
-- 自反改写，不让 Agda 做算术。
atanSum-lower : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (d : ℕ) (2≤d : 2 ≤N d)
              → q - atanTerm q 1 ≤ altSum (atanTerm q) d
atanSum-lower q 0≤q q≤1 d 2≤d =
  let
    a = atanTerm q
    T = altSum (λ j → a (2 +ℕ j)) (d ∸ 2)
    split : altSum a d ≡ altSum a 2 + T
    split = trans (cong (altSum a) (sym (NP.m+[n∸m]≡n 2≤d)))
              (split-two a (d ∸ 2))
    step : altSum a 2 ≤ altSum a 2 + T
    step = subst (λ z → z ≤ altSum a 2 + T) (+-identityʳ (altSum a 2))
             (+-mono-≤ (≤-refl {altSum a 2}) (tail-zero q 0≤q q≤1 (d ∸ 2)))
  in begin≤ q - atanTerm q 1
       ≈⟨ sym (atanSum-two q) ⟩
     altSum a 2
       ≤⟨ step ⟩
     altSum a 2 + T
       ≈⟨ sym split ⟩
     altSum a d
       ≤∎

------------------------------------------------------------------------
-- The lower bound at every level past four
--
-- 每个四层以上层级的下界

-- The tail beyond four is non-negative and decreasing.
--
-- 四之后的尾部非负且递减。
tail4-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (j : ℕ)
          → atanTerm q (4 +ℕ suc j) ≤ atanTerm q (4 +ℕ j)
tail4-dec q 0≤q q≤1 j =
  subst (λ z → atanTerm q z ≤ atanTerm q (4 +ℕ j))
    (NP.+-suc 4 j) (atanTerm-dec q 0≤q q≤1 (4 +ℕ j))

tail4-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (j : ℕ)
             → 0ℚ ≤ atanTerm q (4 +ℕ j)
tail4-nonNeg q 0≤q j = atanTerm-nonNeg q 0≤q (4 +ℕ j)

tail4-zero : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (d : ℕ)
           → 0ℚ ≤ altSum (λ j → atanTerm q (4 +ℕ j)) d
tail4-zero q 0≤q q≤1 d =
  proj₁ (altSum-bounds (λ j → atanTerm q (4 +ℕ j))
    (tail4-dec q 0≤q q≤1) (tail4-nonNeg q 0≤q) d)

-- Beyond index four the sum never falls back below its four-term value.
--
-- 下标四以后和式不会落回四项值之下。
atanSum-lower4 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                 (d : ℕ) (4≤d : 4 ≤N d)
               → altSum (atanTerm q) 4 ≤ altSum (atanTerm q) d
atanSum-lower4 q 0≤q q≤1 d 4≤d =
  let
    a = atanTerm q
    T = altSum (λ j → a (4 +ℕ j)) (d ∸ 4)
    split : altSum a d ≡ altSum a (4 +ℕ (d ∸ 4))
    split = cong (altSum a) (sym (NP.m+[n∸m]≡n 4≤d))
    step : altSum a 4 ≤ altSum a 4 + T
    step = subst (λ z → z ≤ altSum a 4 + T) (+-identityʳ (altSum a 4))
             (+-mono-≤ (≤-refl {altSum a 4}) (tail4-zero q 0≤q q≤1 (d ∸ 4)))
  in begin≤ altSum a 4
       ≤⟨ step ⟩
     altSum a 4 + T
       ≈⟨ cong (altSum a 4 +_) (sym (*-identityˡ T)) ⟩
     altSum a 4 + 1ℚ * T
       ≈⟨ sym (shift a 4 (d ∸ 4)) ⟩
     altSum a (4 +ℕ (d ∸ 4))
       ≈⟨ sym split ⟩
     altSum a d
       ≤∎

------------------------------------------------------------------------
-- The lower bound at every level past six
--
-- 每个六层以上层级的下界

tail6-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (j : ℕ)
          → atanTerm q (6 +ℕ suc j) ≤ atanTerm q (6 +ℕ j)
tail6-dec q 0≤q q≤1 j =
  subst (λ z → atanTerm q z ≤ atanTerm q (6 +ℕ j))
    (NP.+-suc 6 j) (atanTerm-dec q 0≤q q≤1 (6 +ℕ j))

tail6-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (j : ℕ)
             → 0ℚ ≤ atanTerm q (6 +ℕ j)
tail6-nonNeg q 0≤q j = atanTerm-nonNeg q 0≤q (6 +ℕ j)

tail6-zero : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (d : ℕ)
           → 0ℚ ≤ altSum (λ j → atanTerm q (6 +ℕ j)) d
tail6-zero q 0≤q q≤1 d =
  proj₁ (altSum-bounds (λ j → atanTerm q (6 +ℕ j))
    (tail6-dec q 0≤q q≤1) (tail6-nonNeg q 0≤q) d)

-- Beyond index six the sum never falls back below its six-term value.
--
-- 下标六以后和式不会落回六项值之下。
atanSum-lower6 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                 (d : ℕ) (6≤d : 6 ≤N d)
               → altSum (atanTerm q) 6 ≤ altSum (atanTerm q) d
atanSum-lower6 q 0≤q q≤1 d 6≤d =
  let
    a = atanTerm q
    T = altSum (λ j → a (6 +ℕ j)) (d ∸ 6)
    split : altSum a d ≡ altSum a (6 +ℕ (d ∸ 6))
    split = cong (altSum a) (sym (NP.m+[n∸m]≡n 6≤d))
    step : altSum a 6 ≤ altSum a 6 + T
    step = subst (λ z → z ≤ altSum a 6 + T) (+-identityʳ (altSum a 6))
             (+-mono-≤ (≤-refl {altSum a 6}) (tail6-zero q 0≤q q≤1 (d ∸ 6)))
  in begin≤ altSum a 6
       ≤⟨ step ⟩
     altSum a 6 + T
       ≈⟨ cong (altSum a 6 +_) (sym (*-identityˡ T)) ⟩
     altSum a 6 + 1ℚ * T
       ≈⟨ sym (shift a 6 (d ∸ 6)) ⟩
     altSum a (6 +ℕ (d ∸ 6))
       ≈⟨ sym split ⟩
     altSum a d
       ≤∎

------------------------------------------------------------------------
-- The upper bound at every level past three
--
-- 每个三层以上层级的上界

-- The tail beyond three is non-negative and decreasing.
--
-- 三之后的尾部非负且递减。
tail3-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (j : ℕ)
          → atanTerm q (3 +ℕ suc j) ≤ atanTerm q (3 +ℕ j)
tail3-dec q 0≤q q≤1 j =
  subst (λ z → atanTerm q z ≤ atanTerm q (3 +ℕ j))
    (NP.+-suc 3 j) (atanTerm-dec q 0≤q q≤1 (3 +ℕ j))

tail3-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (j : ℕ)
             → 0ℚ ≤ atanTerm q (3 +ℕ j)
tail3-nonNeg q 0≤q j = atanTerm-nonNeg q 0≤q (3 +ℕ j)

tail3-zero : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (d : ℕ)
           → 0ℚ ≤ altSum (λ j → atanTerm q (3 +ℕ j)) d
tail3-zero q 0≤q q≤1 d =
  proj₁ (altSum-bounds (λ j → atanTerm q (3 +ℕ j))
    (tail3-dec q 0≤q q≤1) (tail3-nonNeg q 0≤q) d)

-- The third sign is minus one, so the tail beyond three enters negatively.
--
-- 第三个符号为负一，故三之后的尾部以负号进入。
sign-three : sign 3 ≡ neg 1ℚ
sign-three = cong neg sign-two

-- Beyond index three the sum never rises above its three-term value.
--
-- 下标三以后和式不会升回三项值之上。
atanSum-upper3 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                 (d : ℕ) (3≤d : 3 ≤N d)
               → altSum (atanTerm q) d ≤ altSum (atanTerm q) 3
atanSum-upper3 q 0≤q q≤1 d 3≤d =
  let
    a = atanTerm q
    T = altSum (λ j → a (3 +ℕ j)) (d ∸ 3)
    split : altSum a d ≡ altSum a (3 +ℕ (d ∸ 3))
    split = cong (altSum a) (sym (NP.m+[n∸m]≡n 3≤d))
    tail≥0 : 0ℚ ≤ T
    tail≥0 = tail3-zero q 0≤q q≤1 (d ∸ 3)
    negT≤0 : neg T ≤ 0ℚ
    negT≤0 = subst (λ z → neg T ≤ z) (sym neg-0)
               (neg-antimono-≤ {0ℚ} {T} tail≥0)
    step : altSum a 3 + neg T ≤ altSum a 3 + 0ℚ
    step = +-mono-≤ (≤-refl {altSum a 3}) negT≤0
  in begin≤ altSum a d
       ≈⟨ split ⟩
     altSum a (3 +ℕ (d ∸ 3))
       ≈⟨ shift a 3 (d ∸ 3) ⟩
     altSum a 3 + sign 3 * T
       ≈⟨ cong (altSum a 3 +_) (cong (λ z → z * T) sign-three) ⟩
     altSum a 3 + (neg 1ℚ) * T
       ≈⟨ cong (altSum a 3 +_) (neg-mul-left T) ⟩
     altSum a 3 + neg T
       ≤⟨ step ⟩
     altSum a 3 + 0ℚ
       ≈⟨ +-identityʳ (altSum a 3) ⟩
     altSum a 3
       ≤∎

------------------------------------------------------------------------
-- The sampling index is past two
--
-- 采样下标大于二

-- M at level zero is the modulus at K 0, which for atanSeq is 5.
--
-- 零层的 M 是 K 0 处的模数，对 atanSeq 即 5。
two≤five : 2 ≤N 5
two≤five = s≤s (s≤s z≤n)

M-zero≤ : (x : CauchySeq) (n : ℕ) → M x 0 ≤N M x n
M-zero≤ x zero = NP.≤-refl
M-zero≤ x (suc n) = NP.≤-trans (M-zero≤ x n) (M-mono x n)

-- The modulus of the arctangent sequence is at least two.
--
-- 反正切序列的模数至少为二。
M-two : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
      → 2 ≤N M (atanSeq q 0≤q q≤1) n
M-two q 0≤q q≤1 n =
  NP.≤-trans two≤five
    (NP.≤-trans (μ≤M (atanSeq q 0≤q q≤1) 0)
      (M-zero≤ (atanSeq q 0≤q q≤1) n))

-- The modulus of the arctangent sequence is at least four.
--
-- 反正切序列的模数至少为四。
four≤five : 4 ≤N 5
four≤five = s≤s (s≤s (s≤s (s≤s z≤n)))

M-four : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
       → 4 ≤N M (atanSeq q 0≤q q≤1) n
M-four q 0≤q q≤1 n =
  NP.≤-trans four≤five
    (NP.≤-trans (μ≤M (atanSeq q 0≤q q≤1) 0)
      (M-zero≤ (atanSeq q 0≤q q≤1) n))

M-zero-five : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
            → M (atanSeq q 0≤q q≤1) 0 ≡ 5
M-zero-five q 0≤q q≤1 = refl

M-one-nine : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
           → M (atanSeq q 0≤q q≤1) 1 ≡ 9
M-one-nine q 0≤q q≤1 = refl

six≤nine : 6 ≤N 9
six≤nine = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))

M-one≤ : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (m : ℕ)
       → M (atanSeq q 0≤q q≤1) 1 ≤N M (atanSeq q 0≤q q≤1) (suc m)
M-one≤ q 0≤q q≤1 zero = NP.≤-refl
M-one≤ q 0≤q q≤1 (suc m) =
  NP.≤-trans (M-one≤ q 0≤q q≤1 m)
    (M-mono (atanSeq q 0≤q q≤1) (suc m))

-- From level one on the modulus is at least six.
--
-- 从第一层起模数至少为六。
M-six-suc : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (m : ℕ)
          → 6 ≤N M (atanSeq q 0≤q q≤1) (suc m)
M-six-suc q 0≤q q≤1 m =
  NP.≤-trans
    (subst (λ z → 6 ≤N z) (sym (M-one-nine q 0≤q q≤1)) six≤nine)
    (M-one≤ q 0≤q q≤1 m)

three≤five : 3 ≤N 5
three≤five = s≤s (s≤s (s≤s z≤n))

M-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
        → 3 ≤N M (atanSeq q 0≤q q≤1) n
M-three q 0≤q q≤1 n =
  NP.≤-trans three≤five
    (NP.≤-trans (μ≤M (atanSeq q 0≤q q≤1) 0)
      (M-zero≤ (atanSeq q 0≤q q≤1) n))

------------------------------------------------------------------------
-- Locating a level whose tolerance is below the bound
--
-- 找一层其容差低于该下界

-- width-below supplies a level whose dyadic width is under the bound,
-- and the width of the rational zero is twice its tolerance.
--
-- width-below 给出一层其二进宽度低于该下界，而有理零的宽度正是其容差的两倍。
level-below : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
            → Σ ℕ (λ m → δ m + δ m < q - atanTerm q 1)
level-below q 0<q q≤1 =
  let
    0≤q = <⇒≤ 0<q
    L = q - atanTerm q 1
    0<L : 0ℚ < L
    0<L = pos-diff (atanTerm q 1) q (atanTerm-one<q q 0≤q q≤1 0<q)
    w = width-below 0ℝ L 0<L
  in proj₁ w , subst (λ z → z < L) (width-dyadic 0ℚ (proj₁ w)) (proj₂ w)

------------------------------------------------------------------------
-- Endpoints of the completion at a level
--
-- 完备化在某一层的端点

-- The lower endpoint of cauchy→realI is the sampled partial sum minus
-- the tolerance; this is the only unfolding the final step needs.
--
-- cauchy→realI 的下端点是采样部分和减去容差；最后一步只需这一处展开。
l-cauchy : (x : CauchySeq) (n : ℕ)
         → l (cauchy→realI x) n ≡ f x (M x n) - δ n
l-cauchy x n = cong RealI.l (node-go x n)

------------------------------------------------------------------------
-- Strict positivity
--
-- 严格正性

-- Every level of atanq above two sits at least q - atanTerm q 1 above
-- its centre, and the tolerance at the chosen level is below half of
-- that bound, so the lower endpoint of 0ℝ lands under the lower
-- endpoint of atanq.
--
-- atanq 每个二层以上的层级都比其中心高出至少 q - atanTerm q 1，而所选层的
-- 容差低于该下界的一半，故 0ℝ 的下端点落在 atanq 的下端点之下。
atanq-pos : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
          → 0ℝ <ℝ atanq q (<⇒≤ 0<q) q≤1
atanq-pos q 0<q q≤1 =
  let
    0≤q = <⇒≤ 0<q
    x = atanSeq q 0≤q q≤1
    lvl = level-below q 0<q q≤1
    m = proj₁ lvl
    a = atanTerm q
    c = altSum a (M x m)
    h1 : δ m + δ m < c
    h1 = <-≤-trans (proj₂ lvl) (atanSum-lower q 0≤q q≤1 (M x m) (M-two q 0≤q q≤1 m))
    h2 : δ m < c - δ m
    h2 = lt-shift (δ m) c (δ m) h1
  in m , subst₂ _<_
       (sym (u-zero m)) (sym (l-cauchy x m)) h2

------------------------------------------------------------------------
-- The arctangent at the reciprocal of a point above one
--
-- 大于一的点的倒数处的反正切

-- The reciprocal argument, with the positivity instance pinned once so
-- that every later proof speaks about the same rational term.
--
-- 倒数参数；正性实例在此固定一次，后续证明因而谈同一个有理项。
inv-arg : (q : ℚ) (1<q : 1ℚ < q) → ℚ
inv-arg q 1<q =
  1/_ q {{pos⇒nonZero q {{positive (<-≤-trans 0<1 (<⇒≤ 1<q))}}}}

-- One divided by one is one, by cross multiplication.
--
-- 由交叉相乘，一除以一等于一。
one/one≡one : 1/_ 1ℚ {{pos⇒nonZero 1ℚ {{positive 0<1}}}} ≡ 1ℚ
one/one≡one = ≃⇒≡ (*≡* refl)

-- The reciprocal of a point above one is positive.
--
-- 大于一的点的倒数为正。
inv-arg-pos : (q : ℚ) (1<q : 1ℚ < q) → 0ℚ < inv-arg q 1<q
inv-arg-pos q 1<q =
  positive⁻¹ (inv-arg q 1<q)
    {{1/pos⇒pos q {{positive (<-≤-trans 0<1 (<⇒≤ 1<q))}}}}

-- The reciprocal of a point above one is at most one, since the
-- reciprocal is antitone and one divided by one is one.
--
-- 大于一的点的倒数至多为一：倒数取反序，而一除以一仍为一。
inv-arg-le-one : (q : ℚ) (1<q : 1ℚ < q) → inv-arg q 1<q ≤ 1ℚ
inv-arg-le-one q 1<q =
  ≤-trans
    (recip-antitone {a = 1ℚ} {b = q} 0<1 (<⇒≤ 1<q))
    (≤-reflexive one/one≡one)

-- The arctangent at the reciprocal of a point above one, which is the
-- second summand of the complement identity for arctangent.
--
-- 大于一的点的倒数处的反正切，即反正切补恒等式的第二个加项。
atanq-inv : (q : ℚ) (1<q : 1ℚ < q) → RealI
atanq-inv q 1<q =
  atanq (inv-arg q 1<q) (<⇒≤ (inv-arg-pos q 1<q)) (inv-arg-le-one q 1<q)

------------------------------------------------------------------------
-- Decay fails outside the unit interval
--
-- 单位区间外的衰减不成立

-- At the base two the first two terms are two and eight thirds, the
-- latter by cross multiplication, and two is below eight thirds
-- because 6 < 8.
--
-- 底数为二时前两项是二与八分之三，后者由交叉相乘判定；而二小于八分之三，
-- 因 6 < 8。
qpow-two-three : qpow (embed 2) 3 ≡ embed 8
qpow-two-three = ≃⇒≡ (*≡* refl)

-- The second arctangent term at two is eight times the inverse.
--
-- 取二时反正切的第二项等于八倍倒数。
atanTerm-two-one : atanTerm (embed 2) 1 ≡ embed 8 * atanInv 1
atanTerm-two-one = cong (_* atanInv 1) qpow-two-three

two<eight-thirds : embed 2 < embed 8 * atanInv 1
two<eight-thirds =
  *<* (+<+ (NP.m<n⇒m<1+n (s<s (s<s (s<s (s<s (s<s (s<s z<s))))))))

-- No positive base has decreasing terms everywhere: at q = 2 the second
-- term already exceeds the first, so the decay hypothesis of the
-- alternating estimate cannot hold outside the unit interval.
--
-- 没有正底数能让通项处处递减：在 q = 2 处第二项已超过首项，故交错估计的
-- 递减前提在单位区间外不可能成立。
atanTerm-not-dec :
  ¬ ((q : ℚ) → 0ℚ < q → (n : ℕ) → atanTerm q (suc n) ≤ atanTerm q n)
atanTerm-not-dec h =
  <-irrefl refl
    (≤-<-trans
      (subst (λ z → z ≤ embed 2) (sym atanTerm-two-one)
        (subst (λ z → atanTerm (embed 2) 1 ≤ z)
          (atanTerm-zero (embed 2)) (h (embed 2) 0<embed2 zero)))
    two<eight-thirds)

------------------------------------------------------------------------
-- A rational lower bound from the two-term sum
--
-- 由二项和给出的有理下界

-- Negating a positive dyadic radius puts it strictly below the radius.
--
-- 正二进半径取负后严格低于该半径。
negδ<δ : (n : ℕ) → neg (δ n) < δ n
negδ<δ n =
  <-≤-trans
    (subst (λ z → neg (δ n) < z) neg-0
      (neg-antimono-< (δ-pos n)))
    (<⇒≤ (δ-pos n))

-- The upper endpoint of a completed Cauchy sequence is its sampled
-- value plus the dyadic radius.
--
-- 完备化序列的上端点等于其采样值加上二进半径。
u-cauchy : (x : CauchySeq) (n : ℕ)
         → u (cauchy→realI x) n ≡ f x (M x n) + δ n
u-cauchy x n = cong RealI.u (node-go x n)

-- The arctangent stays above its two-term sum, at every base in the unit
-- interval. The proof reads the lower endpoint of atanq and the upper
-- endpoint of the embedded rational at the same level; the two-term
-- lower bound for the partial sums then closes the gap.
--
-- 反正切在单位区间的每个底数上都高于其二项和。证明在同一层读取 atanq
-- 的下端点与有理嵌入的上端点，再用部分和的二项下界闭合间隙。
atanq-lower : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
            → embedℚ (q - atanTerm q 1) ≤ℝ atanq q 0≤q q≤1
atanq-lower q 0≤q q≤1 (n , h) =
  let
    a = atanTerm q
    x = atanSeq q 0≤q q≤1
    L = q - a 1
    h' : altSum a (M x n) + δ n < neg (δ n) + L
    h' = subst₂ _<_
           (u-cauchy x n)
           (l-dyadic L n)
           h
    h'' : δ n + altSum a (M x n) < neg (δ n) + L
    h'' = subst (λ z → z < neg (δ n) + L)
            (+-comm (altSum a (M x n)) (δ n)) h'
    lower : L ≤ altSum a (M x n)
    lower = atanSum-lower q 0≤q q≤1 (M x n) (M-two q 0≤q q≤1 n)
    step₁ : neg (δ n) + L ≤ neg (δ n) + altSum a (M x n)
    step₁ = +-mono-≤ (≤-refl {neg (δ n)}) lower
    step₂ : neg (δ n) + altSum a (M x n) < δ n + altSum a (M x n)
    step₂ = +-monoˡ-< (altSum a (M x n)) (negδ<δ n)
  in <-asym h'' (≤-<-trans step₁ step₂)

-- The arctangent stays above its four-term sum, at every base in the
-- unit interval. The proof is the two-term argument with the four-term
-- lower bound in place of the two-term one.
--
-- 反正切在单位区间的每个底数上都高于其四项和。证明与二项版本同构，只把
-- 二项下界换成四项下界。
atanq-lower4 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
             → embedℚ (altSum (atanTerm q) 4) ≤ℝ atanq q 0≤q q≤1
atanq-lower4 q 0≤q q≤1 (n , h) =
  let
    a = atanTerm q
    x = atanSeq q 0≤q q≤1
    L = altSum a 4
    h' : altSum a (M x n) + δ n < neg (δ n) + L
    h' = subst₂ _<_
           (u-cauchy x n)
           (l-dyadic L n)
           h
    h'' : δ n + altSum a (M x n) < neg (δ n) + L
    h'' = subst (λ z → z < neg (δ n) + L)
            (+-comm (altSum a (M x n)) (δ n)) h'
    lower : L ≤ altSum a (M x n)
    lower = atanSum-lower4 q 0≤q q≤1 (M x n) (M-four q 0≤q q≤1 n)
    step₁ : neg (δ n) + L ≤ neg (δ n) + altSum a (M x n)
    step₁ = +-mono-≤ (≤-refl {neg (δ n)}) lower
    step₂ : neg (δ n) + altSum a (M x n) < δ n + altSum a (M x n)
    step₂ = +-monoˡ-< (altSum a (M x n)) (negδ<δ n)
  in <-asym h'' (≤-<-trans step₁ step₂)

-- The sixth partial sum is no larger than the fifth, because the sixth
-- term enters with a negative sign.
--
-- 第六个部分和不大于第五个，因为第六项以负号进入。
altSum-six≤five : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                → altSum (atanTerm q) 6 ≤ altSum (atanTerm q) 5
altSum-six≤five q 0≤q q≤1 =
  let
    a = atanTerm q
    sign-five : sign 5 ≡ neg 1ℚ
    sign-five = refl
    neg-a5≤0 : neg (a 5) ≤ 0ℚ
    neg-a5≤0 = subst (λ z → neg (a 5) ≤ z) (sym neg-0)
                 (neg-antimono-≤ {0ℚ} {a 5} (atanTerm-nonNeg q 0≤q 5))
    term≤0 : sign 5 * a 5 ≤ 0ℚ
    term≤0 = subst (λ z → z ≤ 0ℚ)
               (sym (trans (cong (λ s → s * a 5) sign-five)
                 (neg-mul-left (a 5))))
               neg-a5≤0
    step : altSum a 5 + sign 5 * a 5 ≤ altSum a 5 + 0ℚ
    step = +-mono-≤ (≤-refl {altSum a 5}) term≤0
    suffix : altSum a 6 ≡ altSum a 5 + sign 5 * a 5
    suffix = altSum-suc a 5
  in begin≤ altSum a 6
       ≈⟨ suffix ⟩
     altSum a 5 + sign 5 * a 5
       ≤⟨ step ⟩
     altSum a 5 + 0ℚ
       ≈⟨ +-identityʳ (altSum a 5) ⟩
     altSum a 5
       ≤∎

-- The arctangent stays above its six-term sum. Level zero is excluded
-- from the six-term tail bound, and is closed directly because the
-- six-term sum is below the five-term sum.
--
-- 反正切在单位区间的每个底数上都高于其六项和。零层不适用六项尾部界，
-- 因六项和低于五项和而直接闭合。
atanq-lower6 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
             → embedℚ (altSum (atanTerm q) 6) ≤ℝ atanq q 0≤q q≤1
atanq-lower6 q 0≤q q≤1 (zero , h) =
  let
    a = atanTerm q
    x = atanSeq q 0≤q q≤1
    L = altSum a 6
    h' : altSum a (M x 0) + δ 0 < neg (δ 0) + L
    h' = subst₂ _<_
           (u-cauchy x 0)
           (l-dyadic L 0)
           h
    h'' : δ 0 + altSum a 5 < neg (δ 0) + L
    h'' = subst (λ z → z < neg (δ 0) + L)
            (+-comm (altSum a (M x 0)) (δ 0))
            (subst (λ z → z + δ 0 < neg (δ 0) + L)
              (cong (altSum a) (M-zero-five q 0≤q q≤1)) h')
    L≤5 : L ≤ altSum a 5
    L≤5 = altSum-six≤five q 0≤q q≤1
    rhs≤ : neg (δ 0) + L ≤ neg (δ 0) + altSum a 5
    rhs≤ = +-mono-≤ (≤-refl {neg (δ 0)}) L≤5
    rhs< : neg (δ 0) + altSum a 5 < δ 0 + altSum a 5
    rhs< = +-monoˡ-< (altSum a 5) (negδ<δ 0)
  in <-asym h'' (≤-<-trans rhs≤ rhs<)
atanq-lower6 q 0≤q q≤1 (suc m , h) =
  let
    a = atanTerm q
    x = atanSeq q 0≤q q≤1
    L = altSum a 6
    h' : altSum a (M x (suc m)) + δ (suc m) < neg (δ (suc m)) + L
    h' = subst₂ _<_
           (u-cauchy x (suc m))
           (l-dyadic L (suc m))
           h
    h'' : δ (suc m) + altSum a (M x (suc m)) < neg (δ (suc m)) + L
    h'' = subst (λ z → z < neg (δ (suc m)) + L)
            (+-comm (altSum a (M x (suc m))) (δ (suc m))) h'
    lower : L ≤ altSum a (M x (suc m))
    lower = atanSum-lower6 q 0≤q q≤1 (M x (suc m)) (M-six-suc q 0≤q q≤1 m)
    step₁ : neg (δ (suc m)) + L ≤ neg (δ (suc m)) + altSum a (M x (suc m))
    step₁ = +-mono-≤ (≤-refl {neg (δ (suc m))}) lower
    step₂ : neg (δ (suc m)) + altSum a (M x (suc m))
          < δ (suc m) + altSum a (M x (suc m))
    step₂ = +-monoˡ-< (altSum a (M x (suc m))) (negδ<δ (suc m))
  in <-asym h'' (≤-<-trans step₁ step₂)

-- The arctangent stays below its three-term sum, at every base in the
-- unit interval. The upper endpoint of the embedded bound and the lower
-- endpoint of atanq meet at one level; the three-term upper bound for the
-- partial sums closes the gap.
--
-- 反正切在单位区间的每个底数上都低于其三项和。有理上界的上端点与 atanq
-- 的下端点在同一个层级相遇，再由部分和的三项上界闭合间隙。
atanq-upper3 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
             → atanq q 0≤q q≤1 ≤ℝ embedℚ (altSum (atanTerm q) 3)
atanq-upper3 q 0≤q q≤1 (n , h) =
  let
    a = atanTerm q
    x = atanSeq q 0≤q q≤1
    U = altSum a 3
    h' : δ n + U < altSum a (M x n) + neg (δ n)
    h' = subst₂ _<_
           (u-dyadic U n)
           (l-cauchy x n)
           h
    upper : altSum a (M x n) ≤ U
    upper = atanSum-upper3 q 0≤q q≤1 (M x n) (M-three q 0≤q q≤1 n)
    step : altSum a (M x n) + neg (δ n) ≤ U + neg (δ n)
    step = +-mono-≤ upper (≤-refl {neg (δ n)})
    h'' : δ n + U < U + neg (δ n)
    h'' = <-≤-trans h' step
    contra : U + neg (δ n) < δ n + U
    contra = subst (λ z → U + neg (δ n) < z)
               (+-comm U (δ n)) (+-monoʳ-< U (negδ<δ n))
  in <-asym h'' contra
