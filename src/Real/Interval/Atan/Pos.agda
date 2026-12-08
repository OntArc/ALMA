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
import Data.Nat.Base as NB
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _*_; _-_; ∣_∣)
  renaming (-_ to neg)
open import Data.Rational.Base using (1/_; NonZero; positive; *≡*; *<*)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; ≤-<-trans; <-≤-trans; <⇒≤; *-assoc
  ; *-identityˡ; *-identityʳ; *-comm; *-monoʳ-<-pos; +-identityˡ; +-identityʳ
  ; +-assoc; +-comm; +-mono-≤; neg-distribˡ-*; *-zeroˡ; pos⇒nonZero; 1/pos⇒pos
  ; positive⁻¹; ≃⇒≡; <-irrefl)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive; 0<1; lt-shift)
open import Real using (CauchySeq; embed; embed-mono-<)
open CauchySeq renaming (f to seq-f)
open import Real.CauchyToInterval using (M; M-mono; μ≤M; node-go; cauchy→realI; K)
open import Real.IntervalEquiv using (l; u; width)
open import Real.Interval using (RealI; δ)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Atan.Core using
  (qpow; qpow-nonNeg; qpow-le-one; idx; atanInv; atanInv-nonNeg; atanTerm
  ; atanTerm-zero; atanTerm-nonNeg; atanTerm-dec; sign; altSum; altSum-bounds
  ; shift; atanSeq; atanq)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; strict-recip; recip-antitone)
open import Real.Interval.Node using (u-dyadic; width-dyadic)
open import Real.Interval.OrderLaws using (width-below)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.Rational using (pos-diff)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)

------------------------------------------------------------------------
-- Elementary partial sums
--
-- 初等部分和

-- altSum a 1 collapses to the first term; altSum a 2 to the first term
-- minus the second. Both are pure unfolding plus unit laws, and every
-- later argument about the atan series reads the two-term value.
--
-- altSum a 1 化为首项，altSum a 2 化为首项减去第二项。两者都是展开加单位律，
-- 后面关于 atan 级数的论证都要读这个二项值。
altSum-one : (a : ℕ → ℚ) → altSum a 1 ≡ a 0
altSum-one a = begin
  altSum a 1
    ≡⟨⟩
  0ℚ + 1ℚ * a 0
    ≡⟨ +-identityˡ (1ℚ * a 0) ⟩
  1ℚ * a 0
    ≡⟨ *-identityˡ (a 0) ⟩
  a 0
    ∎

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

tail-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (j : ℕ)
            → 0ℚ ≤ atanTerm q (2 +ℕ j)
tail-nonNeg q 0≤q j = atanTerm-nonNeg q 0≤q (2 +ℕ j)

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

M-two : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
      → 2 ≤N M (atanSeq q 0≤q q≤1) n
M-two q 0≤q q≤1 n =
  NP.≤-trans two≤five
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
         → l (cauchy→realI x) n ≡ seq-f x (M x n) - δ n
l-cauchy x n = cong RealI.l (node-go x n)

u-zero : (n : ℕ) → u 0ℝ n ≡ δ n
u-zero n = trans (u-dyadic 0ℚ n) (+-identityʳ (δ n))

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

atanTerm-two-one : atanTerm (embed 2) 1 ≡ embed 8 * atanInv 1
atanTerm-two-one = cong (_* atanInv 1) qpow-two-three

two<eight-thirds : embed 2 < embed 8 * atanInv 1
two<eight-thirds =
  *<* (+<+ (NP.m<n⇒m<1+n (s<s (s<s (s<s (s<s (s<s (s<s z<s))))))))

two-pos : 0ℚ < embed 2
two-pos = *<* (+<+ (s≤s z≤n))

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
          (atanTerm-zero (embed 2)) (h (embed 2) two-pos zero)))
    two<eight-thirds)
