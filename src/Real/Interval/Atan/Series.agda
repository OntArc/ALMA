------------------------------------------------------------------------
-- Monotone terms and partial sums of the arctangent series
--
-- 反正切级数的单调通项与部分和
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.Series where

open import Data.Nat using (ℕ; zero; suc; _^_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _-_; _*_)
  renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; ≤-antisym; <⇒≤; <-irrefl; +-identityˡ
  ; *-distribˡ-+; *-inverseʳ; *-comm)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; _:=_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (embed; embed-mono-≤; embed-*-hom; 0≤embed; ε)
open import Real.IntervalEquiv using (n<2^n)
open import Real.Interval.Atan.Core using
  (qpow; qpow-nonNeg; atanInv; atanInv-nonNeg; atanTerm; idx; altSum; altSum-suc
  ; altSum-bounds; sign; idx·inv≡1)
open import Real.Interval.Atan.DiffDec using (diff-dec)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; 0≤diff)
open import Real.Interval.Series.Bounds using (le-self-add)

------------------------------------------------------------------------
-- Powers are monotone in the base
--
-- 幂对底数单调

-- Both bases are non-negative and the second dominates the first, so
-- each inductive step multiplies two comparisons of the same shape.
--
-- 两个底数非负且后者支配前者，故归纳步只是把同形的两个比较相乘。
qpow-mono : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (n : ℕ)
          → qpow q n ≤ qpow q' n
qpow-mono q q' 0≤q q≤q' zero    = ≤-refl
qpow-mono q q' 0≤q q≤q' (suc n) =
  *-mono-≤-nonNeg (qpow-nonNeg q 0≤q n)
    (qpow-mono q q' 0≤q q≤q' n) 0≤q q≤q'

------------------------------------------------------------------------
-- Terms are monotone in the base
--
-- 通项对底数单调

-- The reciprocal factor 1/(2k+1) does not depend on the base, so the
-- term comparison is one multiplication by a non-negative factor.
--
-- 倒数因子 1/(2k+1) 与底数无关，故通项比较只是一次非负因子乘法。
atanTerm-mono : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (k : ℕ)
              → atanTerm q k ≤ atanTerm q' k
atanTerm-mono q q' 0≤q q≤q' k =
  *-mono-≤-nonNeg (qpow-nonNeg q 0≤q (idx k))
    (qpow-mono q q' 0≤q q≤q' (idx k))
    (atanInv-nonNeg k) (≤-refl {atanInv k})

------------------------------------------------------------------------
-- Partial sums respect pointwise equality
--
-- 部分和尊重逐点相等

-- The recursion only reads the sequence at the current index, so the
-- proof is the induction that the definition suggests.
--
-- 递推只在当前下标读取序列，故证明就是定义所提示的归纳。
altSum-cong : (p q : ℕ → ℚ) (eq : ∀ k → p k ≡ q k) (d : ℕ)
            → altSum p d ≡ altSum q d
altSum-cong p q eq zero    = refl
altSum-cong p q eq (suc d) =
  cong₂ _+_ (altSum-cong p q eq d) (cong (sign d *_) (eq d))

------------------------------------------------------------------------
-- Partial sums are additive in the sequence
--
-- 部分和对序列可加

-- Additivity is what turns a comparison of two series into a single
-- alternating sum of their difference, which is where the two-sided
-- bound of Core applies.
--
-- 可加性把两个级数的比较化成其差序列的单个交错和，这正是 Core 的
-- 双边界适用之处。
altSum-split : (p q : ℕ → ℚ) (d : ℕ)
             → altSum (λ k → p k + q k) d ≡ altSum p d + altSum q d
altSum-split p q zero = sym (+-identityˡ 0ℚ)
altSum-split p q (suc d) = begin
  altSum (λ k → p k + q k) d + sign d * (p d + q d)
    ≡⟨ cong₂ _+_ (altSum-split p q d)
         (*-distribˡ-+ (sign d) (p d) (q d)) ⟩
  (altSum p d + altSum q d) + (sign d * p d + sign d * q d)
    ≡⟨ solve 4 (λ A B C D →
           ((A :+ B) :+ (C :+ D)) := ((A :+ C) :+ (B :+ D)))
         refl (altSum p d) (altSum q d) (sign d * p d) (sign d * q d) ⟩
  (altSum p d + sign d * p d) + (altSum q d + sign d * q d)
    ≡⟨ cong₂ _+_ (sym (altSum-suc p d)) (sym (altSum-suc q d)) ⟩
  altSum p (suc d) + altSum q (suc d)
    ∎

------------------------------------------------------------------------
-- A criterion for monotone partial sums
--
-- 部分和单调的判据

-- Adding the difference back recovers the larger sequence entry; this is
-- the only rational identity the criterion needs.
--
-- 把差加回去即得较大的序列项；这是判据唯一需要的有理恒等式。
add-diff : (x y : ℚ) → x + (y - x) ≡ y
add-diff x y =
  solve 2 (λ X Y → (X :+ (Y :- X)) := Y) refl x y

-- If the smaller series is dominated pointwise and the difference
-- sequence decreases, its partial sums never overtake the larger one's.
-- The difference is non-negative, so Core's two-sided bound puts the
-- alternating sum of differences above zero, and additivity converts
-- that into the comparison of the two partial sums.
--
-- 若较小级数逐点被支配、且差序列递减，其部分和不会追上较大者。差非负，
-- 故 Core 的双边界把差序列的交错和压在零以上，可加性再把它转成两个部分
-- 和的比较。
altSum-mono : (a b : ℕ → ℚ) (le : ∀ k → a k ≤ b k)
              (dec : ∀ k → b (suc k) - a (suc k) ≤ b k - a k) (n : ℕ)
            → altSum a n ≤ altSum b n
altSum-mono a b le dec n =
  ≤-trans (le-self-add {p = altSum a n} {q = altSum dseq n} lower)
          (≤-reflexive path)
  where
  dseq : ℕ → ℚ
  dseq k = b k - a k

  nonneg : ∀ k → 0ℚ ≤ dseq k
  nonneg k = 0≤diff (le k)

  lower : 0ℚ ≤ altSum dseq n
  lower = proj₁ (altSum-bounds dseq dec nonneg n)

  pointwise : ∀ k → a k + dseq k ≡ b k
  pointwise k = add-diff (a k) (b k)

  path : altSum a n + altSum dseq n ≡ altSum b n
  path = trans (sym (altSum-split a dseq n))
           (altSum-cong (λ k → a k + dseq k) b pointwise n)

------------------------------------------------------------------------
-- The terms do not vanish beyond one
--
-- q>1 处通项不趋零

-- The rational two raised to a natural number is the embedding of the
-- natural two raised to that number: the successor law of `qpow` and
-- the multiplicativity of the embedding meet at `2 ^ suc m` by
-- definition.
--
-- 有理数二的自然数次幂等于二的该次自然幂的嵌入：`qpow` 的后继律与
-- 嵌入的乘法性在 `2 ^ suc m` 处按定义相接。
pow-two-hom : (m : ℕ) → qpow (embed 2) m ≡ embed (2 ^ m)
pow-two-hom zero = refl
pow-two-hom (suc m) =
  begin
    qpow (embed 2) (suc m)
      ≡⟨⟩
    qpow (embed 2) m * embed 2
      ≡⟨ cong (_* embed 2) (pow-two-hom m) ⟩
    embed (2 ^ m) * embed 2
      ≡⟨ *-comm (embed (2 ^ m)) (embed 2) ⟩
    embed 2 * embed (2 ^ m)
      ≡⟨ sym (embed-*-hom 2 (2 ^ m)) ⟩
    embed (2 ^ suc m)
  ∎

-- The odd index 2n+1 is below the power 2^(2n+1), and the embedding is
-- monotone, so the power dominates the index.
--
-- 奇下标 2n+1 小于幂 2^(2n+1)，而嵌入单调，故该幂支配该下标。
embed-idx≤qpow : (n : ℕ) → embed (idx n) ≤ qpow (embed 2) (idx n)
embed-idx≤qpow n =
  subst (λ z → embed (idx n) ≤ z) (sym (pow-two-hom (idx n)))
    (embed-mono-≤ {idx n} {2 ^ idx n} (NP.<⇒≤ (n<2^n (idx n))))

-- Multiplying the index bound by the non-negative reciprocal keeps the
-- direction, and the left side collapses to one, so every term of the
-- series at two is at least one.
--
-- 以下标界乘以非负倒数不改变方向，左端又化为一，故二处的级数通项一律
-- 不小于一。
one≤term-two : (n : ℕ) → 1ℚ ≤ atanTerm (embed 2) n
one≤term-two n =
  subst (λ z → z ≤ atanTerm (embed 2) n) (idx·inv≡1 n)
    (*-mono-≤-nonNeg {a = embed (idx n)} {a' = qpow (embed 2) (idx n)}
                      {b = atanInv n} {b' = atanInv n}
      (0≤embed (idx n)) (embed-idx≤qpow n)
      (atanInv-nonNeg n) (≤-refl {atanInv n}))

------------------------------------------------------------------------
-- The terms do not tend to zero
--
-- 通项不趋零

-- The zero-th tolerance is the rational one, so the lower bound at two
-- contradicts the very first Cauchy tolerance.
--
-- 第零层精度即有理数一，于是二处的通项下界与最初一层柯西容差直接冲突。
ε0≡1 : ε 0 ≡ 1ℚ
ε0≡1 = refl

-- Rewriting the tolerance in a strict comparison is the only transport
-- needed to compare a term with one.
--
-- 在严格比较中改写容差，是把通项与一作比较所需的唯一搬移。
term-at-one : (N : ℕ) → atanTerm (embed 2) N < ε 0 → atanTerm (embed 2) N < 1ℚ
term-at-one N = subst (λ z → atanTerm (embed 2) N < z) ε0≡1

-- A term that is at or above one and also below one forces the
-- irreflexive comparison one below one.
--
-- 既不小于一又小于一的通项逼出"一小于一"这一非自反比较。
below-one : (N : ℕ) → atanTerm (embed 2) N < ε 0 → 1ℚ < 1ℚ
below-one N h =
  subst (λ z → z < 1ℚ)
        (sym (≤-antisym (one≤term-two N) (<⇒≤ (term-at-one N h))))
        (term-at-one N h)

-- Terms at two stay at or above one at every index, while a vanishing
-- sequence would eventually put them below the zero-th tolerance; hence
-- the terms do not tend to zero.
--
-- 二处通项在每个下标都不低于一，而趋零的序列终将把它压到第零层精度之下，
-- 故通项不趋零。
terms-not-tend-zero :
  ¬ (∀ k → Σ ℕ (λ N → ∀ n → Data.Nat._≤_ N n → atanTerm (embed 2) n < ε k))
terms-not-tend-zero H =
  <-irrefl refl
    (below-one (proj₁ (H 0)) (proj₂ (H 0) (proj₁ (H 0)) NP.≤-refl))

------------------------------------------------------------------------
-- Partial sums are monotone in the base
--
-- 部分和对底数单调

-- The pointwise comparison of the terms and the decrease of their
-- differences supply the criterion with its two premises, so the partial
-- sums at the smaller base never overtake those at the larger one.
--
-- 通项的逐点比较与差序列的递减满足判据的两个前提，故小底数的部分和不会
-- 追上大底数的部分和。
altSum-base-mono : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
                   (n : ℕ)
                 → altSum (atanTerm q) n ≤ altSum (atanTerm q') n
altSum-base-mono q q' 0≤q q≤q' q'≤1 n =
  altSum-mono (atanTerm q) (atanTerm q')
    (λ k → atanTerm-mono q q' 0≤q q≤q' k)
    (diff-dec q q' 0≤q q≤q' q'≤1) n
