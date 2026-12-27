------------------------------------------------------------------------
-- The bracket series against the geometric powers, and its crossed form
--
-- 括号级数对几何幂列之差，及其乘过分母形
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.AtanBracket where

open import Data.Nat using (ℕ; zero; suc; _^_; _∸_; s≤s; z≤n)
  renaming (_+_ to _+ℕ_; _*_ to _ℕ*_; _≤_ to _≤ℕ_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; ∣_∣)
  renaming (-_ to neg)
open import Data.Rational using (_<_; -_; nonNegative)
open import Data.Rational.Base using (1/_; positive)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; <⇒≤; 0≤∣p∣; ∣-p∣≡∣p∣; <-≤-trans
  ; ∣p+q∣≤∣p∣+∣q∣; ∣p*q∣≡∣p∣*∣q∣; 0≤p⇒∣p∣≡p; *-identityˡ
  ; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; pos⇒nonZero; positive⁻¹; 1/pos⇒pos
  ; *-inverseʳ; *-comm)
open import Data.Rational.Solver
open +-*-Solver using (solve; con; _:+_; _:*_; _:-_; _:=_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1; 0<1)
open import Real using (embed; 2ℚ; 2ℚ≡1+1; 0≤embed; ε; half; 0<ε)
open import Real.Interval.Atan.Core using
  (altSum; altSum-diff; qpow; idx; atanInv; atanTerm)
open import Real.Interval.Atan.DiffDec using (geomDiff)
open import Real.Interval.Atan.GeomBase using (qpow-neg-abs; qpow-sq-tail)
open import Real.Interval.Atan.Rem2 using (atanq-diff-factor)
open import Real.Interval.Atan.SlopeGeom using (dq-term-lo; dq-term-hi; atanGeom)
open import Real.Interval.Exp.Core using (sub-nonNeg)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; 0≤diff; 0<recipPow2; 0≤recipPow2; recipPow2-mono
  ; recipPow2-bound; 2ℚ*half≡1)
open import Real.Interval.Node using (mul-nonNeg)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.Bounds using (le-self-add; 0≤2ℚ)
open import Real.Interval.Series.SumTools using
  (sumTo; sumTo-mono; sumTo-scale; altSum-diff-abs; sumTo-nonNeg)
open import Real.Interval.Trig.AtanPowGap using (qpow-gap-lip)
open import Real.IntervalEquiv using (recipPow2)

------------------------------------------------------------------------
-- The bracket series against the geometric powers
--
-- 括号级数对几何幂列

-- The bracket series and the geometric power series differ by the gap of
-- the bases times a weight that depends only on the depth. The weight is
-- what the two-index limit needs: at a depth fixed by the level it is a
-- constant, so the difference is controlled by the base gap alone.
--
-- 括号级数与几何幂列之差，等于底数间隙乘一个只依赖深度的权重。这个权重正是
-- 二指标极限所需：在由层级固定的深度上它是常数，故差完全由底数间隙控制。
bracket-gap : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
              (N : ℕ) (1≤N : 1 ≤ℕ N)
            → ∣ altSum (λ k → geomDiff q' q (idx k) * atanInv k) N
                - altSum (λ k → qpow (q * q) k) N ∣
              ≤ sumTo (λ k → embed ((k +ℕ 2) ℕ* 2 ^ k)) (N ∸ 1)
                * (2ℚ * (q' - q))
bracket-gap q q' 0≤q q≤q' q'≤1 N 1≤N = begin≤
  ∣ altSum br N - altSum (λ k → qpow (q * q) k) N ∣
    ≈⟨ cong ∣_∣ (altSum-diff br (λ k → qpow (q * q) k) N) ⟩
  ∣ altSum (λ t → br t - qpow (q * q) t) N ∣
    ≤⟨ altSum-diff-abs br (λ t → qpow (q * q) t) N 1≤N ⟩
  sumTo (λ t → ∣ br t - qpow (q * q) t ∣) (N ∸ 1)
    ≤⟨ sumTo-mono (λ t → ∣ br t - qpow (q * q) t ∣)
         (λ t → embed ((t +ℕ 2) ℕ* 2 ^ t) * (2ℚ * (q' - q)))
         term-bound (N ∸ 1) ⟩
  sumTo (λ t → embed ((t +ℕ 2) ℕ* 2 ^ t) * (2ℚ * (q' - q))) (N ∸ 1)
    ≈⟨ sumTo-scale (λ k → embed ((k +ℕ 2) ℕ* 2 ^ k)) (2ℚ * (q' - q))
         (N ∸ 1) ⟩
  sumTo (λ k → embed ((k +ℕ 2) ℕ* 2 ^ k)) (N ∸ 1) * (2ℚ * (q' - q))
  ≤∎
  where
  -- The bracket term of the slope series.
  --
  -- 斜率级数的括号通项。
  br : ℕ → ℚ
  br k = geomDiff q' q (idx k) * atanInv k

  -- The bracket term dominates the geometric power, so the gap is
  -- non-negative and its absolute value is itself.
  --
  -- 括号通项从下方界住几何幂，故间隙非负，其绝对值即自身。
  gap-nonNeg : (t : ℕ) → 0ℚ ≤ br t - qpow (q * q) t
  gap-nonNeg t = sub-nonNeg (qpow (q * q) t) (br t) (dq-term-lo q q' 0≤q q≤q' t)

  -- The gap is at most the gap of the two geometric powers.
  --
  -- 间隙不超过两条几何幂之差。
  gap-upper : (t : ℕ) → br t - qpow (q * q) t ≤ qpow (q' * q') t - qpow (q * q) t
  gap-upper t =
    +-mono-≤ (dq-term-hi q q' 0≤q q≤q' t) (≤-refl {neg (qpow (q * q) t)})

  -- The absolute gap is bounded by the weighted base gap.
  --
  -- 绝对间隙被加权的底数间隙控制。
  term-bound : (t : ℕ)
             → ∣ br t - qpow (q * q) t ∣
               ≤ embed ((t +ℕ 2) ℕ* 2 ^ t) * (2ℚ * (q' - q))
  term-bound t = begin≤
    ∣ br t - qpow (q * q) t ∣
      ≈⟨ 0≤p⇒∣p∣≡p (gap-nonNeg t) ⟩
    br t - qpow (q * q) t
      ≤⟨ gap-upper t ⟩
    qpow (q' * q') t - qpow (q * q) t
      ≤⟨ qpow-gap-lip q q' 0≤q q≤q' q'≤1 t ⟩
    embed ((t +ℕ 2) ℕ* 2 ^ t) * (2ℚ * (q' - q))
    ≤∎

------------------------------------------------------------------------
-- The crossed form of the bracket series
--
-- 括号级数的乘过分母形

-- The bracket series, multiplied by the denominator `1 + q²`, sits within
-- the depth weight times twice the base gap, plus the geometric power of
-- the squared base. The point of crossing the denominator through is that
-- the limit `1 / (1 + q²)` never has to be named: the two errors stand as
-- a weighted base gap and one explicit power, both of which a later level
-- bounds by its own precision.
--
-- 括号级数乘过分母 `1 + q²` 后，落在「深度权重乘两倍底数间隙」加上「平方底数的
-- 几何幂」之内。乘过分母的好处是不必命名极限 `1 / (1 + q²)`：两个误差分别显式
-- 成加权底数间隙与一个幂，随后由各自的层级用自己的精度压住。
bracket-cross : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
                (N : ℕ) (1≤N : 1 ≤ℕ N)
              → ∣ (1ℚ + q * q)
                    * altSum (λ k → geomDiff q' q (idx k) * atanInv k) N - 1ℚ ∣
                ≤ 2ℚ * (sumTo (λ k → embed ((k +ℕ 2) ℕ* 2 ^ k)) (N ∸ 1)
                          * (2ℚ * (q' - q)))
                  + qpow (q * q) N
bracket-cross q q' 0≤q q≤q' q'≤1 N 1≤N = begin≤
  ∣ (1ℚ + r) * br - 1ℚ ∣
    ≈⟨ cong ∣_∣ split ⟩
  ∣ (1ℚ + r) * (br - gp) + ((1ℚ + r) * gp - 1ℚ) ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ ((1ℚ + r) * (br - gp)) ((1ℚ + r) * gp - 1ℚ) ⟩
  ∣ (1ℚ + r) * (br - gp) ∣ + ∣ (1ℚ + r) * gp - 1ℚ ∣
    ≤⟨ +-mono-≤ head-bound tail-bound ⟩
  2ℚ * (sumTo (λ k → embed ((k +ℕ 2) ℕ* 2 ^ k)) (N ∸ 1) * (2ℚ * (q' - q)))
    + qpow r N
  ≤∎
  where
  -- The squared base and the two series it relates.

  -- 平方底数及与之相关的两个级数。
  r : ℚ
  r = q * q

  br : ℚ
  br = altSum (λ k → geomDiff q' q (idx k) * atanInv k) N

  gp : ℚ
  gp = altSum (λ k → qpow r k) N

  -- The squared base is non-negative and at most one.

  -- 平方底数非负且不超过一。
  0≤r : 0ℚ ≤ r
  0≤r = mul-nonNeg 0≤q 0≤q

  q≤1 : q ≤ 1ℚ
  q≤1 = ≤-trans q≤q' q'≤1

  r≤1 : r ≤ 1ℚ
  r≤1 = ≤-trans (*-mono-≤-nonNeg 0≤q q≤1 0≤q q≤1) (≤-reflexive (*-identityˡ 1ℚ))

  -- The denominator is non-negative and at most two.

  -- 分母非负且不超过二。
  0≤one+r : 0ℚ ≤ 1ℚ + r
  0≤one+r = ≤-trans 0≤1 (le-self-add {p = 1ℚ} 0≤r)

  one+r≤2 : 1ℚ + r ≤ 2ℚ
  one+r≤2 = ≤-trans (+-mono-≤ (≤-refl {1ℚ}) r≤1) (≤-reflexive (sym 2ℚ≡1+1))

  -- Splitting the crossed bracket into its two errors.

  -- 把乘过分母的括号拆成两个误差。
  split : (1ℚ + r) * br - 1ℚ ≡ (1ℚ + r) * (br - gp) + ((1ℚ + r) * gp - 1ℚ)
  split = solve 3 (λ a b c →
            ((con 1ℚ :+ a) :* b :- con 1ℚ)
              := ((con 1ℚ :+ a) :* (b :- c) :+ ((con 1ℚ :+ a) :* c :- con 1ℚ)))
          refl r br gp

  -- The geometric remainder of the squared base.

  -- 平方底数的几何余项。
  rem : (1ℚ + r) * gp - 1ℚ ≡ - (qpow (- r) N)
  rem = trans (cong (λ z → z - 1ℚ) (atanGeom q N))
          (solve 1 (λ a → (con 1ℚ :+ a) :- con 1ℚ := a) refl (- (qpow (- r) N)))

  -- The two errors separately.

  -- 两个误差各自成界。
  head-bound : ∣ (1ℚ + r) * (br - gp) ∣
             ≤ 2ℚ * (sumTo (λ k → embed ((k +ℕ 2) ℕ* 2 ^ k)) (N ∸ 1)
                       * (2ℚ * (q' - q)))
  head-bound = begin≤
    ∣ (1ℚ + r) * (br - gp) ∣
      ≈⟨ ∣p*q∣≡∣p∣*∣q∣ (1ℚ + r) (br - gp) ⟩
    ∣ 1ℚ + r ∣ * ∣ br - gp ∣
      ≈⟨ cong₂ _*_ (0≤p⇒∣p∣≡p 0≤one+r) refl ⟩
    (1ℚ + r) * ∣ br - gp ∣
      ≤⟨ *-mono-≤-nonNeg 0≤one+r one+r≤2 (0≤∣p∣ (br - gp))
           (bracket-gap q q' 0≤q q≤q' q'≤1 N 1≤N) ⟩
    2ℚ * (sumTo (λ k → embed ((k +ℕ 2) ℕ* 2 ^ k)) (N ∸ 1) * (2ℚ * (q' - q)))
    ≤∎

  tail-bound : ∣ (1ℚ + r) * gp - 1ℚ ∣ ≤ qpow r N
  tail-bound = ≤-reflexive (begin
    ∣ (1ℚ + r) * gp - 1ℚ ∣
      ≡⟨ cong ∣_∣ rem ⟩
    ∣ - (qpow (- r) N) ∣
      ≡⟨ ∣-p∣≡∣p∣ (qpow (- r) N) ⟩
    ∣ qpow (- r) N ∣
      ≡⟨ qpow-neg-abs r 0≤r N ⟩
    qpow r N
    ∎)

------------------------------------------------------------------------
-- The crossed bracket at a fixed level
--
-- 固定层级上乘过分母的括号

-- The geometric power of the squared base is the only part of the bound
-- that depends on the depth, so a strictly smaller base turns it into the
-- precision of a single level; what remains is the depth weight times the
-- base gap. The endpoint of the unit interval is excluded here, because
-- the tail modulus needs a strict gap.
--
-- 界中只有平方底数的几何幂依赖深度，故底数严格小于一时它可被换成单个层级的
-- 精度；剩下的就是深度权重乘底数间隙。单位区间端点在此排除，因为尾部模数需要
-- 严格的间隙。
bracket-cross-eps : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
                    (q<1 : q < 1ℚ) (k : ℕ)
                  → Σ ℕ (λ N₀ → ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
                      → ∣ (1ℚ + q * q)
                            * altSum (λ j → geomDiff q' q (idx j) * atanInv j) N
                          - 1ℚ ∣
                        ≤ 2ℚ * (sumTo (λ j → embed ((j +ℕ 2) ℕ* 2 ^ j)) (N ∸ 1)
                                  * (2ℚ * (q' - q)))
                          + ε k)
bracket-cross-eps q q' 0≤q q≤q' q'≤1 q<1 k = N₀ , bound
  where
  picked : Σ ℕ (λ N → ∀ n → N ≤ℕ n → qpow (q * q) n < ε k)
  picked = qpow-sq-tail q 0≤q q<1 k

  N₀ : ℕ
  N₀ = proj₁ picked

  bound : ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
        → ∣ (1ℚ + q * q) * altSum (λ j → geomDiff q' q (idx j) * atanInv j) N - 1ℚ ∣
          ≤ 2ℚ * (sumTo (λ j → embed ((j +ℕ 2) ℕ* 2 ^ j)) (N ∸ 1)
                    * (2ℚ * (q' - q)))
            + ε k
  bound N N₀≤N 1≤N =
    ≤-trans (bracket-cross q q' 0≤q q≤q' q'≤1 N 1≤N)
      (+-mono-≤ (≤-refl {2ℚ * (sumTo (λ j → embed ((j +ℕ 2) ℕ* 2 ^ j)) (N ∸ 1)
                            * (2ℚ * (q' - q)))})
        (<⇒≤ (proj₂ picked N N₀≤N)))

------------------------------------------------------------------------
-- The crossed difference quotient
--
-- 乘过分母的差商

-- Multiplying the bracket by the base gap turns the level bound into the
-- bound on the difference quotient: the crossed difference of the two
-- partial sums minus the base gap is the base gap times the crossed
-- bracket error. What is still depth dependent is only the weight in
-- front of the base gap.
--
-- 用底数间隙乘过括号后，层级界就成为差商界：两个部分和乘过分母后之差再减去底数
-- 间隙，等于底数间隙乘乘过分母的括号误差。仍然依赖深度的只剩底数间隙前的那
-- 个权重。
bracket-cross-quot : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
                     (q<1 : q < 1ℚ) (k : ℕ)
                   → Σ ℕ (λ N₀ → ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
                       → ∣ (1ℚ + q * q)
                             * (altSum (atanTerm q') N - altSum (atanTerm q) N)
                           - (q' - q) ∣
                         ≤ (q' - q) * (2ℚ * (sumTo (λ j → embed ((j +ℕ 2) ℕ* 2 ^ j))
                                                       (N ∸ 1)
                                                 * (2ℚ * (q' - q)))
                                        + ε k))
bracket-cross-quot q q' 0≤q q≤q' q'≤1 q<1 k = N₀ , bound
  where
  picked : Σ ℕ (λ N₀ → ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
              → ∣ (1ℚ + q * q) * altSum (λ j → geomDiff q' q (idx j) * atanInv j) N
                    - 1ℚ ∣
                ≤ 2ℚ * (sumTo (λ j → embed ((j +ℕ 2) ℕ* 2 ^ j)) (N ∸ 1)
                          * (2ℚ * (q' - q)))
                  + ε k)
  picked = bracket-cross-eps q q' 0≤q q≤q' q'≤1 q<1 k

  N₀ : ℕ
  N₀ = proj₁ picked

  -- The base gap and its non-negativity.

  -- 底数间隙及其非负性。
  d : ℚ
  d = q' - q

  0≤d : 0ℚ ≤ d
  0≤d = 0≤diff q≤q'

  -- The bracket series at a given depth.

  -- 给定深度上的括号级数。
  brAt : ℕ → ℚ
  brAt N = altSum (λ j → geomDiff q' q (idx j) * atanInv j) N

  -- The crossed difference of the two partial sums factors through the
  -- crossed bracket error, with the base gap in front.

  -- 两个部分和乘过分母后之差，经乘过分母的括号误差分解，底数间隙在前。
  factoredAt : (N : ℕ)
             → (1ℚ + q * q) * (altSum (atanTerm q') N - altSum (atanTerm q) N) - d
               ≡ d * ((1ℚ + q * q) * brAt N - 1ℚ)
  factoredAt N =
    trans (cong (λ z → (1ℚ + q * q) * z - d) (atanq-diff-factor q q' N))
      (solve 3 (λ a b c →
         (con 1ℚ :+ a) :* (c :* b) :- c
           := c :* ((con 1ℚ :+ a) :* b :- con 1ℚ))
        refl (q * q) (brAt N) d)

  bound : ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
        → ∣ (1ℚ + q * q) * (altSum (atanTerm q') N - altSum (atanTerm q) N) - d ∣
          ≤ d * (2ℚ * (sumTo (λ j → embed ((j +ℕ 2) ℕ* 2 ^ j)) (N ∸ 1)
                          * (2ℚ * (q' - q)))
                   + ε k)
  bound N N₀≤N 1≤N = begin≤
    ∣ (1ℚ + q * q) * (altSum (atanTerm q') N - altSum (atanTerm q) N) - d ∣
      ≈⟨ cong ∣_∣ (factoredAt N) ⟩
    ∣ d * ((1ℚ + q * q) * brAt N - 1ℚ) ∣
      ≈⟨ ∣p*q∣≡∣p∣*∣q∣ d ((1ℚ + q * q) * brAt N - 1ℚ) ⟩
    ∣ d ∣ * ∣ (1ℚ + q * q) * brAt N - 1ℚ ∣
      ≈⟨ cong₂ _*_ (0≤p⇒∣p∣≡p 0≤d) refl ⟩
    d * ∣ (1ℚ + q * q) * brAt N - 1ℚ ∣
      ≤⟨ *-monoˡ-≤-nonNeg d {{nonNegative 0≤d}} (proj₂ picked N N₀≤N 1≤N) ⟩
    d * (2ℚ * (sumTo (λ j → embed ((j +ℕ 2) ℕ* 2 ^ j)) (N ∸ 1)
                      * (2ℚ * (q' - q)))
             + ε k)
    ≤∎

------------------------------------------------------------------------
-- A depth budget for the crossed quotient
--
-- 乘过分母后差商的深度预算

-- Below the returned threshold the crossed weight term, together with the
-- series tail, stays under the requested precision.
--
-- 返回的阈值之下，乘过分母的权重项连同级数尾都不超过所要求的精度。
quot-budget : (W : ℚ) (0≤W : 0ℚ ≤ W) (K : ℕ) →
  Σ ℚ (λ δ → 0ℚ < δ ×
    ∀ d → 0ℚ ≤ d → d ≤ δ →
      d * (2ℚ * (W * (2ℚ * d)) + ε K) ≤ ε K)
quot-budget W 0≤W K = δ , 0<δ , bound
  where
  -- The constant in front of the gap in the bracketed form.
  --
  -- 括号形中间隙前面的常数。
  C : ℚ
  C = 2ℚ * (W * 2ℚ)

  0≤C : 0ℚ ≤ C
  0≤C = mul-nonNeg 0≤2ℚ (mul-nonNeg 0≤W 0≤2ℚ)

  picked : Σ ℕ (λ N → ∀ n → N ≤ℕ n → C * recipPow2 n < ε K)
  picked = recipPow2-bound C 0≤C K

  N : ℕ
  N = proj₁ picked

  δ : ℚ
  δ = recipPow2 (suc N)

  0<δ : 0ℚ < δ
  0<δ = 0<recipPow2 (suc N)

  -- The budgeted depth is past the threshold of the pick.
  --
  -- 预算深度越过所选阈值。
  ≤suc : ∀ n → n ≤ℕ suc n
  ≤suc zero = z≤n
  ≤suc (suc n) = s≤s (≤suc n)

  Cδ<K : C * δ < ε K
  Cδ<K = proj₂ picked (suc N) (≤suc N)

  -- The budgeted denominator is at most one half.
  --
  -- 预算分母至多一半。
  δ≤half : δ ≤ half
  δ≤half = ≤-trans (recipPow2-mono {1} {suc N} (s≤s z≤n)) (≤-refl {half})

  2δ≤1 : 2ℚ * δ ≤ 1ℚ
  2δ≤1 = ≤-trans
    (*-mono-≤-nonNeg 0≤2ℚ (≤-refl {2ℚ}) (0≤recipPow2 (suc N)) δ≤half)
    (≤-reflexive 2ℚ*half≡1)

  0≤εK : 0ℚ ≤ ε K
  0≤εK = <⇒≤ (0<ε K)

  -- The constant part stays under the precision.
  --
  -- 常数部分保持在精度之下。
  Cd≤εK : ∀ d → 0ℚ ≤ d → d ≤ δ → C * d ≤ ε K
  Cd≤εK d 0≤d d≤δ =
    ≤-trans (*-mono-≤-nonNeg 0≤C (≤-refl {C}) 0≤d d≤δ) (<⇒≤ Cδ<K)

  -- Rewriting the weight term into the constant part.
  --
  -- 把权重项改写成常数部分。
  C-form : ∀ d → 2ℚ * (W * (2ℚ * d)) ≡ C * d
  C-form d =
    solve 2 (λ a b →
      con 2ℚ :* (a :* (con 2ℚ :* b))
        := (con 2ℚ :* (a :* con 2ℚ)) :* b)
      refl W d

  double-ε : ε K + ε K ≡ 2ℚ * ε K
  double-ε = solve 1 (λ a → a :+ a := con 2ℚ :* a) refl (ε K)

  assoc-2 : ∀ d → d * (2ℚ * ε K) ≡ (2ℚ * d) * ε K
  assoc-2 d =
    solve 2 (λ a b → a :* (con 2ℚ :* b) := (con 2ℚ :* a) :* b) refl d (ε K)

  bound : ∀ d → 0ℚ ≤ d → d ≤ δ →
    d * (2ℚ * (W * (2ℚ * d)) + ε K) ≤ ε K
  bound d 0≤d d≤δ = begin≤
    d * (2ℚ * (W * (2ℚ * d)) + ε K)
      ≈⟨ cong (d *_) (cong (_+ ε K) (C-form d)) ⟩
    d * (C * d + ε K)
      ≤⟨ *-monoˡ-≤-nonNeg d {{nonNegative 0≤d}}
           (+-mono-≤ (Cd≤εK d 0≤d d≤δ) (≤-refl {ε K})) ⟩
    d * (ε K + ε K)
      ≈⟨ cong (d *_) double-ε ⟩
    d * (2ℚ * ε K)
      ≈⟨ assoc-2 d ⟩
    (2ℚ * d) * ε K
      ≤⟨ *-monoʳ-≤-nonNeg (ε K) {{nonNegative 0≤εK}}
           (*-mono-≤-nonNeg 0≤2ℚ (≤-refl {2ℚ}) 0≤d d≤δ) ⟩
    (2ℚ * δ) * ε K
      ≤⟨ *-monoʳ-≤-nonNeg (ε K) {{nonNegative 0≤εK}} 2δ≤1 ⟩
    1ℚ * ε K
      ≈⟨ *-identityˡ (ε K) ⟩
    ε K
    ≤∎

------------------------------------------------------------------------
-- The crossed quotient at a chosen depth
--
-- 选定深度上的乘过分母差商

-- The depth weight before the gap.
--
-- 间隙前的深度权重。
W-of : (N : ℕ) → ℚ
W-of N = sumTo (λ j → embed ((j +ℕ 2) ℕ* 2 ^ j)) (N ∸ 1)

0≤W-of : ∀ N → 0ℚ ≤ W-of N
0≤W-of N = sumTo-nonNeg (λ j → embed ((j +ℕ 2) ℕ* 2 ^ j))
  (λ j → 0≤embed ((j +ℕ 2) ℕ* 2 ^ j)) (N ∸ 1)

-- At a depth past every threshold the crossed difference is directly under
-- the precision once the increment is small enough.
--
-- 越过全部阈值的深度上，只要增量足小，乘过分母的差就直接在精度之下。
cross-point : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
              (q<1 : q < 1ℚ) (K : ℕ)
            → Σ ℕ (λ N₀ → ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
                → Σ ℚ (λ δ → 0ℚ < δ × ((q' - q) ≤ δ
                    → ∣ (1ℚ + q * q)
                          * (altSum (atanTerm q') N - altSum (atanTerm q) N)
                        - (q' - q) ∣
                      ≤ ε K)))
cross-point q q' 0≤q q≤q' q'≤1 q<1 K = N₀ , body
  where
  picked = bracket-cross-quot q q' 0≤q q≤q' q'≤1 q<1 K

  N₀ : ℕ
  N₀ = proj₁ picked

  bound-quot : ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
             → ∣ (1ℚ + q * q) * (altSum (atanTerm q') N - altSum (atanTerm q) N) - (q' - q) ∣
               ≤ (q' - q) * (2ℚ * (W-of N * (2ℚ * (q' - q))) + ε K)
  bound-quot = proj₂ picked

  -- The depth budget taken at the given depth.
  --
  -- 在给定深度上取的深度预算。
  budgetOf : (N : ℕ) → Σ ℚ (λ δ → 0ℚ < δ × ∀ d → 0ℚ ≤ d → d ≤ δ →
               d * (2ℚ * (W-of N * (2ℚ * d)) + ε K) ≤ ε K)
  budgetOf N = quot-budget (W-of N) (0≤W-of N) K

  δof : ℕ → ℚ
  δof N = proj₁ (budgetOf N)

  0<δof : ∀ N → 0ℚ < δof N
  0<δof N = proj₁ (proj₂ (budgetOf N))

  -- The budget at the gap itself.
  --
  -- 在间隙本身上的预算。
  at-gap : ∀ N → (q' - q) ≤ δof N
         → (q' - q) * (2ℚ * (W-of N * (2ℚ * (q' - q))) + ε K) ≤ ε K
  at-gap N d≤δ =
    proj₂ (proj₂ (budgetOf N)) (q' - q) (0≤diff q≤q') d≤δ

  body : ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
       → Σ ℚ (λ δ → 0ℚ < δ × ((q' - q) ≤ δ
           → ∣ (1ℚ + q * q) * (altSum (atanTerm q') N - altSum (atanTerm q) N) - (q' - q) ∣
             ≤ ε K))
  body N N₀≤N 1≤N = δof N , 0<δof N
    , λ d≤δ → ≤-trans (bound-quot N N₀≤N 1≤N) (at-gap N d≤δ)

------------------------------------------------------------------------
-- The slope of the crossed form
--
-- 乘过分母形上的斜率

-- One plus the square is positive for a non-negative point.
--
-- 非负点上一加平方为正。
1+q*q-pos : (q : ℚ) (0≤q : 0ℚ ≤ q) → 0ℚ < 1ℚ + q * q
1+q*q-pos q 0≤q = <-≤-trans 0<1 (le-self-add {p = 1ℚ} (mul-nonNeg 0≤q 0≤q))

-- The reciprocal of one plus the square, the slope of the arctangent.
--
-- 一加平方的倒数，即反正切的斜率。
gp : (q : ℚ) (0≤q : 0ℚ ≤ q) → ℚ
gp q 0≤q =
  1/_ (1ℚ + q * q) {{pos⇒nonZero (1ℚ + q * q) {{positive (1+q*q-pos q 0≤q)}}}}

0<gp : (q : ℚ) (0≤q : 0ℚ ≤ q) → 0ℚ < gp q 0≤q
0<gp q 0≤q =
  positive⁻¹ (gp q 0≤q) {{1/pos⇒pos (1ℚ + q * q) {{positive (1+q*q-pos q 0≤q)}}}}

-- The slope is the inverse of one plus the square.
--
-- 斜率是一加平方的逆。
gp-inv : ∀ (q : ℚ) (0≤q : 0ℚ ≤ q) → gp q 0≤q * (1ℚ + q * q) ≡ 1ℚ
gp-inv q 0≤q =
  trans (*-comm (gp q 0≤q) (1ℚ + q * q))
    (*-inverseʳ (1ℚ + q * q)
      {{pos⇒nonZero (1ℚ + q * q) {{positive (1+q*q-pos q 0≤q)}}}})

-- The slope distributes the crossed form into the bare difference.
--
-- 斜率把乘过分母的形化为裸差。
gp-dist : (q : ℚ) (0≤q : 0ℚ ≤ q) (X d : ℚ)
        → gp q 0≤q * ((1ℚ + q * q) * X - d) ≡ X - gp q 0≤q * d
gp-dist q 0≤q X d = begin
    gp q 0≤q * ((1ℚ + q * q) * X - d)
      ≡⟨ solve 4 (λ a b c e → a :* (b :* c :- e) := (a :* b) :* c :- a :* e)
           refl (gp q 0≤q) (1ℚ + q * q) X d ⟩
    (gp q 0≤q * (1ℚ + q * q)) * X - gp q 0≤q * d
      ≡⟨ cong (λ u → u * X - gp q 0≤q * d) (gp-inv q 0≤q) ⟩
    1ℚ * X - gp q 0≤q * d
      ≡⟨ cong (λ u → u - gp q 0≤q * d) (*-identityˡ X) ⟩
    X - gp q 0≤q * d
      ∎

-- The difference of the two partial sums.
--
-- 两个部分和之差。
D-of : (q q' : ℚ) (N : ℕ) → ℚ
D-of q q' N = altSum (atanTerm q') N - altSum (atanTerm q) N

-- Any absolute bound on the crossed difference turns into one on the bare
-- difference, scaled by the slope.
--
-- 乘过分母之差的任何绝对界都变成裸差的界，以斜率为比例。
slope-form : (q : ℚ) (0≤q : 0ℚ ≤ q) (X d P : ℚ)
           → ∣ (1ℚ + q * q) * X - d ∣ ≤ P
           → ∣ X - gp q 0≤q * d ∣ ≤ gp q 0≤q * P
slope-form q 0≤q X d P bnd = begin≤
    ∣ X - gp q 0≤q * d ∣
      ≈⟨ cong ∣_∣ (sym (gp-dist q 0≤q X d)) ⟩
    ∣ gp q 0≤q * ((1ℚ + q * q) * X - d) ∣
      ≈⟨ ∣p*q∣≡∣p∣*∣q∣ (gp q 0≤q) ((1ℚ + q * q) * X - d) ⟩
    ∣ gp q 0≤q ∣ * ∣ (1ℚ + q * q) * X - d ∣
      ≈⟨ cong (λ u → u * ∣ (1ℚ + q * q) * X - d ∣)
           (0≤p⇒∣p∣≡p (<⇒≤ (0<gp q 0≤q))) ⟩
    gp q 0≤q * ∣ (1ℚ + q * q) * X - d ∣
      ≤⟨ *-monoˡ-≤-nonNeg (gp q 0≤q) {{nonNegative (<⇒≤ (0<gp q 0≤q))}} bnd ⟩
    gp q 0≤q * P
    ≤∎

-- Dividing the crossed form by the denominator gives the slope form.
--
-- 把乘过分母的形除回分母，得到斜率形。
cross-slope : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
              (q<1 : q < 1ℚ) (K : ℕ)
            → Σ ℕ (λ N₀ → ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
                → Σ ℚ (λ δ → 0ℚ < δ × ((q' - q) ≤ δ
                    → ∣ D-of q q' N - gp q 0≤q * (q' - q) ∣
                      ≤ gp q 0≤q * ε K)))
cross-slope q q' 0≤q q≤q' q'≤1 q<1 K = N₀ , body
  where
  picked = cross-point q q' 0≤q q≤q' q'≤1 q<1 K

  N₀ : ℕ
  N₀ = proj₁ picked

  bound : ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
        → Σ ℚ (λ δ → 0ℚ < δ × ((q' - q) ≤ δ
            → ∣ (1ℚ + q * q) * D-of q q' N - (q' - q) ∣ ≤ ε K))
  bound = proj₂ picked

  δof : ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N → ℚ
  δof N N₀≤N 1≤N = proj₁ (bound N N₀≤N 1≤N)

  0<δof : ∀ N N₀≤N 1≤N → 0ℚ < δof N N₀≤N 1≤N
  0<δof N N₀≤N 1≤N = proj₁ (proj₂ (bound N N₀≤N 1≤N))

  boundAt : ∀ N N₀≤N 1≤N → (q' - q) ≤ δof N N₀≤N 1≤N
          → ∣ (1ℚ + q * q) * D-of q q' N - (q' - q) ∣ ≤ ε K
  boundAt N N₀≤N 1≤N d≤δ =
    proj₂ (proj₂ (bound N N₀≤N 1≤N)) d≤δ

  body : ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
       → Σ ℚ (λ δ → 0ℚ < δ × ((q' - q) ≤ δ
           → ∣ D-of q q' N - gp q 0≤q * (q' - q) ∣ ≤ gp q 0≤q * ε K))
  body N N₀≤N 1≤N = δof N N₀≤N 1≤N
    , 0<δof N N₀≤N 1≤N
    , λ d≤δ → slope-form q 0≤q (D-of q q' N) (q' - q) (ε K)
        (boundAt N N₀≤N 1≤N d≤δ)

-- The slope form carrying the rate: the residual is bounded by the slope
-- times the increment times the depth factor, with no threshold left.
--
-- 带速率的斜率形：残差被斜率乘增量再乘深度因子所界，不再含阈值。
slope-rate : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
             (q<1 : q < 1ℚ) (K : ℕ)
           → Σ ℕ (λ N₀ → ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
               → ∣ D-of q q' N - gp q 0≤q * (q' - q) ∣
                 ≤ gp q 0≤q * ((q' - q)
                     * (2ℚ * (W-of N * (2ℚ * (q' - q))) + ε K)))
slope-rate q q' 0≤q q≤q' q'≤1 q<1 K = N₀ , body
  where
  picked = bracket-cross-quot q q' 0≤q q≤q' q'≤1 q<1 K

  N₀ : ℕ
  N₀ = proj₁ picked

  rate : ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
       → ∣ (1ℚ + q * q) * D-of q q' N - (q' - q) ∣
         ≤ (q' - q) * (2ℚ * (W-of N * (2ℚ * (q' - q))) + ε K)
  rate = proj₂ picked

  body : ∀ N → N₀ ≤ℕ N → 1 ≤ℕ N
       → ∣ D-of q q' N - gp q 0≤q * (q' - q) ∣
         ≤ gp q 0≤q * ((q' - q)
             * (2ℚ * (W-of N * (2ℚ * (q' - q))) + ε K))
  body N N₀≤N 1≤N =
    slope-form q 0≤q (D-of q q' N) (q' - q)
      ((q' - q) * (2ℚ * (W-of N * (2ℚ * (q' - q))) + ε K))
      (rate N N₀≤N 1≤N)
