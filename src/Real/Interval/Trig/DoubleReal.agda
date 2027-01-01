------------------------------------------------------------------------
-- Doubling assembled at the real level
--
-- 实数层的倍角装配
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DoubleReal where

open import Data.Nat using (ℕ; suc; _⊔_)
  renaming (_≤_ to _≤ℕ_; _*_ to _*ℕ_; _+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _*_; _+_; _-_; _<_; _≤_; ∣_∣)
open import Data.Rational.Properties using
  (0≤∣p∣; *-comm; ≤-refl; ≤-trans; ≤-reflexive; ≤-<-trans; <⇒≤; +-mono-≤
  ; +-identityˡ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1)
open import Real using (0<ε; 2ℚ; module CauchySeq; ε; embed; embed-mono-≤)
open import Real.Archimedean using (ε-≤-1; ε-scale)
open import Real.CauchyToInterval using (M)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_)
open import Real.Interval.Bounded using (bound; 0≤bound)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; abs-swap; sq-gap; tri-diff)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Limit using
  (centre-product-gap-mag; eps-add-below; sum3-below)
open import Real.Interval.Node using (centre-sub)
open import Real.Interval.Pi.Core using (atan1)
open import Real.Interval.Rational using (mag)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Trig.AtanDomain using
  (abs-centre-double≤two; atan1-mag≤two)
open import Real.Interval.Trig.CosAddGap using (diff-diff-le)
open import Real.Interval.Trig.CosDiag using (cosDia; cosDiaSeq)
open import Real.Interval.Trig.CosDoubleCentre using
  (centre-mag-cosqW; centre-mag-sinqW; 0≤double-abs; cosqW-double-centre-wide)
open import Real.Interval.Trig.CosDoubleModulus using (1≤2ℚ)
open import Real.Interval.Trig.CosDiaClose using
  (cosDia-gap-double-c; doubleCentre; three-parts)
open import Real.Interval.Trig.DoubleDepth using
  (cosSample; sinSample; prod-reindex; cosqW-proof-align; sinqW-proof-align)
open import Real.Interval.Trig.Limit using (ε-level)
open import Real.Interval.Trig.Order using (cosqW; cosW-mod)
open import Real.Interval.Trig.PythApprox using
  (centre-half-of-double-c; double-sum≤two-c; sq-cos-close; sq-sin-close
  ; abs-sum≤two-c; cosqW-double-align-c)
open import Real.Interval.Trig.RepBound using
  (centre-abs≤bound; abs-centre≤two-mag)
open import Real.Interval.Trig.SinDiaReal using (sinDia; sinDiaSeq)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.IntervalEquiv using (bound-w; centre)

-- The doubling brick carries over to the two-window proofs used elsewhere
-- in the assembly: the outer window is the same, and the two inner factors
-- are moved onto the unit-window proofs by the alignment bounds at a
-- scaled level.
--
-- 倍增分解件可搬到装配其余部分所用的宽二证明上：外层窗口相同，两个内层因子
-- 由缩放层上的对齐界搬到单位窗证明上。
cosqW-double-ctx-c :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ)
  (cb : (m : ℕ) → ∣ centre (x +ℝ x) m ∣ ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW (cosSample x n + cosSample x n)
                    (0≤double-abs (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-sum≤two-c x cb n)) n
          - (centre (cosqW (cosSample x n)
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
             * centre (cosqW (cosSample x n)
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
           - centre (sinqW (cosSample x n)
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
             * centre (sinqW (cosSample x n)
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n) ∣
        < ε k)
cosqW-double-ctx-c x xb cb k = N , step
  where
  J : ℕ
  J = ε-level k

  Cw : ℚ
  Cw = 2ℚ + (2ℚ + 1ℚ)

  0≤Cw : 0ℚ ≤ Cw
  0≤Cw = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
           (+-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤1))

  b : ℕ
  b = proj₁ (bound-w Cw 0≤Cw)

  Cw≤b : Cw ≤ embed b
  Cw≤b = proj₂ (bound-w Cw 0≤Cw)

  Cw≤sb : Cw ≤ embed (suc b)
  Cw≤sb = ≤-trans Cw≤b (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  j : ℕ
  j = proj₁ (ε-scale b J)

  bεj : embed (suc b) * ε j < ε J
  bεj = proj₂ (ε-scale b J)

  δ : ℚ
  δ = ε j

  0≤δ : 0ℚ ≤ δ
  0≤δ = <⇒≤ (0<ε j)

  qc : ℕ → ℚ
  qc n = centre x (M (cosDiaSeq (x +ℝ x)) n)

  cO : ℕ → ℚ
  cO n = centre (cosqW (cosSample x n) (0≤∣p∣ (qc n))
                  (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n

  cU : ℕ → ℚ
  cU n = centre (cosqW (cosSample x n) (0≤∣p∣ (qc n))
                  (unit≤2 (cosSample x n) (centre-half-of-double-c x cb n))) n

  dO : ℕ → ℚ
  dO n = centre (sinqW (cosSample x n) (0≤∣p∣ (qc n))
                  (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n

  dU : ℕ → ℚ
  dU n = centre (sinqW (cosSample x n) (0≤∣p∣ (qc n))
                  (unit≤2 (cosSample x n) (centre-half-of-double-c x cb n))) n

  Ct : ℕ → ℚ
  Ct n = centre (cosqW (cosSample x n + cosSample x n)
                  (0≤double-abs (qc n)) (abs-sum≤two-c x cb n)) n

  uu : ℕ → ℚ
  uu n = cU n * cU n - dU n * dU n

  oo : ℕ → ℚ
  oo n = cO n * cO n - dO n * dO n

  cosWide : ℚ
  cosWide = 1ℚ + (1ℚ + δ)

  sinWide : ℚ
  sinWide = 2ℚ + (2ℚ + δ)

  0≤cosWide : 0ℚ ≤ cosWide
  0≤cosWide = +-mono-≤ 0≤1 (+-mono-≤ 0≤1 0≤δ)

  0≤sinWide : 0ℚ ≤ sinWide
  0≤sinWide = +-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤δ)

  cosWide≤Cw : cosWide ≤ Cw
  cosWide≤Cw =
    +-mono-≤ 1≤2ℚ (+-mono-≤ 1≤2ℚ (≤-trans (ε-≤-1 j) (≤-refl {1ℚ})))

  sinWide≤Cw : sinWide ≤ Cw
  sinWide≤Cw = +-mono-≤ (≤-refl {2ℚ}) (+-mono-≤ (≤-refl {2ℚ}) (ε-≤-1 j))

  tail : δ * Cw ≤ embed (suc b) * ε j
  tail = ≤-trans (≤-reflexive (*-comm δ Cw))
           (*-mono-≤-nonNeg 0≤Cw Cw≤sb 0≤δ (≤-refl {δ}))

  cMid : δ * cosWide ≤ δ * Cw
  cMid = *-mono-≤-nonNeg 0≤δ (≤-refl {δ}) 0≤cosWide cosWide≤Cw

  cBound : δ * cosWide ≤ embed (suc b) * ε j
  cBound = ≤-trans cMid tail

  sMid : δ * sinWide ≤ δ * Cw
  sMid = *-mono-≤-nonNeg 0≤δ (≤-refl {δ}) 0≤sinWide sinWide≤Cw

  sBound : δ * sinWide ≤ embed (suc b) * ε j
  sBound = ≤-trans sMid tail

  NB : ℕ
  NB = proj₁ (cosqW-double-centre-wide J)

  NL : ℕ
  NL = suc (cosW-mod (ε-level j))

  N : ℕ
  N = NB ⊔ NL

  NB≤ : NB ≤ℕ N
  NB≤ = NP.m≤m⊔n NB NL

  NL≤ : NL ≤ℕ N
  NL≤ = NP.m≤n⊔m NB NL

  hB : ∀ n → NB ≤ℕ n → ∣ Ct n - uu n ∣ < ε J
  hB n NB≤n =
    proj₂ (cosqW-double-centre-wide J) (cosSample x n)
      (0≤∣p∣ (qc n)) (centre-half-of-double-c x cb n)
      (0≤double-abs (qc n)) (abs-sum≤two-c x cb n) n NB≤n

  cAlign : ∀ n → NL ≤ℕ n → ∣ cO n - cU n ∣ < ε j
  cAlign n NL≤n =
    proj₂ (cosqW-proof-align (cosSample x n) (0≤∣p∣ (qc n))
      (centre-half-of-double-c x cb n) (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb) j)
      n NL≤n

  sAlign : ∀ n → NL ≤ℕ n → ∣ dO n - dU n ∣ < ε j
  sAlign n NL≤n =
    proj₂ (sinqW-proof-align (cosSample x n) (0≤∣p∣ (qc n))
      (centre-half-of-double-c x cb n) (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb) j)
      n NL≤n

  dc : ∀ n → NL ≤ℕ n → ∣ cU n - cO n ∣ ≤ δ
  dc n NL≤n =
    ≤-trans (≤-reflexive (abs-swap (cU n) (cO n))) (<⇒≤ (cAlign n NL≤n))

  ds : ∀ n → NL ≤ℕ n → ∣ dU n - dO n ∣ ≤ δ
  ds n NL≤n =
    ≤-trans (≤-reflexive (abs-swap (dU n) (dO n))) (<⇒≤ (sAlign n NL≤n))

  magC : ∀ n → ∣ cU n ∣ ≤ 1ℚ
  magC n =
    centre-mag-cosqW (cosSample x n) (0≤∣p∣ (qc n))
      (unit≤2 (cosSample x n) (centre-half-of-double-c x cb n)) n

  magD : ∀ n → ∣ dU n ∣ ≤ 2ℚ
  magD n =
    centre-mag-sinqW (cosSample x n) (0≤∣p∣ (qc n))
      (unit≤2 (cosSample x n) (centre-half-of-double-c x cb n)) n

  cRaw : ∀ n → NL ≤ℕ n → ∣ cU n * cU n - cO n * cO n ∣ ≤ embed (suc b) * ε j
  cRaw n NL≤n = ≤-trans (sq-gap (cU n) (cO n) 1ℚ δ (magC n) (dc n NL≤n)) cBound

  sRaw : ∀ n → NL ≤ℕ n → ∣ dU n * dU n - dO n * dO n ∣ ≤ embed (suc b) * ε j
  sRaw n NL≤n = ≤-trans (sq-gap (dU n) (dO n) 2ℚ δ (magD n) (ds n NL≤n)) sBound

  sC : ∀ n → NL ≤ℕ n → ∣ cU n * cU n - cO n * cO n ∣ ≤ ε J
  sC n NL≤n = ≤-trans (cRaw n NL≤n) (<⇒≤ bεj)

  sD : ∀ n → NL ≤ℕ n → ∣ dU n * dU n - dO n * dO n ∣ ≤ ε J
  sD n NL≤n = ≤-trans (sRaw n NL≤n) (<⇒≤ bεj)

  pair≤ : ∀ n → N ≤ℕ n → ∣ uu n - oo n ∣ ≤ ε J + ε J
  pair≤ n N≤n =
    ≤-trans
      (diff-diff-le (cU n * cU n) (dU n * dU n) (cO n * cO n) (dO n * dO n))
      (+-mono-≤ (sC n (NP.≤-trans NL≤ N≤n)) (sD n (NP.≤-trans NL≤ N≤n)))
  main≤ : ∀ n → N ≤ℕ n → ∣ Ct n - oo n ∣ ≤ ε J + (ε J + ε J)
  main≤ n N≤n =
    ≤-trans (tri-diff (Ct n) (uu n) (oo n))
      (+-mono-≤ (<⇒≤ (hB n (NP.≤-trans NB≤ N≤n))) (pair≤ n N≤n))

  step : ∀ n → N ≤ℕ n → ∣ Ct n - oo n ∣ < ε k
  step n N≤n = ≤-<-trans (main≤ n N≤n) (three-parts k)

------------------------------------------------------------------------
-- The point-layer double angle of the diagonal cosine
--
-- 对角余弦的点层倍角

-- The diagonal cosine of the doubled argument differs from the difference
-- of the squared diagonal centres by an arbitrarily small gap: the four
-- assembled gaps and the two square gaps are summed at a scaled level and
-- folded in two rounds by the three-piece budget.
--
-- 二倍自变量的对角余弦与两个对角中心平方之差相差任意小的量：四段已装配的差界
-- 与两段平方差在缩放层上求和，再由三份预算折两层。

cos-dia-double-pt-c :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ)
  (cb : (m : ℕ) → ∣ centre (x +ℝ x) m ∣ ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia (x +ℝ x)) n
          - (centre (cosDia x) n * centre (cosDia x) n
             - centre (sinDia x) n * centre (sinDia x) n) ∣ < ε k)
cos-dia-double-pt-c x xb cb k = N , step
  where
  K : ℕ
  K = suc (2 *ℕ k)

  J : ℕ
  J = suc (2 *ℕ suc (2 *ℕ K))

  qc : ℕ → ℚ
  qc n = centre x (M (cosDiaSeq (x +ℝ x)) n)

  qs : ℕ → ℚ
  qs n = centre x (M (sinDiaSeq (x +ℝ x)) n)

  X0 : ℕ → ℚ
  X0 n = centre (cosDia (x +ℝ x)) n

  X1 : ℕ → ℚ
  X1 n = centre (cosqW (doubleCentre x n)
                (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
                (cb (M (cosDiaSeq (x +ℝ x)) n))) n

  X2 : ℕ → ℚ
  X2 n = centre (cosqW (cosSample x n + cosSample x n)
                (0≤double-abs (qc n)) (abs-sum≤two-c x cb n)) n

  cOn : ℕ → ℚ
  cOn n = centre (cosqW (cosSample x n) (0≤∣p∣ (qc n))
                   (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n

  dOn : ℕ → ℚ
  dOn n = centre (sinqW (cosSample x n) (0≤∣p∣ (qc n))
                   (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n

  dSn : ℕ → ℚ
  dSn n = centre (sinqW (sinSample x n) (0≤∣p∣ (qs n))
                   (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n

  Pn Qn : ℕ → ℚ
  Pn n = centre (cosDia x) n
  Qn n = centre (sinDia x) n

  X3 : ℕ → ℚ
  X3 n = cOn n * cOn n - dOn n * dOn n

  X4 : ℕ → ℚ
  X4 n = cOn n * cOn n - dSn n * dSn n

  X5 : ℕ → ℚ
  X5 n = Pn n * Pn n - Qn n * Qn n

  d1 d2 d3 d4 d5 d6 : ℕ → ℚ
  d1 n = ∣ X0 n - X1 n ∣
  d2 n = ∣ X1 n - X2 n ∣
  d3 n = ∣ X2 n - X3 n ∣
  d4 n = ∣ X3 n - X4 n ∣
  d5 n = ∣ cOn n * cOn n - Pn n * Pn n ∣
  d6 n = ∣ dSn n * dSn n - Qn n * Qn n ∣

  w1 = cosDia-gap-double-c x cb J
  w2 = cosqW-double-align-c x cb J
  w3 = cosqW-double-ctx-c x xb cb J
  w4 = prod-reindex x xb J
  w5 = sq-cos-close x xb J
  w6 = sq-sin-close x xb J

  N1 N2 N3 N4 N5 N6 : ℕ
  N1 = proj₁ w1
  N2 = proj₁ w2
  N3 = proj₁ w3
  N4 = proj₁ w4
  N5 = proj₁ w5
  N6 = proj₁ w6

  R5 R4 R3 R2 : ℕ
  R5 = N5 ⊔ N6
  R4 = N4 ⊔ R5
  R3 = N3 ⊔ R4
  R2 = N2 ⊔ R3

  N : ℕ
  N = N1 ⊔ R2

  N1≤ : N1 ≤ℕ N
  N1≤ = NP.m≤m⊔n N1 R2

  R2≤ : R2 ≤ℕ N
  R2≤ = NP.m≤n⊔m N1 R2

  R3≤R2 : R3 ≤ℕ R2
  R3≤R2 = NP.m≤n⊔m N2 R3

  R4≤R3 : R4 ≤ℕ R3
  R4≤R3 = NP.m≤n⊔m N3 R4

  R5≤R4 : R5 ≤ℕ R4
  R5≤R4 = NP.m≤n⊔m N4 R5

  N6≤R5 : N6 ≤ℕ R5
  N6≤R5 = NP.m≤n⊔m N5 N6

  R3≤ : R3 ≤ℕ N
  R3≤ = NP.≤-trans R3≤R2 R2≤

  R4≤ : R4 ≤ℕ N
  R4≤ = NP.≤-trans R4≤R3 R3≤

  R5≤ : R5 ≤ℕ N
  R5≤ = NP.≤-trans R5≤R4 R4≤

  N2≤ : N2 ≤ℕ N
  N2≤ = NP.≤-trans (NP.m≤m⊔n N2 R3) R2≤

  N3≤ : N3 ≤ℕ N
  N3≤ = NP.≤-trans (NP.m≤m⊔n N3 R4) R3≤

  N4≤ : N4 ≤ℕ N
  N4≤ = NP.≤-trans (NP.m≤m⊔n N4 R5) R4≤

  N5≤ : N5 ≤ℕ N
  N5≤ = NP.≤-trans (NP.m≤m⊔n N5 N6) R5≤

  N6≤ : N6 ≤ℕ N
  N6≤ = NP.≤-trans N6≤R5 R5≤

  h1 : ∀ n → N ≤ℕ n → d1 n < ε J
  h1 n N≤n = proj₂ w1 n (NP.≤-trans N1≤ N≤n)

  h2 : ∀ n → N ≤ℕ n → d2 n < ε J
  h2 n N≤n = proj₂ w2 n (NP.≤-trans N2≤ N≤n)

  h3 : ∀ n → N ≤ℕ n → d3 n < ε J
  h3 n N≤n = proj₂ w3 n (NP.≤-trans N3≤ N≤n)

  h4 : ∀ n → N ≤ℕ n → d4 n < ε J
  h4 n N≤n = proj₂ w4 n (NP.≤-trans N4≤ N≤n)

  h5 : ∀ n → N ≤ℕ n → d5 n < ε J
  h5 n N≤n = proj₂ w5 n (NP.≤-trans N5≤ N≤n)

  h6 : ∀ n → N ≤ℕ n → d6 n < ε J
  h6 n N≤n = proj₂ w6 n (NP.≤-trans N6≤ N≤n)

  leftB : ∀ n → ∣ X0 n - X3 n ∣ ≤ d1 n + (d2 n + d3 n)
  leftB n =
    ≤-trans (tri-diff (X0 n) (X1 n) (X3 n))
      (+-mono-≤ (≤-refl {d1 n}) (tri-diff (X1 n) (X2 n) (X3 n)))

  rightB : ∀ n → ∣ X3 n - X5 n ∣ ≤ d4 n + (d5 n + d6 n)
  rightB n =
    ≤-trans (tri-diff (X3 n) (X4 n) (X5 n))
      (+-mono-≤ (≤-refl {d4 n})
        (diff-diff-le (cOn n * cOn n) (dSn n * dSn n)
                      (Pn n * Pn n) (Qn n * Qn n)))

  boundAll : ∀ n → ∣ X0 n - X5 n ∣
      ≤ (d1 n + (d2 n + d3 n)) + (d4 n + (d5 n + d6 n))
  boundAll n =
    ≤-trans (tri-diff (X0 n) (X3 n) (X5 n)) (+-mono-≤ (leftB n) (rightB n))

  part1 : ∀ n → N ≤ℕ n → d1 n + (d2 n + d3 n) < ε K
  part1 n N≤n =
    sum3-below (d1 n) (d2 n) (d3 n) K (h1 n N≤n) (h2 n N≤n) (h3 n N≤n)

  part2 : ∀ n → N ≤ℕ n → d4 n + (d5 n + d6 n) < ε K
  part2 n N≤n =
    sum3-below (d4 n) (d5 n) (d6 n) K (h4 n N≤n) (h5 n N≤n) (h6 n N≤n)

  step : ∀ n → N ≤ℕ n
      → ∣ centre (cosDia (x +ℝ x)) n
          - (centre (cosDia x) n * centre (cosDia x) n
             - centre (sinDia x) n * centre (sinDia x) n) ∣ < ε k
  step n N≤n =
    ≤-<-trans (boundAll n)
      (eps-add-below (d1 n + (d2 n + d3 n)) (d4 n + (d5 n + d6 n)) k
        (part1 n N≤n) (part2 n N≤n))

------------------------------------------------------------------------
-- The double angle on the real level
--
-- 实数层倍角

-- The diagonal cosine of the doubled argument equals the sum of the squared
-- diagonal cosines with the squared diagonal sign flipped: the point-layer
-- identity is transported across the centre gap of the two products, and the
-- three pieces are folded by the three-piece budget.
--
-- 二倍自变量的对角余弦等于对角余弦平方与对角正弦平方之差：点层恒等式经两个
-- 乘积的中心差搬运，三份小量由三份预算折层。

cos-dia-double-c :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ)
  (cb : (m : ℕ) → ∣ centre (x +ℝ x) m ∣ ≤ 2ℚ)
  → cosDia (x +ℝ x) ≈ℝ ((cosDia x *ℝ cosDia x) -ℝ (sinDia x *ℝ sinDia x))
cos-dia-double-c x xb cb k = N , step
  where
  L : ℕ
  L = ε-level k

  Mb : ℚ
  Mb = bound (cosDia x)

  0≤Mb : 0ℚ ≤ Mb
  0≤Mb = 0≤bound (cosDia x)

  Ms : ℚ
  Ms = bound (sinDia x)

  0≤Ms : 0ℚ ≤ Ms
  0≤Ms = 0≤bound (sinDia x)

  magc : ∀ m → ∣ centre (cosDia x) m ∣ ≤ Mb
  magc m = centre-abs≤bound (cosDia x) m

  mags : ∀ m → ∣ centre (sinDia x) m ∣ ≤ Ms
  mags m = centre-abs≤bound (sinDia x) m

  w0 = cos-dia-double-pt-c x xb cb L
  w1 = centre-product-gap-mag (cosDia x) (cosDia x) Mb Mb 0≤Mb 0≤Mb magc magc L
  w2 = centre-product-gap-mag (sinDia x) (sinDia x) Ms Ms 0≤Ms 0≤Ms mags mags L

  N0 N1 N2 : ℕ
  N0 = proj₁ w0
  N1 = proj₁ w1
  N2 = proj₁ w2

  R : ℕ
  R = N1 ⊔ N2

  N : ℕ
  N = N0 ⊔ R

  N0≤ : N0 ≤ℕ N
  N0≤ = NP.m≤m⊔n N0 R

  R≤ : R ≤ℕ N
  R≤ = NP.m≤n⊔m N0 R

  N1≤R : N1 ≤ℕ R
  N1≤R = NP.m≤m⊔n N1 N2

  N2≤R : N2 ≤ℕ R
  N2≤R = NP.m≤n⊔m N1 N2

  N1≤ : N1 ≤ℕ N
  N1≤ = NP.≤-trans N1≤R R≤

  N2≤ : N2 ≤ℕ N
  N2≤ = NP.≤-trans N2≤R R≤

  A c s P1 P2 B C : ℕ → ℚ
  A n = centre (cosDia (x +ℝ x)) n
  c n = centre (cosDia x) n
  s n = centre (sinDia x) n
  P1 n = centre (cosDia x *ℝ cosDia x) n
  P2 n = centre (sinDia x *ℝ sinDia x) n
  B n = c n * c n - s n * s n
  C n = P1 n - P2 n

  g0 : ∀ n → N ≤ℕ n → ∣ A n - B n ∣ < ε L
  g0 n N≤n = proj₂ w0 n (NP.≤-trans N0≤ N≤n)

  g1 : ∀ n → N ≤ℕ n → ∣ P1 n - c n * c n ∣ < ε L
  g1 n N≤n = proj₂ w1 n (NP.≤-trans N1≤ N≤n)

  g2 : ∀ n → N ≤ℕ n → ∣ P2 n - s n * s n ∣ < ε L
  g2 n N≤n = proj₂ w2 n (NP.≤-trans N2≤ N≤n)

  swapc : ∀ n → ∣ c n * c n - P1 n ∣ ≡ ∣ P1 n - c n * c n ∣
  swapc n = abs-swap (c n * c n) (P1 n)

  swaps : ∀ n → ∣ s n * s n - P2 n ∣ ≡ ∣ P2 n - s n * s n ∣
  swaps n = abs-swap (s n * s n) (P2 n)

  inner : ∀ n → ∣ B n - C n ∣
      ≤ ∣ P1 n - c n * c n ∣ + ∣ P2 n - s n * s n ∣
  inner n =
    ≤-trans
      (diff-diff-le (c n * c n) (s n * s n) (P1 n) (P2 n))
      (+-mono-≤ (≤-reflexive (swapc n)) (≤-reflexive (swaps n)))

  bound3 : ∀ n → ∣ A n - C n ∣
      ≤ ∣ A n - B n ∣ + (∣ P1 n - c n * c n ∣ + ∣ P2 n - s n * s n ∣)
  bound3 n =
    ≤-trans (tri-diff (A n) (B n) (C n))
      (+-mono-≤ (≤-refl {∣ A n - B n ∣}) (inner n))

  subEq : ∀ n → centre ((cosDia x *ℝ cosDia x) -ℝ (sinDia x *ℝ sinDia x)) n ≡ C n
  subEq n = centre-sub (cosDia x *ℝ cosDia x) (sinDia x *ℝ sinDia x) n

  boundAll : ∀ n →
      ∣ A n
        - centre ((cosDia x *ℝ cosDia x) -ℝ (sinDia x *ℝ sinDia x)) n ∣
      ≤ ∣ A n - B n ∣ + (∣ P1 n - c n * c n ∣ + ∣ P2 n - s n * s n ∣)
  boundAll n =
    ≤-trans
      (≤-reflexive (cong (λ z → ∣ A n - z ∣) (subEq n)))
      (bound3 n)

  step : ∀ n → N ≤ℕ n
      → ∣ centre (cosDia (x +ℝ x)) n
          - centre ((cosDia x *ℝ cosDia x) -ℝ (sinDia x *ℝ sinDia x)) n ∣ < ε k
  step n N≤n =
    ≤-<-trans (boundAll n)
      (sum3-below (∣ A n - B n ∣) (∣ P1 n - c n * c n ∣) (∣ P2 n - s n * s n ∣)
        k (g0 n N≤n) (g1 n N≤n) (g2 n N≤n))

------------------------------------------------------------------------
-- The doubled arctangent of one
--
-- 二倍的一处反正切

-- The sampled centre at the doubled arctangent of one lies in the unit
-- interval: the endpoint window fails at this point, while the centre bound
-- holds at every level.
--
-- 二倍的一处反正切处的采样中心落在单位区间内：该点的端点窗口不成立，而中心界
-- 逐层成立。
cosSample-atan1≤one : (n : ℕ) → cosSample atan1 n ≤ 1ℚ
cosSample-atan1≤one n = centre-half-of-double-c atan1 abs-centre-double≤two n

-- The doubled sampled centre at the arctangent of one is bounded by two.
--
-- 一处反正切处加倍后的采样中心被二界住。
double-sum-atan1≤two : (n : ℕ)
  → ∣ centre atan1 (M (cosDiaSeq (atan1 +ℝ atan1)) n)
      + centre atan1 (M (cosDiaSeq (atan1 +ℝ atan1)) n) ∣ ≤ 2ℚ
double-sum-atan1≤two n =
  double-sum≤two-c atan1 abs-centre-double≤two n

------------------------------------------------------------------------
-- The double angle at twice atan one
--
-- 二倍一处反正切处的倍角

-- At twice atan one both windows are discharged: the single-point window by
-- three halves below two, and the doubled-point window by the centre bound of
-- the atan one sum. The identity therefore holds with no hypothesis left.
--
-- 在二倍一处反正切处两个窗口均已兑现：单点窗口靠二分之三在二之下，二倍点
-- 窗口靠反正切和一处的中心界。恒等式因此不带任何前提成立。
cos-dia-double-atan1 :
  cosDia (atan1 +ℝ atan1) ≈ℝ
    ((cosDia atan1 *ℝ cosDia atan1) -ℝ (sinDia atan1 *ℝ sinDia atan1))
cos-dia-double-atan1 = cos-dia-double-c atan1 atan1-mag≤two abs-centre-double≤two
