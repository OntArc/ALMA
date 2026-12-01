------------------------------------------------------------------------
-- The logarithm inverts the exponential
--
-- 对数反演指数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.LogExp where

open import Data.Empty using (⊥)
open import Data.Product using (Σ; _×_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _<_)
open import Data.Rational.Properties using (≤-refl; <⇒≤; <-cmp)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)
open import Relation.Nullary using (¬_)

open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ)
open import Real.Interval.DensityArch using (dense)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using
  (expℝ-ge-one; expℝ-mono; expℝ-pos)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg; expℝ-at-rat)
open import Real.Interval.Elementary.LogAdjunction using
  (expq-lt-of-rat-lt-log; rat-le-log-of-expq-lt)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym)
open import Real.Interval.Exp.Core using (expq)
open import Real.Interval.Exp.Full using
  (expq-total; expq-total-lt-one; expq-total-nonNeg; expq-total-strict-mono)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-antisym; ≤ℝ-<trans; <-≤ℝ-trans; <⇒≤ℝ; ≈⇒≤ℝ)
open import Real.Interval.Reasoning.Order using (beginℝ≤_; _≤ℝ⟨_⟩_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect)

------------------------------------------------------------------------
-- The two cuts at a point of the domain
--
-- 定义域一点处的两个割

-- `E` is the exponential at `x` and `L` its logarithm. Strictness on the
-- exponential side is supplied by the rational strict monotonicity of
-- `expq-total`, so the transfer from the rational form to the total form
-- stays at the level of `≤`.
--
-- E 是 x 处的指数，L 是它的对数。指数一侧的严格性由 expq-total 在有理层的
-- 严格单调性提供，于是从有理形式到全形式的搬运只停在 ≤ 层。

module _ (x : RealI) (0≤x : 0ℝ ≤ℝ x) where

  E : RealI
  E = expℝ x 0≤x

  0<E : 0ℝ <ℝ E
  0<E = expℝ-pos x 0≤x

  1≤E : 1ℝ ≤ℝ E
  1≤E = expℝ-ge-one x 0≤x

  L : RealI
  L = logℝ-total E 0<E

  ----------------------------------------------------------------------
  -- Rational points below the point
  --
  -- 该点之下的有理点

  -- A rational `r` strictly between the given point and `x` upgrades the
  -- non-strict comparisons into a strict one: `expq-total` is strictly
  -- monotone at the rational level, and `r` is already at most `x`.
  --
  -- 夹在该点与 x 之间的有理数 r 把非严格比较升级为严格：expq-total 在有理层
  -- 严格单调，而 r 本就在 x 之下。
  expq-total-below-E-of-pos : (q : ℚ) (0≤q : 0ℚ ≤ q) (q<x : embedℚ q <ℝ x)
                            → expq-total q <ℝ E
  expq-total-below-E-of-pos q 0≤q q<x =
    let
      win : Σ ℚ (λ r → (embedℚ q <ℝ embedℚ r) × (embedℚ r <ℝ x))
      win = dense q<x

      r : ℚ
      r = proj₁ win

      q<rEmb : embedℚ q <ℝ embedℚ r
      q<rEmb = proj₁ (proj₂ win)

      r<x : embedℚ r <ℝ x
      r<x = proj₂ (proj₂ win)

      q<r : q < r
      q<r = embedℚ-reflect q r q<rEmb

      0<r : 0ℚ < r
      0<r = embedℚ-reflect 0ℚ r (≤ℝ-<trans (embed-nonNeg q 0≤q) q<rEmb)

      0≤r : 0ℚ ≤ r
      0≤r = <⇒≤ 0<r

      step1 : expq-total q <ℝ expq-total r
      step1 = expq-total-strict-mono q r q<r

      step2 : expq-total r ≤ℝ expq r 0≤r
      step2 = ≈⇒≤ℝ (expq-total-nonNeg r 0≤r)

      step3 : expq r 0≤r ≤ℝ expℝ (embedℚ r) (embed-nonNeg r 0≤r)
      step3 = ≈⇒≤ℝ (≈ℝ-sym (expℝ-at-rat r 0≤r))

      step4 : expℝ (embedℚ r) (embed-nonNeg r 0≤r) ≤ℝ E
      step4 = expℝ-mono (embedℚ r) x (embed-nonNeg r 0≤r) 0≤x (<⇒≤ℝ r<x)
    in
      <-≤ℝ-trans step1 (beginℝ≤
        expq-total r                             ≤ℝ⟨ step2 ⟩
        expq r 0≤r                               ≤ℝ⟨ step3 ⟩
        expℝ (embedℚ r) (embed-nonNeg r 0≤r)     ≤ℝ⟨ step4 ⟩
        E                                        ≤ℝ∎)

  -- Below the origin the exponential stays at most one while `E` is above
  -- one, so no reference to `x` is needed.
  --
  -- 原点之下指数不超过一，而 E 在一之上，故不必再借助 x。
  expq-below-E-of-neg : (q : ℚ) (q<0 : q < 0ℚ) → expq-total q <ℝ E
  expq-below-E-of-neg q q<0 = <-≤ℝ-trans (expq-total-lt-one q q<0) 1≤E

  ----------------------------------------------------------------------
  -- The point is at most the logarithm
  --
  -- 该点不超过对数

  -- The logarithm is the least upper bound of the rational points whose
  -- exponential stays below `E`, so a rational point squeezed between `L`
  -- and `x` must have its exponential at most `E`. That fails in all three
  -- cases of the trichotomy, so the squeeze itself is impossible.
  --
  -- 对数是"指数低于 E"的有理点集的最小上界，故夹在 L 与 x 之间的有理点，
  -- 其指数必不超过 E。三分法的三种情形都通不过，夹逼本身遂不可能。
  x-le-log-tri : (q : ℚ) (L<q : L <ℝ embedℚ q) (q<x : embedℚ q <ℝ x)
               → Tri (0ℚ < q) (0ℚ ≡ q) (q < 0ℚ) → ⊥
  x-le-log-tri q L<q q<x (tri< 0<q _ _) =
    let
      below : expq-total q <ℝ E
      below = expq-total-below-E-of-pos q (<⇒≤ 0<q) q<x

      le : embedℚ q ≤ℝ L
      le = rat-le-log-of-expq-lt E 0<E q below
    in
      le L<q
  x-le-log-tri q L<q q<x (tri≈ _ eq _) =
    let
      below : expq-total q <ℝ E
      below = subst (λ z → expq-total z <ℝ E) eq
                (expq-total-below-E-of-pos 0ℚ (≤-refl {0ℚ})
                   (subst (λ z → embedℚ z <ℝ x) (sym eq) q<x))

      le : embedℚ q ≤ℝ L
      le = rat-le-log-of-expq-lt E 0<E q below
    in
      le L<q
  x-le-log-tri q L<q q<x (tri> _ _ q<0) =
    let
      below : expq-total q <ℝ E
      below = expq-below-E-of-neg q q<0

      le : embedℚ q ≤ℝ L
      le = rat-le-log-of-expq-lt E 0<E q below
    in
      le L<q

  x-le-log : x ≤ℝ L
  x-le-log L<x =
    let
      win : Σ ℚ (λ q → (L <ℝ embedℚ q) × (embedℚ q <ℝ x))
      win = dense {x = L} {y = x} L<x

      q : ℚ
      q = proj₁ win

      L<q : L <ℝ embedℚ q
      L<q = proj₁ (proj₂ win)

      q<x : embedℚ q <ℝ x
      q<x = proj₂ (proj₂ win)
    in
      x-le-log-tri q L<q q<x (<-cmp 0ℚ q)

  ----------------------------------------------------------------------
  -- The logarithm is at most the point
  --
  -- 对数不超过该点

  -- A rational `s` strictly between `x` and the given point lifts `E` up
  -- to the total form at `s`; strict monotonicity of that form carries it
  -- to the given point.
  --
  -- 夹在 x 与该点之间的有理数 s 把 E 抬到 s 处的全定义形式；该形式的严格单调
  -- 再把它带到该点。
  expq-total-above-E : (q : ℚ) (x<q : x <ℝ embedℚ q) → E <ℝ expq-total q
  expq-total-above-E q x<q =
    let
      win : Σ ℚ (λ s → (x <ℝ embedℚ s) × (embedℚ s <ℝ embedℚ q))
      win = dense x<q

      s : ℚ
      s = proj₁ win

      x<s : x <ℝ embedℚ s
      x<s = proj₁ (proj₂ win)

      s<qEmb : embedℚ s <ℝ embedℚ q
      s<qEmb = proj₂ (proj₂ win)

      s<q : s < q
      s<q = embedℚ-reflect s q s<qEmb

      0<s : 0ℚ < s
      0<s = embedℚ-reflect 0ℚ s (≤ℝ-<trans 0≤x x<s)

      0≤s : 0ℚ ≤ s
      0≤s = <⇒≤ 0<s

      step1 : E ≤ℝ expℝ (embedℚ s) (embed-nonNeg s 0≤s)
      step1 = expℝ-mono x (embedℚ s) 0≤x (embed-nonNeg s 0≤s) (<⇒≤ℝ x<s)

      step2 : expℝ (embedℚ s) (embed-nonNeg s 0≤s) ≤ℝ expq s 0≤s
      step2 = ≈⇒≤ℝ (expℝ-at-rat s 0≤s)

      step3 : expq s 0≤s ≤ℝ expq-total s
      step3 = ≈⇒≤ℝ (≈ℝ-sym (expq-total-nonNeg s 0≤s))

      step4 : expq-total s <ℝ expq-total q
      step4 = expq-total-strict-mono s q s<q
    in
      ≤ℝ-<trans (beginℝ≤
        E                                        ≤ℝ⟨ step1 ⟩
        expℝ (embedℚ s) (embed-nonNeg s 0≤s)     ≤ℝ⟨ step2 ⟩
        expq s 0≤s                               ≤ℝ⟨ step3 ⟩
        expq-total s                             ≤ℝ∎) step4

  -- A rational point squeezed between `x` and `L` is below `E` on the
  -- exponential side and above it by monotonicity. As `≤` is the negation
  -- of the opposite strict order, the two comparisons are already
  -- contradictory.
  --
  -- 夹在 x 与 L 之间的有理点，在指数一侧低于 E、又由单调性高于 E。由于 ≤ 就是
  -- 反向严格序的否定，这两个比较本身已经互相矛盾。
  log-le-x : ¬ (x <ℝ L)
  log-le-x x<L =
    let
      win : Σ ℚ (λ q → (x <ℝ embedℚ q) × (embedℚ q <ℝ L))
      win = dense {x = x} {y = L} x<L

      q : ℚ
      q = proj₁ win

      x<q : x <ℝ embedℚ q
      x<q = proj₁ (proj₂ win)

      q<L : embedℚ q <ℝ L
      q<L = proj₂ (proj₂ win)

      below : expq-total q <ℝ E
      below = expq-lt-of-rat-lt-log E 0<E q q<L

      above : E <ℝ expq-total q
      above = expq-total-above-E q x<q

      le : expq-total q ≤ℝ E
      le = <⇒≤ℝ below
    in
      le above

  ----------------------------------------------------------------------
  -- The round trip
  --
  -- 往返

  log-exp-roundtrip : L ≈ℝ x
  log-exp-roundtrip = ≈ℝ-sym (≤ℝ-antisym x-le-log log-le-x)
