------------------------------------------------------------------------
-- A lower bound for the wide sine and its positivity
--
-- 宽域正弦的下界与其正性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinWideLower where

open import Data.Nat using (ℕ; zero; suc; s≤s; z≤n; _∸_) renaming (_≤_ to _≤ℕ_)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _-_; _*_; _+_)
open import Data.Rational.Base using (_÷_; positive) renaming (-_ to neg)
open import Data.Rational.Properties as RP using
  (≤-refl; ≤-trans; ≤-reflexive; ≤-total; <⇒≤; ≤-<-trans; <-≤-trans
  ; +-mono-≤; *-identityʳ; neg-antimono-≤; pos*pos⇒pos; positive⁻¹)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0<1)
open import Real using (2ℚ; embed)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Atan.Core using (altSum; altSum-bounds)
open import Real.Interval.Exp.Core using
  (div-suc-nonNeg; sucNonZero; term; term-suc; term-nonNeg)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.Order using (<-irrefl; _<ℝ_)
open import Real.Interval.Rational using (suc∸1)
open import Real.Interval.Reasoning using
  (begin≤_; _≤⟨_⟩_; _≈⟨_⟩_; _≤∎)
open import Real.Interval.Trig.Term using
  (term-one≡q; term-dec-of; cosStep-third; cosStep-two-third-nonNeg
  ; cosStep-ratio-three)
open import Real.Interval.Trig.Step using (mul-subˡ)
open import Real.Interval.Trig.Order using
  (cosW-mod; sinq; sinq-pos; third-pos; altSum-shift-one; value-lower-pos)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.Interval.Trig.SinWide using
  (sinOdd; sinTail-dec; sinTail-nonNeg-coeff; sinPairW; sinqW; sinqW≈sinq)
open import Real.Interval.Trig.TanWide using (sinqW-irr)

------------------------------------------------------------------------
-- The tail of the sine series
--
-- 正弦级数的尾部

-- The shifted sine coefficients are non-negative and bounded by their
-- head, which is the two-sided tail estimate used below.
--
-- 平移后的正弦系数非负，且被其首项所界；这正是下文所用的双边尾部估计。
sin-tail-bounds : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
                → (0ℚ ≤ altSum (λ j → sinOdd q (suc j)) m)
                  × (altSum (λ j → sinOdd q (suc j)) m ≤ sinOdd q 1)
sin-tail-bounds q 0≤q q≤2 m =
  altSum-bounds (λ j → sinOdd q (suc j))
    (λ j → sinTail-dec q 0≤q q≤2 j)
    (λ j → sinTail-nonNeg-coeff q 0≤q j) m

-- The leading term of the floor is the base, and the floor sits one
-- addition step above the shifted tail.
--
-- 地板的首项即底数，且地板比平移尾部高出一个加法步。
sin-tail-shift : (q : ℚ) (m : ℕ)
               → sinOdd q 0 - altSum (λ j → sinOdd q (suc j)) m
                 ≡ altSum (sinOdd q) (suc m)
sin-tail-shift q m = sym (altSum-shift-one (sinOdd q) m)

-- Every partial sum from the first index on stays above the leading term
-- minus the second, the index shift being carried by the addition
-- equation rather than by rewriting inside the sum.
--
-- 自首下标起，每个部分和都不低于首项减次项；下标平移用加法等式承担，
-- 不在部分和内部改写。
sin-series-lower : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
                 → sinOdd q 0 - sinOdd q 1 ≤ altSum (sinOdd q) (suc m)
sin-series-lower q 0≤q q≤2 m = begin≤
  sinOdd q 0 - sinOdd q 1
    ≤⟨ +-mono-≤ {sinOdd q 0} {sinOdd q 0}
        {neg (sinOdd q 1)} {neg (altSum (λ j → sinOdd q (suc j)) m)}
        (≤-refl {sinOdd q 0})
        (neg-antimono-≤ (proj₂ (sin-tail-bounds q 0≤q q≤2 m))) ⟩
  sinOdd q 0 - altSum (λ j → sinOdd q (suc j)) m
    ≈⟨ sin-tail-shift q m ⟩
  altSum (sinOdd q) (suc m)
  ≤∎

-- The same floor holds at every index of at least one term, the index
-- being read back from its predecessor through the arithmetic equation.
--
-- 至少一项之后，同一地板在任一下标处成立；下标经算术等式由前驱读回。
sin-bound-lower : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
                → (m : ℕ) → 1 ≤ℕ m
                → sinOdd q 0 - sinOdd q 1 ≤ altSum (sinOdd q) m
sin-bound-lower q 0≤q q≤2 m m≥1 = begin≤
  sinOdd q 0 - sinOdd q 1
    ≤⟨ sin-series-lower q 0≤q q≤2 (m ∸ 1) ⟩
  altSum (sinOdd q) (suc (m ∸ 1))
    ≈⟨ cong (altSum (sinOdd q)) (suc∸1 m≥1) ⟩
  altSum (sinOdd q) m
  ≤∎

------------------------------------------------------------------------
-- The second coefficient is strictly below the first
--
-- 次项严格低于首项

-- One minus twice a third is itself a third, an identity that closes by
-- the normalization of the embedded fraction.
--
-- 一减三分之二恰等于三分之一；该恒等式经嵌入分数的规范化直接闭合。
one-less-two-thirds : 1ℚ - 2ℚ * cosStep-third ≡ cosStep-third
one-less-two-thirds = refl

-- The second sine coefficient is bounded by two thirds of the base, the
-- third term being the second times a quotient of at most two thirds.
--
-- 正弦次项被底数三分之二所界：第三项即次项乘一个不大于三分之二的商。
sinOdd-one≤two-thirds : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
                     → sinOdd q 1 ≤ q * (2ℚ * cosStep-third)
sinOdd-one≤two-thirds q 0≤q q≤2 = begin≤
  sinOdd q 1
    ≈⟨ term-suc q 2 ⟩
  term q 2 * _÷_ q (embed 3) {{sucNonZero 2}}
    ≤⟨ *-mono-≤-nonNeg
        {a = term q 2} {a' = term q 2}
        {b = _÷_ q (embed 3) {{sucNonZero 2}}}
        {b' = 2ℚ * cosStep-third}
        (term-nonNeg q 0≤q 2) (≤-refl)
        (div-suc-nonNeg q 0≤q 2)
        (cosStep-ratio-three q 0≤q q≤2 0) ⟩
  term q 2 * (2ℚ * cosStep-third)
    ≤⟨ *-mono-≤-nonNeg
        {a = term q 2} {a' = q}
        {b = 2ℚ * cosStep-third} {b' = 2ℚ * cosStep-third}
        (term-nonNeg q 0≤q 2)
        (≤-trans (term-dec-of q 0≤q 1 q≤2) (≤-reflexive (term-one≡q q)))
        cosStep-two-third-nonNeg (≤-refl) ⟩
  q * (2ℚ * cosStep-third)
  ≤∎

-- The leading sine coefficient equals the base.
--
-- 正弦首项等于底数本身。
sinOdd-head : (q : ℚ) → sinOdd q 0 ≡ q
sinOdd-head q = term-one≡q q

-- The leading term of the floor is the base.
--
-- 地板的首项读作底数本身。
sinOdd-gap-head : (q : ℚ) → sinOdd q 0 - sinOdd q 1 ≡ q - sinOdd q 1
sinOdd-gap-head q = cong (λ z → z - sinOdd q 1) (sinOdd-head q)

-- Subtracting twice a third of the base drops it to a third of the base.
--
-- 从底数中减去其三分之二，恰余三分之一。
q-third-eq : (q : ℚ) → q * cosStep-third ≡ q - q * (2ℚ * cosStep-third)
q-third-eq q = begin
  q * cosStep-third
    ≡⟨ cong (λ z → q * z) (sym one-less-two-thirds) ⟩
  q * (1ℚ - 2ℚ * cosStep-third)
    ≡⟨ mul-subˡ q 1ℚ (2ℚ * cosStep-third) ⟩
  q * 1ℚ - q * (2ℚ * cosStep-third)
    ≡⟨ cong (λ z → z - q * (2ℚ * cosStep-third)) (*-identityʳ q) ⟩
  q - q * (2ℚ * cosStep-third)
  ∎

-- The floor drops by at most two thirds of the base once the second
-- coefficient is that small.
--
-- 次项如此之小时，地板至多下降底数的三分之二。
sinOdd-gap-bound : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
                 → q - q * (2ℚ * cosStep-third) ≤ q - sinOdd q 1
sinOdd-gap-bound q 0≤q q≤2 =
  +-mono-≤ {q} {q} {neg (q * (2ℚ * cosStep-third))} {neg (sinOdd q 1)}
    (≤-refl {q})
    (neg-antimono-≤ (sinOdd-one≤two-thirds q 0≤q q≤2))

-- The floor keeps at least a third of the base.
--
-- 地板至少保留底数的三分之一。
q-third≤floor : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
              → q * cosStep-third ≤ sinOdd q 0 - sinOdd q 1
q-third≤floor q 0≤q q≤2 = begin≤
  q * cosStep-third
    ≈⟨ q-third-eq q ⟩
  q - q * (2ℚ * cosStep-third)
    ≤⟨ sinOdd-gap-bound q 0≤q q≤2 ⟩
  q - sinOdd q 1
    ≈⟨ sym (sinOdd-gap-head q) ⟩
  sinOdd q 0 - sinOdd q 1
  ≤∎

-- A third of a positive base is positive.
--
-- 正底数的三分之一为正。
q-third-pos : (q : ℚ) (0<q : 0ℚ < q) → 0ℚ < q * cosStep-third
q-third-pos q 0<q =
  positive⁻¹ (q * cosStep-third)
    {{pos*pos⇒pos q ⦃ positive 0<q ⦄ cosStep-third ⦃ positive third-pos ⦄}}

-- A positive base of at most two has the second sine coefficient strictly
-- below the first: the floor keeps at least a third of the base, and a
-- third of a positive base is positive.
--
-- 底数为正且不超过二时，正弦次项严格低于首项：地板至少保留底数的三分
-- 之一，而正底数的三分之一为正。
sinOdd-one<q : (q : ℚ) (0<q : 0ℚ < q) (q≤2 : q ≤ 2ℚ)
             → 0ℚ < sinOdd q 0 - sinOdd q 1
sinOdd-one<q q 0<q q≤2 =
  <-≤-trans (q-third-pos q 0<q) (q-third≤floor q (<⇒≤ 0<q) q≤2)

------------------------------------------------------------------------
-- Positivity of the wide sine
--
-- 宽域正弦的正性

-- A base above one is certainly positive.
--
-- 大于一的底数当然为正。
one<q : (q : ℚ) (1≤q : 1ℚ ≤ q) → 0ℚ < q
one<q q 1≤q = <-≤-trans 0<1 1≤q

-- A base between one and two has positive wide sine, the floor being the
-- first coefficient minus the second.
--
-- 底数在一与二之间时宽域正弦为正，其地板即首项减次项。
sinqW-pos-above-one : (q : ℚ) (1≤q : 1ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
                    → 0ℝ <ℝ sinqW q (<⇒≤ (one<q q 1≤q)) q≤2
sinqW-pos-above-one q 1≤q q≤2 =
  value-lower-pos (sinOdd q) (λ k → suc (cosW-mod k))
    (sinPairW q (<⇒≤ (one<q q 1≤q)) q≤2)
    (λ k → s≤s z≤n)
    (sinOdd q 0 - sinOdd q 1)
    (sinOdd-one<q q (one<q q 1≤q) q≤2)
    (sin-bound-lower q (<⇒≤ (one<q q 1≤q)) q≤2)

-- A positive base of at most one has positive wide sine, the unit
-- interval sine being carried over.
--
-- 正且不超过一的底数其宽域正弦为正，单位区间正弦搬入即可。
sinqW-pos-below-one : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
                    → 0ℝ <ℝ sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
sinqW-pos-below-one q 0<q q≤1 =
  ≈-<-respʳ
    (≈ℝ-sym (sinqW≈sinq q 0<q q≤1))
    (sinq-pos q 0<q q≤1)

-- The two branches of positivity, split at one.
--
-- 正性的两支，按底数与一的大小分开。
sinqW-pos-split : (q : ℚ) (0<q : 0ℚ < q) (q≤2 : q ≤ 2ℚ)
                → 1ℚ ≤ q ⊎ q ≤ 1ℚ
                → 0ℝ <ℝ sinqW q (<⇒≤ 0<q) q≤2
sinqW-pos-split q 0<q q≤2 (inj₁ 1≤q) =
  ≈-<-respʳ
    (sinqW-irr q (<⇒≤ (one<q q 1≤q)) (<⇒≤ 0<q) q≤2 q≤2)
    (sinqW-pos-above-one q 1≤q q≤2)
sinqW-pos-split q 0<q q≤2 (inj₂ q≤1) =
  ≈-<-respʳ {x = 0ℝ}
    {y = sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1)}
    {z = sinqW q (<⇒≤ 0<q) q≤2}
    (sinqW-irr q (<⇒≤ 0<q) (<⇒≤ 0<q) (unit≤2 q q≤1) q≤2)
    (sinqW-pos-below-one q 0<q q≤1)

-- A positive base of at most two has positive wide sine: below one the
-- unit-interval sine is transferred in, above one the floor applies.
--
-- 正且不超过二的底数其宽域正弦为正：不超过一时搬入单位区间正弦，
-- 超过一时用上条地板。
sinqW-pos : (q : ℚ) (0<q : 0ℚ < q) (q≤2 : q ≤ 2ℚ)
          → 0ℝ <ℝ sinqW q (<⇒≤ 0<q) q≤2
sinqW-pos q 0<q q≤2 = sinqW-pos-split q 0<q q≤2 (≤-total 1ℚ q)

-- A positive wide sine is nonzero.
--
-- 正的宽域正弦非零。
sinqW-nonzero : (q : ℚ) (0<q : 0ℚ < q) (q≤2 : q ≤ 2ℚ)
              → ¬ (sinqW q (<⇒≤ 0<q) q≤2 ≈ℝ 0ℝ)
sinqW-nonzero q 0<q q≤2 t≈0 =
  <-irrefl 0ℝ (≈-<-respʳ t≈0 (sinqW-pos q 0<q q≤2))
