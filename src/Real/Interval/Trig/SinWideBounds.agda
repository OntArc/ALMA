------------------------------------------------------------------------
-- Bounds for the wide sine: coarse, linear, and unit
--
-- 宽正弦的界：粗界、线性界与单位界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinWideBounds where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (suc; s≤s; zero; z≤n; ℕ)
  renaming (_≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (proj₂)
open import Data.Rational using (0ℚ; 1ℚ; _*_; _-_; _<_; _≤_; ℚ)
open import Data.Rational.Base using (_÷_)
open import Data.Rational.Properties using
  (*-identityʳ; <-cmp; <-≤-trans; <⇒≤; positive⁻¹; +-mono-≤; neg-antimono-≤
  ; ≤-refl; ≤-reflexive; ≤-trans; ≤⇒≯)
open import Relation.Binary using (Tri; tri<; tri>; tri≈)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; module ≡-Reasoning; sym)
open ≡-Reasoning

open import Real using (2ℚ; CauchySeq; embed; embed-mono-≤; half)
open import Real.CauchyToInterval using (M; μK0≤M) renaming (a to sample)
open import Real.Interval using (embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ)
open import Real.Interval.Atan.Core using (altSum; altSum-bounds; altSum-cong)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ; embedℚ-cong)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.Core using
  (div-suc-nonNeg; term; term-nonNeg; term-suc)
open import Real.Interval.Exp.UpperBound using (term-two-eq)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; ≈ℝ-of-eq)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-identityˡ)
open import Real.Interval.Mul.Order using
  (*ℝ-nonNeg; *ℝ-≤-mono; pos*pos; ≤-resp-≈ʳ; ≤-resp-≈ˡ)
open import Real.Interval.Node using (centre-0ℝ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (<⇒≤ℝ; ≈⇒≤ℝ; ≤ℝ-<trans; ≤ℝ-resp-≈)
open import Real.Interval.Reasoning using (_≈⟨_⟩_; _≤∎; _≤⟨_⟩_; begin≤_)
open import Real.Interval.Trig.AltLower using (altSum-lower-pos)
open import Real.Interval.Trig.ConvTail using (sinq-le-embed)
open import Real.Interval.Trig.CosCompare using (altSum-zero)
open import Real.Interval.Trig.CosWideOne using (cauchy-ge-embed)
open import Real.Interval.Trig.Order using (cosW-mod; sinq)
open import Real.Interval.Trig.Series using (altSeq)
open import Real.Interval.Trig.SinMonoReal using (sinq-mono)
open import Real.Interval.Trig.SinPoint using
  (centre-sinqW; sinAbs-zero; sinqW-idx)
open import Real.Interval.Trig.SinWide using
  (sinOdd; sinOdd-nonNeg; sinOdd≡sinAbs; sinPairW; sinTail-dec; sinqW; sinqW≈sinq)
open import Real.Interval.Trig.SinWideLower using (sinqW-pos)
open import Real.Interval.Trig.SinWideNonNeg using (sinqW-nonNeg-wide)
open import Real.Interval.Trig.TanWide using (sinqW-irr)
open import Real.Interval.Trig.Term using (quot-le-suc; sinAbs; term-one≡q)
open import Real.Interval.Trig.Upper using (limit≤bound; sinq≤1)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.IntervalEquiv using (centre)

------------------------------------------------------------------------
-- Case analysis and monotonicity
--
-- 分支分析与单调性

-- The closed and positive reads of the wide sine agree.
--
-- 宽正弦的闭端点读法与正端点读法一致。
sinqW≈sinq-closed : (q : ℚ) (0≤q : 0ℚ ≤ q) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → sinqW q 0≤q (unit≤2 q q≤1) ≈ℝ sinq q 0<q q≤1
sinqW≈sinq-closed q 0≤q 0<q q≤1 =
  ≈ℝ-trans
    {x = sinqW q 0≤q (unit≤2 q q≤1)}
    {y = sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1)}
    {z = sinq q 0<q q≤1}
    (≈ℝ-sym
      (sinqW-irr q (<⇒≤ 0<q) 0≤q
        (unit≤2 q q≤1) (unit≤2 q q≤1)))
    (sinqW≈sinq q 0<q q≤1)

-- The wide sine vanishes at the left endpoint, whatever equality proof is used.
--
-- 宽正弦在左端点取零，与所用的等式见证无关。
sinqW-zero-eq : (q : ℚ) (e : 0ℚ ≡ q) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → sinqW q 0≤q q≤2 ≈ℝ 0ℝ
sinqW-zero-eq q e 0≤q q≤2 =
  ≈ℝ-of-eq (sinqW q 0≤q q≤2) 0ℝ λ n →
    begin
      centre (sinqW q 0≤q q≤2) n
        ≡⟨ centre-sinqW q 0≤q q≤2 n ⟩
      altSum (sinOdd q) (sinqW-idx q 0≤q q≤2 n)
        ≡⟨ altSum-cong (sinOdd q) (λ _ → 0ℚ)
             (λ j → begin
                sinOdd q j
                  ≡⟨ sinOdd≡sinAbs q j ⟩
                sinAbs q j
                  ≡⟨ cong (λ z → sinAbs z j) (sym e) ⟩
                sinAbs 0ℚ j
                  ≡⟨ sinAbs-zero j ⟩
                0ℚ
              ∎) (sinqW-idx q 0≤q q≤2 n) ⟩
      altSum (λ _ → 0ℚ) (sinqW-idx q 0≤q q≤2 n)
        ≡⟨ altSum-zero (sinqW-idx q 0≤q q≤2 n) ⟩
      0ℚ
        ≡⟨ sym (centre-0ℝ n) ⟩
      centre 0ℝ n
    ∎

-- The case split at the left endpoint preserves the order.
--
-- 左端点的分支保持序关系。
sinqW-mono-case : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
  (r≤1 : r ≤ 1ℚ)
  → Tri (0ℚ < q) (0ℚ ≡ q) (q < 0ℚ)
  → sinqW q 0≤q (unit≤2 q (≤-trans q≤r r≤1))
    ≤ℝ sinqW r (≤-trans 0≤q q≤r) (unit≤2 r r≤1)
sinqW-mono-case q r 0≤q q≤r r≤1 (tri< 0<q _ _) =
  ≤ℝ-resp-≈
    {x = sinq q 0<q (≤-trans q≤r r≤1)}
    {x' = sinqW q 0≤q (unit≤2 q (≤-trans q≤r r≤1))}
    {y = sinq r (<-≤-trans 0<q q≤r) r≤1}
    {y' = sinqW r (≤-trans 0≤q q≤r) (unit≤2 r r≤1)}
    (≈ℝ-sym (sinqW≈sinq-closed q 0≤q 0<q (≤-trans q≤r r≤1)))
    (≈ℝ-sym (sinqW≈sinq-closed r (≤-trans 0≤q q≤r) (<-≤-trans 0<q q≤r) r≤1))
    (sinq-mono q r 0<q q≤r r≤1)
sinqW-mono-case q r 0≤q q≤r r≤1 (tri≈ _ e _) =
  ≤ℝ-resp-≈
    {x = 0ℝ}
    {x' = sinqW q 0≤q (unit≤2 q (≤-trans q≤r r≤1))}
    {y = sinqW r (≤-trans 0≤q q≤r) (unit≤2 r r≤1)}
    {y' = sinqW r (≤-trans 0≤q q≤r) (unit≤2 r r≤1)}
    (≈ℝ-sym (sinqW-zero-eq q e 0≤q (unit≤2 q (≤-trans q≤r r≤1))))
    ≈ℝ-refl
    (sinqW-nonNeg-wide r (≤-trans 0≤q q≤r) (unit≤2 r r≤1))
sinqW-mono-case q r 0≤q q≤r r≤1 (tri> _ _ q<0) =
  ⊥-elim (≤⇒≯ 0≤q q<0)

-- The wide sine is monotone on the unit interval.
--
-- 宽正弦在单位区间上单调。
sinqW-mono≤-closed : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
  (r≤1 : r ≤ 1ℚ)
  → sinqW q 0≤q (unit≤2 q (≤-trans q≤r r≤1))
    ≤ℝ sinqW r (≤-trans 0≤q q≤r) (unit≤2 r r≤1)
sinqW-mono≤-closed q r 0≤q q≤r r≤1 =
  sinqW-mono-case q r 0≤q q≤r r≤1 (<-cmp 0ℚ q)

------------------------------------------------------------------------
-- Coefficients decrease from the leading term
--
-- 系数自首项起递减

-- The third sine coefficient is below the first one because both step
-- quotients are at most one on the interval up to two.
--
-- 第三个正弦系数不超过第一个，因为两个步进商在二以内都不超过一。
sinOdd-first-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → sinOdd q 1 ≤ sinOdd q 0
sinOdd-first-dec q 0≤q q≤2 =
  begin≤ (sinOdd q 1)
    ≈⟨ sym (term-suc q 2) ⟩
  term q 2 * (q ÷ embed 3)
    ≤⟨ *-mono-≤-nonNeg (term-nonNeg q 0≤q 2) (≤-refl)
         (div-suc-nonNeg q 0≤q 2)
         (quot-le-suc q 0≤q 2
           (≤-trans q≤2
             (embed-mono-≤ {m = 2} {n = 3} (s≤s (s≤s (z≤n {suc zero})))))) ⟩
  term q 2 * 1ℚ
    ≈⟨ *-identityʳ (term q 2) ⟩
  term q 2
    ≈⟨ sym (term-suc q 1) ⟩
  term q 1 * (q ÷ embed 2)
    ≤⟨ *-mono-≤-nonNeg (term-nonNeg q 0≤q 1) (≤-refl)
         (div-suc-nonNeg q 0≤q 1)
         (quot-le-suc q 0≤q 1 q≤2) ⟩
  term q 1 * 1ℚ
    ≈⟨ *-identityʳ (term q 1) ⟩
  term q 1
  ≤∎

-- Every sine coefficient is below its predecessor.
--
-- 每个正弦系数都不超过其前项。
sinOdd-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → (n : ℕ) → sinOdd q (suc n) ≤ sinOdd q n
sinOdd-dec q 0≤q q≤2 zero = sinOdd-first-dec q 0≤q q≤2
sinOdd-dec q 0≤q q≤2 (suc j) = sinTail-dec q 0≤q q≤2 j

------------------------------------------------------------------------
-- The partial sums stay below two
--
-- 部分和不超过二

-- Each partial sum is at most the leading term, which is at most two.
--
-- 每个部分和不超过首项，而首项不超过二。
sinOdd-partial≤2 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  → altSum (sinOdd q) n ≤ 2ℚ
sinOdd-partial≤2 q 0≤q q≤2 n =
  begin≤ (altSum (sinOdd q) n)
    ≤⟨ proj₂ (altSum-bounds (sinOdd q) (sinOdd-dec q 0≤q q≤2)
         (sinOdd-nonNeg q 0≤q) n) ⟩
  sinOdd q 0
    ≈⟨ term-one≡q q ⟩
  q
    ≤⟨ q≤2 ⟩
  2ℚ
  ≤∎

------------------------------------------------------------------------
-- The wide sine is bounded by two
--
-- 宽正弦以二为界

-- On the interval up to two the wide sine is at most two.
--
-- 在二以内，宽正弦不超过二。
sinqW≤2 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → sinqW q 0≤q q≤2 ≤ℝ embedℚ 2ℚ
sinqW≤2 q 0≤q q≤2 =
  let seq = altSeq (sinOdd q) (λ k → suc (cosW-mod k)) (sinPairW q 0≤q q≤2)
  in limit≤bound seq 2ℚ
       (λ n → sinOdd-partial≤2 q 0≤q q≤2 (M seq n))

------------------------------------------------------------------------
-- Unit sine and the linear bound
--
-- 单位正弦与线性界

-- The case split at zero preserves the linear upper bound.
--
-- 零点的分支保持线性上界。
sinqW≤q-case : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → Tri (0ℚ < q) (0ℚ ≡ q) (q < 0ℚ)
  → sinqW q 0≤q (unit≤2 q q≤1) ≤ℝ embedℚ q
sinqW≤q-case q 0≤q q≤1 (tri< 0<q _ _) =
  ≤ℝ-resp-≈
    {x = sinq q 0<q q≤1}
    {x' = sinqW q 0≤q (unit≤2 q q≤1)}
    {y = embedℚ q}
    {y' = embedℚ q}
    (≈ℝ-sym (sinqW≈sinq-closed q 0≤q 0<q q≤1))
    ≈ℝ-refl
    (sinq-le-embed q 0<q q≤1)
sinqW≤q-case q 0≤q q≤1 (tri≈ _ e _) =
  ≤ℝ-resp-≈
    {x = 0ℝ}
    {x' = sinqW q 0≤q (unit≤2 q q≤1)}
    {y = embedℚ q}
    {y' = embedℚ q}
    (≈ℝ-sym (sinqW-zero-eq q e 0≤q (unit≤2 q q≤1)))
    ≈ℝ-refl
    (≈⇒≤ℝ (embedℚ-cong e))
sinqW≤q-case q 0≤q q≤1 (tri> _ _ q<0) =
  ⊥-elim (≤⇒≯ 0≤q q<0)

-- The wide sine is at most its base on the closed unit interval.
--
-- 宽正弦在闭单位区间上不超过其底数。
sinqW≤q-closed : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → sinqW q 0≤q (unit≤2 q q≤1) ≤ℝ embedℚ q
sinqW≤q-closed q 0≤q q≤1 =
  sinqW≤q-case q 0≤q q≤1 (<-cmp 0ℚ q)

------------------------------------------------------------------------
-- Upper bound at the unit window
--
-- 单位窗口上的上界

-- The wide sine is at most one on the unit interval.
--
-- 宽正弦在单位区间上不超过一。
sinqW≤1 : (q : ℚ) (0≤q : 0ℚ ≤ q) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → sinqW q 0≤q (unit≤2 q q≤1) ≤ℝ 1ℝ
sinqW≤1 q 0≤q 0<q q≤1 =
  ≤ℝ-resp-≈
    {x = sinq q 0<q q≤1}
    {x' = sinqW q 0≤q (unit≤2 q q≤1)}
    {y = 1ℝ}
    {y' = 1ℝ}
    (≈ℝ-sym (sinqW≈sinq-closed q 0≤q 0<q q≤1))
    ≈ℝ-refl
    (sinq≤1 q 0<q q≤1)

------------------------------------------------------------------------
-- Case analysis and closed upper bound
--
-- 分支分析与闭端点上界

-- The three-way split at the left endpoint preserves the upper bound.
--
-- 左端点的三分支保持上界。
sinqW≤1-case : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → Tri (0ℚ < q) (0ℚ ≡ q) (q < 0ℚ)
  → sinqW q 0≤q (unit≤2 q q≤1) ≤ℝ 1ℝ
sinqW≤1-case q 0≤q q≤1 (tri< 0<q _ _) =
  sinqW≤1 q 0≤q 0<q q≤1
sinqW≤1-case q 0≤q q≤1 (tri≈ _ e _) =
  ≤ℝ-resp-≈
    {x = 0ℝ}
    {x' = sinqW q 0≤q (unit≤2 q q≤1)}
    {y = 1ℝ}
    {y' = 1ℝ}
    (≈ℝ-sym (sinqW-zero-eq q e 0≤q (unit≤2 q q≤1)))
    ≈ℝ-refl
    (<⇒≤ℝ 0ℝ<ℝ1ℝ)
sinqW≤1-case q 0≤q q≤1 (tri> _ _ q<0) =
  ⊥-elim (≤⇒≯ 0≤q q<0)

-- The wide sine is at most one on the closed unit interval.
--
-- 宽正弦在闭单位区间上不超过一。
sinqW≤1-closed : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → sinqW q 0≤q (unit≤2 q q≤1) ≤ℝ 1ℝ
sinqW≤1-closed q 0≤q q≤1 =
  sinqW≤1-case q 0≤q q≤1 (<-cmp 0ℚ q)

------------------------------------------------------------------------
-- Product bound
--
-- 乘积界

-- The product of two wide sines is at most the product of two at the
-- upper endpoint of the wide interval.
--
-- 两个宽正弦的乘积不超过宽区间上端点的二之积。
sinqW-mul≤4 : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ)
  → sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2
  ≤ℝ embedℚ 2ℚ *ℝ embedℚ 2ℚ
sinqW-mul≤4 q r 0≤q q≤2 0≤r r≤2 =
  ≤ℝ-trans
    (*ℝ-≤-mono (sinqW q 0≤q q≤2) (embedℚ 2ℚ)
      (sinqW r 0≤r r≤2)
      (sinqW≤2 q 0≤q q≤2)
      (sinqW-nonNeg-wide r 0≤r r≤2))
    (≤-resp-≈ˡ {x = sinqW r 0≤r r≤2 *ℝ embedℚ 2ℚ}
      {y = embedℚ 2ℚ *ℝ sinqW r 0≤r r≤2}
      (≈ℝ-sym (*ℝ-comm (embedℚ 2ℚ) (sinqW r 0≤r r≤2)))
      (*ℝ-≤-mono (sinqW r 0≤r r≤2) (embedℚ 2ℚ) (embedℚ 2ℚ)
        (sinqW≤2 r 0≤r r≤2)
        (<⇒≤ℝ (0<embedℚ 2ℚ (positive⁻¹ 2ℚ)))))

------------------------------------------------------------------------
-- Product sign
--
-- 乘积符号

-- The product of two wide sines is non-negative on the interval up to two.
--
-- 两个宽正弦在二以内的乘积非负。
sinqW-mul-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ)
  → 0ℝ ≤ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2
sinqW-mul-nonNeg q r 0≤q q≤2 0≤r r≤2 =
  *ℝ-nonNeg _ _
    (sinqW-nonNeg-wide q 0≤q q≤2)
    (sinqW-nonNeg-wide r 0≤r r≤2)

-- A strictly positive wide sine times another one is strictly positive.
--
-- 严格正的两个宽正弦其乘积严格正。
sinqW-mul-pos : (q r : ℚ) (0<q : 0ℚ < q) (q≤2 : q ≤ 2ℚ)
  (0<r : 0ℚ < r) (r≤2 : r ≤ 2ℚ)
  → 0ℝ <ℝ sinqW q (<⇒≤ 0<q) q≤2 *ℝ sinqW r (<⇒≤ 0<r) r≤2
sinqW-mul-pos q r 0<q q≤2 0<r r≤2 =
  pos*pos _ _ (sinqW-pos q 0<q q≤2) (sinqW-pos r 0<r r≤2)

------------------------------------------------------------------------
-- Product monotonicity
--
-- 乘积单调性

-- On the unit box the product of two wide sines is monotone in both bases.
--
-- 单位方框上两个宽正弦的乘积对两个底数单调。
sinqW-mul-mono : (q q' r r' : ℚ)
  (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤r' : r ≤ r') (r'≤1 : r' ≤ 1ℚ)
  → sinqW q 0≤q (unit≤2 q (≤-trans q≤q' q'≤1))
      *ℝ sinqW r 0≤r (unit≤2 r (≤-trans r≤r' r'≤1))
    ≤ℝ sinqW q' (≤-trans 0≤q q≤q') (unit≤2 q' q'≤1)
        *ℝ sinqW r' (≤-trans 0≤r r≤r') (unit≤2 r' r'≤1)
sinqW-mul-mono q q' r r' 0≤q q≤q' q'≤1 0≤r r≤r' r'≤1 =
  ≤ℝ-trans step₁ step₂
  where
    a = sinqW q 0≤q (unit≤2 q (≤-trans q≤q' q'≤1))
    a' = sinqW q' (≤-trans 0≤q q≤q') (unit≤2 q' q'≤1)
    b = sinqW r 0≤r (unit≤2 r (≤-trans r≤r' r'≤1))
    b' = sinqW r' (≤-trans 0≤r r≤r') (unit≤2 r' r'≤1)

    h₁ : a ≤ℝ a'
    h₁ = sinqW-mono≤-closed q q' 0≤q q≤q' q'≤1

    h₂ : b ≤ℝ b'
    h₂ = sinqW-mono≤-closed r r' 0≤r r≤r' r'≤1

    step₁ : a *ℝ b ≤ℝ a' *ℝ b
    step₁ = *ℝ-≤-mono a a' b h₁
      (sinqW-nonNeg-wide r 0≤r (unit≤2 r (≤-trans r≤r' r'≤1)))

    step₂ : a' *ℝ b ≤ℝ a' *ℝ b'
    step₂ = ≤ℝ-resp-≈
      {x = b *ℝ a'} {x' = a' *ℝ b}
      {y = b' *ℝ a'} {y' = a' *ℝ b'}
      (≈ℝ-sym (*ℝ-comm a' b))
      (*ℝ-comm b' a')
      (*ℝ-≤-mono b b' a' h₂
        (sinqW-nonNeg-wide q' (≤-trans 0≤q q≤q') (unit≤2 q' q'≤1)))

-- On the unit box the product of two wide sines is at most one.
--
-- 单位方框上两个宽正弦的乘积不超过一。
sinqW-mul≤1-unit : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → sinqW q 0≤q (unit≤2 q q≤1) *ℝ sinqW r 0≤r (unit≤2 r r≤1)
    ≤ℝ 1ℝ
sinqW-mul≤1-unit q r 0≤q q≤1 0≤r r≤1 =
  ≤-resp-≈ʳ (≤ℝ-trans step₁ step₂) (*ℝ-identityˡ 1ℝ)
  where
    a = sinqW q 0≤q (unit≤2 q q≤1)
    b = sinqW r 0≤r (unit≤2 r r≤1)

    0≤a : 0ℝ ≤ℝ a
    0≤a = sinqW-nonNeg-wide q 0≤q (unit≤2 q q≤1)

    a≤1 : a ≤ℝ 1ℝ
    a≤1 = sinqW≤1-closed q 0≤q q≤1

    b≤1 : b ≤ℝ 1ℝ
    b≤1 = sinqW≤1-closed r 0≤r r≤1

    step₁ : a *ℝ b ≤ℝ a *ℝ 1ℝ
    step₁ = ≤ℝ-resp-≈
      {x = b *ℝ a} {x' = a *ℝ b}
      {y = 1ℝ *ℝ a} {y' = a *ℝ 1ℝ}
      (≈ℝ-sym (*ℝ-comm a b))
      (*ℝ-comm 1ℝ a)
      (*ℝ-≤-mono b 1ℝ a b≤1 0≤a)

    step₂ : a *ℝ 1ℝ ≤ℝ 1ℝ *ℝ 1ℝ
    step₂ = *ℝ-≤-mono a 1ℝ 1ℝ a≤1 (<⇒≤ℝ 0ℝ<ℝ1ℝ)

------------------------------------------------------------------------
-- Strict bound
--
-- 严格界

-- Below one the wide sine is strictly below one.
--
-- 在一以下，宽域正弦严格小于一。
sinqW<1 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q<1 : q < 1ℚ)
  → sinqW q 0≤q (unit≤2 q (<⇒≤ q<1)) <ℝ 1ℝ
sinqW<1 q 0≤q q<1 =
  ≤ℝ-<trans
    (sinqW≤q-closed q 0≤q (<⇒≤ q<1))
    (embedℚ-mono q 1ℚ q<1)

------------------------------------------------------------------------
-- The cubic lower bound on the unit interval
--
-- 单位区间上的三次下界

-- The third sine coefficient stays below a halved square: both of its step
-- quotients are at most one on the interval up to two, so the two increments
-- only shrink the first term.
--
-- 第三个正弦系数不超过一平方之半：它的两个步进商在二以内都不超过一，
-- 故两个增量只会把首项缩小。
sinOdd-one≤q-sq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → sinOdd q 1 ≤ q * (q * half)
sinOdd-one≤q-sq q 0≤q q≤2 =
  begin≤ (sinOdd q 1)
    ≈⟨ sym (term-suc q 2) ⟩
  term q 2 * (q ÷ embed 3)
    ≤⟨ *-mono-≤-nonNeg (term-nonNeg q 0≤q 2) (≤-refl)
         (div-suc-nonNeg q 0≤q 2)
         (quot-le-suc q 0≤q 2
           (≤-trans q≤2
             (embed-mono-≤ {m = 2} {n = 3} (s≤s (s≤s (z≤n {suc zero}))))) ) ⟩
  term q 2 * 1ℚ
    ≈⟨ *-identityʳ (term q 2) ⟩
  term q 2
    ≈⟨ term-two-eq q ⟩
  q * (q * half)
  ≤∎

-- The sampled partial sums of the sine stay above the base minus a halved
-- square, so by the sampling bridge the wide sine does too. The first pair of
-- the partial sums is the base minus the third coefficient, and the third
-- coefficient is below the halved square.
--
-- 正弦的采样部分和不低于底数减半个平方，经采样桥宽域正弦亦然。部分和的第
-- 一对正是底数减去第三个系数，而第三个系数在平方之半以下。
sinqW-lower-sq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → embedℚ (q - q * (q * half)) ≤ℝ sinqW q 0≤q (unit≤2 q q≤1)
sinqW-lower-sq q 0≤q q≤1 = cauchy-ge-embed seq (q - q * (q * half)) sample-lower
  where
  -- Two bounds the unit interval.
  --
  -- 二界住单位区间。
  q≤2 : q ≤ 2ℚ
  q≤2 = unit≤2 q q≤1

  -- The Cauchy sequence whose completion is the wide sine.
  --
  -- 其完备化即宽域正弦的柯西列。
  seq : CauchySeq
  seq = altSeq (sinOdd q) (λ k → suc (cosW-mod k)) (sinPairW q 0≤q q≤2)

  -- Its modulus is a successor already at level zero, so every sampled index
  -- is positive and the two-term lower bound applies.
  --
  -- 其模数在第零层已是后继，故每个采样下标为正，双项下界可用。
  index-pos : (n : ℕ) → suc zero ≤ℕ M seq n
  index-pos n = ℕP.≤-trans (s≤s z≤n) (μK0≤M seq n)

  -- A bigger subtrahend makes for a smaller difference.
  --
  -- 减数越大差越小。
  sub-anti : q - q * (q * half) ≤ q - sinOdd q 1
  sub-anti = +-mono-≤ (≤-refl {q})
    (neg-antimono-≤ (sinOdd-one≤q-sq q 0≤q q≤2))

  -- The base is the first sine coefficient.
  --
  -- 底数即首个正弦系数。
  shift : q - sinOdd q 1 ≤ sinOdd q 0 - sinOdd q 1
  shift = ≤-reflexive (cong (λ z → z - sinOdd q 1) (sym (term-one≡q q)))

  -- Hence every sample stays above the halved-square deficit.
  --
  -- 于是每个采样都不低于该平方之半的缺额。
  sample-lower : ∀ n → q - q * (q * half) ≤ sample seq n
  sample-lower n =
    begin≤ (q - q * (q * half))
      ≤⟨ sub-anti ⟩
    q - sinOdd q 1
      ≤⟨ shift ⟩
    sinOdd q 0 - sinOdd q 1
      ≤⟨ altSum-lower-pos (sinOdd q) (sinOdd-dec q 0≤q q≤2)
           (sinOdd-nonNeg q 0≤q) (M seq n) (index-pos n) ⟩
    sample seq n
    ≤∎
