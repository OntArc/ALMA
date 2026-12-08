------------------------------------------------------------------------
-- atan on all rationals, and its bounds against half pi
--
-- 全部有理数上的 atan，及其与 π/2 的界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.Total where

open import Data.Integer using (+_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _*_; _/_; -_)
open import Data.Rational.Properties using
  ( ≤-refl; ≤-reflexive; <⇒≤; <-cmp; +-mono-<-≤; +-comm; +-identityˡ; <ᵇ⇒<
  ; neg-antimono-< )
open import Data.Unit using (tt)
open import Relation.Binary using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import Real using (half)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-inverseˡ; +ℝ-inverseʳ; +ℝ-identityʳ; negℝ-0ℝ)
open import Real.Interval.Atan.Core using (atanq)
open import Real.Interval.Atan.Order using (atanq≤1; atanq-nonNeg)
open import Real.Interval.Atan.Pos using
  (inv-arg; inv-arg-pos; inv-arg-le-one; atanq-inv)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-refl)
open import Real.Interval.Embed using (embedℚ-*; embedℚ-+; 0ℝ<ℝ1ℝ)
open import Real.Interval.Kit using (0<half)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-identityʳ; *ℝ-distribˡ-+)
open import Real.Interval.Mul.Order using (<-*mono; ≈-<-respʳ; +ℝ-cong)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-<trans; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-resp-≈; ≤ℝ-neg; <⇒≤ℝ)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLaws using (≈-<-resp)
open import Real.Interval.Pi.Core using (atan1; half-pi; three-quarters<atan1)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Half pi above one
--
-- π/2 高于一

-- The rational two, embedded, is a positive real.
--
-- 有理数二嵌入后是正实数。
two-embed-pos : 0ℝ <ℝ embedℚ (+ 2 / 1)
two-embed-pos = 0<embedℚ (+ 2 / 1) (<ᵇ⇒< tt)

-- Three halves are one plus a half.
--
-- 三的一半是一加半。
three-halves≡ : (+ 3 / 2) ≡ 1ℚ + half
three-halves≡ = refl

-- Half plus one exceeds one, so one lies below three halves.
--
-- 半加一超过一，故一低于三的一半。
one<three-halves : 1ℚ < (+ 3 / 2)
one<three-halves =
  subst (λ z → 1ℚ < z) (sym three-halves≡)
    (subst (λ z → 1ℚ < z) (sym (+-comm half 1ℚ))
      (subst (λ z → z < half + 1ℚ) (sym (+-identityˡ 1ℚ))
        (+-mono-<-≤ 0<half (≤-refl {1ℚ}))))

-- The strict bound at one, scaled by two.
--
-- 一处严格界乘上二。
scaled-two : embedℚ (+ 3 / 4) *ℝ embedℚ (+ 2 / 1)
           <ℝ atan1 *ℝ embedℚ (+ 2 / 1)
scaled-two =
  <-*mono (embedℚ (+ 3 / 4)) atan1 (embedℚ (+ 2 / 1))
    three-quarters<atan1 two-embed-pos

-- Three quarters times two are three halves.
--
-- 四分之三乘二为三的一半。
three-halves-times-two : (+ 3 / 4) * (+ 2 / 1) ≡ (+ 3 / 2)
three-halves-times-two = refl

-- Half pi exceeds three halves.
--
-- π/2 超过三的一半。
three-halves<half-pi : embedℚ (+ 3 / 2) <ℝ half-pi
three-halves<half-pi =
  ≈-<-respʳ (*ℝ-comm atan1 (embedℚ (+ 2 / 1)))
    (subst (λ q → embedℚ q <ℝ atan1 *ℝ embedℚ (+ 2 / 1))
      three-halves-times-two
      (≈-<-resp (≈ℝ-sym (embedℚ-* (+ 3 / 4) (+ 2 / 1))) scaled-two))

-- Hence one lies below half pi.
--
-- 因此一低于 π/2。
one<half-pi : 1ℝ <ℝ half-pi
one<half-pi =
  <-trans (embedℚ-mono 1ℚ (+ 3 / 2) one<three-halves) three-halves<half-pi

-- On the unit interval the arctangent stays below half pi.
--
-- 单位区间上反正切保持在 π/2 之下。
atanq<half-pi : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
              → atanq q 0≤q q≤1 <ℝ half-pi
atanq<half-pi q 0≤q q≤1 = ≤ℝ-<trans (atanq≤1 q 0≤q q≤1) one<half-pi

------------------------------------------------------------------------
-- Extension to positive rationals
--
-- 推广到正有理数

-- The extension splits at one: at or below one it reuses atanq, above one
-- it reads half pi minus the arctangent of the reciprocal.
--
-- 推广在一处劈开：一及以下复用 atanq，一以上读作 π/2 减去倒数的反正切。
atan-ext-aux : (q : ℚ) (0<q : 0ℚ < q)
               (c : Tri (q < 1ℚ) (q ≡ 1ℚ) (1ℚ < q)) → RealI
atan-ext-aux q 0<q (tri< q<1 _ _) = atanq q (<⇒≤ 0<q) (<⇒≤ q<1)
atan-ext-aux q 0<q (tri≈ _ q≡1 _) = atanq q (<⇒≤ 0<q) (≤-reflexive q≡1)
atan-ext-aux q 0<q (tri> _ _ 1<q) = half-pi +ℝ negℝ (atanq-inv q 1<q)

-- The arctangent of every positive rational.
--
-- 每个正有理数的反正切。
atan-ext : (q : ℚ) → 0ℚ < q → RealI
atan-ext q 0<q = atan-ext-aux q 0<q (<-cmp q 1ℚ)

-- Adding the subtracted arctangent back recovers half pi, which is the
-- identity the upper branch encodes by definition.
--
-- 把减去的反正切加回来得到 π/2，这正是上分支按定义所编码的恒等式。
atan-above-sum : (q : ℚ) (1<q : 1ℚ < q)
               → (half-pi +ℝ negℝ (atanq-inv q 1<q)) +ℝ atanq-inv q 1<q
                 ≈ℝ half-pi
atan-above-sum q 1<q =
  beginℝ
    (half-pi +ℝ negℝ (atanq-inv q 1<q)) +ℝ atanq-inv q 1<q
  ≈ℝ⟨ +ℝ-assoc half-pi (negℝ (atanq-inv q 1<q)) (atanq-inv q 1<q) ⟩
    half-pi +ℝ (negℝ (atanq-inv q 1<q) +ℝ atanq-inv q 1<q)
  ≈ℝ⟨ +ℝ-cong (≈ℝ-refl {half-pi}) (+ℝ-inverseˡ (atanq-inv q 1<q)) ⟩
    half-pi +ℝ 0ℝ
  ≈ℝ⟨ +ℝ-identityʳ half-pi ⟩
    half-pi
  ∎ℝ

------------------------------------------------------------------------
-- The extension against the order
--
-- 推广与序

-- The arctangent of the reciprocal is at most one.
--
-- 倒数处的反正切至多为一。
inv-atan-le-one : (q : ℚ) (1<q : 1ℚ < q)
                → atanq-inv q 1<q ≤ℝ 1ℝ
inv-atan-le-one q 1<q =
  atanq≤1 (inv-arg q 1<q) (<⇒≤ (inv-arg-pos q 1<q)) (inv-arg-le-one q 1<q)

-- The arctangent of the reciprocal is non negative.
--
-- 倒数处的反正切非负。
inv-atan-nonNeg : (q : ℚ) (1<q : 1ℚ < q)
                → 0ℝ ≤ℝ atanq-inv q 1<q
inv-atan-nonNeg q 1<q =
  atanq-nonNeg (inv-arg q 1<q) (<⇒≤ (inv-arg-pos q 1<q))
    (inv-arg-le-one q 1<q)

-- One lies below half pi in the non-strict order.
--
-- 一在非严格序下低于 π/2。
one≤half-pi : 1ℝ ≤ℝ half-pi
one≤half-pi = <⇒≤ℝ one<half-pi

-- Half pi minus one is non negative, since one is at most half pi.
--
-- π/2 减一是非负的，因为一不超过 π/2。
zero≤half-pi-minus-one : 0ℝ ≤ℝ half-pi +ℝ negℝ 1ℝ
zero≤half-pi-minus-one =
  ≤ℝ-resp-≈ (+ℝ-inverseʳ 1ℝ) (≈ℝ-refl {half-pi +ℝ negℝ 1ℝ})
    (≤ℝ-+-mono {x = 1ℝ} {y = half-pi} {z = negℝ 1ℝ} one≤half-pi)

-- Subtracting one never exceeds subtracting the reciprocal arctangent.
--
-- 减去一不超过减去倒数的反正切。
half-pi-minus-bound : (q : ℚ) (1<q : 1ℚ < q)
                    → half-pi +ℝ negℝ 1ℝ
                      ≤ℝ half-pi +ℝ negℝ (atanq-inv q 1<q)
half-pi-minus-bound q 1<q =
  ≤ℝ-+-monoˡ {x = negℝ 1ℝ} {y = negℝ (atanq-inv q 1<q)} {z = half-pi}
    (≤ℝ-neg {x = atanq-inv q 1<q} {y = 1ℝ} (inv-atan-le-one q 1<q))

-- Above one the extension is non negative.
--
-- 一以上推广取非负值。
above-nonNeg : (q : ℚ) (1<q : 1ℚ < q)
             → 0ℝ ≤ℝ half-pi +ℝ negℝ (atanq-inv q 1<q)
above-nonNeg q 1<q =
  ≤ℝ-trans zero≤half-pi-minus-one (half-pi-minus-bound q 1<q)

-- Above one the extension stays below half pi.
--
-- 一以上推广保持在 π/2 之下。
above-le-half-pi : (q : ℚ) (1<q : 1ℚ < q)
                 → half-pi +ℝ negℝ (atanq-inv q 1<q) ≤ℝ half-pi
above-le-half-pi q 1<q =
  ≤ℝ-resp-≈ (≈ℝ-refl {half-pi +ℝ negℝ (atanq-inv q 1<q)})
    (+ℝ-identityʳ half-pi)
    (≤ℝ-+-monoˡ {x = negℝ (atanq-inv q 1<q)} {y = 0ℝ} {z = half-pi}
      (≤ℝ-resp-≈ (≈ℝ-refl {negℝ (atanq-inv q 1<q)}) negℝ-0ℝ
        (≤ℝ-neg {x = 0ℝ} {y = atanq-inv q 1<q} (inv-atan-nonNeg q 1<q))))

-- The extension is non negative on every positive rational.
--
-- 每个正有理数上推广取非负值。
atan-ext-nonNeg : (q : ℚ) (0<q : 0ℚ < q)
                  (c : Tri (q < 1ℚ) (q ≡ 1ℚ) (1ℚ < q))
                → 0ℝ ≤ℝ atan-ext-aux q 0<q c
atan-ext-nonNeg q 0<q (tri< q<1 _ _) = atanq-nonNeg q (<⇒≤ 0<q) (<⇒≤ q<1)
atan-ext-nonNeg q 0<q (tri≈ _ q≡1 _) = atanq-nonNeg q (<⇒≤ 0<q) (≤-reflexive q≡1)
atan-ext-nonNeg q 0<q (tri> _ _ 1<q) = above-nonNeg q 1<q

-- The extension stays at most half pi on every positive rational.
--
-- 每个正有理数上推广不超过 π/2。
atan-ext-le-half-pi : (q : ℚ) (0<q : 0ℚ < q)
                     (c : Tri (q < 1ℚ) (q ≡ 1ℚ) (1ℚ < q))
                   → atan-ext-aux q 0<q c ≤ℝ half-pi
atan-ext-le-half-pi q 0<q (tri< q<1 _ _) =
  ≤ℝ-trans (atanq≤1 q (<⇒≤ 0<q) (<⇒≤ q<1)) one≤half-pi
atan-ext-le-half-pi q 0<q (tri≈ _ q≡1 _) =
  ≤ℝ-trans (atanq≤1 q (<⇒≤ 0<q) (≤-reflexive q≡1)) one≤half-pi
atan-ext-le-half-pi q 0<q (tri> _ _ 1<q) = above-le-half-pi q 1<q

------------------------------------------------------------------------
-- Splice at one
--
-- 一处的拼接

-- Two is definitionally one plus one, so the literal and the sum agree.
--
-- 二按定义即一加一，故字面量与和式相同。
two≡ : (+ 2 / 1) ≡ 1ℚ + 1ℚ
two≡ = refl

-- The embedding of two therefore splits into one plus one.
--
-- 于是二的嵌入拆成一加一。
two-split : embedℚ (+ 2 / 1) ≈ℝ 1ℝ +ℝ 1ℝ
two-split = subst (λ q → embedℚ q ≈ℝ 1ℝ +ℝ 1ℝ) (sym two≡) (embedℚ-+ 1ℚ 1ℚ)

-- Embedding of two distributes over any real, so a doubled real is a sum.
--
-- 二的嵌入对任意实数可分配，故一个实数乘二即其自加。
two-times : (a : RealI) → embedℚ (+ 2 / 1) *ℝ a ≈ℝ a +ℝ a
two-times a =
  beginℝ
    embedℚ (+ 2 / 1) *ℝ a
  ≈ℝ⟨ *ℝ-cong two-split (≈ℝ-refl {a}) ⟩
    (1ℝ +ℝ 1ℝ) *ℝ a
  ≈ℝ⟨ *ℝ-comm (1ℝ +ℝ 1ℝ) a ⟩
    a *ℝ (1ℝ +ℝ 1ℝ)
  ≈ℝ⟨ *ℝ-distribˡ-+ a 1ℝ 1ℝ ⟩
    a *ℝ 1ℝ +ℝ a *ℝ 1ℝ
  ≈ℝ⟨ +ℝ-cong (*ℝ-identityʳ a) (*ℝ-identityʳ a) ⟩
    a +ℝ a
  ∎ℝ

-- Half pi minus the arctangent of one returns the arctangent of one, so
-- the upper branch extended down to one agrees with the unit branch.
--
-- π/2 减去一的反正切仍得一的反正切，故上分支延到一处与单位分支一致。
splice-one : half-pi +ℝ negℝ atan1 ≈ℝ atan1
splice-one =
  beginℝ
    embedℚ (+ 2 / 1) *ℝ atan1 +ℝ negℝ atan1
  ≈ℝ⟨ +ℝ-cong (two-times atan1) (≈ℝ-refl {negℝ atan1}) ⟩
    (atan1 +ℝ atan1) +ℝ negℝ atan1
  ≈ℝ⟨ +ℝ-assoc atan1 atan1 (negℝ atan1) ⟩
    atan1 +ℝ (atan1 +ℝ negℝ atan1)
  ≈ℝ⟨ +ℝ-cong (≈ℝ-refl {atan1}) (+ℝ-inverseʳ atan1) ⟩
    atan1 +ℝ 0ℝ
  ≈ℝ⟨ +ℝ-identityʳ atan1 ⟩
    atan1
  ∎ℝ

------------------------------------------------------------------------
-- All rationals
--
-- 全部有理数

-- Negation reverses a strict comparison at zero, so a negative rational
-- leaves a positive negation.
--
-- 取负在零处反转严格比较，故负有理数的取负为正。
zero<neg : (q : ℚ) → q < 0ℚ → 0ℚ < - q
zero<neg q q<0 = neg-antimono-< {q} {0ℚ} q<0

-- Half pi is at least zero, since one is.
--
-- π/2 至少为零，因为一为零之上。
zero≤half-pi : 0ℝ ≤ℝ half-pi
zero≤half-pi = ≤ℝ-trans (<⇒≤ℝ 0ℝ<ℝ1ℝ) one≤half-pi

-- The negation of half pi is at most zero.
--
-- π/2 的取负至多为零。
neg-half-pi≤zero : negℝ half-pi ≤ℝ 0ℝ
neg-half-pi≤zero =
  ≤ℝ-resp-≈ (≈ℝ-refl {negℝ half-pi}) negℝ-0ℝ
    (≤ℝ-neg {x = 0ℝ} {y = half-pi} zero≤half-pi)

-- The negated extension is at most zero on positive rationals.
--
-- 正有理数上取负的推广至多为零。
neg-atan-le-zero : (q : ℚ) (0<q : 0ℚ < q) → negℝ (atan-ext q 0<q) ≤ℝ 0ℝ
neg-atan-le-zero q 0<q =
  ≤ℝ-resp-≈ (≈ℝ-refl {negℝ (atan-ext q 0<q)}) negℝ-0ℝ
    (≤ℝ-neg {x = 0ℝ} {y = atan-ext q 0<q}
      (atan-ext-nonNeg q 0<q (<-cmp q 1ℚ)))

-- The branch chosen by the sign of the argument.
--
-- 由自变量符号选定的分支。
atan-all-aux : (q : ℚ) (c : Tri (q < 0ℚ) (q ≡ 0ℚ) (0ℚ < q)) → RealI
atan-all-aux q (tri< q<0 _ _) = negℝ (atan-ext (- q) (zero<neg q q<0))
atan-all-aux q (tri≈ _ q≡0 _) = 0ℝ
atan-all-aux q (tri> _ _ 0<q) = atan-ext q 0<q

-- The arctangent of every rational: negative arguments are read through
-- the odd extension, zero through zero.
--
-- 每个有理数的反正切：负自变量经奇延拓读出，零读作零。
atan-all : ℚ → RealI
atan-all q = atan-all-aux q (<-cmp q 0ℚ)

-- The total arctangent stays at most half pi.
--
-- 全域反正切不超过 π/2。
atan-all-le-half-pi-aux : (q : ℚ) (c : Tri (q < 0ℚ) (q ≡ 0ℚ) (0ℚ < q))
                        → atan-all-aux q c ≤ℝ half-pi
atan-all-le-half-pi-aux q (tri< q<0 _ _) =
  ≤ℝ-trans (neg-atan-le-zero (- q) (zero<neg q q<0)) zero≤half-pi
atan-all-le-half-pi-aux q (tri≈ _ _ _) = zero≤half-pi
atan-all-le-half-pi-aux q (tri> _ _ 0<q) =
  atan-ext-le-half-pi q 0<q (<-cmp q 1ℚ)

-- The total arctangent stays at least minus half pi.
--
-- 全域反正切不低于负的 π/2。
atan-all-lower-aux : (q : ℚ) (c : Tri (q < 0ℚ) (q ≡ 0ℚ) (0ℚ < q))
                   → negℝ half-pi ≤ℝ atan-all-aux q c
atan-all-lower-aux q (tri< q<0 _ _) =
  ≤ℝ-neg {x = atan-ext (- q) (zero<neg q q<0)} {y = half-pi}
    (atan-ext-le-half-pi (- q) (zero<neg q q<0) (<-cmp (- q) 1ℚ))
atan-all-lower-aux q (tri≈ _ _ _) = neg-half-pi≤zero
atan-all-lower-aux q (tri> _ _ 0<q) =
  ≤ℝ-trans neg-half-pi≤zero
    (atan-ext-nonNeg q 0<q (<-cmp q 1ℚ))

-- The public form hides the three-way datum, so the bound reads at every
-- rational without the sign case being supplied by the caller.
--
-- 公开形态把三分证据收进内部，故每个有理数上的界可直接读出，无需调用方
-- 提供符号分支。
atan-all-le-half-pi : (q : ℚ) → atan-all q ≤ℝ half-pi
atan-all-le-half-pi q = atan-all-le-half-pi-aux q (<-cmp q 0ℚ)

-- The same wrapping for the lower bound.
--
-- 下界的同一收进。
atan-all-lower : (q : ℚ) → negℝ half-pi ≤ℝ atan-all q
atan-all-lower q = atan-all-lower-aux q (<-cmp q 0ℚ)

-- At zero the total arctangent is zero.
--
-- 零处全域反正切为零。
atan-all-zero : atan-all 0ℚ ≈ℝ 0ℝ
atan-all-zero = ≈ℝ-refl
