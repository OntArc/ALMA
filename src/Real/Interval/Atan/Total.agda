------------------------------------------------------------------------
-- atan on all rationals, and its bounds against half pi
--
-- 全部有理数上的 atan，及其与 π/2 的界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.Total where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer using (+_)
open import Data.Nat using (ℕ; zero; suc; _⊔_)
open import Data.Product using (proj₁; proj₂; _,_)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _*_; _/_; _÷_; _-_; -_; ∣_∣)
open import Data.Rational.Properties using
  ( ≤-refl; ≤-trans; ≤-reflexive; <⇒≤; <-cmp; +-mono-<-≤; +-mono-≤; +-comm
  ; +-identityˡ; <ᵇ⇒<; <-asym; <-irrefl; <-≤-trans; ≤-<-trans; neg-antimono-<
  ; neg-antimono-≤ )
open import Data.Unit using (tt)
open import Relation.Binary using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive; neg-0; 0<1; 0≤1)
open import Real using (CauchySeq; half; embed; ε)
open CauchySeq
open import Real.CauchyToInterval using (M; a)
open import Real.IntervalEquiv using (centre; l; u)
open import Real.Interval using (RealI; δ; δ-pos; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-inverseˡ; +ℝ-inverseʳ; +ℝ-identityʳ; negℝ-0ℝ; negℝ-negℝ)
open import Real.Interval.Atan.Core using
  (atanq; atanSeq; atanTerm; altSum; neg-diff-abs)
open import Real.Interval.Atan.Order using (atanq≤1; atanq-nonNeg)
open import Real.Interval.Atan.Series using (altSum-base-mono)
open import Real.Interval.Atan.Pos using
  (inv-arg; inv-arg-pos; inv-arg-le-one; atanq-inv)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans; ≈ℝ-refl)
open import Real.Interval.Exp.Ceil using (cauchy-l; cauchy-u)
open import Real.Interval.Embed using (embedℚ-*; embedℚ-+; 0ℝ<ℝ1ℝ)
open import Real.Interval.Kit using (0<half; ≈ℝ-of-eq; recip-antitone)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-identityʳ; *ℝ-distribˡ-+)
open import Real.Interval.Mul.Order using (<-*mono; ≈-<-respʳ; +ℝ-cong)
open import Real.Interval.Node using (centre-neg)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-<trans; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-resp-≈; ≤ℝ-neg; <⇒≤ℝ; ≈⇒≤ℝ
  ; ≤ℝ-refl)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLaws using (≈-<-resp)
open import Real.Interval.Pi.Core using
  (atan1; half-pi; three-quarters<atan1; one-le-one)
open import Real.Interval.Reasoning using (begin<_; _<⟨_⟩≤⟨_⟩≤[_])
open import Real.Interval.Reasoning.Order using (beginℝ≤_; _≤ℝ⟨_⟩_; _≤ℝ∎)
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

------------------------------------------------------------------------
-- Invariance under the rational side conditions
--
-- 有理侧条件下的不变性

-- The sampling index does not depend on how the two rational side
-- conditions on the base are proved.
--
-- 采样下标不依赖底数上两个有理侧条件的证法。
M-proof-irrel : (q : ℚ) (p p′ : 0ℚ ≤ q) (r r′ : q ≤ 1ℚ) (n : ℕ)
              → M (atanSeq q p r) n ≡ M (atanSeq q p′ r′) n
M-proof-irrel q p p′ r r′ zero = refl
M-proof-irrel q p p′ r r′ (suc n) =
  cong₂ _⊔_ (M-proof-irrel q p p′ r r′ n) refl

-- The sampled centre inherits that invariance.
--
-- 采样中心继承这一不变性。
a-same : (q : ℚ) (p p′ : 0ℚ ≤ q) (r r′ : q ≤ 1ℚ) (n : ℕ)
       → a (atanSeq q p r) n ≡ a (atanSeq q p′ r′) n
a-same q p p′ r r′ n = cong (f (atanSeq q p r)) (M-proof-irrel q p p′ r r′ n)

-- The centre of the arctangent is the midpoint of its two bridge
-- endpoints.
--
-- 反正切的中心是其两个桥端点的中点。
centre-form : (q : ℚ) (p : 0ℚ ≤ q) (r : q ≤ 1ℚ) (n : ℕ)
  → centre (atanq q p r) n
    ≡ (a (atanSeq q p r) n - δ n + (a (atanSeq q p r) n + δ n)) ÷ embed 2
centre-form q p r n =
  cong₂ (λ x y → (x + y) ÷ embed 2)
    (cauchy-l (atanSeq q p r) n) (cauchy-u (atanSeq q p r) n)

-- The centre therefore also ignores the side conditions.
--
-- 故中心也不理会侧条件。
centre-same : (q : ℚ) (p p′ : 0ℚ ≤ q) (r r′ : q ≤ 1ℚ) (n : ℕ)
            → centre (atanq q p r) n ≡ centre (atanq q p′ r′) n
centre-same q p p′ r r′ n = begin
  centre (atanq q p r) n
    ≡⟨ centre-form q p r n ⟩
  (a (atanSeq q p r) n - δ n + (a (atanSeq q p r) n + δ n)) ÷ embed 2
    ≡⟨ cong (λ z → (z - δ n + (z + δ n)) ÷ embed 2) (a-same q p p′ r r′ n) ⟩
  (a (atanSeq q p′ r′) n - δ n + (a (atanSeq q p′ r′) n + δ n)) ÷ embed 2
    ≡⟨ sym (centre-form q p′ r′ n) ⟩
  centre (atanq q p′ r′) n
    ∎

-- The arctangent at a fixed base is the same real however the side
-- conditions are proved.
--
-- 固定底数的反正切与侧条件的取法无关。
atanq-irrel : (q : ℚ) (p p′ : 0ℚ ≤ q) (r r′ : q ≤ 1ℚ)
            → atanq q p r ≈ℝ atanq q p′ r′
atanq-irrel q p p′ r r′ = ≈ℝ-of-eq _ _ (centre-same q p p′ r r′)

-- The extension ignores the two side conditions on the base as well.
--
-- 延拓同样不理会底数上的两个侧条件。
atan-ext-aux-irrel : (q : ℚ) (p p′ : 0ℚ < q)
                     (c : Tri (q < 1ℚ) (q ≡ 1ℚ) (1ℚ < q))
                   → atan-ext-aux q p c ≈ℝ atan-ext-aux q p′ c
atan-ext-aux-irrel q p p′ (tri< q<1 _ _) =
  atanq-irrel q (<⇒≤ p) (<⇒≤ p′) (<⇒≤ q<1) (<⇒≤ q<1)
atan-ext-aux-irrel q p p′ (tri≈ _ q≡1 _) =
  atanq-irrel q (<⇒≤ p) (<⇒≤ p′) (≤-reflexive q≡1) (≤-reflexive q≡1)
atan-ext-aux-irrel q p p′ (tri> _ _ 1<q) = ≈ℝ-refl

-- The extension at a fixed base is likewise independent of how the
-- positivity is witnessed.
--
-- 固定底数的延拓同样与正性的见证方式无关。
atan-ext-irrel : (q : ℚ) (p p′ : 0ℚ < q) → atan-ext q p ≈ℝ atan-ext q p′
atan-ext-irrel q p p′ = atan-ext-aux-irrel q p p′ (<-cmp q 1ℚ)

-- Two bases that are equal give equal extensions.
--
-- 相等的两个底数给出相等的延拓。
atan-ext-base : (q r : ℚ) (e : q ≡ r) (p : 0ℚ < q) (p′ : 0ℚ < r)
              → atan-ext q p ≈ℝ atan-ext r p′
atan-ext-base q .q refl p p′ = atan-ext-irrel q p p′

------------------------------------------------------------------------
-- Oddness of the total arctangent
--
-- 全域反正切的奇性

-- Negation leaves the distance of two centres of the same real
-- unchanged.
--
-- 取负不改变同一个实数两个中心的距离。
negℝ-centre-abs : (x y : RealI) (n : ℕ)
  → ∣ centre (negℝ x) n - centre (negℝ y) n ∣ ≡ ∣ centre x n - centre y n ∣
negℝ-centre-abs x y n =
  trans (cong ∣_∣ (cong₂ _-_ (centre-neg x n) (centre-neg y n)))
        (neg-diff-abs (centre x n) (centre y n))

-- Equivalence is preserved by negation.
--
-- 等价关系被取负保持。
negℝ-cong : {x y : RealI} → x ≈ℝ y → negℝ x ≈ℝ negℝ y
negℝ-cong {x} {y} h k =
  proj₁ (h k) , λ n n≥ →
    subst (λ z → z < ε k) (sym (negℝ-centre-abs x y n)) (proj₂ (h k) n n≥)

-- A rational whose negation vanishes is itself zero.
--
-- 取负后为零的有理数本身为零。
neg-zero-eq : (q : ℚ) → - q ≡ 0ℚ → q ≡ 0ℚ
neg-zero-eq q e = begin
  q ≡⟨ sym (neg-involutive q) ⟩
  - (- q) ≡⟨ cong -_ e ⟩
  - 0ℚ ≡⟨ neg-0 ⟩
  0ℚ ∎

-- The total arctangent is odd; the nine cases come from the two signs
-- of the base and of its negation.
--
-- 全域反正切是奇的；九个分支来自底数及其取负的两种符号。
atan-all-odd-aux : (q : ℚ) (c : Tri (q < 0ℚ) (q ≡ 0ℚ) (0ℚ < q))
                   (d : Tri (- q < 0ℚ) (- q ≡ 0ℚ) (0ℚ < - q))
                 → atan-all-aux (- q) d ≈ℝ negℝ (atan-all-aux q c)
atan-all-odd-aux q (tri< q<0 _ _) (tri> _ _ 0<-q) =
  ≈ℝ-trans (≈ℝ-sym (atan-ext-irrel (- q) (zero<neg q q<0) 0<-q))
           (≈ℝ-sym (negℝ-negℝ (atan-ext (- q) (zero<neg q q<0))))
atan-all-odd-aux q (tri< q<0 _ _) (tri< nq<0 _ _) =
  ⊥-elim (<-asym (zero<neg q q<0) nq<0)
atan-all-odd-aux q (tri< q<0 _ _) (tri≈ _ nq≡0 _) =
  ⊥-elim (<-irrefl refl
    (subst (λ z → z < 0ℚ) (neg-zero-eq q nq≡0) q<0))
atan-all-odd-aux q (tri≈ _ q≡0 _) (tri< nq<0 _ _) =
  ⊥-elim (<-irrefl refl
    (subst (λ z → z < 0ℚ) (trans (cong -_ q≡0) neg-0) nq<0))
atan-all-odd-aux q (tri≈ _ _ _) (tri≈ _ _ _) = ≈ℝ-sym negℝ-0ℝ
atan-all-odd-aux q (tri≈ _ q≡0 _) (tri> _ _ 0<-q) =
  ⊥-elim (<-irrefl refl
    (subst (λ z → 0ℚ < z) (trans (cong -_ q≡0) neg-0) 0<-q))
atan-all-odd-aux q (tri> _ _ 0<q) (tri< nq<0 _ _) =
  negℝ-cong (atan-ext-base (- (- q)) q (neg-involutive q)
    (zero<neg (- q) nq<0) 0<q)
atan-all-odd-aux q (tri> _ _ 0<q) (tri≈ _ nq≡0 _) =
  ⊥-elim (<-irrefl refl
    (subst (λ z → 0ℚ < z) (neg-zero-eq q nq≡0) 0<q))
atan-all-odd-aux q (tri> _ _ 0<q) (tri> _ _ 0<-q) =
  ⊥-elim (<-asym
    (subst (λ z → - q < z) (sym neg-0) (neg-antimono-< {0ℚ} {q} 0<q)) 0<-q)

-- Unfolding the total arctangent by the two sign comparisons yields its
-- oddness.
--
-- 用两个符号比较展开全域反正切，即得它的奇性。
atan-all-odd : (q : ℚ) → atan-all (- q) ≈ℝ negℝ (atan-all q)
atan-all-odd q = atan-all-odd-aux q (<-cmp q 0ℚ) (<-cmp (- q) 0ℚ)

------------------------------------------------------------------------
-- Monotonicity of the arctangent on the unit interval
--
-- 反正切在单位区间上的单调性

-- The sampling index is the same for every base, since it only
-- depends on the modulus.
--
-- 采样下标对每个底数都相同，因为它只依赖模数。
M-base : (q q′ : ℚ) (p : 0ℚ ≤ q) (r : q ≤ 1ℚ)
         (p′ : 0ℚ ≤ q′) (r′ : q′ ≤ 1ℚ) (n : ℕ)
       → M (atanSeq q p r) n ≡ M (atanSeq q′ p′ r′) n
M-base q q′ p r p′ r′ zero = refl
M-base q q′ p r p′ r′ (suc n) =
  cong₂ _⊔_ (M-base q q′ p r p′ r′ n) refl

-- At a common sampling index a smaller base gives a smaller partial sum.
--
-- 在同一采样下标处，较小的底数给出较小的部分和。
a-base-mono : (q q′ : ℚ) (0≤q : 0ℚ ≤ q) (q≤q′ : q ≤ q′)
              (q≤1 : q ≤ 1ℚ) (q′≤1 : q′ ≤ 1ℚ) (n : ℕ)
            → a (atanSeq q 0≤q q≤1) n
              ≤ a (atanSeq q′ (≤-trans 0≤q q≤q′) q′≤1) n
a-base-mono q q′ 0≤q q≤q′ q≤1 q′≤1 n =
  subst (λ k → altSum (atanTerm q) (M (atanSeq q 0≤q q≤1) n)
                 ≤ altSum (atanTerm q′) k)
        (M-base q q′ 0≤q q≤1 (≤-trans 0≤q q≤q′) q′≤1 n)
        (altSum-base-mono q q′ 0≤q q≤q′ q′≤1
          (M (atanSeq q 0≤q q≤1) n))

-- The negated dyadic radius is a separate term, so that it can be
-- passed as an implicit argument.
--
-- 取负的二进半径单列一项，以便作为隐式参数传入。
negate-δ : ℕ → ℚ
negate-δ n = - δ n

-- The dyadic radius is positive, so its negation lies below it.
--
-- 二进半径为正，故其取负低于它本身。
negδ≤δ : (n : ℕ) → - δ n ≤ δ n
negδ≤δ n =
  ≤-trans (subst (λ z → - δ n ≤ z) neg-0
    (neg-antimono-≤ {0ℚ} {δ n} (<⇒≤ (δ-pos n))))
    (<⇒≤ (δ-pos n))

-- Adding a fixed centre keeps the two shifted radii ordered.
--
-- 加上固定中心后，两个平移后的半径仍保持次序。
up-shift : (c : ℚ) (n : ℕ) → c - δ n ≤ c + δ n
up-shift c n =
  +-mono-≤ {c} {c} {negate-δ n} {δ n} ≤-refl (negδ≤δ n)

-- Subtracting the same radius preserves order.
--
-- 减去同一个半径保持次序。
down-shift : (x y : ℚ) (n : ℕ) → x ≤ y → x - δ n ≤ y - δ n
down-shift x y n x≤y =
  +-mono-≤ {x} {y} {negate-δ n} {negate-δ n} x≤y ≤-refl

-- A strict separation of the two arctangents contradicts the pointwise
-- order of their sampling centres.
--
-- 两个反正切的严格分离与其采样中心的逐点次序矛盾。
outer : (q q′ : ℚ) (0≤q : 0ℚ ≤ q) (q≤q′ : q ≤ q′)
        (q≤1 : q ≤ 1ℚ) (q′≤1 : q′ ≤ 1ℚ) (n : ℕ)
      → u (atanq q′ (≤-trans 0≤q q≤q′) q′≤1) n < l (atanq q 0≤q q≤1) n
      → a (atanSeq q′ (≤-trans 0≤q q≤q′) q′≤1) n + δ n
        < a (atanSeq q 0≤q q≤1) n - δ n
outer q q′ 0≤q q≤q′ q≤1 q′≤1 n h =
  subst (λ z → z < a (atanSeq q 0≤q q≤1) n - δ n)
        (cauchy-u (atanSeq q′ (≤-trans 0≤q q≤q′) q′≤1) n)
        (subst (λ z → u (atanq q′ (≤-trans 0≤q q≤q′) q′≤1) n < z)
               (cauchy-l (atanSeq q 0≤q q≤1) n)
               h)

-- A strict separation, read one level down, puts the upper endpoint of
-- the larger base below its own lower endpoint.
--
-- 把严格分离下推一层，较大底数的上端点便落到它自己的下端点之下。
push-down : (q q′ : ℚ) (0≤q : 0ℚ ≤ q) (q≤q′ : q ≤ q′)
            (q≤1 : q ≤ 1ℚ) (q′≤1 : q′ ≤ 1ℚ) (n : ℕ)
          → u (atanq q′ (≤-trans 0≤q q≤q′) q′≤1) n < l (atanq q 0≤q q≤1) n
          → a (atanSeq q′ (≤-trans 0≤q q≤q′) q′≤1) n + δ n
            < a (atanSeq q′ (≤-trans 0≤q q≤q′) q′≤1) n - δ n
push-down q q′ 0≤q q≤q′ q≤1 q′≤1 n h =
  <-≤-trans (outer q q′ 0≤q q≤q′ q≤1 q′≤1 n h)
    (down-shift (a (atanSeq q 0≤q q≤1) n)
                (a (atanSeq q′ (≤-trans 0≤q q≤q′) q′≤1) n) n
      (a-base-mono q q′ 0≤q q≤q′ q≤1 q′≤1 n))

-- The separation is impossible, because the two radii cancel at the
-- same centre.
--
-- 该分离不可能，因为两个半径在同一中心上相互抵消。
refute : (q q′ : ℚ) (0≤q : 0ℚ ≤ q) (q≤q′ : q ≤ q′)
         (q≤1 : q ≤ 1ℚ) (q′≤1 : q′ ≤ 1ℚ) (n : ℕ)
       → u (atanq q′ (≤-trans 0≤q q≤q′) q′≤1) n < l (atanq q 0≤q q≤1) n → ⊥
refute q q′ 0≤q q≤q′ q≤1 q′≤1 n h =
  <-irrefl refl
    (≤-<-trans (up-shift (a (atanSeq q′ (≤-trans 0≤q q≤q′) q′≤1) n) n)
      (push-down q q′ 0≤q q≤q′ q≤1 q′≤1 n h))

-- The arctangent is monotone in its base on the unit interval.
--
-- 反正切在单位区间上关于底数单调。
atanq-mono : (q q′ : ℚ) (0≤q : 0ℚ ≤ q) (q≤q′ : q ≤ q′)
             (q≤1 : q ≤ 1ℚ) (q′≤1 : q′ ≤ 1ℚ)
           → atanq q 0≤q q≤1 ≤ℝ atanq q′ (≤-trans 0≤q q≤q′) q′≤1
atanq-mono q q′ 0≤q q≤q′ q≤1 q′≤1 (n , h) =
  refute q q′ 0≤q q≤q′ q≤1 q′≤1 n h

------------------------------------------------------------------------
-- Monotonicity of the extension over the positive rationals
--
-- 推广在正有理数上的单调性

-- Half pi is atan one plus atan one, which is the identity the crossing
-- at one needs.
--
-- π/2 是一处的反正切自加，这是一处穿越所需的恒等式。
atan1-sum : atan1 +ℝ atan1 ≈ℝ half-pi
atan1-sum =
  beginℝ
    atan1 +ℝ atan1
  ≈ℝ⟨ +ℝ-cong (≈ℝ-sym splice-one) (≈ℝ-refl {atan1}) ⟩
    (half-pi +ℝ negℝ atan1) +ℝ atan1
  ≈ℝ⟨ +ℝ-assoc half-pi (negℝ atan1) atan1 ⟩
    half-pi +ℝ (negℝ atan1 +ℝ atan1)
  ≈ℝ⟨ +ℝ-cong (≈ℝ-refl {half-pi}) (+ℝ-inverseˡ atan1) ⟩
    half-pi +ℝ 0ℝ
  ≈ℝ⟨ +ℝ-identityʳ half-pi ⟩
    half-pi
  ∎ℝ

-- A unit interval arctangent stays at most the arctangent of one.
--
-- 单位区间上的反正切至多为一处的反正切。
atanq-le-atan1 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
               → atanq q 0≤q q≤1 ≤ℝ atan1
atanq-le-atan1 q 0≤q q≤1 =
  ≤ℝ-resp-≈ (≈ℝ-refl {atanq q 0≤q q≤1})
    (atanq-irrel 1ℚ (≤-trans 0≤q q≤1) 0≤1 (≤-refl {1ℚ}) one-le-one)
    (atanq-mono q 1ℚ 0≤q q≤1 q≤1 (≤-refl {1ℚ}))

-- The arctangent of a reciprocal is at most the arctangent of one.
--
-- 倒数处的反正切至多为一处的反正切。
atanq-inv-le-atan1 : (q : ℚ) (1<q : 1ℚ < q) → atanq-inv q 1<q ≤ℝ atan1
atanq-inv-le-atan1 q 1<q =
  atanq-le-atan1 (inv-arg q 1<q) (<⇒≤ (inv-arg-pos q 1<q))
    (inv-arg-le-one q 1<q)

-- Adding an addend and subtracting it again returns the original point,
-- so a shift cancels.
--
-- 加上加项再减去它回到原点，故平移可消。
shift-split : (x a : RealI) → (x +ℝ a) +ℝ negℝ a ≈ℝ x
shift-split x a =
  beginℝ
    (x +ℝ a) +ℝ negℝ a
  ≈ℝ⟨ +ℝ-assoc x a (negℝ a) ⟩
    x +ℝ (a +ℝ negℝ a)
  ≈ℝ⟨ +ℝ-cong (≈ℝ-refl {x}) (+ℝ-inverseʳ a) ⟩
    x +ℝ 0ℝ
  ≈ℝ⟨ +ℝ-identityʳ x ⟩
    x
  ∎ℝ

-- A bound on a shifted point cancels the shift on the right.
--
-- 平移后的点上的界可在右侧消去该平移。
le-sub : {x y a : RealI} → x +ℝ a ≤ℝ y → x ≤ℝ y +ℝ negℝ a
le-sub {x} {y} {a} x+a≤y =
  ≤ℝ-trans (≈⇒≤ℝ (≈ℝ-sym (shift-split x a)))
    (≤ℝ-+-mono {x = x +ℝ a} {y = y} {z = negℝ a} x+a≤y)

-- At or below one the arctangent lies below half pi minus the
-- arctangent of any reciprocal. The comparison runs through atan one,
-- which both sides are bounded by, and through the doubling of atan one.
--
-- 一及以下的反正切低于 π/2 减去任意倒数处的反正切。比较经由两侧都受其
-- 界住的一处反正切，以及该值的加倍。
atanq-cross : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
              (q′ : ℚ) (1<q′ : 1ℚ < q′)
            → atanq q 0≤q q≤1 ≤ℝ half-pi +ℝ negℝ (atanq-inv q′ 1<q′)
atanq-cross q 0≤q q≤1 q′ 1<q′ =
  le-sub {x = atanq q 0≤q q≤1} {y = half-pi} {a = atanq-inv q′ 1<q′}
    (beginℝ≤
      atanq q 0≤q q≤1 +ℝ atanq-inv q′ 1<q′
        ≤ℝ⟨ ≤ℝ-+-mono {x = atanq q 0≤q q≤1} {y = atan1}
             {z = atanq-inv q′ 1<q′} (atanq-le-atan1 q 0≤q q≤1) ⟩
      atan1 +ℝ atanq-inv q′ 1<q′
        ≤ℝ⟨ ≤ℝ-+-monoˡ {x = atanq-inv q′ 1<q′} {y = atan1} {z = atan1}
             (atanq-inv-le-atan1 q′ 1<q′) ⟩
      atan1 +ℝ atan1
        ≤ℝ⟨ ≈⇒≤ℝ atan1-sum ⟩
      half-pi
    ≤ℝ∎)

-- The reciprocal of a larger point lies at most the reciprocal of a
-- smaller one above one.
--
-- 大于一的较大点的倒数至多等于较小点的倒数。
inv≤inv : (q q′ : ℚ) (1<q : 1ℚ < q) (1<q′ : 1ℚ < q′) (q≤q′ : q ≤ q′)
        → inv-arg q′ 1<q′ ≤ inv-arg q 1<q
inv≤inv q q′ 1<q 1<q′ q≤q′ =
  recip-antitone {a = q} {b = q′} (<-≤-trans 0<1 (<⇒≤ 1<q)) q≤q′

-- The arctangent of the reciprocal reverses with the base above one.
--
-- 一以上倒数处的反正切随底数反向。
inv-mono : (q q′ : ℚ) (1<q : 1ℚ < q) (1<q′ : 1ℚ < q′) (q≤q′ : q ≤ q′)
         → atanq-inv q′ 1<q′ ≤ℝ atanq-inv q 1<q
inv-mono q q′ 1<q 1<q′ q≤q′ =
  ≤ℝ-resp-≈ (≈ℝ-refl {atanq-inv q′ 1<q′})
    (atanq-irrel (inv-arg q 1<q)
      (≤-trans (<⇒≤ (inv-arg-pos q′ 1<q′)) (inv≤inv q q′ 1<q 1<q′ q≤q′))
      (<⇒≤ (inv-arg-pos q 1<q))
      (inv-arg-le-one q 1<q) (inv-arg-le-one q 1<q))
    (atanq-mono (inv-arg q′ 1<q′) (inv-arg q 1<q)
      (<⇒≤ (inv-arg-pos q′ 1<q′)) (inv≤inv q q′ 1<q 1<q′ q≤q′)
      (inv-arg-le-one q′ 1<q′) (inv-arg-le-one q 1<q))

-- Above one the extension is monotone, because the subtracted
-- arctangent reverses.
--
-- 一以上推广单调，因为被减去的反正切反向。
above-mono : (q q′ : ℚ) (1<q : 1ℚ < q) (1<q′ : 1ℚ < q′) (q≤q′ : q ≤ q′)
           → half-pi +ℝ negℝ (atanq-inv q 1<q)
             ≤ℝ half-pi +ℝ negℝ (atanq-inv q′ 1<q′)
above-mono q q′ 1<q 1<q′ q≤q′ =
  ≤ℝ-+-monoˡ {x = negℝ (atanq-inv q 1<q)}
    {y = negℝ (atanq-inv q′ 1<q′)} {z = half-pi}
    (≤ℝ-neg {x = atanq-inv q′ 1<q′} {y = atanq-inv q 1<q}
      (inv-mono q q′ 1<q 1<q′ q≤q′))

-- A base above one cannot also lie at most one, because that would put
-- one strictly below itself.
--
-- 大于一的底数不可能同时不超过一，否则一将严格低于自身。
contra-high : (q q′ : ℚ) (1<q : 1ℚ < q) (q′≤1 : q′ ≤ 1ℚ) (q≤q′ : q ≤ q′) → ⊥
contra-high q q′ 1<q q′≤1 q≤q′ =
  <-irrefl refl (begin< 1ℚ <⟨ 1<q ⟩≤⟨ q≤q′ ⟩≤[ q′≤1 ])

-- The extension is monotone in the base wherever both arguments are
-- positive. The three-way split at one is matched on the two branch
-- witnesses, and the impossible combinations are eliminated.
--
-- 推广在底数为正时单调。一处的三分在两个分支见证上匹配，不可能的组合
-- 直接消去。
atan-ext-aux-mono :
  (q q′ : ℚ) (0<q : 0ℚ < q) (0<q′ : 0ℚ < q′) (q≤q′ : q ≤ q′)
  (c : Tri (q < 1ℚ) (q ≡ 1ℚ) (1ℚ < q))
  (c′ : Tri (q′ < 1ℚ) (q′ ≡ 1ℚ) (1ℚ < q′))
  → atan-ext-aux q 0<q c ≤ℝ atan-ext-aux q′ 0<q′ c′
atan-ext-aux-mono q q′ 0<q 0<q′ q≤q′ (tri< q<1 _ _) (tri< q′<1 _ _) =
  ≤ℝ-resp-≈ (≈ℝ-refl {atanq q (<⇒≤ 0<q) (<⇒≤ q<1)})
    (atanq-irrel q′ (≤-trans (<⇒≤ 0<q) q≤q′) (<⇒≤ 0<q′)
      (<⇒≤ q′<1) (<⇒≤ q′<1))
    (atanq-mono q q′ (<⇒≤ 0<q) q≤q′ (<⇒≤ q<1) (<⇒≤ q′<1))
atan-ext-aux-mono q q′ 0<q 0<q′ q≤q′ (tri< q<1 _ _) (tri≈ _ q′≡1 _) =
  ≤ℝ-resp-≈ (≈ℝ-refl {atanq q (<⇒≤ 0<q) (<⇒≤ q<1)})
    (atanq-irrel q′ (≤-trans (<⇒≤ 0<q) q≤q′) (<⇒≤ 0<q′)
      (≤-reflexive q′≡1) (≤-reflexive q′≡1))
    (atanq-mono q q′ (<⇒≤ 0<q) q≤q′ (<⇒≤ q<1) (≤-reflexive q′≡1))
atan-ext-aux-mono q q′ 0<q 0<q′ q≤q′ (tri≈ _ q≡1 _) (tri< q′<1 _ _) =
  ≤ℝ-resp-≈ (≈ℝ-refl {atanq q (<⇒≤ 0<q) (≤-reflexive q≡1)})
    (atanq-irrel q′ (≤-trans (<⇒≤ 0<q) q≤q′) (<⇒≤ 0<q′)
      (<⇒≤ q′<1) (<⇒≤ q′<1))
    (atanq-mono q q′ (<⇒≤ 0<q) q≤q′ (≤-reflexive q≡1) (<⇒≤ q′<1))
atan-ext-aux-mono q q′ 0<q 0<q′ q≤q′ (tri≈ _ q≡1 _) (tri≈ _ q′≡1 _) =
  ≤ℝ-resp-≈ (≈ℝ-refl {atanq q (<⇒≤ 0<q) (≤-reflexive q≡1)})
    (atanq-irrel q′ (≤-trans (<⇒≤ 0<q) q≤q′) (<⇒≤ 0<q′)
      (≤-reflexive q′≡1) (≤-reflexive q′≡1))
    (atanq-mono q q′ (<⇒≤ 0<q) q≤q′ (≤-reflexive q≡1) (≤-reflexive q′≡1))
atan-ext-aux-mono q q′ 0<q 0<q′ q≤q′ (tri< q<1 _ _) (tri> _ _ 1<q′) =
  atanq-cross q (<⇒≤ 0<q) (<⇒≤ q<1) q′ 1<q′
atan-ext-aux-mono q q′ 0<q 0<q′ q≤q′ (tri≈ _ q≡1 _) (tri> _ _ 1<q′) =
  atanq-cross q (<⇒≤ 0<q) (≤-reflexive q≡1) q′ 1<q′
atan-ext-aux-mono q q′ 0<q 0<q′ q≤q′ (tri> _ _ 1<q) (tri< q′<1 _ _) =
  ⊥-elim (contra-high q q′ 1<q (<⇒≤ q′<1) q≤q′)
atan-ext-aux-mono q q′ 0<q 0<q′ q≤q′ (tri> _ _ 1<q) (tri≈ _ q′≡1 _) =
  ⊥-elim (contra-high q q′ 1<q (≤-reflexive q′≡1) q≤q′)
atan-ext-aux-mono q q′ 0<q 0<q′ q≤q′ (tri> _ _ 1<q) (tri> _ _ 1<q′) =
  above-mono q q′ 1<q 1<q′ q≤q′

-- The extension is monotone in the positive base, with the branch taken
-- from the comparison with one.
--
-- 推广关于正底数单调，分支取自与一的比较。
atan-ext-mono : (q q′ : ℚ) (0<q : 0ℚ < q) (0<q′ : 0ℚ < q′) (q≤q′ : q ≤ q′)
              → atan-ext q 0<q ≤ℝ atan-ext q′ 0<q′
atan-ext-mono q q′ 0<q 0<q′ q≤q′ =
  atan-ext-aux-mono q q′ 0<q 0<q′ q≤q′ (<-cmp q 1ℚ) (<-cmp q′ 1ℚ)

------------------------------------------------------------------------
-- Monotonicity of the total arctangent
--
-- 全域反正切的单调性

-- A base equal to zero cannot be followed by a negative base, because
-- the order would put zero strictly below itself.
--
-- 等于零的底数之后不可能跟负数底数，否则序会使零严格低于自身。
contra-low : (q q′ : ℚ) (q≡0 : q ≡ 0ℚ) (q′<0 : q′ < 0ℚ) (q≤q′ : q ≤ q′) → ⊥
contra-low q q′ q≡0 q′<0 q≤q′ =
  <-irrefl refl (≤-<-trans (subst (λ z → z ≤ q′) q≡0 q≤q′) q′<0)

-- A positive base cannot be followed by a negative one.
--
-- 正的底数之后不可能跟负数底数。
contra-cross : (q q′ : ℚ) (0<q : 0ℚ < q) (q′<0 : q′ < 0ℚ) (q≤q′ : q ≤ q′) → ⊥
contra-cross q q′ 0<q q′<0 q≤q′ = <-asym (<-≤-trans 0<q q≤q′) q′<0

-- A positive base cannot be followed by one equal to zero.
--
-- 正的底数之后不可能跟等于零的底数。
contra-mid : (q q′ : ℚ) (0<q : 0ℚ < q) (q′≡0 : q′ ≡ 0ℚ) (q≤q′ : q ≤ q′) → ⊥
contra-mid q q′ 0<q q′≡0 q≤q′ =
  <-irrefl refl (subst (λ z → 0ℚ < z) q′≡0 (<-≤-trans 0<q q≤q′))

-- The branch chosen by the sign of the argument is monotone. On the
-- negative side both bases are negated, so the order reverses twice and
-- the extension law applies; across zero the negated extension is at
-- most zero while the extension is non negative; the impossible
-- combinations are eliminated.
--
-- 由自变量符号选定的分支单调。负侧两个底数都取负，故序反转两次后适用
-- 推广定律；跨越零时取负的推广至多为零而推广本身非负；不可能的组合
-- 直接消去。
atan-all-aux-mono : (q q′ : ℚ) (q≤q′ : q ≤ q′)
  (c : Tri (q < 0ℚ) (q ≡ 0ℚ) (0ℚ < q))
  (c′ : Tri (q′ < 0ℚ) (q′ ≡ 0ℚ) (0ℚ < q′))
  → atan-all-aux q c ≤ℝ atan-all-aux q′ c′
atan-all-aux-mono q q′ q≤q′ (tri< q<0 _ _) (tri< q′<0 _ _) =
  ≤ℝ-neg {x = atan-ext (- q′) (zero<neg q′ q′<0)}
    {y = atan-ext (- q) (zero<neg q q<0)}
    (atan-ext-mono (- q′) (- q) (zero<neg q′ q′<0) (zero<neg q q<0)
      (neg-antimono-≤ q≤q′))
atan-all-aux-mono q q′ q≤q′ (tri< q<0 _ _) (tri≈ _ q′≡0 _) =
  neg-atan-le-zero (- q) (zero<neg q q<0)
atan-all-aux-mono q q′ q≤q′ (tri< q<0 _ _) (tri> _ _ 0<q′) =
  ≤ℝ-trans (neg-atan-le-zero (- q) (zero<neg q q<0))
    (atan-ext-nonNeg q′ 0<q′ (<-cmp q′ 1ℚ))
atan-all-aux-mono q q′ q≤q′ (tri≈ _ q≡0 _) (tri< q′<0 _ _) =
  ⊥-elim (contra-low q q′ q≡0 q′<0 q≤q′)
atan-all-aux-mono q q′ q≤q′ (tri≈ _ q≡0 _) (tri≈ _ q′≡0 _) = ≤ℝ-refl
atan-all-aux-mono q q′ q≤q′ (tri≈ _ q≡0 _) (tri> _ _ 0<q′) =
  atan-ext-nonNeg q′ 0<q′ (<-cmp q′ 1ℚ)
atan-all-aux-mono q q′ q≤q′ (tri> _ _ 0<q) (tri< q′<0 _ _) =
  ⊥-elim (contra-cross q q′ 0<q q′<0 q≤q′)
atan-all-aux-mono q q′ q≤q′ (tri> _ _ 0<q) (tri≈ _ q′≡0 _) =
  ⊥-elim (contra-mid q q′ 0<q q′≡0 q≤q′)
atan-all-aux-mono q q′ q≤q′ (tri> _ _ 0<q) (tri> _ _ 0<q′) =
  atan-ext-mono q q′ 0<q 0<q′ q≤q′

-- The total arctangent is monotone on all rationals, with the branch
-- taken from the comparison with zero.
--
-- 全域反正切在全部有理数上单调，分支取自与零的比较。
atan-all-mono : (q q′ : ℚ) → q ≤ q′ → atan-all q ≤ℝ atan-all q′
atan-all-mono q q′ q≤q′ =
  atan-all-aux-mono q q′ q≤q′ (<-cmp q 0ℚ) (<-cmp q′ 0ℚ)
