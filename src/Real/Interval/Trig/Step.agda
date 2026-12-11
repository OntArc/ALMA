------------------------------------------------------------------------
-- Cosine step factors: the two quotient increments of one cosine step
--
-- 余弦步因子：一次余弦步的两个商增量
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Step where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; s≤s; z≤n)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _*_; _-_; _+_; -_; Positive)
open import Data.Rational.Base using (_÷_; positive)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; *-assoc; *-zeroˡ; *-identityˡ; *-identityʳ
  ; *-comm; +-mono-≤; +-comm; +-identityˡ; +-identityʳ; +-inverseʳ
  ; neg-antimono-≤; *-distribʳ-+; *-distribˡ-+; neg-distribˡ-*; neg-distribʳ-*
  ; <⇒≤; <-irrefl; ≤-<-trans; positive⁻¹; pos*pos⇒pos)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; trans; subst; subst₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using
  (0<1; neg-involutive; neg-0; sub-add-split; cancel-common; sub-cancel-common
  ; swap-mid; neg-sub)
open import Real using
  (embed; 2ℚ; 0<embed; embed-+-hom; embed-*-hom; embed-mono-≤; embed-suc-pos)
open import Real.IntervalEquiv using (recip≤1; 1≤embed-suc)
open import Real.Interval.Exp.Core using
  (term; term-suc; div-suc-nonNeg; sucNonZero; sub-nonNeg)
open import Real.Interval.Exp.Order using (div-mono; term-mono)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.OrderLe using (sub-mono)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Rational using
  (powQ; powQ-suc; ÷-cancel; tri-elim; *-<-mono-right; plus-diff)
open import Real.Interval.Trig.Term using (cosIdx-eq;
  cosIdx; cosAbs; cosAbs-nonNeg; cosStep-third; cosStep-fourth; cosStep-num
  ; cosStep-ratio-three; cosStep-ratio-four; powQ-nonNeg)

------------------------------------------------------------------------
-- Prefix negation
--
-- 前缀取负

-- Prefix negation, named so that ring lemmas can be applied to it.
--
-- 前缀取负，命名后可直接作用于各条环引理。
neg : ℚ → ℚ
neg x = -_ x

------------------------------------------------------------------------
-- Quotient increments of the exponential term
--
-- 指数通项的商增量

-- One quotient increment of the exponential term, at the index the
-- cosine recurrence needs.
--
-- 指数通项的一个商增量，取余弦递推所需的下标。
cosStepDiv : (x : ℚ) (k : ℕ) → ℚ
cosStepDiv x k = _÷_ x (embed (suc k)) {{sucNonZero k}}

------------------------------------------------------------------------
-- The cosine step factor
--
-- 余弦步因子

-- The two successive quotient increments of one cosine step. The two
-- denominators are the odd and even increments after the doubled index,
-- so the factor depends on the base only.
--
-- 一次余弦步的两个相继商增量。两个分母是倍下标之后的奇数与偶数增量，
-- 因此该因子只依赖底数。
cosStepA : ℚ → ℕ → ℚ
cosStepA x j = cosStepDiv x (suc (suc (cosIdx j))) *
               cosStepDiv x (suc (suc (suc (cosIdx j))))

------------------------------------------------------------------------
-- The coefficient advances by the step factor
--
-- 系数按步因子前进

-- Two successive increments compose to a single multiplication by the
-- step factor. The quotient algebra is the associativity of the product
-- alone, so the identity is definitional after the two recurrences.
--
-- 两个相继增量合成为乘一次步因子。商代数只需乘法的结合律，故两次递推
-- 之后该恒等式仅剩定义。
cosAbs-pair : (x : ℚ) (j : ℕ)
            → cosAbs x (suc (suc j)) ≡ cosAbs x (suc j) * cosStepA x j
cosAbs-pair x j = sym (begin
  cosAbs x (suc j) * cosStepA x j
    ≡⟨ sym (*-assoc (term x (suc (suc (cosIdx j))))
         (cosStepDiv x (suc (suc (cosIdx j))))
         (cosStepDiv x (suc (suc (suc (cosIdx j)))))) ⟩
  (term x (suc (suc (cosIdx j))) *
   cosStepDiv x (suc (suc (cosIdx j)))) *
    cosStepDiv x (suc (suc (suc (cosIdx j))))
    ≡⟨ cong (λ z → z * cosStepDiv x (suc (suc (suc (cosIdx j)))))
       (term-suc x (suc (suc (cosIdx j)))) ⟩
  term x (suc (suc (suc (cosIdx j)))) *
    cosStepDiv x (suc (suc (suc (cosIdx j))))
    ≡⟨ term-suc x (suc (suc (suc (cosIdx j)))) ⟩
  term x (suc (suc (suc (suc (cosIdx j)))))
    ≡⟨⟩
  cosAbs x (suc (suc j))
    ∎)

------------------------------------------------------------------------
-- Non-negativity of the step factor
--
-- 步因子的非负性

-- Each quotient increment is non-negative for a non-negative base, and a
-- product of two non-negatives is non-negative.
--
-- 非负底数下每个商增量非负，两个非负之积非负。
cosStepA-nonNeg : (x : ℚ) (0≤x : 0ℚ ≤ x) (j : ℕ) → 0ℚ ≤ cosStepA x j
cosStepA-nonNeg x 0≤x j =
  subst (λ z → z ≤ cosStepA x j) (*-zeroˡ 0ℚ)
    (*-mono-≤-nonNeg {a = 0ℚ}
      {a' = cosStepDiv x (suc (suc (cosIdx j)))}
      {b = 0ℚ}
      {b' = cosStepDiv x (suc (suc (suc (cosIdx j))))}
      (≤-refl {0ℚ})
      (div-suc-nonNeg x 0≤x (suc (suc (cosIdx j))))
      (≤-refl {0ℚ})
      (div-suc-nonNeg x 0≤x (suc (suc (suc (cosIdx j))))))

------------------------------------------------------------------------
-- Monotonicity of the step factor
--
-- 步因子的单调性

-- The step factor grows with the base, because each quotient increment
-- does.
--
-- 步因子随底数增大，因为每个商增量都如此。
cosStepA-mono : (q p : ℚ) (0≤q : 0ℚ ≤ q) (q≤p : q ≤ p) (j : ℕ)
              → cosStepA q j ≤ cosStepA p j
cosStepA-mono q p 0≤q q≤p j =
  *-mono-≤-nonNeg
    (div-suc-nonNeg q 0≤q (suc (suc (cosIdx j))))
    (div-mono q p 0≤q q≤p (suc (suc (cosIdx j))))
    (div-suc-nonNeg q 0≤q (suc (suc (suc (cosIdx j)))))
    (div-mono q p 0≤q q≤p (suc (suc (suc (cosIdx j)))))

------------------------------------------------------------------------
-- The step factor is at most one
--
-- 步因子不大于一

-- One third is at most one, being the reciprocal of an increment of at
-- least one.
--
-- 三分之一不大于一，因为它是至少为一的增量的倒数。
cosStep-third≤1 : cosStep-third ≤ 1ℚ
cosStep-third≤1 = recip≤1 (embed 3) (1≤embed-suc 2) (sucNonZero 2)

-- The two ratio bounds multiply to one third exactly, so the step factor
-- is bounded by one third and hence by one.
--
-- 两条比值界相乘恰为三分之一，故步因子不超过三分之一，从而不超过一。
cosStepA-one : (x : ℚ) (0≤x : 0ℚ ≤ x) (x≤2 : x ≤ 2ℚ) (j : ℕ)
             → cosStepA x j ≤ 1ℚ
cosStepA-one x 0≤x x≤2 j =
  begin≤ (cosStepA x j)
    ≤⟨ *-mono-≤-nonNeg
         {a = cosStepDiv x (suc (suc (cosIdx j)))}
         {a' = 2ℚ * cosStep-third}
         {b = cosStepDiv x (suc (suc (suc (cosIdx j))))}
         {b' = 2ℚ * cosStep-fourth}
         (div-suc-nonNeg x 0≤x (suc (suc (cosIdx j))))
         (cosStep-ratio-three x 0≤x x≤2 (cosIdx j))
         (div-suc-nonNeg x 0≤x (suc (suc (suc (cosIdx j)))))
         (cosStep-ratio-four x 0≤x x≤2 (cosIdx j)) ⟩
         (2ℚ * cosStep-third) * (2ℚ * cosStep-fourth)
    ≤⟨ ≤-reflexive (sym cosStep-num) ⟩
         cosStep-third
    ≤⟨ cosStep-third≤1 ⟩
         1ℚ
    ≤∎

------------------------------------------------------------------------
-- The one-minus form of a product
--
-- 一减因子的乘积形式

-- Subtracting a factor and multiplying by a value agree once the product
-- is distributed.
--
-- 先减因子再乘值，与展开乘积后相减一致。
one-sub-mul : (A c : ℚ) → (1ℚ - A) * c ≡ c - A * c
one-sub-mul A c = begin
  (1ℚ - A) * c
    ≡⟨ *-distribʳ-+ c 1ℚ (neg A) ⟩
  1ℚ * c + (neg A) * c
    ≡⟨ cong (λ z → z + (neg A) * c) (*-identityˡ c) ⟩
  c + (neg A) * c
    ≡⟨ cong (c +_) (sym (neg-distribˡ-* A c)) ⟩
  c + neg (A * c)
    ≡⟨⟩
  c - A * c
    ∎

------------------------------------------------------------------------
-- The one-minus factors are ordered
--
-- 一减因子之间的次序

-- The gap from the step factor to one is non-negative, because the factor
-- stays below one.
--
-- 步因子到一的间隙非负，因为因子始终在一以下。
gap-nonNeg : (x : ℚ) (0≤x : 0ℚ ≤ x) (x≤2 : x ≤ 2ℚ) (j : ℕ)
           → 0ℚ ≤ 1ℚ - cosStepA x j
gap-nonNeg x 0≤x x≤2 j =
  begin≤ 0ℚ
    ≤⟨ ≤-reflexive (sym (+-inverseʳ 1ℚ)) ⟩
         1ℚ + (neg 1ℚ)
    ≤⟨ +-mono-≤ (≤-refl {1ℚ})
         (neg-antimono-≤ (cosStepA-one x 0≤x x≤2 j)) ⟩
         1ℚ + (neg (cosStepA x j))
    ≤∎

------------------------------------------------------------------------
-- Power cross monotonicity
--
-- 幂交叉单调性

-- A product of two non-negative rationals is non-negative.
--
-- 两个非负有理数之积非负。
mul-nonNeg : (a b : ℚ) → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
mul-nonNeg a b 0≤a 0≤b =
  ≤-trans (≤-reflexive (sym (*-zeroˡ b)))
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = a} {b = b} {b' = b}
      (≤-refl {0ℚ}) 0≤a 0≤b (≤-refl {b}))

-- The power is monotone in its base on the non-negative side.
--
-- 在非负一侧，幂关于底数单调。
powQ-base-mono : (q p : ℚ) (0≤q : 0ℚ ≤ q) (q≤p : q ≤ p) (n : ℕ)
               → powQ q n ≤ powQ p n
powQ-base-mono q p 0≤q q≤p zero = ≤-refl
powQ-base-mono q p 0≤q q≤p (suc n) =
  begin≤ (powQ q (suc n))
    ≈⟨ powQ-suc q n ⟩
  q * powQ q n
    ≤⟨ *-mono-≤-nonNeg 0≤q q≤p (powQ-nonNeg q 0≤q n)
         (powQ-base-mono q p 0≤q q≤p n) ⟩
  p * powQ p n
    ≈⟨ sym (powQ-suc p n) ⟩
  powQ p (suc n)
  ≤∎

-- A difference multiplied on the right distributes over its subtrahend.
--
-- 差式右乘把减项分配进各乘积。
mul-subʳ : (A B C : ℚ) → (B - C) * A ≡ B * A - C * A
mul-subʳ A B C = begin
  (B - C) * A           ≡⟨ *-distribʳ-+ A B (neg C) ⟩
  B * A + (neg C) * A   ≡⟨ cong (λ z → B * A + z) (sym (neg-distribˡ-* C A)) ⟩
  B * A + neg (C * A)   ≡⟨⟩
  B * A - C * A         ∎

-- A difference multiplied on the left distributes likewise.
--
-- 差式左乘同样分配。
mul-subˡ : (A B C : ℚ) → A * (B - C) ≡ A * B - A * C
mul-subˡ A B C = begin
  A * (B - C)           ≡⟨ *-distribˡ-+ A B (neg C) ⟩
  A * B + A * neg C     ≡⟨ cong (λ z → A * B + z) (sym (neg-distribʳ-* A C)) ⟩
  A * B + neg (A * C)   ≡⟨⟩
  A * B - A * C         ∎

-- The next power cumulant of the smaller base stays within four times the
-- current difference of powers.
--
-- 较小底数的下一步幂增量不超过当前幂差的四倍。
pow-cross-le : (R Q : ℚ) (m : ℕ) (0≤Q : 0ℚ ≤ Q) (Q≤R : Q ≤ R) (Q≤4 : Q ≤ embed 4)
             → powQ Q (suc m) * (R - Q)
               ≤ embed 4 * (powQ R (suc m) - powQ Q (suc m))
pow-cross-le R Q zero 0≤Q Q≤R Q≤4 =
  begin≤ (powQ Q (suc zero) * (R - Q))
    ≈⟨ cong (λ z → z * (R - Q)) (*-identityʳ Q) ⟩
  Q * (R - Q)
    ≤⟨ *-mono-≤-nonNeg 0≤Q Q≤4 (sub-nonNeg Q R Q≤R) (≤-refl {R - Q}) ⟩
  embed 4 * (R - Q)
    ≈⟨ cong (λ z → embed 4 * z)
         (sym (cong₂ _-_ (*-identityʳ R) (*-identityʳ Q))) ⟩
  embed 4 * (powQ R (suc zero) - powQ Q (suc zero))
  ≤∎
pow-cross-le R Q (suc m) 0≤Q Q≤R Q≤4 =
  begin≤ (powQ Q (suc (suc m)) * (R - Q))
    ≈⟨ cong (λ z → z * (R - Q)) (powQ-suc Q (suc m)) ⟩
  (Q * powQ Q (suc m)) * (R - Q)
    ≈⟨ *-assoc Q (powQ Q (suc m)) (R - Q) ⟩
  Q * (powQ Q (suc m) * (R - Q))
    ≤⟨ *-mono-≤-nonNeg 0≤Q Q≤R
         (mul-nonNeg (powQ Q (suc m)) (R - Q)
           (powQ-nonNeg Q 0≤Q (suc m)) (sub-nonNeg Q R Q≤R))
         (pow-cross-le R Q m 0≤Q Q≤R Q≤4) ⟩
  R * (embed 4 * (powQ R (suc m) - powQ Q (suc m)))
    ≈⟨ sym (*-assoc R (embed 4) (powQ R (suc m) - powQ Q (suc m))) ⟩
  (R * embed 4) * (powQ R (suc m) - powQ Q (suc m))
    ≈⟨ cong (λ z → z * (powQ R (suc m) - powQ Q (suc m)))
         (*-comm R (embed 4)) ⟩
  (embed 4 * R) * (powQ R (suc m) - powQ Q (suc m))
    ≈⟨ *-assoc (embed 4) R (powQ R (suc m) - powQ Q (suc m)) ⟩
  embed 4 * (R * (powQ R (suc m) - powQ Q (suc m)))
    ≈⟨ cong (λ z → embed 4 * z)
         (mul-subˡ R (powQ R (suc m)) (powQ Q (suc m))) ⟩
  embed 4 * (R * powQ R (suc m) - R * powQ Q (suc m))
    ≤⟨ *-mono-≤-nonNeg (≤-trans 0≤Q Q≤4) (≤-refl {embed 4})
         (sub-nonNeg (R * powQ Q (suc m)) (R * powQ R (suc m))
           (*-mono-≤-nonNeg (≤-trans 0≤Q Q≤R)
             (≤-refl {R})
             (powQ-nonNeg Q 0≤Q (suc m))
             (powQ-base-mono Q R 0≤Q Q≤R (suc m))))
         (sub-mono (≤-refl {R * powQ R (suc m)})
           (*-mono-≤-nonNeg 0≤Q Q≤R
             (powQ-nonNeg Q 0≤Q (suc m)) (≤-refl {powQ Q (suc m)}))) ⟩
  embed 4 * (powQ R (suc (suc m)) - powQ Q (suc (suc m)))
  ≤∎

------------------------------------------------------------------------
-- Splitting the difference of successive powers
--
-- 相继幂差的分解

-- The difference of two successive powers splits into the scaled previous
-- difference plus the cross product of the smaller power with the base gap.
--
-- 两个相继幂之差分解为前一差式的倍乘与较小幂对底数间隙的交叉积之和。
pow-succ-split : (R Q : ℚ) (m : ℕ)
  → powQ R (suc (suc m)) - powQ Q (suc (suc m))
    ≡ R * (powQ R (suc m) - powQ Q (suc m)) + powQ Q (suc m) * (R - Q)
pow-succ-split R Q m = begin
  powQ R (suc (suc m)) - powQ Q (suc (suc m))
    ≡⟨⟩
  R * powQ R (suc m) - Q * powQ Q (suc m)
    ≡⟨ sym (cancel-common (R * powQ R (suc m)) (Q * powQ Q (suc m))
         (R * powQ Q (suc m))) ⟩
  (R * powQ R (suc m) + R * powQ Q (suc m))
    - (Q * powQ Q (suc m) + R * powQ Q (suc m))
    ≡⟨ cong (λ z → (R * powQ R (suc m) + R * powQ Q (suc m)) - z)
         (+-comm (Q * powQ Q (suc m)) (R * powQ Q (suc m))) ⟩
  (R * powQ R (suc m) + R * powQ Q (suc m))
    - (R * powQ Q (suc m) + Q * powQ Q (suc m))
    ≡⟨ sub-add-split (R * powQ R (suc m)) (R * powQ Q (suc m))
         (R * powQ Q (suc m)) (Q * powQ Q (suc m)) ⟩
  (R * powQ R (suc m) - R * powQ Q (suc m))
    + (R * powQ Q (suc m) - Q * powQ Q (suc m))
    ≡⟨ cong₂ _+_ (sym (mul-subˡ R (powQ R (suc m)) (powQ Q (suc m))))
         (sym (trans (*-comm (powQ Q (suc m)) (R - Q))
           (mul-subʳ (powQ Q (suc m)) R Q))) ⟩
  R * (powQ R (suc m) - powQ Q (suc m)) + powQ Q (suc m) * (R - Q)
  ∎

-- The difference of successive powers contracts by at most a factor eight,
-- on bases within two.
--
-- 在不超过二的底数上，相继幂差的收缩因子至多为八。
pow-diff-succ-le : (R Q : ℚ) (m : ℕ) (0≤Q : 0ℚ ≤ Q) (Q≤R : Q ≤ R)
                   (Q≤4 : Q ≤ embed 4) (R≤4 : R ≤ embed 4)
  → powQ R (suc (suc m)) - powQ Q (suc (suc m))
    ≤ embed 8 * (powQ R (suc m) - powQ Q (suc m))
pow-diff-succ-le R Q m 0≤Q Q≤R Q≤4 R≤4 =
  begin≤ (powQ R (suc (suc m)) - powQ Q (suc (suc m)))
    ≤⟨ ≤-reflexive (pow-succ-split R Q m) ⟩
  R * (powQ R (suc m) - powQ Q (suc m)) + powQ Q (suc m) * (R - Q)
    ≤⟨ +-mono-≤
         (*-mono-≤-nonNeg (≤-trans 0≤Q Q≤R) R≤4
           (sub-nonNeg (powQ Q (suc m)) (powQ R (suc m))
             (powQ-base-mono Q R 0≤Q Q≤R (suc m)))
           (≤-refl {powQ R (suc m) - powQ Q (suc m)}))
         (pow-cross-le R Q m 0≤Q Q≤R Q≤4) ⟩
  embed 4 * (powQ R (suc m) - powQ Q (suc m))
    + embed 4 * (powQ R (suc m) - powQ Q (suc m))
    ≈⟨ sym (*-distribʳ-+ (powQ R (suc m) - powQ Q (suc m)) (embed 4) (embed 4)) ⟩
  (embed 4 + embed 4) * (powQ R (suc m) - powQ Q (suc m))
    ≈⟨ cong (λ z → z * (powQ R (suc m) - powQ Q (suc m)))
         (sym (embed-+-hom 4 4)) ⟩
  embed 8 * (powQ R (suc m) - powQ Q (suc m))
  ≤∎

------------------------------------------------------------------------
-- Cross-multiplied term identity
--
-- 通项的叉乘恒等式

-- The step quotient cancels against its own denominator.
--
-- 步商与其自身分母相消。
div-cancel-step : (a : ℚ) (k : ℕ) → cosStepDiv a k * embed (suc k) ≡ a
div-cancel-step a k = ÷-cancel a (embed (suc k)) {{sucNonZero k}}

-- Factorial of the embeddings, the common denominator of the cosine term.
--
-- 各嵌入的阶乘，即余弦通项的公共分母。
cosFact : ℕ → ℚ
cosFact zero    = 1ℚ
cosFact (suc k) = embed (suc k) * cosFact k

-- The cosine term times its common denominator is the matching power.
--
-- 余弦通项与其公共分母之积等于对应的幂。
term-pow-fact : (q : ℚ) (k : ℕ) → term q k * cosFact k ≡ powQ q k
term-pow-fact q zero = *-identityʳ 1ℚ
term-pow-fact q (suc k) = begin
  term q (suc k) * cosFact (suc k)
    ≡⟨⟩
  (term q k * cosStepDiv q k) * (embed (suc k) * cosFact k)
    ≡⟨ cong ((term q k * cosStepDiv q k) *_) (*-comm (embed (suc k)) (cosFact k)) ⟩
  (term q k * cosStepDiv q k) * (cosFact k * embed (suc k))
    ≡⟨ swap-mid (term q k) (cosStepDiv q k) (cosFact k) (embed (suc k)) ⟩
  (term q k * cosFact k) * (cosStepDiv q k * embed (suc k))
    ≡⟨ cong₂ _*_ (term-pow-fact q k) (div-cancel-step q k) ⟩
  powQ q k * q
    ≡⟨ *-comm (powQ q k) q ⟩
  q * powQ q k
    ≡⟨⟩
  powQ q (suc k) ∎
------------------------------------------------------------------------
-- Cancelling a positive factor on the right
--
-- 右端正因子的消去

-- A positive factor can be cancelled from an inequality.
--
-- 不等式两端的正因子可以消去。
le-cancel-pos : (a b p : ℚ) → 0ℚ < p → a * p ≤ b * p → a ≤ b
le-cancel-pos a b p 0<p h = tri-elim a b
  (λ a<b → <⇒≤ a<b)
  (λ a≡b → ≤-reflexive a≡b)
  (λ b<a → ⊥-elim (<-irrefl refl (≤-<-trans h (*-<-mono-right b a p b<a 0<p))))

------------------------------------------------------------------------
-- Denomination indices of one cosine step
--
-- 一次余弦步的分母下标

-- The two indices whose embedding denominators one cosine step divides by.
--
-- 一次余弦步所除的嵌入分母对应的两个下标。
cosK1 : (j : ℕ) → ℕ
cosK1 j = suc (suc (cosIdx j))

-- The second denominator index, one step past the first.
--
-- 第二个分母下标，比第一个再进一位。
cosK2 : (j : ℕ) → ℕ
cosK2 j = suc (suc (suc (cosIdx j)))

-- The product of those two denominators.
--
-- 该两个分母之积。
cosStepK : (j : ℕ) → ℚ
cosStepK j = embed (suc (cosK1 j)) * embed (suc (cosK2 j))

------------------------------------------------------------------------
-- The cosine step factor as a cross-multiplied square
--
-- 余弦步因子的叉乘平方形式

-- The step factor times the denominator product is the square of the base.
--
-- 步因子与分母之积相乘，等于底数的平方。
cosStepA-den : (x : ℚ) (j : ℕ) → cosStepA x j * cosStepK j ≡ x * x
cosStepA-den x j = begin
  cosStepA x j * cosStepK j
    ≡⟨⟩
  (cosStepDiv x (cosK1 j) * cosStepDiv x (cosK2 j)) * cosStepK j
    ≡⟨ swap-mid (cosStepDiv x (cosK1 j)) (cosStepDiv x (cosK2 j))
         (embed (suc (cosK1 j))) (embed (suc (cosK2 j))) ⟩
  (cosStepDiv x (cosK1 j) * embed (suc (cosK1 j)))
    * (cosStepDiv x (cosK2 j) * embed (suc (cosK2 j)))
    ≡⟨ cong₂ _*_ (div-cancel-step x (cosK1 j)) (div-cancel-step x (cosK2 j)) ⟩
  x * x ∎

-- One minus the step factor, cleared by the denominator product, is the gap
-- between that product and the square.
--
-- 一减步因子经分母之积通分后，是分母之积与平方之差。
one-sub-stepA : (x : ℚ) (j : ℕ) → (1ℚ - cosStepA x j) * cosStepK j ≡ cosStepK j - x * x
one-sub-stepA x j = begin
  (1ℚ - cosStepA x j) * cosStepK j
    ≡⟨ mul-subʳ (cosStepK j) 1ℚ (cosStepA x j) ⟩
  1ℚ * cosStepK j - cosStepA x j * cosStepK j
    ≡⟨ cong₂ (λ u v → u - v) (*-identityˡ (cosStepK j)) (cosStepA-den x j) ⟩
  cosStepK j - x * x ∎
------------------------------------------------------------------------
-- Recovering order from a nonnegative difference
--
-- 由非负差回到序

-- A nonnegative difference of the form b - a gives a ≤ b.
--
-- 形如 b - a 的非负差给出 a ≤ b。
le-of-nonNeg-diff : (a b : ℚ) → 0ℚ ≤ b - a → a ≤ b
le-of-nonNeg-diff a b 0≤diff =
  subst₂ _≤_ (+-identityʳ a) (plus-diff a b)
    (+-mono-≤ (≤-refl {a}) 0≤diff)

-- A nonpositive difference of the form a - b gives a ≤ b.
--
-- 形如 a - b 的非正差给出 a ≤ b。
le-of-nonPos-diff : (a b : ℚ) → a - b ≤ 0ℚ → a ≤ b
le-of-nonPos-diff a b a-b≤0 =
  le-of-nonNeg-diff a b
    (subst (λ z → 0ℚ ≤ z) (neg-sub a b)
      (subst (λ z → z ≤ neg (a - b)) (neg-0)
        (neg-antimono-≤ {a - b} {0ℚ} a-b≤0)))

------------------------------------------------------------------------
-- Subtraction of two differences
--
-- 两个差式之差

-- Subtracting one difference from another swaps the inner pair.
--
-- 两个差式相减，内层的一对操作数互换。
sub4 : (a b c d : ℚ) → (a - b) - (c - d) ≡ (a + d) - (b + c)
sub4 a b c d = begin
  (a - b) - (c - d)
    ≡⟨ cong ((a - b) +_) (neg-sub c d) ⟩
  (a - b) + (d - c)
    ≡⟨ sym (sub-add-split a b d c) ⟩
  (a + d) - (b + c) ∎

------------------------------------------------------------------------
-- The cleared gap of one cosine step
--
-- 一步余弦的消分母间隙

-- The term gap cleared by the denominator product is a power gap.
--
-- 通项差经分母之积通分后成为一个幂差。
pow-sub-form : (K x : ℚ) (m : ℕ)
  → powQ x m * (K - x) ≡ K * powQ x m - powQ x (suc m)
pow-sub-form K x m = begin
  powQ x m * (K - x)
    ≡⟨ *-comm (powQ x m) (K - x) ⟩
  (K - x) * powQ x m
    ≡⟨ mul-subʳ (powQ x m) K x ⟩
  K * powQ x m - x * powQ x m
    ≡⟨⟩
  K * powQ x m - powQ x (suc m) ∎

-- The difference of two cleared gaps is the scaled power gap less the
-- next power gap.
--
-- 两条消分母间隙之差等于缩放后的幂差再减去下一层幂差。
pow-gap-diff : (K R Q : ℚ) (m : ℕ)
  → powQ R m * (K - R) - powQ Q m * (K - Q)
  ≡ K * (powQ R m - powQ Q m) - (powQ R (suc m) - powQ Q (suc m))
pow-gap-diff K R Q m = begin
  powQ R m * (K - R) - powQ Q m * (K - Q)
    ≡⟨ cong₂ (λ u v → u - v) (pow-sub-form K R m) (pow-sub-form K Q m) ⟩
  (K * powQ R m - powQ R (suc m)) - (K * powQ Q m - powQ Q (suc m))
    ≡⟨ sub4 (K * powQ R m) (powQ R (suc m)) (K * powQ Q m) (powQ Q (suc m)) ⟩
  (K * powQ R m + powQ Q (suc m)) - (powQ R (suc m) + K * powQ Q m)
    ≡⟨ cong (λ z → (K * powQ R m + powQ Q (suc m)) - z)
         (+-comm (powQ R (suc m)) (K * powQ Q m)) ⟩
  (K * powQ R m + powQ Q (suc m)) - (K * powQ Q m + powQ R (suc m))
    ≡⟨ sub-add-split (K * powQ R m) (K * powQ Q m)
         (powQ Q (suc m)) (powQ R (suc m)) ⟩
  (K * powQ R m - K * powQ Q m) + (powQ Q (suc m) - powQ R (suc m))
    ≡⟨ cong₂ _+_ (sym (mul-subˡ K (powQ R m) (powQ Q m)))
         (sym (neg-sub (powQ R (suc m)) (powQ Q (suc m)))) ⟩
  K * (powQ R m - powQ Q m) + (-_ (powQ R (suc m) - powQ Q (suc m)))
    ≡⟨⟩
  K * (powQ R m - powQ Q m) - (powQ R (suc m) - powQ Q (suc m)) ∎

-- The cleared gaps are monotone in the base, on bases within two.
--
-- 在不超过二的底数上，消分母间隙关于底数单调。
pow-step-le : (R Q : ℚ) (m : ℕ) (0≤Q : 0ℚ ≤ Q) (Q≤R : Q ≤ R)
              (Q≤4 : Q ≤ embed 4) (R≤4 : R ≤ embed 4)
              (K : ℚ) (8≤K : embed 8 ≤ K)
  → powQ Q (suc m) * (K - Q) ≤ powQ R (suc m) * (K - R)
pow-step-le R Q m 0≤Q Q≤R Q≤4 R≤4 K 8≤K =
  le-of-nonNeg-diff (powQ Q (suc m) * (K - Q)) (powQ R (suc m) * (K - R))
    (subst (λ z → 0ℚ ≤ z) (sym (pow-gap-diff K R Q (suc m)))
      (sub-nonNeg (powQ R (suc (suc m)) - powQ Q (suc (suc m)))
        (K * (powQ R (suc m) - powQ Q (suc m)))
        (≤-trans (pow-diff-succ-le R Q m 0≤Q Q≤R Q≤4 R≤4)
          (*-mono-≤-nonNeg (<⇒≤ (0<embed 7)) 8≤K
            (sub-nonNeg (powQ Q (suc m)) (powQ R (suc m))
              (powQ-base-mono Q R 0≤Q Q≤R (suc m)))
            (≤-refl {powQ R (suc m) - powQ Q (suc m)})))))

------------------------------------------------------------------------
-- Powers of products and even powers
--
-- 乘积的幂与偶次幂

-- Powers are multiplicative in the base.
--
-- 幂关于底数乘性。
powQ-mul : (x y : ℚ) (n : ℕ) → powQ (x * y) n ≡ powQ x n * powQ y n
powQ-mul x y zero = sym (*-identityʳ 1ℚ)
powQ-mul x y (suc n) = begin
  powQ (x * y) (suc n)
    ≡⟨⟩
  (x * y) * powQ (x * y) n
    ≡⟨ cong ((x * y) *_) (powQ-mul x y n) ⟩
  (x * y) * (powQ x n * powQ y n)
    ≡⟨ swap-mid x y (powQ x n) (powQ y n) ⟩
  (x * powQ x n) * (y * powQ y n)
    ≡⟨⟩
  powQ x (suc n) * powQ y (suc n) ∎

-- Exponents add under one base.
--
-- 同一底数下指数可加。
powQ-add : (x : ℚ) (m n : ℕ) → powQ x (m +ℕ n) ≡ powQ x m * powQ x n
powQ-add x zero n = sym (*-identityˡ (powQ x n))
powQ-add x (suc m) n = begin
  powQ x (suc m +ℕ n)
    ≡⟨⟩
  x * powQ x (m +ℕ n)
    ≡⟨ cong (x *_) (powQ-add x m n) ⟩
  x * (powQ x m * powQ x n)
    ≡⟨ sym (*-assoc x (powQ x m) (powQ x n)) ⟩
  (x * powQ x m) * powQ x n
    ≡⟨⟩
  powQ x (suc m) * powQ x n ∎

-- A square power reads as the double exponent.
--
-- 平方幂即双倍指数。
powQ-sqr : (x : ℚ) (n : ℕ) → powQ (x * x) n ≡ powQ x (cosIdx n)
powQ-sqr x n = begin
  powQ (x * x) n
    ≡⟨ powQ-mul x x n ⟩
  powQ x n * powQ x n
    ≡⟨ sym (powQ-add x n n) ⟩
  powQ x (n +ℕ n)
    ≡⟨ cong (powQ x) (sym (cosIdx-eq n)) ⟩
  powQ x (cosIdx n) ∎

------------------------------------------------------------------------
-- Positivity of the clearing factors
--
-- 消分母因子的正性

-- The rational factorial is positive.
--
-- 有理阶乘为正。
cosFact-pos : (n : ℕ) → Positive (cosFact n)
cosFact-pos zero = positive 0<1
cosFact-pos (suc n) =
  subst (λ z → Positive z) (*-comm (cosFact n) (embed (suc n)))
    (pos*pos⇒pos (cosFact n) {{cosFact-pos n}} (embed (suc n)) {{embed-suc-pos}})

-- The denominator product of one cosine step is positive.
--
-- 一次余弦步的分母之积为正。
cosStepK-pos : (j : ℕ) → Positive (cosStepK j)
cosStepK-pos j =
  pos*pos⇒pos (embed (suc (cosK1 j))) {{embed-suc-pos}}
    (embed (suc (cosK2 j))) {{embed-suc-pos}}

-- A small natural number is below the successor triple of any index.
--
-- 小自然数低于任一下标的三重后继。
three≤ : (n : ℕ) → 3 ≤ℕ suc (suc (suc n))
three≤ n = s≤s (s≤s (s≤s z≤n))

-- The same bound for four.
--
-- 四的同型下界。
four≤ : (n : ℕ) → 4 ≤ℕ suc (suc (suc (suc n)))
four≤ n = s≤s (s≤s (s≤s (s≤s z≤n)))

-- The denominator product of one cosine step is at least eight.
--
-- 一次余弦步的分母之积不小于八。
cosStepK-lower : (j : ℕ) → embed 8 ≤ cosStepK j
cosStepK-lower j =
  subst (λ z → embed 8 ≤ z) (embed-*-hom (suc (cosK1 j)) (suc (cosK2 j)))
    (embed-mono-≤ (NP.≤-trans (NP.m≤m+n 8 4)
      (NP.*-mono-≤ (three≤ (cosIdx j)) (four≤ (cosIdx j)))))

------------------------------------------------------------------------
-- The cleared gap between two cosine terms
--
-- 两条余弦通项之间的消分母间隙

-- A square base stays below the fourth denominator once the base is
-- within two.
--
-- 底数不超过二时，其平方不超过第四个分母。
sq-le-four : (x : ℚ) (0≤x : 0ℚ ≤ x) (x≤2 : x ≤ 2ℚ) → x * x ≤ embed 4
sq-le-four x 0≤x x≤2 =
  ≤-trans (*-mono-≤-nonNeg 0≤x x≤2 0≤x x≤2)
    (≤-reflexive (sym (embed-*-hom 2 2)))

-- Associating a product of two products into one product and a tail.
--
-- 两个乘积之积重排为一个乘积与一个尾因子。
triple-assoc : (a b c d : ℚ) → (a * b) * (c * d) ≡ (a * (b * c)) * d
triple-assoc a b c d = begin
  (a * b) * (c * d)
    ≡⟨ sym (*-assoc (a * b) c d) ⟩
  ((a * b) * c) * d
    ≡⟨ cong (λ z → z * d) (*-assoc a b c) ⟩
  (a * (b * c)) * d ∎

-- Rotating a product so that the middle factor moves inside.
--
-- 旋转乘积，使中间因子移到内层。
mul-rotate : (a P K : ℚ) → (a * P) * K ≡ P * (a * K)
mul-rotate a P K = begin
  (a * P) * K
    ≡⟨ *-assoc a P K ⟩
  a * (P * K)
    ≡⟨ cong (a *_) (*-comm P K) ⟩
  a * (K * P)
    ≡⟨ sym (*-assoc a K P) ⟩
  (a * K) * P
    ≡⟨ *-comm (a * K) P ⟩
  P * (a * K) ∎

-- A difference of a factor against its scaled copy.
--
-- 一个因子与其缩放副本之差。
cleared-diff : (c A : ℚ) → c - c * A ≡ (1ℚ - A) * c
cleared-diff c A = begin
  c - c * A
    ≡⟨ cong (λ z → c - z) (*-comm c A) ⟩
  c - A * c
    ≡⟨ sym (one-sub-mul A c) ⟩
  (1ℚ - A) * c ∎

-- The reversed difference as the negation of the cleared one.
--
-- 反向之差即消分母式的取负。
neg-cleared-diff : (c A : ℚ) → c * A - c ≡ neg ((1ℚ - A) * c)
neg-cleared-diff c A = begin
  c * A - c
    ≡⟨ sym (neg-sub c (c * A)) ⟩
  neg (c - c * A)
    ≡⟨ cong neg (cleared-diff c A) ⟩
  neg ((1ℚ - A) * c) ∎

-- The tail difference of a cosine step is the difference of the cleared
-- gaps, up to order.
--
-- 一步余弦的尾部差, 在序的意义上即两条消分母间隙之差。
stepA-sub-form : (c_r c_q A_r A_q : ℚ)
  → (c_r - c_q) - (c_r * A_r - c_q * A_q)
    ≡ (1ℚ - A_r) * c_r - (1ℚ - A_q) * c_q
stepA-sub-form c_r c_q A_r A_q = begin
  (c_r - c_q) - (c_r * A_r - c_q * A_q)
    ≡⟨ sub4 c_r c_q (c_r * A_r) (c_q * A_q) ⟩
  (c_r + c_q * A_q) - (c_q + c_r * A_r)
    ≡⟨ cong (λ z → z - (c_q + c_r * A_r)) (+-comm c_r (c_q * A_q)) ⟩
  (c_q * A_q + c_r) - (c_q + c_r * A_r)
    ≡⟨ sub-add-split (c_q * A_q) c_q c_r (c_r * A_r) ⟩
  (c_q * A_q - c_q) + (c_r - c_r * A_r)
    ≡⟨ +-comm (c_q * A_q - c_q) (c_r - c_r * A_r) ⟩
  (c_r - c_r * A_r) + (c_q * A_q - c_q)
    ≡⟨ cong₂ _+_ (cleared-diff c_r A_r) (neg-cleared-diff c_q A_q) ⟩
  (1ℚ - A_r) * c_r + neg ((1ℚ - A_q) * c_q)
    ≡⟨⟩
  (1ℚ - A_r) * c_r - (1ℚ - A_q) * c_q ∎

-- A comparison of the cleared gaps yields the comparison of the tail
-- differences.
--
-- 消分母间隙的比较给出尾部差的比较。
stepA-diff : (c_r c_q A_r A_q : ℚ)
  → (1ℚ - A_q) * c_q ≤ (1ℚ - A_r) * c_r
  → c_r * A_r - c_q * A_q ≤ c_r - c_q
stepA-diff c_r c_q A_r A_q h =
  le-of-nonNeg-diff (c_r * A_r - c_q * A_q) (c_r - c_q)
    (subst (λ z → 0ℚ ≤ z) (sym (stepA-sub-form c_r c_q A_r A_q))
      (sub-nonNeg ((1ℚ - A_q) * c_q) ((1ℚ - A_r) * c_r) h))

-- Clearing both cosine tails by the common positive factor.
--
-- 用公共正因子消去两条余弦尾部。
stepA-cleared : (x : ℚ) (j : ℕ)
  → (1ℚ - cosStepA x j) * cosAbs x (suc j)
    * (cosFact (suc (suc (cosIdx j))) * cosStepK j)
  ≡ powQ (x * x) (suc j) * (cosStepK j - x * x)
stepA-cleared x j = begin
  ((1ℚ - cosStepA x j) * cosAbs x (suc j))
    * (cosFact (suc (suc (cosIdx j))) * cosStepK j)
    ≡⟨ triple-assoc (1ℚ - cosStepA x j) (cosAbs x (suc j))
         (cosFact (suc (suc (cosIdx j)))) (cosStepK j) ⟩
  ((1ℚ - cosStepA x j)
    * (cosAbs x (suc j) * cosFact (suc (suc (cosIdx j)))))
    * cosStepK j
    ≡⟨ cong (λ z → z * cosStepK j)
         (cong (λ w → (1ℚ - cosStepA x j) * w)
           (term-pow-fact x (suc (suc (cosIdx j))))) ⟩
  ((1ℚ - cosStepA x j) * powQ x (suc (suc (cosIdx j)))) * cosStepK j
    ≡⟨ mul-rotate (1ℚ - cosStepA x j) (powQ x (suc (suc (cosIdx j))))
         (cosStepK j) ⟩
  powQ x (suc (suc (cosIdx j))) * ((1ℚ - cosStepA x j) * cosStepK j)
    ≡⟨ cong (powQ x (suc (suc (cosIdx j))) *_) (one-sub-stepA x j) ⟩
  powQ x (suc (suc (cosIdx j))) * (cosStepK j - x * x)
    ≡⟨ cong (λ z → z * (cosStepK j - x * x)) (sym (powQ-sqr x (suc j))) ⟩
  powQ (x * x) (suc j) * (cosStepK j - x * x) ∎

-- The common clearing factor of one cosine step is positive.
--
-- 一次余弦步的公共消分母因子为正。
cosFact-stepK-pos : (j : ℕ)
  → 0ℚ < cosFact (suc (suc (cosIdx j))) * cosStepK j
cosFact-stepK-pos j =
  positive⁻¹ (cosFact (suc (suc (cosIdx j))) * cosStepK j)
    {{pos*pos⇒pos (cosFact (suc (suc (cosIdx j))))
       {{cosFact-pos (suc (suc (cosIdx j)))}} (cosStepK j) {{cosStepK-pos j}}}}

-- The cleared gap is monotone in the base across one cosine step.
--
-- 跨一步余弦，消分母间隙关于底数单调。
cosDiff-gap : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤2 : r ≤ 2ℚ)
              (j : ℕ)
  → (1ℚ - cosStepA q j) * cosAbs q (suc j)
  ≤ (1ℚ - cosStepA r j) * cosAbs r (suc j)
cosDiff-gap q r 0≤q q≤r r≤2 j =
  le-cancel-pos ((1ℚ - cosStepA q j) * cosAbs q (suc j))
    ((1ℚ - cosStepA r j) * cosAbs r (suc j))
    (cosFact (suc (suc (cosIdx j))) * cosStepK j)
    (cosFact-stepK-pos j)
    (subst₂ _≤_ (sym (stepA-cleared q j)) (sym (stepA-cleared r j))
      (pow-step-le (r * r) (q * q) j
        (mul-nonNeg q q 0≤q 0≤q)
        (*-mono-≤-nonNeg 0≤q q≤r 0≤q q≤r)
        (sq-le-four q 0≤q (≤-trans q≤r r≤2))
        (sq-le-four r (≤-trans 0≤q q≤r) r≤2)
        (cosStepK j) (cosStepK-lower j)))

-- The cosine terms decrease in the index, uniformly in the base pair.
--
-- 余弦通项关于下标递减，且对底数对一致。
cosDiff-dec : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (r≤2 : r ≤ 2ℚ)
              (j : ℕ)
  → cosAbs r (suc (suc j)) - cosAbs q (suc (suc j))
  ≤ cosAbs r (suc j) - cosAbs q (suc j)
cosDiff-dec q r 0≤q q≤r r≤2 j =
  subst (λ z → z - cosAbs q (suc (suc j))
          ≤ cosAbs r (suc j) - cosAbs q (suc j))
    (sym (cosAbs-pair r j))
    (subst (λ z → (cosAbs r (suc j) * cosStepA r j) - z
             ≤ cosAbs r (suc j) - cosAbs q (suc j))
      (sym (cosAbs-pair q j))
      (stepA-diff (cosAbs r (suc j)) (cosAbs q (suc j))
        (cosStepA r j) (cosStepA q j) (cosDiff-gap q r 0≤q q≤r r≤2 j)))
