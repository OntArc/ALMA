------------------------------------------------------------------------
-- Cosine at a rational point as an affine expression
--
-- 有理点余弦的仿射表达式
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosPoint where

open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s; pred)
  renaming (_≤_ to _≤ℕ_; _+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _-_; -_; _*_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; ≤-<-trans; +-identityˡ; +-assoc; +-inverseʳ
  ; neg-distrib-+; 0≤p⇒∣p∣≡p; *-identityˡ; *-zeroʳ; +-identityʳ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive; 0≤1)
open import Real using (ε; 0<ε; embed; CauchySeq)
open import Real.CauchyToInterval using
  (K; M; μ≤M; point; cauchy→realI; centre-cauchy→realI; centre-point)
open import Real.IntervalEquiv using (centre; n<2^n)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (_-ℝ_; negℝ; 0ℝ)
open import Real.Interval.Atan.Core using (altSum; sign)
open import Real.Interval.Bounded using (bound)
open import Real.Interval.Embed using (centre-embedℚ; embedℚ-cong)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.Core using (term)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.Node using
  (centre-add; centre-neg; centre-sub; centre-0ℝ)
open import Real.Interval.NegLaws using (negℝ-cong)
open import Real.Interval.Reasoning.Nat using (beginℕ≤_; _≤ℕ⟨_⟩_; _≤ℕ∎)
open import Real.Interval.Trig.Term using (cosAbs; cosIdx)
open import Real.Interval.Trig.Series using (altLimit; altSeq)
  renaming (cosPair to cosPairQ)
open import Real.Interval.Trig.Order using (cosq)
open import Real.Interval.Trig.CosSeqCore using (cosMod; cosTerm)
open import Real.Interval.Trig.CosCauchy using (cosLimit; cosPair-bound)
open import Real.Interval.Trig.CosCompare using (nonZero-of-one≤)
open import Real.Interval.Trig.CosRead using
  (cosAbs-point-pair; cumMod; μ≤cumMod; cumMod-mono≤; bound-point; cosAlt-point-f
  ; ≈ℝ-of-centre; mono-three-add)
open import Real.Interval.Trig.Limit using
  (n<K; centre-altLimit; altLimit-cong-eq)
open import Real.Interval.Trig.Zero using (cosAbs-zero-head; cosAbs-zero-suc)

------------------------------------------------------------------------
-- The common modulus
--
-- 共同模数

-- Adding three on both sides preserves the order.
--
-- 两侧同加三保持序。
add3 : (a b : ℕ) → a ≤ℕ b → 3 +ℕ a ≤ℕ 3 +ℕ b
add3 a b h = NP.+-mono-≤ {3} {3} {a} {b} NP.≤-refl h

-- The common modulus dominates the cosine modulus and the point modulus.
--
-- 共同模数同时支配余弦模数与点模数。
ν : ℕ → ℕ
ν k = (3 +ℕ cumMod cosMod k) +ℕ suc (suc k)

-- The cosine modulus at a level lies below the common modulus.
--
-- 某层的余弦模数落在共同模数之下。
ν≥base : (k : ℕ) → 3 +ℕ cosMod k ≤ℕ ν k
ν≥base k =
  NP.≤-trans (add3 (cosMod k) (cumMod cosMod k) (μ≤cumMod cosMod k))
    (NP.m≤m+n (3 +ℕ cumMod cosMod k) (suc (suc k)))

-- The cosine modulus itself lies below the common modulus.
--
-- 余弦模数本身落在共同模数之下。
cosMod≤ν : (k : ℕ) → cosMod k ≤ℕ ν k
cosMod≤ν k =
  NP.≤-trans (NP.≤-trans (mono-three-add (cosMod k))
    (add3 (cosMod k) (cumMod cosMod k) (μ≤cumMod cosMod k)))
    (NP.m≤m+n (3 +ℕ cumMod cosMod k) (suc (suc k)))

------------------------------------------------------------------------
-- The cosine series at the common modulus
--
-- 共同模数下的余弦级数

-- The cosine partial sums satisfy the Cauchy bound at the common modulus.
--
-- 余弦部分和在共同模数处满足柯西界。
cosPair-ν : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k n m : ℕ)
  → ν k ≤ℕ n → ν k ≤ℕ m
  → ∣ altSum (cosAbs ∣ r ∣) n - altSum (cosAbs ∣ r ∣) m ∣ < ε k
cosPair-ν r 0≤r r≤1 k n m h≤n h≤m =
  cosAbs-point-pair r 0≤r r≤1 k n m
    (NP.≤-trans (ν≥base k) h≤n) (NP.≤-trans (ν≥base k) h≤m)
    (NP.≤-total n m)

-- A cosine partial-sum series read at an explicit modulus.
--
-- 按给定模数读取的余弦部分和数列。
altSeqMod : (a : ℕ → ℚ) (μ : ℕ → ℕ)
  → ((k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
      → ∣ altSum a n - altSum a m ∣ < ε k) → CauchySeq
altSeqMod a μ p = altSeq a μ p

-- The cosine coefficients at a non-negative argument agree with those of its
-- absolute value.
--
-- 非负点处的余弦系数与其绝对值的系数一致。
abs-value : (r : ℚ) (0≤r : 0ℚ ≤ r) (j : ℕ) → cosAbs ∣ r ∣ j ≡ cosAbs r j
abs-value r 0≤r j = cong (λ z → term z (cosIdx j)) (0≤p⇒∣p∣≡p {r} 0≤r)

-- The cosine value is the limit of the series at the common modulus.
--
-- 余弦值就是共同模数下级数的极限。
cosq-rebase : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → cosq r 0≤r r≤1 ≈ℝ cauchy→realI (altSeqMod (cosAbs ∣ r ∣) ν (cosPair-ν r 0≤r r≤1))
cosq-rebase r 0≤r r≤1 =
  altLimit-cong-eq (cosAbs r) (cosAbs ∣ r ∣)
    (λ k → suc (suc k)) ν (cosPairQ r 0≤r r≤1) (cosPair-ν r 0≤r r≤1)
    (λ j → sym (abs-value r 0≤r j))

-- The cosine of a point satisfies the Cauchy bound at the common modulus.
--
-- 点余弦在共同模数处满足柯西界。
cosPair-point-ν : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (xb : bound (point r) ≤ embed 3) (k n m : ℕ)
  → ν k ≤ℕ n → ν k ≤ℕ m
  → ∣ altSum (cosTerm (point r)) n - altSum (cosTerm (point r)) m ∣ < ε k
cosPair-point-ν r 0≤r r≤1 xb k n m h≤n h≤m =
  cosPair-bound (point r) xb k n m
    (NP.≤-trans (cosMod≤ν k) h≤n) (NP.≤-trans (cosMod≤ν k) h≤m)

-- The cosine term series of a point at the common modulus.
--
-- 点余弦项级数在共同模数下。
cosTermSeqν : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (xb : bound (point r) ≤ embed 3) → CauchySeq
cosTermSeqν r 0≤r r≤1 xb =
  altSeq (cosTerm (point r)) ν (cosPair-point-ν r 0≤r r≤1 xb)

-- The cosine limit of a point is the limit at the common modulus.
--
-- 点的余弦极限就是共同模数下的极限。
cosLimit-rebase : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → cosLimit (point r) (bound-point r 0≤r r≤1)
    ≈ℝ cauchy→realI (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1))
cosLimit-rebase r 0≤r r≤1 =
  altLimit-cong-eq (cosTerm (point r)) (cosTerm (point r)) cosMod ν
    (cosPair-bound (point r) (bound-point r 0≤r r≤1))
    (cosPair-point-ν r 0≤r r≤1 (bound-point r 0≤r r≤1))
    (λ j → refl)

------------------------------------------------------------------------
-- Centres of the affine right-hand side
--
-- 仿射右端的中心

-- Cancelling a common prefix on the left.
--
-- 从左侧约去共同前缀。
sub-self-cancel : (a b : ℚ) → a - (a - b) ≡ b
sub-self-cancel a b = begin
  a - (a - b)
    ≡⟨ cong (λ z → a + z) (neg-distrib-+ a (- b)) ⟩
  a + (- a + - (- b))
    ≡⟨ cong (λ z → a + (- a + z)) (neg-involutive b) ⟩
  a + (- a + b)
    ≡⟨ sym (+-assoc a (- a) b) ⟩
  (a + - a) + b
    ≡⟨ cong (λ z → z + b) (+-inverseʳ a) ⟩
  0ℚ + b
    ≡⟨ +-identityˡ b ⟩
  b ∎

-- The centre of the affine right-hand side is a shifted partial sum.
--
-- 仿射右端的中心是平移部分和。
affine-right-centre : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
  → centre (embedℚ (altSum (cosAbs ∣ r ∣) 3)
      -ℝ cauchy→realI (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1))) n
    ≡ altSum (cosAbs ∣ r ∣) (3 +ℕ M (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1)) n)
affine-right-centre r 0≤r r≤1 n = begin
  centre (embedℚ (altSum (cosAbs ∣ r ∣) 3)
    -ℝ cauchy→realI (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1))) n
    ≡⟨ centre-sub (embedℚ (altSum (cosAbs ∣ r ∣) 3))
         (cauchy→realI (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1))) n ⟩
  centre (embedℚ (altSum (cosAbs ∣ r ∣) 3)) n
    - centre (cauchy→realI (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1))) n
    ≡⟨ cong₂ (λ a b → a - b)
         (centre-embedℚ (altSum (cosAbs ∣ r ∣) 3) n)
         (trans (centre-cauchy→realI
                   (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1)) n)
           (cosAlt-point-f r 0≤r r≤1
             (M (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1)) n))) ⟩
  altSum (cosAbs ∣ r ∣) 3
    - (altSum (cosAbs ∣ r ∣) 3
        - altSum (cosAbs ∣ r ∣)
            (3 +ℕ M (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1)) n))
    ≡⟨ sub-self-cancel (altSum (cosAbs ∣ r ∣) 3)
         (altSum (cosAbs ∣ r ∣)
           (3 +ℕ M (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1)) n)) ⟩
  altSum (cosAbs ∣ r ∣)
    (3 +ℕ M (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1)) n) ∎

------------------------------------------------------------------------
-- The affine identity
--
-- 仿射恒等式

-- The modulus chain reaches the cosine side of the pair.
--
-- 模数链到达对的余弦一侧。
affineH1 : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k n : ℕ)
  → k ≤ℕ K n
  → 3 +ℕ cosMod k ≤ℕ M (altSeqMod (cosAbs ∣ r ∣) ν (cosPair-ν r 0≤r r≤1)) n
affineH1 r 0≤r r≤1 k n hk =
  beginℕ≤ 3 +ℕ cosMod k
  ≤ℕ⟨ add3 (cosMod k) (cumMod cosMod k) (μ≤cumMod cosMod k) ⟩
  3 +ℕ cumMod cosMod k
  ≤ℕ⟨ add3 (cumMod cosMod k) (cumMod cosMod (K n))
       (cumMod-mono≤ cosMod k (K n) hk) ⟩
  3 +ℕ cumMod cosMod (K n)
  ≤ℕ⟨ NP.m≤m+n (3 +ℕ cumMod cosMod (K n)) (suc (suc (K n))) ⟩
  ν (K n)
  ≤ℕ⟨ μ≤M (altSeqMod (cosAbs ∣ r ∣) ν (cosPair-ν r 0≤r r≤1)) n ⟩
  M (altSeqMod (cosAbs ∣ r ∣) ν (cosPair-ν r 0≤r r≤1)) n
  ≤ℕ∎

-- The modulus chain reaches the term side of the pair.
--
-- 模数链到达对的项一侧。
affineH2 : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k n : ℕ)
  → k ≤ℕ K n
  → 3 +ℕ cosMod k
    ≤ℕ 3 +ℕ M (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1)) n
affineH2 r 0≤r r≤1 k n hk =
  beginℕ≤ 3 +ℕ cosMod k
  ≤ℕ⟨ add3 (cosMod k) (cumMod cosMod k) (μ≤cumMod cosMod k) ⟩
  3 +ℕ cumMod cosMod k
  ≤ℕ⟨ add3 (cumMod cosMod k) (cumMod cosMod (K n))
       (cumMod-mono≤ cosMod k (K n) hk) ⟩
  3 +ℕ cumMod cosMod (K n)
  ≤ℕ⟨ NP.m≤m+n (3 +ℕ cumMod cosMod (K n)) (suc (suc (K n))) ⟩
  ν (K n)
  ≤ℕ⟨ μ≤M (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1)) n ⟩
  M (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1)) n
  ≤ℕ⟨ mono-three-add (M (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1)) n) ⟩
  3 +ℕ M (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1)) n
  ≤ℕ∎

-- The affine identity holds within every prescribed precision.
--
-- 仿射恒等式在任意给定精度内成立。
affineBound : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k n : ℕ)
  → k ≤ℕ n
  → ∣ centre (cauchy→realI (altSeqMod (cosAbs ∣ r ∣) ν (cosPair-ν r 0≤r r≤1))) n
    - centre (embedℚ (altSum (cosAbs ∣ r ∣) 3)
        -ℝ cauchy→realI (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1))) n ∣
    < ε k
affineBound r 0≤r r≤1 k n n≥k =
  ≤-<-trans
    (≤-reflexive (cong₂ (λ a b → ∣ a - b ∣)
      (centre-cauchy→realI (altSeqMod (cosAbs ∣ r ∣) ν (cosPair-ν r 0≤r r≤1)) n) (affine-right-centre r 0≤r r≤1 n)))
    (cosAbs-point-pair r 0≤r r≤1 k
      (M (altSeqMod (cosAbs ∣ r ∣) ν (cosPair-ν r 0≤r r≤1)) n)
      (3 +ℕ M (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1)) n)
      (affineH1 r 0≤r r≤1 k n (NP.<⇒≤ (NP.≤-<-trans n≥k (n<K n))))
      (affineH2 r 0≤r r≤1 k n (NP.<⇒≤ (NP.≤-<-trans n≥k (n<K n))))
      (NP.≤-total _ _))

-- The two sides of the affine identity are equivalent.
--
-- 仿射恒等式两端等价。
affineStep : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → cauchy→realI (altSeqMod (cosAbs ∣ r ∣) ν (cosPair-ν r 0≤r r≤1))
    ≈ℝ embedℚ (altSum (cosAbs ∣ r ∣) 3)
        -ℝ cauchy→realI (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1))
affineStep r 0≤r r≤1 k = k , λ n n≥k → affineBound r 0≤r r≤1 k n n≥k

-- Cosine at a rational point is a constant minus the cosine limit at the
-- common modulus.
--
-- 有理点的余弦是常数减去共同模数下的余弦极限。
cosq-shifted : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → cosq r 0≤r r≤1
    ≈ℝ embedℚ (altSum (cosAbs ∣ r ∣) 3)
        -ℝ cauchy→realI (cosTermSeqν r 0≤r r≤1 (bound-point r 0≤r r≤1))
cosq-shifted r 0≤r r≤1 =
  ≈ℝ-trans (cosq-rebase r 0≤r r≤1) (affineStep r 0≤r r≤1)

-- Cosine at a rational point equals a constant minus the cosine limit.
--
-- 有理点的余弦等于常数减去余弦极限。
cosq-affine : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → cosq r 0≤r r≤1
    ≈ℝ embedℚ (altSum (cosAbs ∣ r ∣) 3)
        -ℝ cosLimit (point r) (bound-point r 0≤r r≤1)
cosq-affine r 0≤r r≤1 =
  ≈ℝ-trans (cosq-shifted r 0≤r r≤1)
    (+ℝ-cong {x = embedℚ (altSum (cosAbs ∣ r ∣) 3)}
      {x' = embedℚ (altSum (cosAbs ∣ r ∣) 3)} ≈ℝ-refl
      (negℝ-cong (≈ℝ-sym (cosLimit-rebase r 0≤r r≤1))))

-- The cosine coefficients alternate over a vanishing tail, so every proper
-- partial sum beyond the head is one.
--
-- 余弦系数在消失的尾部上交错，故首项之后的每个真部分和为一。
altSum-zero-suc : (n : ℕ) → altSum (cosAbs 0ℚ) (suc n) ≡ 1ℚ
altSum-zero-suc zero = begin
  0ℚ + sign 0 * cosAbs 0ℚ 0
    ≡⟨ cong (λ z → 1ℚ * z) cosAbs-zero-head ⟩
  0ℚ + 1ℚ * 1ℚ
    ≡⟨ +-identityˡ (1ℚ * 1ℚ) ⟩
  1ℚ * 1ℚ
    ≡⟨ *-identityˡ 1ℚ ⟩
  1ℚ ∎
altSum-zero-suc (suc n) = begin
  altSum (cosAbs 0ℚ) (suc n) + sign (suc n) * cosAbs 0ℚ (suc n)
    ≡⟨ cong₂ _+_ (altSum-zero-suc n)
         (trans (cong (sign (suc n) *_) (cosAbs-zero-suc n))
           (*-zeroʳ (sign (suc n)))) ⟩
  1ℚ + 0ℚ
    ≡⟨ +-identityʳ 1ℚ ⟩
  1ℚ ∎

-- A vanishing coefficient family has vanishing partial sums.
--
-- 系数族恒零时，部分和恒零。
altSum-zero-of : (a : ℕ → ℚ) (h : (n : ℕ) → a n ≡ 0ℚ)
  (m : ℕ) → altSum a m ≡ 0ℚ
altSum-zero-of a h zero = refl
altSum-zero-of a h (suc m) = begin
  altSum a m + sign m * a m
    ≡⟨ cong₂ _+_ (altSum-zero-of a h m)
         (trans (cong (sign m *_) (h m)) (*-zeroʳ (sign m))) ⟩
  0ℚ + 0ℚ
    ≡⟨ +-identityˡ 0ℚ ⟩
  0ℚ ∎

-- The unshifted modulus of the cosine series passes one.
--
-- 余弦级数的未平移模数过一。
cosq-zero-μ : (n : ℕ) → suc zero ≤ℕ M (altSeq (cosAbs 0ℚ) (λ k → suc (suc k)) (cosPairQ 0ℚ ≤-refl 0≤1)) n
cosq-zero-μ n =
  NP.≤-trans (s≤s z≤n) (μ≤M (altSeq (cosAbs 0ℚ) (λ k → suc (suc k)) (cosPairQ 0ℚ ≤-refl 0≤1)) n)

-- The index at zero is a successor.
--
-- 零处的下标是后继。
cosq-M-suc : (n : ℕ)
  → M (altSeq (cosAbs 0ℚ) (λ k → suc (suc k)) (cosPairQ 0ℚ ≤-refl 0≤1)) n ≡ suc (pred (M (altSeq (cosAbs 0ℚ) (λ k → suc (suc k)) (cosPairQ 0ℚ ≤-refl 0≤1)) n))
cosq-M-suc n =
  sym (NP.suc-pred (M (altSeq (cosAbs 0ℚ) (λ k → suc (suc k)) (cosPairQ 0ℚ ≤-refl 0≤1)) n)
    {{nonZero-of-one≤ (M (altSeq (cosAbs 0ℚ) (λ k → suc (suc k)) (cosPairQ 0ℚ ≤-refl 0≤1)) n) (cosq-zero-μ n)}})

-- The cosine partial sum at zero is one.
--
-- 零处的余弦部分和为一。
cosq-M-altSum : (n : ℕ)
  → altSum (cosAbs 0ℚ) (M (altSeq (cosAbs 0ℚ) (λ k → suc (suc k)) (cosPairQ 0ℚ ≤-refl 0≤1)) n) ≡ 1ℚ
cosq-M-altSum n =
  trans (cong (altSum (cosAbs 0ℚ)) (cosq-M-suc n))
    (altSum-zero-suc (pred (M (altSeq (cosAbs 0ℚ) (λ k → suc (suc k)) (cosPairQ 0ℚ ≤-refl 0≤1)) n)))

-- The centre of the cosine at zero is one.
--
-- 零处余弦的中心为一。
cosq-centre-zero : (n : ℕ) → centre (cosq 0ℚ ≤-refl 0≤1) n ≡ 1ℚ
cosq-centre-zero n =
  trans (centre-altLimit (cosAbs 0ℚ) (λ k → suc (suc k))
    (cosPairQ 0ℚ ≤-refl 0≤1) n)
    (cosq-M-altSum n)

-- Cosine at zero is one.
--
-- 零处余弦为一。
cosq-zero : cosq 0ℚ ≤-refl 0≤1 ≈ℝ embedℚ 1ℚ
cosq-zero =
  ≈ℝ-of-centre
    (λ n → trans (cosq-centre-zero n) (sym (centre-embedℚ 1ℚ n)))

-- Every cosine term of the origin vanishes.
--
-- 原点的余弦通项全为零。
cosTerm-point-zero : (n : ℕ) → cosTerm (point 0ℚ) n ≡ 0ℚ
cosTerm-point-zero n = begin
  (cosAbs ∣ centre (point 0ℚ) n ∣ (suc (suc (suc n))))
    ≡⟨ cong (λ z → cosAbs ∣ z ∣ (suc (suc (suc n))))
         (centre-point 0ℚ n) ⟩
  cosAbs ∣ 0ℚ ∣ (suc (suc (suc n)))
    ≡⟨ cong (λ z → cosAbs z (suc (suc (suc n))))
         (0≤p⇒∣p∣≡p {0ℚ} ≤-refl) ⟩
  cosAbs 0ℚ (suc (suc (suc n)))
    ≡⟨ cosAbs-zero-suc (suc (suc n)) ⟩
  0ℚ ∎

-- The cosine limit of the origin is zero.
--
-- 原点余弦的极限为零。
cosLimit-point-zero : (xb : bound (point 0ℚ) ≤ embed 3)
  → cosLimit (point 0ℚ) xb ≈ℝ 0ℝ
cosLimit-point-zero xb =
  ≈ℝ-of-centre (λ n → begin
    centre (cosLimit (point 0ℚ) xb) n
      ≡⟨ centre-altLimit (cosTerm (point 0ℚ)) cosMod
           (cosPair-bound (point 0ℚ) xb) n ⟩
    altSum (cosTerm (point 0ℚ))
      (M (altSeq (cosTerm (point 0ℚ)) cosMod (cosPair-bound (point 0ℚ) xb)) n)
      ≡⟨ altSum-zero-of (cosTerm (point 0ℚ)) cosTerm-point-zero
           (M (altSeq (cosTerm (point 0ℚ)) cosMod (cosPair-bound (point 0ℚ) xb)) n) ⟩
    0ℚ
      ≡⟨ sym (centre-0ℝ n) ⟩
    centre 0ℝ n ∎)

------------------------------------------------------------------------
-- Cosine data depend only on the rational representative
--
-- 余弦数据只依赖有理代表

-- Equal rationals give equal cosine coefficients.
--
-- 相等的有理点给出相等的余弦系数。
cosAbs-cong : (q r : ℚ) → q ≡ r → (n : ℕ) → cosAbs q n ≡ cosAbs r n
cosAbs-cong q r p n = cong (λ z → term z (cosIdx n)) p

-- Equal rationals give equal cosine terms of their points.
--
-- 相等的有理点给出相等的点余弦通项。
cosTerm-point-cong : (r s : ℚ) → r ≡ s → (n : ℕ)
  → cosTerm (point r) n ≡ cosTerm (point s) n
cosTerm-point-cong r s p n = begin
  cosTerm (point r) n
    ≡⟨ cong (λ z → cosAbs ∣ z ∣ (suc (suc (suc n)))) (centre-point r n) ⟩
  (cosAbs ∣ r ∣ (suc (suc (suc n))))
    ≡⟨ cong (λ z → cosAbs ∣ z ∣ (suc (suc (suc n)))) p ⟩
  (cosAbs ∣ s ∣ (suc (suc (suc n))))
    ≡⟨ sym (cong (λ z → cosAbs ∣ z ∣ (suc (suc (suc n)))) (centre-point s n)) ⟩
  cosTerm (point s) n ∎

-- Equal rationals give equal cosine limits of their points.
--
-- 相等的有理点给出相等的点余弦极限。
cosLimit-point-cong : (r s : ℚ) → r ≡ s
  → (xb : bound (point r) ≤ embed 3) (xb' : bound (point s) ≤ embed 3)
  → cosLimit (point r) xb ≈ℝ cosLimit (point s) xb'
cosLimit-point-cong r s p xb xb' =
  altLimit-cong-eq (cosTerm (point r)) (cosTerm (point s)) cosMod cosMod
    (cosPair-bound (point r) xb) (cosPair-bound (point s) xb')
    (cosTerm-point-cong r s p)

-- Equal rationals give equal cosine values.
--
-- 相等的有理点给出相等的余弦值。
cosq-cong : (r s : ℚ) (p : r ≡ s)
  → (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → (0≤s : 0ℚ ≤ s) (s≤1 : s ≤ 1ℚ)
  → cosq r 0≤r r≤1 ≈ℝ cosq s 0≤s s≤1
cosq-cong r s p 0≤r r≤1 0≤s s≤1 =
  altLimit-cong-eq (cosAbs r) (cosAbs s) (λ k → suc (suc k)) (λ k → suc (suc k))
    (cosPairQ r 0≤r r≤1) (cosPairQ s 0≤s s≤1)
    (cosAbs-cong r s p)

------------------------------------------------------------------------
-- The cosine at the origin, cross-checked through the affine identity
--
-- 原点余弦经仿射恒等式的交叉校验

-- The cosine prefix at the origin is one.
--
-- 原点处的余弦前缀等于一。
cosPrefix-zero : altSum (cosAbs 0ℚ) 3 ≡ 1ℚ
cosPrefix-zero = altSum-zero-suc 2

-- The affine identity at the origin has the value one as its constant.
--
-- 原点处仿射恒等式的常数等于一。
cosq-zero-affine : cosq 0ℚ ≤-refl 0≤1
  ≈ℝ embedℚ 1ℚ -ℝ cosLimit (point 0ℚ) (bound-point 0ℚ ≤-refl 0≤1)
cosq-zero-affine =
  ≈ℝ-trans (cosq-affine 0ℚ ≤-refl 0≤1)
    (+ℝ-cong {x = embedℚ (altSum (cosAbs ∣ 0ℚ ∣) 3)}
      {x' = embedℚ 1ℚ}
      (embedℚ-cong (begin
        altSum (cosAbs ∣ 0ℚ ∣) 3
          ≡⟨ cong (λ z → altSum (cosAbs z) 3)
               (0≤p⇒∣p∣≡p {0ℚ} ≤-refl) ⟩
        altSum (cosAbs 0ℚ) 3
          ≡⟨ cosPrefix-zero ⟩
        1ℚ ∎)) ≈ℝ-refl)

-- The affine identity at the origin carries a vanishing tail.
--
-- 原点处仿射恒等式的尾部为零。
cosq-zero-tail-zero : cosq 0ℚ ≤-refl 0≤1 ≈ℝ embedℚ 1ℚ -ℝ 0ℝ
cosq-zero-tail-zero =
  ≈ℝ-trans cosq-zero-affine
    (+ℝ-cong {x = embedℚ 1ℚ} {x' = embedℚ 1ℚ} ≈ℝ-refl
      (negℝ-cong (cosLimit-point-zero (bound-point 0ℚ ≤-refl 0≤1))))

------------------------------------------------------------------------
-- The origin cosine against one
--
-- 原点余弦与一之差

-- The cosine at the origin differs from one by zero, the difference
-- carried to the self-difference of one.
--
-- 原点余弦与一之差为零：该差被送到一的自差上。
cosq-zero-sub : cosq 0ℚ ≤-refl 0≤1 -ℝ embedℚ 1ℚ ≈ℝ 0ℝ
cosq-zero-sub = ≈ℝ-of-centre (λ n → begin
    centre (cosq 0ℚ ≤-refl 0≤1 -ℝ embedℚ 1ℚ) n
  ≡⟨ centre-add (cosq 0ℚ ≤-refl 0≤1) (negℝ (embedℚ 1ℚ)) n ⟩
    centre (cosq 0ℚ ≤-refl 0≤1) n + centre (negℝ (embedℚ 1ℚ)) n
  ≡⟨ cong (λ w → w + centre (negℝ (embedℚ 1ℚ)) n) (cosq-centre-zero n) ⟩
    1ℚ + centre (negℝ (embedℚ 1ℚ)) n
  ≡⟨ cong (λ w → 1ℚ + w) (centre-neg (embedℚ 1ℚ) n) ⟩
    1ℚ + - (centre (embedℚ 1ℚ) n)
  ≡⟨ cong (λ w → 1ℚ + - w) (centre-embedℚ 1ℚ n) ⟩
    1ℚ + - 1ℚ
  ≡⟨ +-inverseʳ 1ℚ ⟩
    0ℚ
  ≡⟨ sym (centre-0ℝ n) ⟩
    centre 0ℝ n
  ∎)
