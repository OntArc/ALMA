------------------------------------------------------------------------
-- Shift and band estimates for a product
--
-- 乘积的移位与带状估计
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Mul.Near where

open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; ∣_∣; nonNegative) renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; +-mono-≤; +-comm; +-assoc; +-identityˡ
  ; +-identityʳ; +-inverseˡ; +-inverseʳ; *-comm; *-distribʳ-+; *-distribˡ-+
  ; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; ∣p+q∣≤∣p∣+∣q∣; ∣p*q∣≡∣p∣*∣q∣
  ; ∣p∣≡p∨∣p∣≡-p; 0≤∣p∣; neg-distribˡ-*; neg-distribʳ-*; neg-antimono-≤
  ; *-identityˡ; *-identityʳ)
open import Data.Sum using (inj₁; inj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive; telescope)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)

------------------------------------------------------------------------
-- Two-sided bounds and the absolute value
--
-- 双边界与绝对值

-- A number between `-A` and `A` has absolute value at most `A`.
--
-- 夹在 -A 与 A 之间的数，其绝对值不超过 A。
abs-both : (t A : ℚ) → neg A ≤ t → t ≤ A → ∣ t ∣ ≤ A
abs-both t A low high =
  case_of_ {B = ∣ t ∣ ≤ A} (∣p∣≡p∨∣p∣≡-p t)
    λ { (inj₁ eq) → ≤-trans (≤-reflexive eq) high
      ; (inj₂ eq) →
          ≤-trans (≤-reflexive eq)
            (≤-trans (neg-antimono-≤ low) (≤-reflexive (neg-involutive A)))}

------------------------------------------------------------------------
-- Shifts of a difference
--
-- 差的移位

-- Shifting a difference by the subtrahend recovers the minuend.
--
-- 差值补回减数即得被减数。
sub-cancel : (q d : ℚ) → (q - d) + d ≡ q
sub-cancel q d =
  begin
    (q - d) + d
  ≡⟨ refl ⟩
    (q + neg d) + d
  ≡⟨ +-assoc q (neg d) d ⟩
    q + (neg d + d)
  ≡⟨ cong (q +_) (+-inverseˡ d) ⟩
    q + 0ℚ
  ≡⟨ +-identityʳ q ⟩
    q
  ∎

-- Shifting `c - A` by `neg c` leaves `neg A`.
--
-- 把 c - A 经 neg c 移位，留下 neg A。
sub-shift : (c A : ℚ) → (c - A) + neg c ≡ neg A
sub-shift c A =
  begin
    (c - A) + neg c
  ≡⟨ refl ⟩
    (c + neg A) + neg c
  ≡⟨ +-assoc c (neg A) (neg c) ⟩
    c + (neg A + neg c)
  ≡⟨ cong (c +_) (+-comm (neg A) (neg c)) ⟩
    c + (neg c + neg A)
  ≡⟨ sym (+-assoc c (neg c) (neg A)) ⟩
    (c + neg c) + neg A
  ≡⟨ cong (_+ neg A) (+-inverseʳ c) ⟩
    0ℚ + neg A
  ≡⟨ +-identityˡ (neg A) ⟩
    neg A
  ∎

-- A difference whose minuend lies below its subtrahend is non-positive.
--
-- 被减数不大于减数时，差非正。
sub-nonpos : (p c : ℚ) → p ≤ c → p - c ≤ 0ℚ
sub-nonpos p c p≤c =
  begin≤
    p - c
      ≤⟨ +-mono-≤ p≤c (≤-refl {neg c}) ⟩
    c + neg c
      ≤⟨ ≤-reflexive (+-inverseʳ c) ⟩
    0ℚ
  ≤∎

------------------------------------------------------------------------
-- Distributing a subtraction over a product
--
-- 减法对乘积的分配

-- Subtracting a common right factor splits the left factor.
--
-- 减去同一右因子即拆开左因子。
mul-sub-left : (p c q : ℚ) → p * q - c * q ≡ (p - c) * q
mul-sub-left p c q =
  begin
    p * q - c * q
  ≡⟨ refl ⟩
    p * q + neg (c * q)
  ≡⟨ cong (p * q +_) (neg-distribˡ-* c q) ⟩
    p * q + (neg c * q)
  ≡⟨ sym (*-distribʳ-+ q p (neg c)) ⟩
    (p + neg c) * q
  ≡⟨ refl ⟩
    (p - c) * q
  ∎

-- Subtracting a common left factor splits the right factor.
--
-- 减去同一左因子即拆开右因子。
mul-sub-right : (c q d : ℚ) → c * q - c * d ≡ c * (q - d)
mul-sub-right c q d =
  begin
    c * q - c * d
  ≡⟨ refl ⟩
    c * q + neg (c * d)
  ≡⟨ cong (c * q +_) (neg-distribʳ-* c d) ⟩
    c * q + (c * neg d)
  ≡⟨ sym (*-distribˡ-+ c q (neg d)) ⟩
    c * (q + neg d)
  ≡⟨ refl ⟩
    c * (q - d)
  ∎

-- The two split differences reassemble into a single difference.
--
-- 两份拆开的差重新拼成一份差。
diff-split : (p c q d : ℚ) → (p * q - c * q) + (c * q - c * d) ≡ p * q - c * d
diff-split p c q d = telescope (p * q) (c * q) (c * d)

------------------------------------------------------------------------
-- Band estimates
--
-- 带状估计

-- A point within `B` of `d` has absolute value at most `∣ d ∣ + B`.
--
-- 与 d 相距不超过 B 的点，其绝对值不超过 ∣ d ∣ + B。
abs-shift : (q d B : ℚ) → ∣ q - d ∣ ≤ B → ∣ q ∣ ≤ ∣ d ∣ + B
abs-shift q d B leq =
  begin≤
    ∣ q ∣
      ≤⟨ ≤-reflexive (sym (cong ∣_∣ (sub-cancel q d))) ⟩
    ∣ (q - d) + d ∣
      ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (q - d) d ⟩
    ∣ q - d ∣ + ∣ d ∣
      ≤⟨ +-mono-≤ leq (≤-refl {∣ d ∣}) ⟩
    B + ∣ d ∣
      ≤⟨ ≤-reflexive (+-comm B ∣ d ∣) ⟩
    ∣ d ∣ + B
  ≤∎

-- A point above `c - A` and below `c`, with `A` non-negative, lies within
-- `A` of `c`.
--
-- 位于 c - A 与 c 之间、且 A 非负的点，与 c 相距不超过 A。
band-abs : (t c A : ℚ) → 0ℚ ≤ A → c - A ≤ t → t ≤ c → ∣ t - c ∣ ≤ A
band-abs t c A 0≤A cA≤t t≤c =
  abs-both (t - c) A
    (≤-trans (≤-reflexive (sym (sub-shift c A))) (+-mono-≤ cA≤t (≤-refl {neg c})))
    (≤-trans (sub-nonpos t c t≤c) 0≤A)

-- The left split difference is bounded by `A` times the magnitude of the
-- right factor.
--
-- 左拆差被 A 与右因子绝对值之积界住。
prod-near-band : (p q c A : ℚ) → 0ℚ ≤ A → c - A ≤ p → p ≤ c → ∣ p * q - c * q ∣ ≤ A * ∣ q ∣
prod-near-band p q c A 0≤A cA≤p p≤c =
  begin≤
    ∣ p * q - c * q ∣
      ≤⟨ ≤-reflexive (cong ∣_∣ (mul-sub-left p c q)) ⟩
    ∣ (p - c) * q ∣
      ≤⟨ ≤-reflexive (∣p*q∣≡∣p∣*∣q∣ (p - c) q) ⟩
    ∣ p - c ∣ * ∣ q ∣
      ≤⟨ *-monoʳ-≤-nonNeg ∣ q ∣ {{nonNegative (0≤∣p∣ q)}} (band-abs p c A 0≤A cA≤p p≤c) ⟩
    A * ∣ q ∣
  ≤∎

-- The right split difference is bounded by the magnitude of the left
-- factor times `B`.
--
-- 右拆差被左因子绝对值与 B 之积界住。
quot-near-band : (c q d B : ℚ) → 0ℚ ≤ B → d - B ≤ q → q ≤ d → ∣ c * q - c * d ∣ ≤ ∣ c ∣ * B
quot-near-band c q d B 0≤B dB≤q q≤d =
  begin≤
    ∣ c * q - c * d ∣
      ≤⟨ ≤-reflexive (cong ∣_∣ (mul-sub-right c q d)) ⟩
    ∣ c * (q - d) ∣
      ≤⟨ ≤-reflexive (∣p*q∣≡∣p∣*∣q∣ c (q - d)) ⟩
    ∣ c ∣ * ∣ q - d ∣
      ≤⟨ *-monoˡ-≤-nonNeg ∣ c ∣ {{nonNegative (0≤∣p∣ c)}} (band-abs q d B 0≤B dB≤q q≤d) ⟩
    ∣ c ∣ * B
  ≤∎

-- A product inside a box stays within a linear band of the product of the
-- box centres, the band growing with the two half-widths `A` and `B`.
--
-- 落在盒内的乘积与盒中心之积的偏差不超过一条线性带，带宽随两个半宽 A、B 增长。
near-mul : (p q c d A B : ℚ) → 0ℚ ≤ A → 0ℚ ≤ B
         → c - A ≤ p → p ≤ c → d - B ≤ q → q ≤ d
         → ∣ p * q - c * d ∣ ≤ A * (∣ d ∣ + B) + B * ∣ c ∣
near-mul p q c d A B 0≤A 0≤B cA≤p p≤c dB≤q q≤d =
  begin≤
    ∣ p * q - c * d ∣
      ≤⟨ ≤-reflexive (sym (cong ∣_∣ (diff-split p c q d))) ⟩
    ∣ (p * q - c * q) + (c * q - c * d) ∣
      ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (p * q - c * q) (c * q - c * d) ⟩
    ∣ p * q - c * q ∣ + ∣ c * q - c * d ∣
      ≤⟨ +-mono-≤ (prod-near-band p q c A 0≤A cA≤p p≤c)
                  (quot-near-band c q d B 0≤B dB≤q q≤d) ⟩
    A * ∣ q ∣ + ∣ c ∣ * B
      ≤⟨ +-mono-≤ (*-monoˡ-≤-nonNeg A {{nonNegative 0≤A}}
                    (abs-shift q d B (band-abs q d B 0≤B dB≤q q≤d)))
                  (≤-refl {∣ c ∣ * B}) ⟩
    A * (∣ d ∣ + B) + ∣ c ∣ * B
      ≤⟨ +-mono-≤ (≤-refl {A * (∣ d ∣ + B)}) (≤-reflexive (*-comm ∣ c ∣ B)) ⟩
    A * (∣ d ∣ + B) + B * ∣ c ∣
  ≤∎

-- A product difference is bounded by the sum of the two factor gaps, provided
-- the remaining two factors stay inside the unit band.
--
-- 其余两个因子落在单位带内时，乘积之差被两个因子间隙之和界住。
prod-diff-two : (p q c d A B : ℚ) → 0ℚ ≤ A → 0ℚ ≤ B
              → ∣ p - c ∣ ≤ A → ∣ q - d ∣ ≤ B
              → ∣ q ∣ ≤ 1ℚ → ∣ c ∣ ≤ 1ℚ
              → ∣ p * q - c * d ∣ ≤ A + B
prod-diff-two p q c d A B 0≤A 0≤B gapP gapQ q≤1 c≤1 =
  begin≤
    ∣ p * q - c * d ∣
      ≤⟨ ≤-reflexive (sym (cong ∣_∣ (diff-split p c q d))) ⟩
    ∣ (p * q - c * q) + (c * q - c * d) ∣
      ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (p * q - c * q) (c * q - c * d) ⟩
    ∣ p * q - c * q ∣ + ∣ c * q - c * d ∣
      ≤⟨ +-mono-≤
           (≤-reflexive (trans (cong ∣_∣ (mul-sub-left p c q))
                               (∣p*q∣≡∣p∣*∣q∣ (p - c) q)))
           (≤-reflexive (trans (cong ∣_∣ (mul-sub-right c q d))
                               (∣p*q∣≡∣p∣*∣q∣ c (q - d)))) ⟩
    ∣ p - c ∣ * ∣ q ∣ + ∣ c ∣ * ∣ q - d ∣
      ≤⟨ +-mono-≤
           (*-monoʳ-≤-nonNeg ∣ q ∣ {{nonNegative (0≤∣p∣ q)}} gapP)
           (*-monoˡ-≤-nonNeg ∣ c ∣ {{nonNegative (0≤∣p∣ c)}} gapQ) ⟩
    A * ∣ q ∣ + ∣ c ∣ * B
      ≤⟨ +-mono-≤
           (*-monoˡ-≤-nonNeg A {{nonNegative 0≤A}} q≤1)
           (*-monoʳ-≤-nonNeg B {{nonNegative 0≤B}} c≤1) ⟩
    A * 1ℚ + 1ℚ * B
      ≤⟨ ≤-reflexive (cong₂ _+_ (*-identityʳ A) (*-identityˡ B)) ⟩
    A + B
  ≤∎
