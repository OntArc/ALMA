------------------------------------------------------------------------
-- Sign flips of the trigonometric coefficient rows
--
-- 三角系数行的符号翻转
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SignFlip where

open import Data.Nat using (ℕ; zero; suc; _∸_)
open import Data.Nat.Properties as NP using ()
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; ∣_∣; nonNegative)
open import Data.Rational.Properties using
  (*-assoc; neg-distribˡ-*; neg-distribʳ-*; neg-distrib-+; +-comm; ≤-total
  ; ≤-trans; ≤-reflexive; 0≤p⇒∣p∣≡p; ∣-p∣≡∣p∣; *-distribʳ-+; +-mono-≤
  ; neg-antimono-≤; *-monoʳ-≤-nonNeg)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using
  (neg-neg-mul; neg-involutive; neg-0; sub-shift-cancel)
open import Real using (half; 2ℚ)
open import Real.IntervalEquiv using (recipPow2)
open import Real.Interval.Atan.Core using
  (altSum; altSum-cong; altSum-neg; altSum-suc; sign)
open import Real.Interval.Exp.Factorial using (invProd)
open import Real.Interval.Kit using
  (0≤diff; 0≤half; two-half; recipPow2-mono; 0≤recipPow2; one≤two-mul)
open import Real.Interval.Rational using (powQ; powQ-suc)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.SumSquare using
  (convRow; up-term; up-abs-le; cosRowB)
open import Real.Interval.Trig.ParitySum using (dbl)
open import Real.Interval.Trig.Term using
  (cosAbs; sinAbs; cosAbs≤recipPow2; cosAbs≤two-recipPow2; cosAbs-nonNeg
  ; sinAbs-nonNeg; sinAbs-dec)
open import Real.Interval.Trig.RowConv using (cosAbs-dbl; sinAbs-dbl)
open import Real.Interval.Trig.Coeff using (nsumQ)
open import Real.Interval.Trig.SumShift using (nsumQ-cong)
open import Real.Interval.Trig.SinStepBound using
  (convS; cosConv-eq; sub-add-cancelˡ; sub-le; cosRowB-step; nonNeg-mul
  ; row-tail-bound)
open import Real.Interval.Trig.ConvTail using (nsumQ-neg; sub-diff-shift)
open import Real.Interval.Trig.SinHalfSplit using (convS-suc)

------------------------------------------------------------------------
-- Powers at the doubled index are even in the base
--
-- 双倍下标处的幂对底数取偶

-- Flipping the base does not change the doubled power.
--
-- 翻转底数不改变双倍幂。
powQ-neg-dbl : (q : ℚ) (k : ℕ) → powQ (- q) (dbl k) ≡ powQ q (dbl k)
powQ-neg-dbl q zero = refl
powQ-neg-dbl q (suc k) = begin
  powQ (- q) (dbl (suc k))
    ≡⟨ refl ⟩
  powQ (- q) (suc (suc (dbl k)))
    ≡⟨ powQ-suc (- q) (suc (dbl k)) ⟩
  (- q) * powQ (- q) (suc (dbl k))
    ≡⟨ cong ((- q) *_) (powQ-suc (- q) (dbl k)) ⟩
  (- q) * ((- q) * powQ (- q) (dbl k))
    ≡⟨ cong (λ z → (- q) * ((- q) * z)) (powQ-neg-dbl q k) ⟩
  (- q) * ((- q) * powQ q (dbl k))
    ≡⟨ sym (*-assoc (- q) (- q) (powQ q (dbl k))) ⟩
  ((- q) * (- q)) * powQ q (dbl k)
    ≡⟨ cong (_* powQ q (dbl k)) (neg-neg-mul q q) ⟩
  (q * q) * powQ q (dbl k)
    ≡⟨ *-assoc q q (powQ q (dbl k)) ⟩
  q * (q * powQ q (dbl k))
    ≡⟨ cong (q *_) (sym (powQ-suc q (dbl k))) ⟩
  q * powQ q (suc (dbl k))
    ≡⟨ sym (powQ-suc q (suc (dbl k))) ⟩
  powQ q (suc (suc (dbl k)))
    ≡⟨ refl ⟩
  powQ q (dbl (suc k)) ∎

------------------------------------------------------------------------
-- Powers at the odd index are odd in the base
--
-- 奇下标处的幂对底数取奇

-- Flipping the base negates the odd power.
--
-- 翻转底数把奇次幂取负。
powQ-neg-odd : (q : ℚ) (k : ℕ) → powQ (- q) (suc (dbl k)) ≡ - powQ q (suc (dbl k))
powQ-neg-odd q k = begin
  powQ (- q) (suc (dbl k))
    ≡⟨ powQ-suc (- q) (dbl k) ⟩
  (- q) * powQ (- q) (dbl k)
    ≡⟨ cong ((- q) *_) (powQ-neg-dbl q k) ⟩
  (- q) * powQ q (dbl k)
    ≡⟨ sym (neg-distribˡ-* q (powQ q (dbl k))) ⟩
  - (q * powQ q (dbl k))
    ≡⟨ cong -_ (sym (powQ-suc q (dbl k))) ⟩
  - powQ q (suc (dbl k)) ∎

------------------------------------------------------------------------
-- The cosine row is even and the sine row is odd
--
-- 余弦行取偶、正弦行取奇

-- The cosine coefficient is even in the base.
--
-- 余弦系数对底数取偶。
cosAbs-neg : (q : ℚ) (n : ℕ) → cosAbs (- q) n ≡ cosAbs q n
cosAbs-neg q n = begin
  cosAbs (- q) n
    ≡⟨ cosAbs-dbl (- q) n ⟩
  powQ (- q) (dbl n) * invProd (dbl n)
    ≡⟨ cong (_* invProd (dbl n)) (powQ-neg-dbl q n) ⟩
  powQ q (dbl n) * invProd (dbl n)
    ≡⟨ sym (cosAbs-dbl q n) ⟩
  cosAbs q n ∎

-- The sine coefficient is odd in the base.
--
-- 正弦系数对底数取奇。
sinAbs-neg : (q : ℚ) (n : ℕ) → sinAbs (- q) n ≡ - sinAbs q n
sinAbs-neg q n = begin
  sinAbs (- q) n
    ≡⟨ sinAbs-dbl (- q) n ⟩
  powQ (- q) (suc (dbl n)) * invProd (suc (dbl n))
    ≡⟨ cong (_* invProd (suc (dbl n))) (powQ-neg-odd q n) ⟩
  (- powQ q (suc (dbl n))) * invProd (suc (dbl n))
    ≡⟨ sym (neg-distribˡ-* (powQ q (suc (dbl n))) (invProd (suc (dbl n)))) ⟩
  - (powQ q (suc (dbl n)) * invProd (suc (dbl n)))
    ≡⟨ cong -_ (sym (sinAbs-dbl q n)) ⟩
  - sinAbs q n ∎

------------------------------------------------------------------------
-- The sine part flips sign with its second factor
--
-- 正弦部分随第二因子翻转而变号

-- The sine part is odd in the second factor.
--
-- 正弦部分对第二因子取奇。
convS-neg : (q r : ℚ) (n : ℕ) → convS q (- r) n ≡ - convS q r n
convS-neg q r n = begin
  convS q (- r) n
    ≡⟨ nsumQ-cong (λ i → sinAbs q i * sinAbs (- r) (n ∸ suc i))
                  (λ i → sinAbs q i * (- sinAbs r (n ∸ suc i)))
                  n
                  (λ i _ → cong (sinAbs q i *_) (sinAbs-neg r (n ∸ suc i))) ⟩
  nsumQ (λ i → sinAbs q i * (- sinAbs r (n ∸ suc i))) n
    ≡⟨ nsumQ-cong (λ i → sinAbs q i * (- sinAbs r (n ∸ suc i)))
                  (λ i → - (sinAbs q i * sinAbs r (n ∸ suc i)))
                  n
                  (λ i _ → sym (neg-distribʳ-* (sinAbs q i) (sinAbs r (n ∸ suc i)))) ⟩
  nsumQ (λ i → - (sinAbs q i * sinAbs r (n ∸ suc i))) n
    ≡⟨ nsumQ-neg (λ i → sinAbs q i * sinAbs r (n ∸ suc i)) n ⟩
  - convS q r n ∎

------------------------------------------------------------------------
-- The cosine of a difference reads through the cosine row
--
-- 差的余弦经余弦行读出

-- The cosine row with a flipped second factor equals the original row.
--
-- 第二因子翻转后的余弦行等于原行。
rowFlip : (q r : ℚ) (n : ℕ)
        → convRow (cosAbs q) (cosAbs (- r)) n ≡ convRow (cosAbs q) (cosAbs r) n
rowFlip q r n =
  nsumQ-cong (λ i → cosAbs q i * cosAbs (- r) (n ∸ i))
             (λ i → cosAbs q i * cosAbs r (n ∸ i))
             (suc n)
             (λ i _ → cong (cosAbs q i *_) (cosAbs-neg r (n ∸ i)))

-- The cosine of a difference is the cosine row minus the sine part.
--
-- 差的余弦等于余弦行减去正弦部分。
cosAbs-sub : (q r : ℚ) (n : ℕ)
           → cosAbs (q - r) n ≡ convRow (cosAbs q) (cosAbs r) n - convS q r n
cosAbs-sub q r n = begin
  cosAbs (q - r) n
    ≡⟨ sym (trans (cong (_+ convS q (- r) n) (cosConv-eq q (- r) n))
                  (sub-shift-cancel (cosAbs (q - r) n) (convS q (- r) n))) ⟩
  convRow (cosAbs q) (cosAbs (- r)) n + convS q (- r) n
    ≡⟨ cong₂ _+_ (rowFlip q r n) (convS-neg q r n) ⟩
  convRow (cosAbs q) (cosAbs r) n + (- convS q r n)
    ≡⟨ refl ⟩
  convRow (cosAbs q) (cosAbs r) n - convS q r n ∎

------------------------------------------------------------------------
-- The sine part over a shifted bound
--
-- 正弦部分的移位界

-- Two opposite differences are each other's negation.
--
-- 两个方向相反的差互为取负。
sub-neg-swap : (q r : ℚ) → q - r ≡ - (r - q)
sub-neg-swap q r = begin
  q - r
    ≡⟨ refl ⟩
  q + (- r)
    ≡⟨ +-comm q (- r) ⟩
  (- r) + q
    ≡⟨ cong ((- r) +_) (sym (neg-involutive q)) ⟩
  (- r) + (- (- q))
    ≡⟨ sym (neg-distrib-+ r (- q)) ⟩
  - (r + (- q))
    ≡⟨ refl ⟩
  - (r - q) ∎

-- The cosine coefficient of a difference is symmetric in the two ends.
--
-- 差的余弦系数对两端对称。
cosAbs-swap : (q r : ℚ) (n : ℕ) → cosAbs (q - r) n ≡ cosAbs (r - q) n
cosAbs-swap q r n = begin
  cosAbs (q - r) n
    ≡⟨ cong (λ z → cosAbs z n) (sub-neg-swap q r) ⟩
  cosAbs (- (r - q)) n
    ≡⟨ cosAbs-neg (r - q) n ⟩
  cosAbs (r - q) n ∎

-- The sine part one successor further adds the next row with the flipped sign.
--
-- 正弦部分再进一层后继，按翻转的符号补上下一行。
convS-tail-shift : (q r : ℚ) (n : ℕ)
                 → altSum (convS q r) (suc (suc n))
                   ≡ altSum (convS q r) (suc n) - sign n * convS q r (suc n)
convS-tail-shift q r n = begin
  altSum (convS q r) (suc (suc n))
    ≡⟨ altSum-suc (convS q r) (suc n) ⟩
  altSum (convS q r) (suc n) + sign (suc n) * convS q r (suc n)
    ≡⟨ cong (λ z → altSum (convS q r) (suc n) + z)
            (sym (neg-distribˡ-* (sign n) (convS q r (suc n)))) ⟩
  altSum (convS q r) (suc n) + (- (sign n * convS q r (suc n)))
    ≡⟨ refl ⟩
  altSum (convS q r) (suc n) - sign n * convS q r (suc n) ∎

------------------------------------------------------------------------
-- The cosine row of a difference obeys the dyadic bound
--
-- 差的余弦行满足二进界

-- The left branch reads the swapped difference on the positive side.
--
-- 左分支在正参数一侧读交换后的差。
cosAbs-diff-case : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                   (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
                 → q ≤ r ⊎ r ≤ q → cosAbs (q - r) n ≤ recipPow2 n
cosAbs-diff-case q r 0≤q q≤1 0≤r r≤1 n (inj₁ q≤r) =
  ≤-trans (≤-reflexive (cosAbs-swap q r n))
          (cosAbs≤recipPow2 (r - q) (0≤diff q≤r)
            (≤-trans (sub-le r q 0≤q) r≤1) n)
cosAbs-diff-case q r 0≤q q≤1 0≤r r≤1 n (inj₂ r≤q) =
  cosAbs≤recipPow2 (q - r) (0≤diff r≤q)
    (≤-trans (sub-le q r 0≤r) q≤1) n

-- The cosine coefficient of a difference is below the dyadic reciprocal
-- inside the unit square.
--
-- 单位方内差的余弦系数不超过二进倒数。
cosAbs-diff-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                 (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
               → cosAbs (q - r) n ≤ recipPow2 n
cosAbs-diff-le q r 0≤q q≤1 0≤r r≤1 n =
  cosAbs-diff-case q r 0≤q q≤1 0≤r r≤1 n (≤-total q r)

------------------------------------------------------------------------
-- The sine part is the difference of the two cosine rows
--
-- 正弦部分是两条余弦行之差

-- The cosine of a sum is the cosine row plus the sine part.
--
-- 和的余弦等于余弦行加正弦部分。
cosAdd-row : (q r : ℚ) (n : ℕ)
           → cosAbs (q + r) n ≡ convRow (cosAbs q) (cosAbs r) n + convS q r n
cosAdd-row q r n =
  sym (trans (cong (_+ convS q r n) (cosConv-eq q r n))
             (sub-shift-cancel (cosAbs (q + r) n) (convS q r n)))

-- Twice the sine part is the difference of the two cosine rows.
--
-- 正弦部分的两倍是两条余弦行之差。
convS-cos-diff : (q r : ℚ) (n : ℕ)
               → cosAbs (q + r) n - cosAbs (q - r) n ≡ convS q r n + convS q r n
convS-cos-diff q r n = begin
  cosAbs (q + r) n - cosAbs (q - r) n
    ≡⟨ cong₂ _-_ (cosAdd-row q r n) (cosAbs-sub q r n) ⟩
  (convRow (cosAbs q) (cosAbs r) n + convS q r n)
    - (convRow (cosAbs q) (cosAbs r) n - convS q r n)
    ≡⟨ sub-diff-shift (convRow (cosAbs q) (cosAbs r) n + convS q r n)
                      (convRow (cosAbs q) (cosAbs r) n) (convS q r n) ⟩
  ((convRow (cosAbs q) (cosAbs r) n + convS q r n)
    - convRow (cosAbs q) (cosAbs r) n) + convS q r n
    ≡⟨ cong (_+ convS q r n)
            (trans (cong (λ z → z - convRow (cosAbs q) (cosAbs r) n)
                         (+-comm (convRow (cosAbs q) (cosAbs r) n) (convS q r n)))
                   (sub-add-cancelˡ (convS q r n)
                                    (convRow (cosAbs q) (cosAbs r) n))) ⟩
  convS q r n + convS q r n ∎

------------------------------------------------------------------------
-- The cosine row of a difference is bounded in absolute value
--
-- 差的余弦行按绝对值有界

-- Each branch reads the difference on its non-negative side.
--
-- 每一分支都在非负一侧读出该差。
cosAbs-abs-case : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
                → q ≤ r ⊎ r ≤ q → ∣ cosAbs (q - r) n ∣ ≤ recipPow2 n
cosAbs-abs-case q r 0≤q q≤1 0≤r r≤1 n (inj₁ q≤r) =
  ≤-trans (≤-reflexive (trans (cong ∣_∣ (cosAbs-swap q r n))
                              (0≤p⇒∣p∣≡p (cosAbs-nonNeg (r - q) (0≤diff q≤r) n))))
          (cosAbs-diff-le r q 0≤r r≤1 0≤q q≤1 n)
cosAbs-abs-case q r 0≤q q≤1 0≤r r≤1 n (inj₂ r≤q) =
  ≤-trans (≤-reflexive (0≤p⇒∣p∣≡p (cosAbs-nonNeg (q - r) (0≤diff r≤q) n)))
          (cosAbs-diff-le q r 0≤q q≤1 0≤r r≤1 n)

-- The absolute value of the difference row stays below the dyadic reciprocal.
--
-- 差行的绝对值不超过二进倒数。
cosAbs-abs-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
              → ∣ cosAbs (q - r) n ∣ ≤ recipPow2 n
cosAbs-abs-le q r 0≤q q≤1 0≤r r≤1 n =
  cosAbs-abs-case q r 0≤q q≤1 0≤r r≤1 n (≤-total q r)

------------------------------------------------------------------------
-- Negation is bounded by the absolute value
--
-- 取负不超过绝对值

-- Each branch writes the absolute value on its own side.
--
-- 每一分支把绝对值写到相应一侧。
neg≤abs-case : (x : ℚ) → x ≤ 0ℚ ⊎ 0ℚ ≤ x → - x ≤ ∣ x ∣
neg≤abs-case x (inj₁ x≤0) =
  begin≤ - x
    ≈⟨ sym (trans (sym (∣-p∣≡∣p∣ x))
                  (0≤p⇒∣p∣≡p
                    (≤-trans (≤-reflexive (sym neg-0)) (neg-antimono-≤ x≤0)))) ⟩
    ∣ x ∣ ≤∎
neg≤abs-case x (inj₂ 0≤x) =
  begin≤ - x
    ≤⟨ ≤-trans (neg-antimono-≤ 0≤x) (≤-reflexive (sym neg-0)) ⟩
    0ℚ
    ≤⟨ 0≤x ⟩
    x
    ≈⟨ sym (0≤p⇒∣p∣≡p 0≤x) ⟩
    ∣ x ∣ ≤∎

-- The negation of a number stays below its absolute value.
--
-- 数的取负不超过其绝对值。
neg≤abs : (x : ℚ) → - x ≤ ∣ x ∣
neg≤abs x = neg≤abs-case x (≤-total x 0ℚ)

------------------------------------------------------------------------
-- The sine part is bounded by the dyadic reciprocal
--
-- 正弦部分被二进倒数界住

-- A difference of two bounded terms is bounded by the doubled bound.
--
-- 两个有界项之差被加倍后的界界住。
diff-le-recip : (A B : ℚ) (n : ℕ) → A ≤ recipPow2 n → ∣ B ∣ ≤ recipPow2 n
              → A - B ≤ recipPow2 n + recipPow2 n
diff-le-recip A B n A≤ B≤ = +-mono-≤ A≤ (≤-trans (neg≤abs B) B≤)

-- The sine part is half the difference of the two cosine rows.
--
-- 正弦部分是两条余弦行之差的一半。
convS-half : (q r : ℚ) (m : ℕ)
           → convS q r m ≡ (cosAbs (q + r) m - cosAbs (q - r) m) * half
convS-half q r m = sym (begin
  (cosAbs (q + r) m - cosAbs (q - r) m) * half
    ≡⟨ cong (_* half) (convS-cos-diff q r m) ⟩
  (convS q r m + convS q r m) * half
    ≡⟨ *-distribʳ-+ half (convS q r m) (convS q r m) ⟩
  convS q r m * half + convS q r m * half
    ≡⟨ two-half (convS q r m) ⟩
  convS q r m ∎)

-- The sine part stays below the dyadic reciprocal.
--
-- 正弦部分不超过二进倒数。
convS-le-recip : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                 (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                 (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ) (m : ℕ)
               → convS q r m ≤ recipPow2 m
convS-le-recip q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤1 m =
  begin≤ convS q r m
    ≈⟨ convS-half q r m ⟩
    (cosAbs (q + r) m - cosAbs (q - r) m) * half
    ≤⟨ *-monoʳ-≤-nonNeg half {{nonNegative 0≤half}}
         (diff-le-recip (cosAbs (q + r) m) (cosAbs (q - r) m) m
           (cosAbs≤recipPow2 (q + r) 0≤qr qr≤1 m)
           (cosAbs-abs-le q r 0≤q q≤1 0≤r r≤1 m)) ⟩
    (recipPow2 m + recipPow2 m) * half
    ≈⟨ trans (*-distribʳ-+ half (recipPow2 m) (recipPow2 m))
             (two-half (recipPow2 m)) ⟩
    recipPow2 m ≤∎

-- The upper triangle of the sine product is bounded by the dyadic reciprocal.
--
-- 正弦积的上三角被二进倒数界住。
up-bound-sin : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
               (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
               (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ) (n : ℕ)
             → ∣ up-term (sinAbs q) (sinAbs r) n ∣ ≤ recipPow2 (suc n)
up-bound-sin q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤1 n =
  begin≤ ∣ up-term (sinAbs q) (sinAbs r) n ∣
    ≤⟨ up-abs-le (sinAbs q) (sinAbs r) n
         (λ k k<sucn → row-tail-bound (sinAbs r) (sinAbs-dec r 0≤r r≤1)
                          (sinAbs-nonNeg r 0≤r) (n ∸ k) (n ∸ (n ∸ k)))
         (sinAbs-nonNeg q 0≤q) ⟩
    cosRowB (sinAbs q) (sinAbs r) n
    ≤⟨ cosRowB-step (sinAbs q) (sinAbs r) n
         (nonNeg-mul (sinAbs q (suc n)) (sinAbs r 0)
           (sinAbs-nonNeg q 0≤q (suc n)) (sinAbs-nonNeg r 0≤r 0)) ⟩
    convRow (sinAbs q) (sinAbs r) (suc n)
    ≈⟨ sym (convS-suc q r (suc n)) ⟩
    convS q r (suc (suc n))
    ≤⟨ convS-le-recip q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤1 (suc (suc n)) ⟩
    recipPow2 (suc (suc n))
    ≤⟨ recipPow2-mono (NP.n≤1+n (suc n)) ⟩
    recipPow2 (suc n) ≤∎

------------------------------------------------------------------------
-- The same bounds inside the window two
--
-- 窗口二之内的同类界

-- A difference of two terms bounded by one constant is bounded by twice it.
--
-- 两个被同一常数界住的项之差被该常数的两倍界住。
diff-le-recip-two : (A B C : ℚ) → A ≤ C → ∣ B ∣ ≤ C → A - B ≤ C + C
diff-le-recip-two A B C A≤C B≤C = +-mono-≤ A≤C (≤-trans (neg≤abs B) B≤C)

-- A dyadic reciprocal is bounded by twice the previous one.
--
-- 二进倒数被其前一项的两倍界住。
recipPow2-suc≤two-mul : (m : ℕ) → recipPow2 (suc m) ≤ 2ℚ * recipPow2 m
recipPow2-suc≤two-mul m =
  ≤-trans (recipPow2-mono (NP.n≤1+n m)) (one≤two-mul (recipPow2 m) (0≤recipPow2 m))

-- The sine part stays below twice the dyadic reciprocal inside the window
-- two. The difference form of the sine part pays only one factor two per
-- cosine row, and the shifted argument stays inside the bound two because
-- both arguments are inside one.
--
-- 正弦部分在窗口二之内不超过二进倒数的两倍。正弦部分的差式对每条余弦行只付一
-- 个因子二，平移后的自变量因两个自变量都在一之内而落在二之内。
convS-le-recip-two : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                     (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                     (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ) (m : ℕ)
                   → convS q r (suc m) ≤ 2ℚ * recipPow2 m
convS-le-recip-two q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 m =
  begin≤ convS q r (suc m)
    ≈⟨ convS-half q r (suc m) ⟩
    (cosAbs (q + r) (suc m) - cosAbs (q - r) (suc m)) * half
    ≤⟨ *-monoʳ-≤-nonNeg half {{nonNegative 0≤half}}
         (diff-le-recip-two (cosAbs (q + r) (suc m)) (cosAbs (q - r) (suc m))
           (2ℚ * recipPow2 m)
           (cosAbs≤two-recipPow2 (q + r) 0≤qr qr≤2 m)
           (≤-trans (cosAbs-abs-le q r 0≤q q≤1 0≤r r≤1 (suc m))
                    (recipPow2-suc≤two-mul m))) ⟩
    (2ℚ * recipPow2 m + 2ℚ * recipPow2 m) * half
    ≈⟨ trans (*-distribʳ-+ half (2ℚ * recipPow2 m) (2ℚ * recipPow2 m))
             (two-half (2ℚ * recipPow2 m)) ⟩
    2ℚ * recipPow2 m ≤∎

-- The upper triangle of the sine product stays below twice the dyadic
-- reciprocal, inside the window two.
--
-- 正弦积的上三角在窗口二之内落在二进倒数的两倍之下。
up-bound-sin-two : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                   (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                   (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ) (n : ℕ)
                 → ∣ up-term (sinAbs q) (sinAbs r) n ∣ ≤ 2ℚ * recipPow2 (suc n)
up-bound-sin-two q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 n =
  begin≤ ∣ up-term (sinAbs q) (sinAbs r) n ∣
    ≤⟨ up-abs-le (sinAbs q) (sinAbs r) n
         (λ k k<sucn → row-tail-bound (sinAbs r) (sinAbs-dec r 0≤r r≤1)
                          (sinAbs-nonNeg r 0≤r) (n ∸ k) (n ∸ (n ∸ k)))
         (sinAbs-nonNeg q 0≤q) ⟩
    cosRowB (sinAbs q) (sinAbs r) n
    ≤⟨ cosRowB-step (sinAbs q) (sinAbs r) n
         (nonNeg-mul (sinAbs q (suc n)) (sinAbs r 0)
           (sinAbs-nonNeg q 0≤q (suc n)) (sinAbs-nonNeg r 0≤r 0)) ⟩
    convRow (sinAbs q) (sinAbs r) (suc n)
    ≈⟨ sym (convS-suc q r (suc n)) ⟩
    convS q r (suc (suc n))
    ≤⟨ convS-le-recip-two q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 (suc n) ⟩
    2ℚ * recipPow2 (suc n) ≤∎

------------------------------------------------------------------------
-- Alternating sums under a sign flip
--
-- 符号翻转下的交错和

-- Reading the pointwise cosine flip through the alternating sum keeps the
-- cosine rows even.
--
-- 把余弦行的逐点翻转读穿交错和，余弦行保持偶性。
cosAltSum-neg : (q : ℚ) (d : ℕ)
  → altSum (cosAbs (- q)) d ≡ altSum (cosAbs q) d
cosAltSum-neg q d = altSum-cong (cosAbs (- q)) (cosAbs q) (cosAbs-neg q) d

-- Reading the pointwise sine flip through the alternating sum makes the
-- sine rows odd, the negation standing outside the whole sum.
--
-- 把正弦行的逐点翻转读穿交错和，正弦行呈奇性，取负落在整个和之外。
sinAltSum-neg : (q : ℚ) (d : ℕ)
  → altSum (sinAbs (- q)) d ≡ - altSum (sinAbs q) d
sinAltSum-neg q d = altSum-neg (sinAbs q) (sinAbs (- q)) (sinAbs-neg q) d
