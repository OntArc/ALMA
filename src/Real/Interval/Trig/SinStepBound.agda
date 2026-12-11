------------------------------------------------------------------------
-- Products, shifted tails and the sine term at the shifted bound
--
-- 乘积、移位尾段与平移界处的正弦通项
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinStepBound where

open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _∸_) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational as ℚR using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_; ∣_∣)
  renaming (_≤_ to _≤ℚ_)
open import Data.Rational.Properties using
  (*-assoc; *-comm; *-identityˡ; *-identityʳ; *-distribˡ-+; *-distribʳ-+
  ; *-cancelˡ-≤-pos; neg-distribˡ-*; +-assoc; +-identityˡ; +-comm
  ; ≤-reflexive; ≤-<-trans; *-zeroʳ; +-identityʳ; ≤-refl; ≤-trans; +-mono-≤
  ; ∣p*q∣≡∣p∣*∣q∣; ∣p+q∣≤∣p∣+∣q∣; 0≤p⇒∣p∣≡p; 0≤∣p∣; ∣-p∣≡∣p∣
  ; *-zeroˡ; +-inverseʳ; +-inverseˡ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Real.Interval.Atan.Core using
  (idx; altSum; altSum-suc; altSum-bounds; altSum-diff; shift; sign; sign-add)
open import Real.Interval.Exp.Factorial using
  (invProd; prod; invProd-mul-embed; term-factorial)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Rational using (powQ; powQ-suc)
open import Real.Interval.Trig.ParitySum using (bc; dbl)
open import Real.Interval.Trig.Term using
  (cosAbs; sinAbs; cosIdx; cosAbs-dec; cosAbs-nonNeg; sinAbs-nonNeg)
open import Real.Interval.Trig.Limit using (altSum-cong)
open import Real.Interval.Trig.Coeff using (nsumQ; coef)
open import Real.Interval.Trig.SumShift using
  (row; nsumQ-mul; nsumQ-cong; nsumQ-dbl; dbl-add; dbl-∸; powQ-add-binom)
open import Real.Interval.Trig.RowConv
open import Real.Interval.Trig.SumSquare

------------------------------------------------------------------------
-- Non-negativity of products and of the shifted tails
--
-- 乘积的非负性与移位尾段的界

-- The empty product of two nonnegatives is below their product.
--
-- 两个非负数之积非负。
nonNeg-mul : (x y : ℚ) → 0ℚ ≤ℚ x → 0ℚ ≤ℚ y → 0ℚ ≤ℚ x * y
nonNeg-mul x y 0≤x 0≤y =
  ≤-trans (≤-reflexive (sym (*-zeroʳ 0ℚ)))
          (*-mono-≤-nonNeg (≤-refl {x = 0ℚ}) 0≤x (≤-refl {x = 0ℚ}) 0≤y)

-- A number sits below itself with a zero appended.
--
-- 一个数不超过它与零之和。
x≤x+0 : (x : ℚ) → x ≤ℚ ℚR._+_ x 0ℚ
x≤x+0 x = ≤-reflexive (sym (+-identityʳ x))

-- Adding a nonnegative term does not decrease the sum.
--
-- 加上非负项使和不减。
le-add-nonNeg : (x y : ℚ) → 0ℚ ≤ℚ y → x ≤ℚ ℚR._+_ x y
le-add-nonNeg x y 0≤y =
  ≤-trans (x≤x+0 x) (+-mono-≤ (≤-refl {x = x}) 0≤y)

-- The signed coefficient of a shifted index splits through the leading sign.
--
-- 移位指标的带号系数经首符号拆开。
altCoef-sum-split : (b : ℕ → ℚ) (m j : ℕ)
                  → altCoef b (suc m +ℕ j) ≡ sign (suc m) * (sign j * b (suc m +ℕ j))
altCoef-sum-split b m j =
  trans (cong (λ s → s * b (suc m +ℕ j)) (sign-add (suc m) j))
        (*-assoc (sign (suc m)) (sign j) (b (suc m +ℕ j)))

-- A shifted row tail is the leading sign times the shifted alternating sum.
--
-- 移位行尾和等于首符号乘以移位交错和。
row-tail-eq : (b : ℕ → ℚ) (m k : ℕ)
            → nsumQ (λ j → altCoef b (suc m +ℕ j)) k
              ≡ sign (suc m) * altSum (λ j → b (suc m +ℕ j)) k
row-tail-eq b m k = begin
  nsumQ (λ j → altCoef b (suc m +ℕ j)) k
    ≡⟨ nsumQ-cong (λ j → altCoef b (suc m +ℕ j))
                (λ j → sign (suc m) * (sign j * b (suc m +ℕ j))) k
                (λ j _ → altCoef-sum-split b m j) ⟩
  nsumQ (λ j → sign (suc m) * (sign j * b (suc m +ℕ j))) k
    ≡⟨ nsumQ-mulˡ (sign (suc m)) (λ j → sign j * b (suc m +ℕ j)) k ⟩
  sign (suc m) * nsumQ (λ j → sign j * b (suc m +ℕ j)) k
    ≡⟨ cong (λ z → sign (suc m) * z)
             (sym (altSum-nsumQ (λ j → b (suc m +ℕ j)) k)) ⟩
  sign (suc m) * altSum (λ j → b (suc m +ℕ j)) k ∎

-- A monotone coefficient stays monotone after shifting the index.
--
-- 单调系数在指标移位后仍单调。
shift-dec : (b : ℕ → ℚ) (dec : ∀ k → b (suc k) ≤ℚ b k) (m j : ℕ)
          → b (suc m +ℕ suc j) ≤ℚ b (suc m +ℕ j)
shift-dec b dec m j =
  ≤-trans (≤-reflexive (cong b (NP.+-suc (suc m) j))) (dec (suc m +ℕ j))

-- The shifted alternating tail is nonnegative.
--
-- 移位交错尾段非负。
tail-nonNeg : (b : ℕ → ℚ) (dec : ∀ k → b (suc k) ≤ℚ b k)
              (0≤b : ∀ k → 0ℚ ≤ℚ b k) (m k : ℕ)
            → 0ℚ ≤ℚ altSum (λ j → b (suc m +ℕ j)) k
tail-nonNeg b dec 0≤b m k =
  proj₁ (altSum-bounds (λ j → b (suc m +ℕ j))
    (λ j → shift-dec b dec m j) (λ j → 0≤b (suc m +ℕ j)) k)

-- The shifted alternating tail is bounded by its leading coefficient.
--
-- 移位交错尾段被其首项系数界住。
tail-le : (b : ℕ → ℚ) (dec : ∀ k → b (suc k) ≤ℚ b k)
          (0≤b : ∀ k → 0ℚ ≤ℚ b k) (m k : ℕ)
        → altSum (λ j → b (suc m +ℕ j)) k ≤ℚ b (suc m)
tail-le b dec 0≤b m k =
  ≤-trans
    (proj₂ (altSum-bounds (λ j → b (suc m +ℕ j))
      (λ j → shift-dec b dec m j) (λ j → 0≤b (suc m +ℕ j)) k))
    (≤-reflexive (cong b (NP.+-identityʳ (suc m))))

-- A shifted row tail is bounded by the coefficient at the shifted index.
--
-- 移位行尾和被移位指标处的系数界住。
row-tail-bound : (b : ℕ → ℚ) (dec : ∀ k → b (suc k) ≤ℚ b k)
                 (0≤b : ∀ k → 0ℚ ≤ℚ b k) (m k : ℕ)
               → ∣ nsumQ (λ j → altCoef b (suc m +ℕ j)) k ∣ ≤ℚ b (suc m)
row-tail-bound b dec 0≤b m k =
  ≤-trans
    (≤-reflexive (begin
      ∣ nsumQ (λ j → altCoef b (suc m +ℕ j)) k ∣
        ≡⟨ cong (λ z → ∣ z ∣) (row-tail-eq b m k) ⟩
      ∣ sign (suc m) * altSum (λ j → b (suc m +ℕ j)) k ∣
        ≡⟨ sign-mul-abs (suc m) (altSum (λ j → b (suc m +ℕ j)) k) ⟩
      ∣ altSum (λ j → b (suc m +ℕ j)) k ∣
        ≡⟨ 0≤p⇒∣p∣≡p (tail-nonNeg b dec 0≤b m k) ⟩
      altSum (λ j → b (suc m +ℕ j)) k ∎))
    (tail-le b dec 0≤b m k)

-- Subtracting a summand and adding it back cancels out.
--
-- 减去再加回同一项相互抵消。
sub-add-cancelˡ : (x y : ℚ) → (ℚR._+_ x y) - y ≡ x
sub-add-cancelˡ x y = begin
  (ℚR._+_ x y) - y        ≡⟨ +-assoc x y (- y) ⟩
  ℚR._+_ x (ℚR._+_ y (- y))  ≡⟨ cong (ℚR._+_ x) (+-inverseʳ y) ⟩
  ℚR._+_ x 0ℚ          ≡⟨ +-identityʳ x ⟩
  x                        ∎

-- Subtracting a term then re-adding it returns the minuend.
--
-- 先减后加回同一项得回被减数。
sub-add-cancelʳ : (x y : ℚ) → (x - y) + y ≡ x
sub-add-cancelʳ x y = begin
  (x - y) + y           ≡⟨ +-assoc x (- y) y ⟩
  x + ((- y) + y)       ≡⟨ cong (x +_) (+-inverseˡ y) ⟩
  x + 0ℚ               ≡⟨ +-identityʳ x ⟩
  x                     ∎

-- Subtracting a nonnegative term does not increase the minuend.
--
-- 减去的项非负时被减数不增。
sub-le : (x y : ℚ) → 0ℚ ≤ℚ y → x - y ≤ℚ x
sub-le x y 0≤y =
  ≤-trans (le-add-nonNeg (x - y) y 0≤y) (≤-reflexive (sub-add-cancelʳ x y))

-- The sine part of the cosine split.
--
-- 余弦劈分中的正弦部分。
convS : (q r : ℚ) (n : ℕ) → ℚ
convS q r n = nsumQ (λ i → sinAbs q i * sinAbs r (n ∸ suc i)) n

-- The sine part of the cosine split is nonnegative.
--
-- 余弦劈分中的正弦部分非负。
cosS-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (0≤r : 0ℚ ≤ℚ r) (n : ℕ)
            → 0ℚ ≤ℚ convS q r n
cosS-nonNeg q r 0≤q 0≤r n =
  nsumQ-nonNeg (λ i → sinAbs q i * sinAbs r (n ∸ suc i))
    (λ i → nonNeg-mul (sinAbs q i) (sinAbs r (n ∸ suc i))
                            (sinAbs-nonNeg q 0≤q i)
                            (sinAbs-nonNeg r 0≤r (n ∸ suc i))) n

-- The cosine row is the cosine of the sum minus its sine part.
--
-- 余弦行等于和余弦减去其正弦部分。
cosConv-eq : (q r : ℚ) (n : ℕ)
           → convRow (cosAbs q) (cosAbs r) n ≡ cosAbs (q + r) n - convS q r n
cosConv-eq q r n =
  sym (trans
    (sym (cong (λ z → z - convS q r n) (sym (cosAbs-add q r n))))
    (sub-add-cancelˡ (convRow (cosAbs q) (cosAbs r) n) (convS q r n)))

-- The cosine row stays below the cosine of the sum.
--
-- 余弦行不超过和余弦。
cosConv-le : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (0≤r : 0ℚ ≤ℚ r) (n : ℕ)
           → convRow (cosAbs q) (cosAbs r) n ≤ℚ cosAbs (q + r) n
cosConv-le q r 0≤q 0≤r n =
  ≤-trans (≤-reflexive (cosConv-eq q r n))
            (sub-le (cosAbs (q + r) n) (convS q r n) (cosS-nonNeg q r 0≤q 0≤r n))

-- Appending the last row term keeps the row below the full convolution.
--
-- 补上末项后行和不超过整条卷积。
cosRowB-step : (a b : ℕ → ℚ) (n : ℕ) (0ab : 0ℚ ≤ℚ a (suc n) * b 0)
             → cosRowB a b n ≤ℚ convRow a b (suc n)
cosRowB-step a b n 0ab =
  ≤-trans (le-add-nonNeg (cosRowB a b n) (a (suc n) * b 0) 0ab)
            (≤-reflexive (sym (conv-swap-d a b n)))

-- The cosine row is bounded by the cosine of the sum one level up.
--
-- 余弦行被上一层和余弦界住。
cosRowB-add-le : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (0≤r : 0ℚ ≤ℚ r) (n : ℕ)
               → cosRowB (cosAbs q) (cosAbs r) n ≤ℚ cosAbs (q + r) (suc n)
cosRowB-add-le q r 0≤q 0≤r n =
  ≤-trans (cosRowB-step (cosAbs q) (cosAbs r) n
              (nonNeg-mul (cosAbs q (suc n)) (cosAbs r 0)
              (cosAbs-nonNeg q 0≤q (suc n)) (cosAbs-nonNeg r 0≤r 0)))
            (cosConv-le q r 0≤q 0≤r (suc n))

-- Cosine coefficients decrease as the index grows on the unit interval.
--
-- 余弦系数在单位区间内随指标递减。
cosAbs-row-dec : (r : ℚ) (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ) (m : ℕ)
               → cosAbs r (suc m) ≤ℚ cosAbs r m
cosAbs-row-dec r 0≤r r≤1 m = cosAbs-dec r 0≤r r≤1 m

-- The upper triangle of the cosine product is bounded by the cosine of the sum.
--
-- 余弦积的上三角被和余弦界住。
up-bound : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ)
           (n : ℕ)
         → ∣ up-term (cosAbs q) (cosAbs r) n ∣ ≤ℚ cosAbs (q + r) (suc n)
up-bound q r 0≤q 0≤r r≤1 n =
  ≤-trans
    (up-abs-le (cosAbs q) (cosAbs r) n
      (λ k k<sucn → row-tail-bound (cosAbs r) (cosAbs-row-dec r 0≤r r≤1)
                       (cosAbs-nonNeg r 0≤r) (n ∸ k) (n ∸ (n ∸ k)))
      (cosAbs-nonNeg q 0≤q))
    (cosRowB-add-le q r 0≤q 0≤r n)

-- The alternating sum of the cosine row is the cosine of the sum minus its sine part.
--
-- 余弦行的交错和等于和余弦减去其正弦部分。
convSum-eq : (q r : ℚ) (n : ℕ)
           → altSum (convRow (cosAbs q) (cosAbs r)) (suc n)
             ≡ altSum (cosAbs (q + r)) (suc n) - altSum (convS q r) (suc n)
convSum-eq q r n =
  sym (trans (altSum-diff (cosAbs (q + r)) (convS q r) (suc n))
        (altSum-cong (λ j → cosAbs (q + r) j - convS q r j)
                     (convRow (cosAbs q) (cosAbs r))
                     (λ j → sym (cosConv-eq q r j)) (suc n)))

-- The product of the cosine partial sums is the cosine of the sum up to two terms.
--
-- 余弦部分和之积等于和余弦，只差正弦部分与上三角两项。
cosProd-diag : (q r : ℚ) (n : ℕ)
             → altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
               ≡ altSum (cosAbs (q + r)) (suc n) - altSum (convS q r) (suc n)
                 + up-term (cosAbs q) (cosAbs r) n
cosProd-diag q r n =
  trans (altSum-mul-diag (cosAbs q) (cosAbs r) n)
        (cong (λ z → z + up-term (cosAbs q) (cosAbs r) n) (convSum-eq q r n))

-- Adding a term on the left and subtracting it again leaves the term.
--
-- 左边加一项再减回去，只剩这一项。
add-cancel-left : (a c : ℚ) → (a + c) - a ≡ c
add-cancel-left a c = begin
  (a + c) - a        ≡⟨ +-assoc a c (- a) ⟩
  a + (c + (- a))    ≡⟨ cong (a +_) (+-comm c (- a)) ⟩
  a + ((- a) + c)    ≡⟨ sym (+-assoc a (- a) c) ⟩
  (a + (- a)) + c    ≡⟨ cong (_+ c) (+-inverseʳ a) ⟩
  0ℚ + c            ≡⟨ +-identityˡ c ⟩
  c                  ∎

-- Subtracting and adding back the outer term shuffles the two inner ones.
--
-- 减回外层项后，两个内层项互换位置。
sub-shuffle : (a b c : ℚ) → ((a - b) + c) - a ≡ c - b
sub-shuffle a b c = begin
  ((a - b) + c) - a       ≡⟨ cong (λ z → z - a) (+-assoc a (- b) c) ⟩
  (a + ((- b) + c)) - a   ≡⟨ add-cancel-left a ((- b) + c) ⟩
  (- b) + c               ≡⟨ +-comm (- b) c ⟩
  c - b                   ∎

-- The product of the cosine partial sums exceeds the cosine partial sum by two terms.
--
-- 余弦部分和之积超出和余弦的部分和，差值就是正弦部分与上三角两项。
cosProd-sub : (q r : ℚ) (n : ℕ)
            → altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
              - altSum (cosAbs (q + r)) (suc n)
              ≡ up-term (cosAbs q) (cosAbs r) n - altSum (convS q r) (suc n)
cosProd-sub q r n =
  trans (cong (λ z → z - altSum (cosAbs (q + r)) (suc n)) (cosProd-diag q r n))
        (sub-shuffle (altSum (cosAbs (q + r)) (suc n))
                     (altSum (convS q r) (suc n))
                     (up-term (cosAbs q) (cosAbs r) n))

------------------------------------------------------------------------
-- The sine term at the shifted bound
--
-- 平移界处的正心通项

-- Doubling up to a shifted bound is bounded by the doubled bound.
--
-- 到平移界为止的双倍不超过双倍界。
dbl-≤-add : (i n : ℕ) → i ≤ n → dbl i ≤ n +ℕ n
dbl-≤-add i n b =
  NP.≤-trans (NP.≤-reflexive (sym (dbl-add i))) (NP.+-mono-≤ b b)

-- Doubling preserves order.
--
-- 双倍保序。
dbl-mono≤ : (i n : ℕ) → i ≤ n → dbl i ≤ dbl n
dbl-mono≤ i n b =
  NP.≤-trans (dbl-≤-add i n b) (NP.≤-reflexive (dbl-add n))

-- One above the doubled bound reads through the doubled difference.
--
-- 双倍界加一经双倍差读出。
suc-dbl-∸ : (i n : ℕ) → i ≤ n → suc (dbl n) ∸ dbl i ≡ suc (dbl (n ∸ i))
suc-dbl-∸ i n b =
  trans (NP.∸-suc (dbl-mono≤ i n b)) (cong suc (dbl-∸ i n))

-- The sine term of a sum is the binomial row at the odd index.
--
-- 和的正心通项是奇下标处的二项式行。
sinAbs-row-dbl : (q r : ℚ) (n : ℕ)
               → sinAbs (q + r) n ≡ row q r (suc (dbl n)) * invProd (suc (dbl n))
sinAbs-row-dbl q r n = begin
  sinAbs (q + r) n
    ≡⟨ term-factorial (q + r) (idx n) ⟩
  powQ (q + r) (idx n) * invProd (idx n)
    ≡⟨ cong (λ z → powQ (q + r) z * invProd z) (sinIdx-dbl n) ⟩
  powQ (q + r) (suc (dbl n)) * invProd (suc (dbl n))
    ≡⟨ cong (λ z → z * invProd (suc (dbl n))) (powQ-add-binom q r (suc (dbl n))) ⟩
  row q r (suc (dbl n)) * invProd (suc (dbl n)) ∎

-- The sine term of a sum is the bare convolution sum at the odd bound.
--
-- 和的正心通项是奇界处的纯卷积和。
sinAbs-split-a : (q r : ℚ) (n : ℕ)
               → sinAbs (q + r) n
                 ≡ nsumQ (λ k → coef k (suc (dbl n) ∸ k)
                   * powQ q k * powQ r (suc (dbl n) ∸ k)) (suc (suc (dbl n)))
sinAbs-split-a q r n = trans (sinAbs-row-dbl q r n) (row-mul-inv q r (suc (dbl n)))

-- A sum up to the even bound steps one term at a time.
--
-- 到偶界为止的和式逐项展开。
nsumQ-suc-step : (g : ℕ → ℚ) (m : ℕ)
               → nsumQ g (suc m) ≡ ℚR._+_ (nsumQ g m) (g m)
nsumQ-suc-step g m = refl

-- A sum up to the even bound splits into even and odd halves.
--
-- 到偶界为止的和式儡成偶半与奇半各自的卷积和。
nsumQ-dbl-suc : (f : ℕ → ℚ) (n : ℕ)
              → nsumQ f (suc (suc (dbl n)))
              ≡ ℚR._+_ (nsumQ (λ i → f (dbl i)) (suc n))
                       (nsumQ (λ i → f (suc (dbl i))) (suc n))
nsumQ-dbl-suc f n = begin
  nsumQ f (suc (suc (dbl n)))
    ≡⟨ nsumQ-suc-step f (suc (dbl n)) ⟩
  ℚR._+_ (nsumQ f (suc (dbl n))) (f (suc (dbl n)))
    ≡⟨ cong (λ z → ℚR._+_ z (f (suc (dbl n)))) (nsumQ-dbl f n) ⟩
  ℚR._+_ (ℚR._+_ (nsumQ (λ i → f (dbl i)) (suc n))
              (nsumQ (λ i → f (suc (dbl i))) n)) (f (suc (dbl n)))
    ≡⟨ +-assoc (nsumQ (λ i → f (dbl i)) (suc n))
               (nsumQ (λ i → f (suc (dbl i))) n) (f (suc (dbl n))) ⟩
  ℚR._+_ (nsumQ (λ i → f (dbl i)) (suc n))
        (ℚR._+_ (nsumQ (λ i → f (suc (dbl i))) n) (f (suc (dbl n))))
    ≡⟨ cong (λ z → ℚR._+_ (nsumQ (λ i → f (dbl i)) (suc n)) z)
                (sym (nsumQ-suc-step (λ i → f (suc (dbl i))) n)) ⟩
  ℚR._+_ (nsumQ (λ i → f (dbl i)) (suc n))
        (nsumQ (λ i → f (suc (dbl i))) (suc n)) ∎

-- The sine term splits into even and odd convolution halves.
--
-- 正心通项儡成偶半与奇半各自的卷积和。
sinAbs-split : (q r : ℚ) (n : ℕ)
             → sinAbs (q + r) n
               ≡ nsumQ (λ i → coef (dbl i) (suc (dbl n) ∸ dbl i)
                   * powQ q (dbl i) * powQ r (suc (dbl n) ∸ dbl i)) (suc n)
                 + nsumQ (λ i → coef (suc (dbl i)) (suc (dbl n) ∸ suc (dbl i))
                   * powQ q (suc (dbl i)) * powQ r (suc (dbl n) ∸ suc (dbl i))) (suc n)
sinAbs-split q r n =
  trans (sinAbs-split-a q r n)
        (nsumQ-dbl-suc (λ k → coef k (suc (dbl n) ∸ k)
                          * powQ q k * powQ r (suc (dbl n) ∸ k)) n)
