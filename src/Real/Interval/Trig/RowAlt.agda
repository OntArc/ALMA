------------------------------------------------------------------------
-- Row monotonicity, alternating bounds, cosine product and doubling
--
-- 行和单调、交错界、余弦积与倍角
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.RowAlt where

open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _∸_) renaming (_+_ to _+ℕ_)
open import Data.Nat.Base using (z≤n; s≤s)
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

open import Base.RationalRing using (flip3; swap-mid)
open import Real using
  (embed; ε; 2ℚ; embed-*; embed-mono-≤; 0≤embed; embed-suc-pos; 2ℚ≡1+1)
open import Real.Interval.Atan.Core using
  (idx; altSum; altSum-suc; altSum-bounds; altSum-diff; shift; sign; sign-add
  ; sign-abs)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≈⟨_⟩_; _≤∎)
open import Real.Interval.Trig.Term using
  (cosAbs; sinAbs; cosIdx; cosIdx-eq; cosAbs-dec; cosAbs-nonNeg; sinAbs-nonNeg)
open import Real.Interval.Trig.Order using
  (cosq; cosqW; cosPairW; cosW-mod; sinAbs-zero≡q)
open import Real.Interval.Trig.Limit using
  (centre-altLimit; altSum-cong; altLimit-cong-eq)
open import Real.Interval.Trig.Coeff using (nsumQ; coef)
open import Real.Interval.Trig.SumShift using
  (row; row-term; nsumQ-mul; nsumQ-cong; nsumQ-dbl; nsumQ-add; nsumQ-prefix-≤
  ; dbl-add; dbl-∸; dbl-∸-suc; dbl-suc-∸; powQ-add-binom)
open import Real.Interval.Trig.RowConv
open import Real.Interval.Trig.SumSquare
open import Real.Interval.Trig.SinStepBound
open import Real.Interval.Trig.SinHalfSplit

-- The row sum splits off its last summand.
--
-- 行和拆出末项。
convRow-split : (a b : ℕ → ℚ) (m : ℕ)
              → convRow a b (suc m)
                ≡ nsumQ (λ i → a i * b (suc m ∸ i)) (suc m) + a (suc m) * b 0
convRow-split a b m =
  cong (λ z → nsumQ (λ i → a i * b (suc m ∸ i)) (suc m) + a (suc m) * b z)
       (NP.n∸n≡0 m)

-- The product of a coefficient and six is non-negative.
--
-- 系数与六之积非负。
sinAbs-six-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (j : ℕ)
                  → 0ℚ ≤ℚ sinAbs q (suc j) * embed 6
sinAbs-six-nonNeg q 0≤q j =
  *-mono-≤-nonNeg {a = 0ℚ} {a' = sinAbs q (suc j)} {b = 0ℚ} {b' = embed 6}
                    ≤-refl (sinAbs-nonNeg q 0≤q (suc j)) ≤-refl (0≤embed 6)

-- Each row summand shrinks by six.
--
-- 行和的每个被加项按六缩小。
sinAbs-six-term : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
                  (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ)
                  (m i : ℕ) (i≤m : i ≤ m)
                → (sinAbs q i * sinAbs r (suc m ∸ i)) * embed 6
                  ≤ℚ sinAbs q i * sinAbs r (m ∸ i)
sinAbs-six-term q r 0≤q q≤1 0≤r r≤1 m i i≤m = begin≤
  (sinAbs q i * sinAbs r (suc m ∸ i)) * embed 6
    ≈⟨ cong (λ z → (sinAbs q i * sinAbs r z) * embed 6) (NP.∸-suc i≤m) ⟩
  (sinAbs q i * sinAbs r (suc (m ∸ i))) * embed 6
    ≈⟨ *-assoc (sinAbs q i) (sinAbs r (suc (m ∸ i))) (embed 6) ⟩
  sinAbs q i * (sinAbs r (suc (m ∸ i)) * embed 6)
    ≤⟨ *-mono-≤-nonNeg {a = sinAbs q i} {a' = sinAbs q i}
                         {b = sinAbs r (suc (m ∸ i)) * embed 6}
                         {b' = sinAbs r (m ∸ i)}
                         (sinAbs-nonNeg q 0≤q i) ≤-refl
                         (sinAbs-six-nonNeg r 0≤r (m ∸ i))
                         (sinAbs-step-six r 0≤r r≤1 (m ∸ i)) ⟩
  sinAbs q i * sinAbs r (m ∸ i) ≤∎

-- The last summand also shrinks by six.
--
-- 末项同样按六缩小。
sinAbs-six-last : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
                  (b0 : ℚ) (0≤b0 : 0ℚ ≤ℚ b0) (m : ℕ)
                → (sinAbs q (suc m) * b0) * embed 6 ≤ℚ sinAbs q m * b0
sinAbs-six-last q 0≤q q≤1 b0 0≤b0 m = begin≤
  (sinAbs q (suc m) * b0) * embed 6
    ≈⟨ flip3 (sinAbs q (suc m)) b0 (embed 6) ⟩
  (sinAbs q (suc m) * embed 6) * b0
    ≤⟨ *-mono-≤-nonNeg {a = sinAbs q (suc m) * embed 6} {a' = sinAbs q m}
                         {b = b0} {b' = b0}
                         (sinAbs-six-nonNeg q 0≤q m) (sinAbs-step-six q 0≤q q≤1 m)
                         0≤b0 ≤-refl ⟩
  sinAbs q m * b0 ≤∎

-- A product of two coefficient families is non-negative.
--
-- 两族系数之积非负。
sinAbs-mul-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (0≤r : 0ℚ ≤ℚ r)
                    (i j : ℕ) → 0ℚ ≤ℚ sinAbs q i * sinAbs r j
sinAbs-mul-nonNeg q r 0≤q 0≤r i j =
  *-mono-≤-nonNeg {a = 0ℚ} {a' = sinAbs q i} {b = 0ℚ} {b' = sinAbs r j}
                    ≤-refl (sinAbs-nonNeg q 0≤q i) ≤-refl (sinAbs-nonNeg r 0≤r j)

-- An element is bounded by a sum of non-negative summands that ends with it.
--
-- 非负和式的末项被该和式自身控制。
le-add : (x y : ℚ) → 0ℚ ≤ℚ y → x ≤ℚ y + x
le-add x y 0≤y =
  ≤-trans (≤-reflexive (sym (+-identityˡ x))) (+-mono-≤ 0≤y ≤-refl)

-- The last summand is bounded by the row sum.
--
-- 末项被行和控制。
convRow-last-le : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (0≤r : 0ℚ ≤ℚ r) (m : ℕ)
                → sinAbs q m * sinAbs r (m ∸ m) ≤ℚ convRow (sinAbs q) (sinAbs r) m
convRow-last-le q r 0≤q 0≤r m =
  le-add (sinAbs q m * sinAbs r (m ∸ m))
         (nsumQ (λ i → sinAbs q i * sinAbs r (m ∸ i)) m)
         (nsumQ-nonNeg (λ i → sinAbs q i * sinAbs r (m ∸ i))
                       (λ k → sinAbs-mul-nonNeg q r 0≤q 0≤r k (m ∸ k)) m)

-- The row sum splits into its middle sum and its last summand before scaling.
--
-- 行和在乘以六之前拆成中间和与末项。
convRow-six-split : (a b : ℕ → ℚ) (m : ℕ)
                  → convRow a b (suc m) * embed 6
                    ≡ nsumQ (λ i → a i * b (suc m ∸ i)) (suc m) * embed 6
                      + (a (suc m) * b 0) * embed 6
convRow-six-split a b m = begin
  convRow a b (suc m) * embed 6
    ≡⟨ cong (_* embed 6) (convRow-split a b m) ⟩
  (nsumQ (λ i → a i * b (suc m ∸ i)) (suc m) + a (suc m) * b 0) * embed 6
    ≡⟨ *-distribʳ-+ (embed 6)
                       (nsumQ (λ i → a i * b (suc m ∸ i)) (suc m)) (a (suc m) * b 0) ⟩
  nsumQ (λ i → a i * b (suc m ∸ i)) (suc m) * embed 6
    + (a (suc m) * b 0) * embed 6 ∎

-- The scaled row sum is bounded by the row sum plus its last summand.
--
-- 乘以六的行和被行和加末项控制。
convRow-six-bound : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
                    (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ) (m : ℕ)
                  → nsumQ (λ i → sinAbs q i * sinAbs r (suc m ∸ i)) (suc m) * embed 6
                    + (sinAbs q (suc m) * sinAbs r 0) * embed 6
                    ≤ℚ convRow (sinAbs q) (sinAbs r) m + sinAbs q m * sinAbs r (m ∸ m)
convRow-six-bound q r 0≤q q≤1 0≤r r≤1 m = begin≤
  nsumQ (λ i → sinAbs q i * sinAbs r (suc m ∸ i)) (suc m) * embed 6
    + (sinAbs q (suc m) * sinAbs r 0) * embed 6
    ≈⟨ cong₂ _+_
              (sym (nsumQ-mul (λ i → sinAbs q i * sinAbs r (suc m ∸ i)) (embed 6) (suc m)))
              refl ⟩
  nsumQ (λ i → (sinAbs q i * sinAbs r (suc m ∸ i)) * embed 6) (suc m)
    + (sinAbs q (suc m) * sinAbs r 0) * embed 6
    ≤⟨ +-mono-≤
        (nsumQ-mono-≤ (λ i → (sinAbs q i * sinAbs r (suc m ∸ i)) * embed 6)
                    (λ i → sinAbs q i * sinAbs r (m ∸ i)) (suc m)
                    (λ i p → sinAbs-six-term q r 0≤q q≤1 0≤r r≤1 m i (NP.≤-pred p)))
        (sinAbs-six-last q 0≤q q≤1 (sinAbs r 0) (sinAbs-nonNeg r 0≤r 0) m) ⟩
  nsumQ (λ i → sinAbs q i * sinAbs r (m ∸ i)) (suc m) + sinAbs q m * sinAbs r 0
    ≈⟨ cong (λ z → nsumQ (λ i → sinAbs q i * sinAbs r (m ∸ i)) (suc m)
                                  + sinAbs q m * sinAbs r z) (sym (NP.n∸n≡0 m)) ⟩
  nsumQ (λ i → sinAbs q i * sinAbs r (m ∸ i)) (suc m) + sinAbs q m * sinAbs r (m ∸ m) ≤∎

-- Doubling a non-negative rational is bounded by scaling it by six.
--
-- 非负有理数加倍被其乘以六控制。
two-le-six : (x : ℚ) → 0ℚ ≤ℚ x → x + x ≤ℚ x * embed 6
two-le-six x 0≤x = begin≤
  x + x
    ≈⟨ sym (cong₂ _+_ (*-identityʳ x) (*-identityʳ x)) ⟩
  x * 1ℚ + x * 1ℚ
    ≈⟨ sym (*-distribˡ-+ x 1ℚ 1ℚ) ⟩
  x * (1ℚ + 1ℚ)
    ≤⟨ *-mono-≤-nonNeg 0≤x ≤-refl
        (+-mono-≤ (0≤embed 1) (0≤embed 1))
        (≤-trans (≤-reflexive (sym 2ℚ≡1+1))
                   (embed-mono-≤ {m = 2} {n = 6} (s≤s (s≤s z≤n)))) ⟩
  x * embed 6 ≤∎

-- Right multiplication by six can be cancelled from an inequality.
--
-- 不等式两侧的右乘六可被约去。
cancel-six : (x y : ℚ) → x * embed 6 ≤ℚ y * embed 6 → x ≤ℚ y
cancel-six x y h =
  *-cancelˡ-≤-pos (embed 6) (begin≤
    embed 6 * x
      ≈⟨ *-comm (embed 6) x ⟩
    x * embed 6
      ≤⟨ h ⟩
    y * embed 6
      ≈⟨ *-comm y (embed 6) ⟩
    embed 6 * y ≤∎)

-- The row sum does not increase.
--
-- 行和不增。
convRow-add-last-le : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (0≤r : 0ℚ ≤ℚ r) (m : ℕ)
                    → convRow (sinAbs q) (sinAbs r) m + sinAbs q m * sinAbs r (m ∸ m)
                      ≤ℚ convRow (sinAbs q) (sinAbs r) m + convRow (sinAbs q) (sinAbs r) m
convRow-add-last-le q r 0≤q 0≤r m =
  +-mono-≤ {x = convRow (sinAbs q) (sinAbs r) m} {y = convRow (sinAbs q) (sinAbs r) m}
              {u = sinAbs q m * sinAbs r (m ∸ m)} {v = convRow (sinAbs q) (sinAbs r) m}
              ≤-refl (convRow-last-le q r 0≤q 0≤r m)

-- The row sum does not increase.
--
-- 行和不增。
convRow-mono : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
               (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ) (m : ℕ)
             → convRow (sinAbs q) (sinAbs r) (suc m) ≤ℚ convRow (sinAbs q) (sinAbs r) m
convRow-mono q r 0≤q q≤1 0≤r r≤1 m =
  cancel-six (convRow (sinAbs q) (sinAbs r) (suc m)) (convRow (sinAbs q) (sinAbs r) m)
    (begin≤
      convRow (sinAbs q) (sinAbs r) (suc m) * embed 6
        ≈⟨ convRow-six-split (sinAbs q) (sinAbs r) m ⟩
      nsumQ (λ i → sinAbs q i * sinAbs r (suc m ∸ i)) (suc m) * embed 6
        + (sinAbs q (suc m) * sinAbs r 0) * embed 6
        ≤⟨ convRow-six-bound q r 0≤q q≤1 0≤r r≤1 m ⟩
      convRow (sinAbs q) (sinAbs r) m + sinAbs q m * sinAbs r (m ∸ m)
        ≤⟨ convRow-add-last-le q r 0≤q 0≤r m ⟩
      convRow (sinAbs q) (sinAbs r) m + convRow (sinAbs q) (sinAbs r) m
        ≤⟨ two-le-six (convRow (sinAbs q) (sinAbs r) m)
             (nsumQ-nonNeg (λ i → sinAbs q i * sinAbs r (m ∸ i))
                           (λ k → sinAbs-mul-nonNeg q r 0≤q 0≤r k (m ∸ k))
                           (suc m)) ⟩
      convRow (sinAbs q) (sinAbs r) m * embed 6 ≤∎)

-- The row sum at index zero is the product of the two arguments.
--
-- 零指标处的行和是两个自变量之积。
convRow-head-qr : (q r : ℚ) → convRow (sinAbs q) (sinAbs r) 0 ≡ q * r
convRow-head-qr q r = begin
  convRow (sinAbs q) (sinAbs r) 0
    ≡⟨ +-identityˡ (sinAbs q 0 * sinAbs r (0 ∸ 0)) ⟩
  sinAbs q 0 * sinAbs r (0 ∸ 0)
    ≡⟨ cong₂ _*_ (sinAbs-zero≡q q) (sinAbs-zero≡q r) ⟩
  q * r ∎

-- The product of two unit-interval arguments is at most one.
--
-- 两个单位区间自变量之积不超过一。
qmul-le-one : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
              (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ)
            → q * r ≤ℚ 1ℚ
qmul-le-one q r 0≤q q≤1 0≤r r≤1 =
  ≤-trans (*-mono-≤-nonNeg 0≤q q≤1 0≤r r≤1)
           (≤-reflexive (*-identityˡ 1ℚ))

-- The row sum decreases towards index zero.
--
-- 行和朝零指标递减。
convRow-desc : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
               (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ) (k : ℕ)
             → convRow (sinAbs q) (sinAbs r) k ≤ℚ convRow (sinAbs q) (sinAbs r) 0
convRow-desc q r 0≤q q≤1 0≤r r≤1 zero = ≤-refl
convRow-desc q r 0≤q q≤1 0≤r r≤1 (suc k) =
  ≤-trans (convRow-mono q r 0≤q q≤1 0≤r r≤1 k)
           (convRow-desc q r 0≤q q≤1 0≤r r≤1 k)

-- The row sum of two unit-interval sine coefficients is at most one.
--
-- 单位区间正弦系数之行和不超过一。
convRow-le-one : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
                 (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ) (k : ℕ)
               → convRow (sinAbs q) (sinAbs r) k ≤ℚ 1ℚ
convRow-le-one q r 0≤q q≤1 0≤r r≤1 k = begin≤
  convRow (sinAbs q) (sinAbs r) k
    ≤⟨ convRow-desc q r 0≤q q≤1 0≤r r≤1 k ⟩
  convRow (sinAbs q) (sinAbs r) 0
    ≈⟨ convRow-head-qr q r ⟩
  q * r
    ≤⟨ qmul-le-one q r 0≤q q≤1 0≤r r≤1 ⟩
  1ℚ ≤∎

-- A sine row is non-negative termwise.
--
-- 正弦行逐项非负。
convRow-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (0≤r : 0ℚ ≤ℚ r) (n : ℕ)
               → 0ℚ ≤ℚ convRow (sinAbs q) (sinAbs r) n
convRow-nonNeg q r 0≤q 0≤r n =
  nsumQ-nonNeg (λ i → sinAbs q i * sinAbs r (n ∸ i))
    (λ k → sinAbs-mul-nonNeg q r 0≤q 0≤r k (n ∸ k)) (suc n)

-- The alternating sum of a sine row is non-negative.
--
-- 正弦行的交错和非负。
altSum-row-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
                    (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ) (d : ℕ)
                  → 0ℚ ≤ℚ altSum (convRow (sinAbs q) (sinAbs r)) d
altSum-row-nonNeg q r 0≤q q≤1 0≤r r≤1 d =
  proj₁ (altSum-bounds (convRow (sinAbs q) (sinAbs r))
    (λ n → convRow-mono q r 0≤q q≤1 0≤r r≤1 n)
    (λ n → convRow-nonNeg q r 0≤q 0≤r n) d)

-- The alternating sum of a sine row is bounded by the argument product.
--
-- 正弦行的交错和被自变量之积控制。
altSum-row-le : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
                (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ) (d : ℕ)
              → altSum (convRow (sinAbs q) (sinAbs r)) d ≤ℚ q * r
altSum-row-le q r 0≤q q≤1 0≤r r≤1 d =
  ≤-trans (proj₂ (altSum-bounds (convRow (sinAbs q) (sinAbs r))
    (λ n → convRow-mono q r 0≤q q≤1 0≤r r≤1 n)
    (λ n → convRow-nonNeg q r 0≤q 0≤r n) d))
    (≤-reflexive (convRow-head-qr q r))

-- The sine correction at index one vanishes.
--
-- 一指标处的正弦修正消失。
altSum-convS-one : (q r : ℚ) → altSum (convS q r) 1 ≡ 0ℚ
altSum-convS-one q r = begin
  altSum (convS q r) 1
    ≡⟨ altSum-suc (convS q r) 0 ⟩
  altSum (convS q r) 0 + sign 0 * convS q r 0
    ≡⟨ cong (altSum (convS q r) 0 +_) (*-identityˡ (convS q r 0)) ⟩
  altSum (convS q r) 0 + convS q r 0
    ≡⟨ cong (altSum (convS q r) 0 +_) (convS-zero q r) ⟩
  altSum (convS q r) 0 + 0ℚ
    ≡⟨ +-identityʳ (altSum (convS q r) 0) ⟩
  altSum (convS q r) 0
    ≡⟨ refl ⟩
  0ℚ ∎

-- The sine correction summed with alternating signs is the negated sine row.
--
-- 正弦修正的交错和是正弦行交错和的取负。
altSum-convS : (q r : ℚ) (n : ℕ)
             → altSum (convS q r) (suc (suc n))
               ≡ -_ (altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
altSum-convS q r n = begin
  altSum (convS q r) (suc (suc n))
    ≡⟨ shift (convS q r) 1 (suc n) ⟩
  altSum (convS q r) 1 + sign 1 * altSum (λ j → convS q r (1 +ℕ j)) (suc n)
    ≡⟨ cong₂ _+_ (altSum-convS-one q r)
              (cong (sign 1 *_) (altSum-cong (λ j → convS q r (1 +ℕ j))
                                             (convRow (sinAbs q) (sinAbs r))
                                             (λ j → convS-suc q r j) (suc n))) ⟩
  0ℚ + sign 1 * altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
    ≡⟨ +-identityˡ (sign 1 * altSum (convRow (sinAbs q) (sinAbs r)) (suc n)) ⟩
  sign 1 * altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
    ≡⟨ sym (neg-distribˡ-* 1ℚ (altSum (convRow (sinAbs q) (sinAbs r)) (suc n))) ⟩
  -_ (1ℚ * altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
    ≡⟨ cong -_ (*-identityˡ (altSum (convRow (sinAbs q) (sinAbs r)) (suc n))) ⟩
  -_ (altSum (convRow (sinAbs q) (sinAbs r)) (suc n)) ∎

-- The product of two non-negative arguments is non-negative.
--
-- 两个非负自变量之积非负。
qmul-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (0≤r : 0ℚ ≤ℚ r)
            → 0ℚ ≤ℚ q * r
qmul-nonNeg q r 0≤q 0≤r = begin≤
  0ℚ
    ≈⟨ sym (*-zeroˡ r) ⟩
  0ℚ * r
    ≤⟨ *-mono-≤-nonNeg ≤-refl 0≤q 0≤r ≤-refl ⟩
  q * r ≤∎

-- The sine correction summed with alternating signs is bounded by the argument product.
--
-- 正弦修正的交错和被自变量之积控制。
altSum-convS-abs : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
                   (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ) (n : ℕ)
                 → ∣ altSum (convS q r) (suc n) ∣ ≤ℚ q * r
altSum-convS-abs q r 0≤q q≤1 0≤r r≤1 zero = begin≤
  ∣ altSum (convS q r) 1 ∣
    ≈⟨ cong ∣_∣ (altSum-convS-one q r) ⟩
  ∣ 0ℚ ∣
    ≈⟨ 0≤p⇒∣p∣≡p ≤-refl ⟩
  0ℚ
    ≤⟨ qmul-nonNeg q r 0≤q 0≤r ⟩
  q * r ≤∎
altSum-convS-abs q r 0≤q q≤1 0≤r r≤1 (suc m) = begin≤
  ∣ altSum (convS q r) (suc (suc m)) ∣
    ≈⟨ cong ∣_∣ (altSum-convS q r m) ⟩
  ∣ -_ (altSum (convRow (sinAbs q) (sinAbs r)) (suc m)) ∣
    ≈⟨ ∣-p∣≡∣p∣ (altSum (convRow (sinAbs q) (sinAbs r)) (suc m)) ⟩
  ∣ altSum (convRow (sinAbs q) (sinAbs r)) (suc m) ∣
    ≈⟨ 0≤p⇒∣p∣≡p (altSum-row-nonNeg q r 0≤q q≤1 0≤r r≤1 (suc m)) ⟩
  altSum (convRow (sinAbs q) (sinAbs r)) (suc m)
    ≤⟨ altSum-row-le q r 0≤q q≤1 0≤r r≤1 (suc m) ⟩
  q * r ≤∎

-- The cosine product is within the sine part bound of the cosine of the sum.
--
-- 余弦乙积与和余弦的偏差被正弦部分与尾项控制。
cosProd-err : (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
              (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ) (n : ℕ)
            → ∣ altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
                - altSum (cosAbs (q + r)) (suc n) ∣
              ≤ℚ cosAbs (q + r) (suc n) + q * r
cosProd-err q r 0≤q q≤1 0≤r r≤1 n = begin≤
  ∣ altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
      - altSum (cosAbs (q + r)) (suc n) ∣
    ≈⟨ cong ∣_∣ (cosProd-sub q r n) ⟩
  ∣ up-term (cosAbs q) (cosAbs r) n - altSum (convS q r) (suc n) ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (up-term (cosAbs q) (cosAbs r) n)
                                 (- altSum (convS q r) (suc n)) ⟩
  ∣ up-term (cosAbs q) (cosAbs r) n ∣
    + ∣ - altSum (convS q r) (suc n) ∣
    ≈⟨ cong (∣ up-term (cosAbs q) (cosAbs r) n ∣ +_)
              (∣-p∣≡∣p∣ (altSum (convS q r) (suc n))) ⟩
  ∣ up-term (cosAbs q) (cosAbs r) n ∣ + ∣ altSum (convS q r) (suc n) ∣
    ≤⟨ +-mono-≤ (up-bound q r 0≤q 0≤r r≤1 n)
                        (altSum-convS-abs q r 0≤q q≤1 0≤r r≤1 n) ⟩
  cosAbs (q + r) (suc n) + q * r ≤∎

-- The cosine of a doubled argument splits off its sine part.
--
-- 倍角余弦劈出其正弦部分。
cosDouble : (q : ℚ) (n : ℕ)
          → cosAbs (q + q) n ≡ convRow (cosAbs q) (cosAbs q) n + convS q q n
cosDouble q n = cosAbs-add q q n

-- The squared cosine partial sum is within the tail bound of the doubled cosine.
--
-- 余弦平方部分和与倍角余弦的偏差被尾项与平方控制。
cosDouble-err : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ) (n : ℕ)
              → ∣ altSum (cosAbs q) (suc n) * altSum (cosAbs q) (suc n)
                  - altSum (cosAbs (q + q)) (suc n) ∣
                ≤ℚ cosAbs (q + q) (suc n) + q * q
cosDouble-err q 0≤q q≤1 n = cosProd-err q q 0≤q q≤1 0≤q q≤1 n
