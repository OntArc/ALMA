------------------------------------------------------------------------
-- The algebraic assembly of the cosine addition identity
--
-- 余弦加法恒等式的代数装配
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosAdd where

open import Data.Nat using (ℕ; suc; s≤s; z≤n) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Properties as NP using ()
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; ∣_∣; nonNegative)
open import Data.Rational.Properties using
  (+-comm; ≤-trans; ≤-reflexive; 0≤p⇒∣p∣≡p; ∣-p∣≡∣p∣; +-mono-≤
  ; *-monoʳ-≤-nonNeg; +-assoc; *-identityˡ; ≤-<-trans; <⇒≤; ∣p+q∣≤∣p∣+∣q∣)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (ε; 2ℚ; 0<embed; embed-mono-≤)
open import Real.IntervalEquiv using (recipPow2)
open import Real.Interval.Atan.Core using (altSum; sign)
open import Real.Interval.Kit using (recipPow2-bound; 0<recipPow2)
open import Real.Interval.Mul.Limit using (sum3-below)
open import Real.Interval.Rational using (diff-chain)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≈⟨_⟩_; _≤⟨_⟩_; _≤⟨_⟩≤⟨_⟩<[_]; _≤∎)
open import Real.Interval.Trig.SumSquare using (up-term; sign-mul-abs)
open import Real.Interval.Trig.Term using (cosAbs; sinAbs; cosAbs-lt-ε)
open import Real.Interval.Trig.SinStepBound using
  (convS; up-bound; cosS-nonNeg; cosProd-sub)
open import Real.Interval.Trig.ConvTail using (sub-diff-shift; sin-prod-diag; a2)
open import Real.Interval.Trig.SignFlip

------------------------------------------------------------------------
-- The algebraic assembly of the cosine addition identity
--
-- 余弦加法恒等式的代数装配

-- Subtracting two right terms commutes with the left subtraction.
--
-- 减去两个右项时，两个右项可以互换。
sub-sub-comm : (a b c : ℚ) → (a - b) - c ≡ (a - c) - b
sub-sub-comm a b c = begin
  (a + - b) + - c
    ≡⟨ +-assoc a (- b) (- c) ⟩
  a + (- b + - c)
    ≡⟨ cong (a +_) (+-comm (- b) (- c)) ⟩
  a + (- c + - b)
    ≡⟨ sym (+-assoc a (- c) (- b)) ⟩
  (a + - c) + - b ∎

-- A doubly subtracted bracket collapses to a single subtraction.
--
-- 双重减去的括号收成一次减法。
sub-sub-shift : (a b c e : ℚ) → (a - b) - (c - (b - e)) ≡ (a - c) - e
sub-sub-shift a b c e = begin
  (a - b) - (c - (b - e))
    ≡⟨ sub-diff-shift (a - b) c (b - e) ⟩
  ((a - b) - c) + (b - e)
    ≡⟨ cong (_+ (b - e)) (sub-sub-comm a b c) ⟩
  ((a - c) - b) + (b - e)
    ≡⟨ diff-chain (a - c) b e ⟩
  (a - c) - e ∎

-- The cosine and sine products differ from the cosine of the sum by the
-- two upper triangles and the last sine-convolution term.
--
-- 余弦积与正弦积之差同和余弦之差，等于两条上三角与末个正弦卷积项。
prod-diff-gap : (q r : ℚ) (n : ℕ)
              → altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
                - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)
                - altSum (cosAbs (q + r)) (suc n)
              ≡ up-term (cosAbs q) (cosAbs r) n
                - up-term (sinAbs q) (sinAbs r) n
                - sign n * convS q r (suc n)
prod-diff-gap q r n = begin
  altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
    - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)
    - altSum (cosAbs (q + r)) (suc n)
    ≡⟨ sub-sub-comm (altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n))
                    (altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n))
                    (altSum (cosAbs (q + r)) (suc n)) ⟩
  (altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
    - altSum (cosAbs (q + r)) (suc n))
    - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)
    ≡⟨ cong (λ z → z - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n))
            (cosProd-sub q r n) ⟩
  (up-term (cosAbs q) (cosAbs r) n - altSum (convS q r) (suc n))
    - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)
    ≡⟨ cong (λ z → (up-term (cosAbs q) (cosAbs r) n
                    - altSum (convS q r) (suc n)) - z)
            (sin-prod-diag q r n) ⟩
  (up-term (cosAbs q) (cosAbs r) n - altSum (convS q r) (suc n))
    - (up-term (sinAbs q) (sinAbs r) n
        - altSum (convS q r) (suc (suc n)))
    ≡⟨ cong (λ z → (up-term (cosAbs q) (cosAbs r) n
                    - altSum (convS q r) (suc n))
                   - (up-term (sinAbs q) (sinAbs r) n - z))
            (convS-tail-shift q r n) ⟩
  (up-term (cosAbs q) (cosAbs r) n - altSum (convS q r) (suc n))
    - (up-term (sinAbs q) (sinAbs r) n
        - (altSum (convS q r) (suc n) - sign n * convS q r (suc n)))
    ≡⟨ sub-sub-shift (up-term (cosAbs q) (cosAbs r) n)
                     (altSum (convS q r) (suc n))
                     (up-term (sinAbs q) (sinAbs r) n)
                     (sign n * convS q r (suc n)) ⟩
  (up-term (cosAbs q) (cosAbs r) n - up-term (sinAbs q) (sinAbs r) n)
    - sign n * convS q r (suc n) ∎

------------------------------------------------------------------------
-- A three-term triangle bound
--
-- 三项的三角不等式

-- A difference is bounded by the sum of the absolute values.
--
-- 差被绝对值之和界住。
abs-diff : (a b : ℚ) → ∣ a - b ∣ ≤ ∣ a ∣ + ∣ b ∣
abs-diff a b =
  ≤-trans ((∣p+q∣≤∣p∣+∣q∣) a (- b))
          (≤-reflexive (cong (∣ a ∣ +_) (∣-p∣≡∣p∣ b)))

-- A doubly subtracted triple splits into three absolute values.
--
-- 双重减去的三元式拆成三个绝对值。
abs-three : (a b c : ℚ) → ∣ (a - b) - c ∣ ≤ ∣ a ∣ + (∣ b ∣ + ∣ c ∣)
abs-three a b c =
  begin≤ ∣ (a - b) - c ∣
    ≤⟨ (∣p+q∣≤∣p∣+∣q∣) (a - b) (- c) ⟩
    (∣ a - b ∣ + ∣ (- c) ∣)
    ≤⟨ +-mono-≤ (abs-diff a b) (≤-reflexive (∣-p∣≡∣p∣ c)) ⟩
    ((∣ a ∣ + ∣ b ∣) + ∣ c ∣)
    ≈⟨ +-assoc (∣ a ∣) (∣ b ∣) (∣ c ∣) ⟩
    (∣ a ∣ + (∣ b ∣ + ∣ c ∣)) ≤∎

-- A dyadic reciprocal is below its own double.
--
-- 二进倒数不超过自身的两倍。
recip-le-double : (m : ℕ) → recipPow2 m ≤ 2ℚ * recipPow2 m
recip-le-double m =
  begin≤ recipPow2 m
    ≈⟨ sym (*-identityˡ (recipPow2 m)) ⟩
    1ℚ * recipPow2 m
    ≤⟨ *-monoʳ-≤-nonNeg (recipPow2 m) {{nonNegative (<⇒≤ (0<recipPow2 m))}}
         (embed-mono-≤ {1} {2} (s≤s z≤n)) ⟩
    2ℚ * recipPow2 m ≤∎

------------------------------------------------------------------------
-- Each of the three residual terms falls below the level
--
-- 三个残差项各自落在层级之下

-- The cosine upper triangle falls below the level.
--
-- 余弦上三角落在层级之下。
cos-up-below : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
               (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ) (k n : ℕ)
             → proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) ≤ℕ n
             → ∣ up-term (cosAbs q) (cosAbs r) n ∣ < ε k
cos-up-below q r 0≤q 0≤r r≤1 0≤qr qr≤2 k n N≤n =
  ≤-<-trans (up-bound q r 0≤q 0≤r r≤1 n)
            (cosAbs-lt-ε (q + r) 0≤qr qr≤2 k n N≤n)

-- The sine upper triangle falls below the level.
--
-- 正弦上三角落在层级之下。
sin-up-below : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
               (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
               (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ) (k n : ℕ)
             → proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) ≤ℕ n
             → ∣ up-term (sinAbs q) (sinAbs r) n ∣ < ε k
sin-up-below q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤1 k n N≤n =
  ≤-<-trans
    (begin≤ ∣ up-term (sinAbs q) (sinAbs r) n ∣
       ≤⟨ up-bound-sin q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤1 n ⟩
       recipPow2 (suc n)
       ≤⟨ recip-le-double (suc n) ⟩
       2ℚ * recipPow2 (suc n) ≤∎)
    (proj₂ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) (suc n)
           (NP.≤-trans N≤n (NP.n≤1+n n)))

-- The last sine-convolution term falls below the level.
--
-- 末个正弦卷积项落在层级之下。
conv-tail-below : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                  (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ) (k n : ℕ)
                → proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) ≤ℕ n
                → ∣ sign n * convS q r (suc n) ∣ < ε k
conv-tail-below q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤1 k n N≤n =
  ≤-<-trans
    (begin≤ ∣ sign n * convS q r (suc n) ∣
       ≈⟨ sign-mul-abs n (convS q r (suc n)) ⟩
       ∣ convS q r (suc n) ∣
       ≈⟨ 0≤p⇒∣p∣≡p (cosS-nonNeg q r 0≤q 0≤r (suc n)) ⟩
       convS q r (suc n)
       ≤⟨ convS-le-recip q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤1 (suc n) ⟩
       recipPow2 (suc n)
       ≤⟨ recip-le-double (suc n) ⟩
       2ℚ * recipPow2 (suc n) ≤∎)
    (proj₂ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) (suc n)
           (NP.≤-trans N≤n (NP.n≤1+n n)))

------------------------------------------------------------------------
-- The whole residual gap falls below the level
--
-- 整个残差间隙落在层级之下

-- The assembled gap is below the level at the doubled modulus.
--
-- 装配后的间隙在加倍模数下落在层级之下。
prod-gap-below : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                 (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                 (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ) (k n : ℕ)
               → proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) (a2 k)) ≤ℕ n
               → ∣ altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
                 - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)
                 - altSum (cosAbs (q + r)) (suc n) ∣ < ε k
prod-gap-below q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤1 k n N≤n =
  begin< (∣ ((altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n))
              - (altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)))
             - (altSum (cosAbs (q + r)) (suc n)) ∣)
    ≤⟨ ≤-reflexive (cong ∣_∣ (prod-diff-gap q r n)) ⟩≤⟨
      abs-three (up-term (cosAbs q) (cosAbs r) n)
                (up-term (sinAbs q) (sinAbs r) n)
                (sign n * convS q r (suc n)) ⟩<[
    sum3-below
      (∣ up-term (cosAbs q) (cosAbs r) n ∣)
      (∣ up-term (sinAbs q) (sinAbs r) n ∣)
      (∣ sign n * convS q r (suc n) ∣) k
      (cos-up-below q r 0≤q 0≤r r≤1 0≤qr
                    (≤-trans qr≤1 (embed-mono-≤ {1} {2} (s≤s z≤n)))
                    (a2 k) n N≤n)
      (sin-up-below q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤1 (a2 k) n N≤n)
      (conv-tail-below q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤1 (a2 k) n N≤n) ]

------------------------------------------------------------------------
-- The whole residual gap falls below the level, inside the window two
--
-- 整个残差间隙在窗口二之内落在层级之下

-- The sine upper triangle falls below the level inside the window two.
--
-- 正弦上三角在窗口二之内落在层级之下。
sin-up-below-two : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                   (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                   (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ) (k n : ℕ)
                 → proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) ≤ℕ n
                 → ∣ up-term (sinAbs q) (sinAbs r) n ∣ < ε k
sin-up-below-two q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 k n N≤n =
  ≤-<-trans (up-bound-sin-two q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 n)
    (proj₂ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) (suc n)
           (NP.≤-trans N≤n (NP.n≤1+n n)))

-- The last sine-convolution term falls below the level inside the window
-- two.
--
-- 末个正弦卷积项在窗口二之内落在层级之下。
conv-tail-below-two : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                      (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                      (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ) (k n : ℕ)
                    → proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) ≤ℕ n
                    → ∣ sign n * convS q r (suc n) ∣ < ε k
conv-tail-below-two q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 k n N≤n =
  ≤-<-trans
    (begin≤ ∣ sign n * convS q r (suc n) ∣
       ≈⟨ sign-mul-abs n (convS q r (suc n)) ⟩
       ∣ convS q r (suc n) ∣
       ≈⟨ 0≤p⇒∣p∣≡p (cosS-nonNeg q r 0≤q 0≤r (suc n)) ⟩
       convS q r (suc n)
       ≤⟨ convS-le-recip-two q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 n ⟩
       2ℚ * recipPow2 n ≤∎)
    (proj₂ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) n N≤n)

-- The assembled gap is below the level at the doubled modulus, inside the
-- window two.
--
-- 装配后的间隙在窗口二之内于加倍模数下落在层级之下。
prod-gap-below-q2 : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                    (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                    (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ) (k n : ℕ)
                  → proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) (a2 k)) ≤ℕ n
                  → ∣ altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
                    - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)
                    - altSum (cosAbs (q + r)) (suc n) ∣ < ε k
prod-gap-below-q2 q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 k n N≤n =
  begin< (∣ ((altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n))
              - (altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)))
             - (altSum (cosAbs (q + r)) (suc n)) ∣)
    ≤⟨ ≤-reflexive (cong ∣_∣ (prod-diff-gap q r n)) ⟩≤⟨
      abs-three (up-term (cosAbs q) (cosAbs r) n)
                (up-term (sinAbs q) (sinAbs r) n)
                (sign n * convS q r (suc n)) ⟩<[
    sum3-below
      (∣ up-term (cosAbs q) (cosAbs r) n ∣)
      (∣ up-term (sinAbs q) (sinAbs r) n ∣)
      (∣ sign n * convS q r (suc n) ∣) k
      (cos-up-below q r 0≤q 0≤r r≤1 0≤qr qr≤2 (a2 k) n N≤n)
      (sin-up-below-two q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 (a2 k) n N≤n)
      (conv-tail-below-two q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 (a2 k) n N≤n) ]
