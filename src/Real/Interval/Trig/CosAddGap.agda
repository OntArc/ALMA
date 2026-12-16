------------------------------------------------------------------------
-- Gap budgets closing the cosine addition identity
--
-- 闭合余弦加法恒等式的间隙预算
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosAddGap where

open import Data.Nat using (ℕ; zero; suc; s≤s; z≤n) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Base using (_⊔_)
open import Data.Nat.Properties as NP using (m≤m⊔n; m≤n⊔m)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; ∣_∣; nonNegative)
open import Data.Rational.Properties using
  (*-assoc; neg-distribˡ-*; neg-distribʳ-*; neg-distrib-+; +-comm; ≤-total
  ; ≤-trans; ≤-reflexive; 0≤p⇒∣p∣≡p; ∣-p∣≡∣p∣; *-distribʳ-+; +-mono-≤
  ; neg-antimono-≤; *-monoʳ-≤-nonNeg; +-assoc; +-identityˡ; *-identityˡ; <-trans
  ; ≤-<-trans; <⇒≤; ∣p+q∣≤∣p∣+∣q∣; ∣p*q∣≡∣p∣*∣q∣; *-comm; 0≤∣p∣)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.NatMax using
  (nest5; bound-a; bound-b; bound-c; bound-d; bound-e; bound-f)
open import Real using (half; ε; 2ℚ; 2ℚ≡1+1; 0<embed; embed-mono-≤)
open import Real.IntervalEquiv using (centre; recipPow2)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (_-ℝ_)
open import Real.Interval.Atan.Core using (altSum; altSum-suc; sign)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using
  (0≤diff; 0≤half; two-half; recipPow2-bound; 0<recipPow2; recipPow2-n≤1
  ; *-mono-≤-nonNeg; tri-diff)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Near using
  (diff-split; mul-sub-left; mul-sub-right; abs-shift)
open import Real.Interval.Mul.Limit using
  (eps-add-below; eps-chunk<; centre-product-gap)
open import Real.Interval.Node using (centre-sub)
open import Real.Interval.Reasoning using
  (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤⟨_⟩<[_]; _≤⟨_⟩≤⟨_⟩<[_]; _≤∎)
open import Real.Interval.Trig.Term using
  (cosAbs; sinAbs; cosAbs-nonNeg; sinAbs-nonNeg; sinAbs-dec)
open import Real.Interval.Trig.Order using (cosq; sinq)
open import Real.Interval.Trig.ConvTail using
  (sub-diff-shift; a1; a2; a3; cosq-centre-tail; sinq-centre-tail
  ; cosAbs-abs≤one; sinAbs-abs≤one)
open import Real.Interval.Trig.SignFlip
open import Real.Interval.Trig.CosAdd

------------------------------------------------------------------------
-- Banded product gaps
--
-- 带状积差

-- Splitting off a common right factor keeps the left band, doubled by
-- the magnitude of the right factor.
--
-- 拆出公共右因子后，左带乘以右因子的量级。
mul-band-left : (p c q : ℚ) (A : ℚ) → 0ℚ ≤ A
              → ∣ p - c ∣ ≤ A → ∣ q ∣ ≤ 2ℚ
              → ∣ p * q - c * q ∣ ≤ 2ℚ * A
mul-band-left p c q A 0≤A pc q≤2 =
  begin≤ ∣ p * q - c * q ∣
    ≤⟨ ≤-reflexive (cong ∣_∣ (mul-sub-left p c q)) ⟩
    ∣ (p - c) * q ∣
    ≤⟨ ≤-reflexive (∣p*q∣≡∣p∣*∣q∣ (p - c) q) ⟩
    ∣ p - c ∣ * ∣ q ∣
    ≤⟨ *-mono-≤-nonNeg {a = ∣ p - c ∣} {a' = A}
                     {b = ∣ q ∣} {b' = 2ℚ}
         (0≤∣p∣ (p - c)) pc (0≤∣p∣ q) q≤2 ⟩
    A * 2ℚ
    ≤⟨ ≤-reflexive (*-comm A 2ℚ) ⟩
    2ℚ * A ≤∎

-- Splitting off a common left factor keeps the right band, scaled by one.
--
-- 拆出公共左因子后，右带以一倍系数保持。
mul-band-right : (c q d : ℚ) (B : ℚ) → 0ℚ ≤ B
               → ∣ q - d ∣ ≤ B → ∣ c ∣ ≤ 1ℚ
               → ∣ c * q - c * d ∣ ≤ B
mul-band-right c q d B 0≤B qd c≤1 =
  begin≤ ∣ c * q - c * d ∣
    ≤⟨ ≤-reflexive (cong ∣_∣ (mul-sub-right c q d)) ⟩
    ∣ c * (q - d) ∣
    ≤⟨ ≤-reflexive (∣p*q∣≡∣p∣*∣q∣ c (q - d)) ⟩
    ∣ c ∣ * ∣ q - d ∣
    ≤⟨ *-mono-≤-nonNeg {a = ∣ c ∣} {a' = 1ℚ}
                     {b = ∣ q - d ∣} {b' = B}
         (0≤∣p∣ c) c≤1 (0≤∣p∣ (q - d)) qd ⟩
    1ℚ * B
    ≤⟨ ≤-reflexive (*-identityˡ B) ⟩
    B ≤∎

-- A product of nearby points differs by at most twice the first band
-- plus the second band.
--
-- 邻近两点的积之差不超过第一个带的两倍加第二个带。
near-mul-two : (p q c d A B : ℚ) → 0ℚ ≤ A → 0ℚ ≤ B
             → ∣ p - c ∣ ≤ A → ∣ q - d ∣ ≤ B
             → ∣ q ∣ ≤ 2ℚ → ∣ c ∣ ≤ 1ℚ
             → ∣ p * q - c * d ∣ ≤ 2ℚ * A + B
near-mul-two p q c d A B 0≤A 0≤B pc qd q≤2 c≤1 =
  begin≤ ∣ p * q - c * d ∣
    ≤⟨ ≤-reflexive (sym (cong ∣_∣ (diff-split p c q d))) ⟩
    ∣ (p * q - c * q) + (c * q - c * d) ∣
    ≤⟨ (∣p+q∣≤∣p∣+∣q∣) (p * q - c * q) (c * q - c * d) ⟩
    (∣ p * q - c * q ∣ + ∣ c * q - c * d ∣)
    ≤⟨ +-mono-≤ (mul-band-left p c q A 0≤A pc q≤2)
                (mul-band-right c q d B 0≤B qd c≤1) ⟩
    (2ℚ * A + B) ≤∎

------------------------------------------------------------------------
-- Centre magnitudes of the trigonometric limits
--
-- 三角极限的中心量级

-- The centre of the cosine limit has magnitude at most two.
--
-- 余弦极限的中心量级不超过二。
cos-center-two : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
               → ∣ centre (cosq q 0≤q q≤1) n ∣ ≤ 2ℚ
cos-center-two q 0≤q q≤1 n =
  begin≤ ∣ centre (cosq q 0≤q q≤1) n ∣
    ≤⟨ abs-shift (centre (cosq q 0≤q q≤1) n)
                 (altSum (cosAbs q) (suc n)) (recipPow2 n)
                 (cosq-centre-tail q 0≤q q≤1 n) ⟩
    (∣ altSum (cosAbs q) (suc n) ∣ + recipPow2 n)
    ≤⟨ +-mono-≤ (cosAbs-abs≤one q 0≤q q≤1 (suc n))
                (recipPow2-n≤1 n) ⟩
    (1ℚ + 1ℚ)
    ≈⟨ 2ℚ≡1+1 ⟩
    2ℚ ≤∎

-- The centre of the sine limit has magnitude at most two.
--
-- 正弦极限的中心量级不超过二。
sin-center-two : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
               → ∣ centre (sinq q 0<q q≤1) n ∣ ≤ 2ℚ
sin-center-two q 0<q q≤1 n =
  begin≤ ∣ centre (sinq q 0<q q≤1) n ∣
    ≤⟨ abs-shift (centre (sinq q 0<q q≤1) n)
                 (altSum (sinAbs q) (suc n)) (recipPow2 n)
                 (sinq-centre-tail q 0<q q≤1 n) ⟩
    (∣ altSum (sinAbs q) (suc n) ∣ + recipPow2 n)
    ≤⟨ +-mono-≤ (sinAbs-abs≤one q (<⇒≤ 0<q) q≤1 (suc n))
                (recipPow2-n≤1 n) ⟩
    (1ℚ + 1ℚ)
    ≈⟨ 2ℚ≡1+1 ⟩
    2ℚ ≤∎

------------------------------------------------------------------------
-- Centre products against the partial-sum products
--
-- 中心积对照部分和之积

-- The cosine product centre is within the level of its partial-sum
-- product once the product gap and the band both sit below.
--
-- 余弦积的中心与其部分和之积：积差与带宽双双落层时，二者即在层内。
cos-center-near : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k n : ℕ)
                → ∣ centre (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1) n
                    - centre (cosq q 0≤q q≤1) n
                      * centre (cosq r 0≤r r≤1) n ∣ < ε (a1 k)
                → 2ℚ * recipPow2 n + recipPow2 n < ε (a1 k)
                → ∣ centre (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1) n
                    - altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n) ∣ < ε k
cos-center-near q r 0≤q q≤1 0≤r r≤1 k n hgap hband =
  ≤-<-trans
    (tri-diff (centre (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1) n)
              (centre (cosq q 0≤q q≤1) n * centre (cosq r 0≤r r≤1) n)
              (altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)))
    (eps-add-below
      (∣ centre (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1) n
         - centre (cosq q 0≤q q≤1) n
           * centre (cosq r 0≤r r≤1) n ∣)
      (∣ centre (cosq q 0≤q q≤1) n * centre (cosq r 0≤r r≤1) n
         - altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n) ∣)
      k hgap
      (≤-<-trans
        (near-mul-two (centre (cosq q 0≤q q≤1) n)
                      (centre (cosq r 0≤r r≤1) n)
                      (altSum (cosAbs q) (suc n)) (altSum (cosAbs r) (suc n))
                      (recipPow2 n) (recipPow2 n)
                      (<⇒≤ (0<recipPow2 n)) (<⇒≤ (0<recipPow2 n))
                      (cosq-centre-tail q 0≤q q≤1 n)
                      (cosq-centre-tail r 0≤r r≤1 n)
                      (cos-center-two r 0≤r r≤1 n)
                      (cosAbs-abs≤one q 0≤q q≤1 (suc n)))
        hband))

-- The sine product centre is within the level of its partial-sum
-- product once the product gap and the band both sit below.
--
-- 正弦积的中心与其部分和之积：积差与带宽双双落层时，二者即在层内。
sin-center-near : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
                  (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ) (k n : ℕ)
                → ∣ centre (sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1) n
                    - centre (sinq q 0<q q≤1) n
                      * centre (sinq r 0<r r≤1) n ∣ < ε (a1 k)
                → 2ℚ * recipPow2 n + recipPow2 n < ε (a1 k)
                → ∣ centre (sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1) n
                    - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n) ∣ < ε k
sin-center-near q r 0<q q≤1 0<r r≤1 k n hgap hband =
  ≤-<-trans
    (tri-diff (centre (sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1) n)
              (centre (sinq q 0<q q≤1) n * centre (sinq r 0<r r≤1) n)
              (altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)))
    (eps-add-below
      (∣ centre (sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1) n
         - centre (sinq q 0<q q≤1) n
           * centre (sinq r 0<r r≤1) n ∣)
      (∣ centre (sinq q 0<q q≤1) n * centre (sinq r 0<r r≤1) n
         - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n) ∣)
      k hgap
      (≤-<-trans
        (near-mul-two (centre (sinq q 0<q q≤1) n)
                      (centre (sinq r 0<r r≤1) n)
                      (altSum (sinAbs q) (suc n)) (altSum (sinAbs r) (suc n))
                      (recipPow2 n) (recipPow2 n)
                      (<⇒≤ (0<recipPow2 n)) (<⇒≤ (0<recipPow2 n))
                      (sinq-centre-tail q 0<q q≤1 n)
                      (sinq-centre-tail r 0<r r≤1 n)
                      (sin-center-two r 0<r r≤1 n)
                      (sinAbs-abs≤one q (<⇒≤ 0<q) q≤1 (suc n)))
        hband))

------------------------------------------------------------------------
-- Difference of differences
--
-- 差之差

-- The two differences differ by a rearrangement of terms.
--
-- 两个差通过移项相互重合。
diff-diff-eq : (a b c d : ℚ) → (a - b) - (c - d) ≡ (a - c) - (b - d)
diff-diff-eq a b c d =
  begin
    (a - b) - (c - d)
  ≡⟨ sub-diff-shift (a - b) c d ⟩
    ((a - b) - c) + d
  ≡⟨ cong (_+ d) (sub-sub-comm a b c) ⟩
    ((a - c) - b) + d
  ≡⟨ sym (sub-diff-shift (a - c) b d) ⟩
    (a - c) - (b - d)
  ∎

-- The gap between two differences is bounded by the two factor gaps.
--
-- 两个差之间的间隙被两侧因子的间隙界住。
diff-diff-le : (a b c d : ℚ) → ∣(a - b) - (c - d)∣ ≤ ∣(a - c)∣ + ∣(b - d)∣
diff-diff-le a b c d =
  ≤-trans
    (≤-reflexive (cong ∣_∣ (diff-diff-eq a b c d)))
    (abs-diff (a - c) (b - d))

------------------------------------------------------------------------
-- Combining the two centre gaps
--
-- 合并两个中心间隙

-- The two centre gaps at the inner level put the combined gap one level lower.
--
-- 两个内层级的中心间隙把合并后的间隙推到外层级之下。
add-gap-two : (cX cY p s : ℚ) (k : ℕ) →
  ∣ cX - p ∣ < ε (a1 k) → ∣ cY - s ∣ < ε (a1 k) →
  ∣ (cX - cY) - (p - s) ∣ < ε k
add-gap-two cX cY p s k h1 h2 =
  ≤-<-trans (diff-diff-le cX cY p s)
    (eps-add-below (∣ cX - p ∣) (∣ cY - s ∣) k h1 h2)

------------------------------------------------------------------------
-- Gaps carried by an intermediate value
--
-- 中间值承载的间隙

-- Two gaps around an intermediate value close the gap across it.
--
-- 一个中间值两侧的间隙收拢跨过它的间隙。
mid-gap-le : (c m cT : ℚ) (k : ℕ) →
  ∣ c - m ∣ < ε (a1 k) → ∣ m - cT ∣ < ε (a1 k) →
  ∣ c - cT ∣ < ε k
mid-gap-le c m cT k h1 h2 =
  ≤-<-trans (tri-diff c m cT)
    (eps-add-below (∣ c - m ∣) (∣ m - cT ∣) k h1 h2)

------------------------------------------------------------------------
-- Two limits against their partial-sum products
--
-- 两个极限对照其部分和之积

-- Bounds on both limits put the difference of the limits inside the gap
-- of the two partial-sum products.
--
-- 两个极限各自落层时，二者之差落在两个部分和之积的间隙内。
pair-gap-le : (X Y : RealI) (pq ss : ℚ) (n k : ℕ) →
  ∣ centre X n - pq ∣ < ε (a1 k) → ∣ centre Y n - ss ∣ < ε (a1 k) →
  ∣ centre (X -ℝ Y) n - (pq - ss) ∣ < ε k
pair-gap-le X Y pq ss n k h1 h2 =
  ≤-<-trans
    (≤-reflexive (cong (λ z → ∣ z - (pq - ss) ∣) (centre-sub X Y n)))
    (add-gap-two (centre X n) (centre Y n) pq ss k h1 h2)

------------------------------------------------------------------------
-- The fourth doubling of the level
--
-- 层次的第九次加倍

-- A repeated doubling of the second level.
--
-- 第三小层之上的叀倍。
a4 : ℕ → ℕ
a4 k = a1 (a2 (a2 k))

------------------------------------------------------------------------
-- The cosine addition gap against the cosine limit
--
-- 余弦加法间隙对照余弦极限

-- The cosine and sine limit gaps close the gap of the cosine addition.
--
-- 余弦与正弦两个极限间隙收拢余弦加法的间隙。
cos-add-two : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
              (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
              (0<q : 0ℚ < q) (0<r : 0ℚ < r)
              (pq ss cT : ℚ) (k n : ℕ)
            → ∣ centre (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1) n - pq ∣ < ε (a2 k)
            → ∣ centre (sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1) n - ss ∣ < ε (a2 k)
            → ∣ (pq - ss) - cT ∣ < ε (a1 k)
            → ∣ centre (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1
                        -ℝ sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1) n - cT ∣ < ε k
cos-add-two q r 0≤q q≤1 0≤r r≤1 0<q 0<r pq ss cT k n h1 h2 h3 =
  mid-gap-le
    (centre (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1
            -ℝ sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1) n)
    (pq - ss) cT k
    (pair-gap-le (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1)
                 (sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1)
                 pq ss n (a1 k) h1 h2)
    h3

------------------------------------------------------------------------
-- Gaps at the doubled level
--
-- 加倍层级的间隙

-- Two gaps at the doubled level close the gap across an intermediate value.
--
-- 两个加倍层级的间隙收拢跨过中间值的间隙。
mid-gap-le2 : (c m cT : ℚ) (k : ℕ) →
  ∣ c - m ∣ < ε (a2 k) → ∣ m - cT ∣ < ε (a2 k) →
  ∣ c - cT ∣ < ε k
mid-gap-le2 c m cT k h1 h2 =
  ≤-<-trans (tri-diff c m cT)
    (eps-add-below (∣ c - m ∣) (∣ m - cT ∣) k
      (<-trans h1 (eps-chunk< k))
      (<-trans h2 (eps-chunk< k)))

------------------------------------------------------------------------
-- The cosine sum tail against the cosine limit
--
-- 余弦和的尾部对照余弦极限

-- The cosine coefficients of the sum sit at the level of the limit centre.
--
-- 和的余弦系数落在极限中心的水平上。
cos-tail-near : (q r : ℚ) (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ)
                (k n : ℕ)
              → proj₁ (recipPow2-bound 1ℚ (<⇒≤ (0<embed 0)) (a2 k)) ≤ℕ n
              → ∣ altSum (cosAbs (q + r)) (suc n)
                  - centre (cosq (q + r) 0≤qr qr≤1) n ∣ < ε (a2 k)
cos-tail-near q r 0≤qr qr≤1 k n N≤n =
  ≤-<-trans
    (begin≤ ∣ altSum (cosAbs (q + r)) (suc n)
              - centre (cosq (q + r) 0≤qr qr≤1) n ∣
       ≤⟨ ≤-reflexive (cong ∣_∣
           (sub-neg-swap (altSum (cosAbs (q + r)) (suc n))
                         (centre (cosq (q + r) 0≤qr qr≤1) n))) ⟩
       ∣ - (centre (cosq (q + r) 0≤qr qr≤1) n
              - altSum (cosAbs (q + r)) (suc n)) ∣
       ≤⟨ ≤-reflexive (∣-p∣≡∣p∣
           (centre (cosq (q + r) 0≤qr qr≤1) n
            - altSum (cosAbs (q + r)) (suc n))) ⟩
       ∣ centre (cosq (q + r) 0≤qr qr≤1) n
          - altSum (cosAbs (q + r)) (suc n) ∣
       ≤⟨ cosq-centre-tail (q + r) 0≤qr qr≤1 n ⟩
       recipPow2 n
       ≤⟨ ≤-reflexive (sym (*-identityˡ (recipPow2 n))) ⟩
       1ℚ * recipPow2 n ≤∎)
    (proj₂ (recipPow2-bound 1ℚ (<⇒≤ (0<embed 0)) (a2 k)) n N≤n)

------------------------------------------------------------------------
-- The band budget
--
-- 带宽预算

-- Two reciprocal bounds put the band of a product below the level.
--
-- 两个倒数界把一个积的带宽压在层级之下。
band-below : (n k : ℕ)
           → proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) (a1 k)) ≤ℕ n
           → proj₁ (recipPow2-bound 1ℚ (<⇒≤ (0<embed 0)) (a1 k)) ≤ℕ n
           → 2ℚ * recipPow2 n + recipPow2 n < ε k
band-below n k N₂ N₁ =
  eps-add-below (2ℚ * recipPow2 n) (recipPow2 n) k
    (proj₂ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) (a1 k)) n N₂)
    (≤-<-trans (≤-reflexive (sym (*-identityˡ (recipPow2 n))))
      (proj₂ (recipPow2-bound 1ℚ (<⇒≤ (0<embed 0)) (a1 k)) n N₁))

------------------------------------------------------------------------
-- Closing the cosine addition gap at the final level
--
-- 余弦加法间隙在终层闭合

-- Five gaps at the deeper levels close the cosine addition against the
-- cosine limit.
--
-- 五个深层级的间隙收拢余弦加法对照余弦极限的间隙。
cos-add-final : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                (0<q : 0ℚ < q) (0<r : 0ℚ < r)
                (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ)
                (k n : ℕ)
              → ∣ centre (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1) n
                  - centre (cosq q 0≤q q≤1) n * centre (cosq r 0≤r r≤1) n ∣ < ε (a4 k)
              → 2ℚ * recipPow2 n + recipPow2 n < ε (a4 k)
              → ∣ centre (sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1) n
                  - centre (sinq q 0<q q≤1) n * centre (sinq r 0<r r≤1) n ∣ < ε (a4 k)
              → 2ℚ * recipPow2 n + recipPow2 n < ε (a4 k)
              → ∣ altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
                  - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)
                  - altSum (cosAbs (q + r)) (suc n) ∣ < ε (a1 (a2 k))
              → ∣ altSum (cosAbs (q + r)) (suc n)
                  - centre (cosq (q + r) 0≤qr qr≤1) n ∣ < ε (a2 k)
              → ∣ centre (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1
                        -ℝ sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1) n
                  - centre (cosq (q + r) 0≤qr qr≤1) n ∣ < ε k
cos-add-final q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1 k n
              hGc hBc hGs hBs hP hT =
  mid-gap-le2
    (centre (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1
            -ℝ sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1) n)
    (altSum (cosAbs (q + r)) (suc n))
    (centre (cosq (q + r) 0≤qr qr≤1) n) k
    (cos-add-two q r 0≤q q≤1 0≤r r≤1 0<q 0<r
                 (altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n))
                 (altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n))
                 (altSum (cosAbs (q + r)) (suc n)) (a2 k) n
       (cos-center-near q r 0≤q q≤1 0≤r r≤1 (a2 (a2 k)) n hGc hBc)
       (sin-center-near q r 0<q q≤1 0<r r≤1 (a2 (a2 k)) n hGs hBs)
       hP)
    hT

------------------------------------------------------------------------
-- Moduli of the cosine sum assembly
--
-- 余弦和装配的模数

-- The modulus of the cosine product gap.
--
-- 余弦积间隙的模数。
NG-c : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
       (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k : ℕ) → ℕ
NG-c q r 0≤q q≤1 0≤r r≤1 k =
  proj₁ (centre-product-gap (cosq q 0≤q q≤1) (cosq r 0≤r r≤1) (a4 k))

-- The modulus of the sine product gap.
--
-- 正弦积间隙的模数。
NG-s : (q r : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
       (0<r : 0ℚ < r) (r≤1 : r ≤ 1ℚ) (k : ℕ) → ℕ
NG-s q r 0<q q≤1 0<r r≤1 k =
  proj₁ (centre-product-gap (sinq q 0<q q≤1) (sinq r 0<r r≤1) (a4 k))

-- The modulus of the doubled band term.
--
-- 加倍带宽项的模数。
NB₂ : (k : ℕ) → ℕ
NB₂ k = proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) (a1 (a4 k)))

-- The modulus of the single band term.
--
-- 单倍带宽项的模数。
NB₁ : (k : ℕ) → ℕ
NB₁ k = proj₁ (recipPow2-bound 1ℚ (<⇒≤ (0<embed 0)) (a1 (a4 k)))

-- The modulus of the residual product gap.
--
-- 残余积间隙的模数。
NP' : (k : ℕ) → ℕ
NP' k = proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) (a2 (a1 (a2 k))))

-- The modulus of the cosine tail.
--
-- 余弦尾部的模数。
NT : (k : ℕ) → ℕ
NT k = proj₁ (recipPow2-bound 1ℚ (<⇒≤ (0<embed 0)) (a2 k))

-- Discharging the single-index assembly from the merged modulus.
--
-- 由合并模数给出单下标装配。
cos-add-step :
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (0<q : 0ℚ < q) (0<r : 0ℚ < r)
  (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ)
  (k n : ℕ)
  (H : nest5 (NG-c q r 0≤q q≤1 0≤r r≤1 k) (NG-s q r 0<q q≤1 0<r r≤1 k) (NB₂ k) (NB₁ k) (NP' k) ⊔ NT k ≤ℕ n)
  → ∣ centre (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1
            -ℝ sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1) n
      - centre (cosq (q + r) 0≤qr qr≤1) n ∣ < ε k
cos-add-step q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1 k n H =
  cos-add-final q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1 k n
    (proj₂ (centre-product-gap (cosq q 0≤q q≤1) (cosq r 0≤r r≤1) (a4 k)) n
      (bound-a (NG-c q r 0≤q q≤1 0≤r r≤1 k) (NG-s q r 0<q q≤1 0<r r≤1 k) (NB₂ k) (NB₁ k) (NP' k) (NT k) n H))
    (band-below n (a4 k) (bound-c (NG-c q r 0≤q q≤1 0≤r r≤1 k) (NG-s q r 0<q q≤1 0<r r≤1 k) (NB₂ k) (NB₁ k) (NP' k) (NT k) n H) (bound-d (NG-c q r 0≤q q≤1 0≤r r≤1 k) (NG-s q r 0<q q≤1 0<r r≤1 k) (NB₂ k) (NB₁ k) (NP' k) (NT k) n H))
    (proj₂ (centre-product-gap (sinq q 0<q q≤1) (sinq r 0<r r≤1) (a4 k)) n
      (bound-b (NG-c q r 0≤q q≤1 0≤r r≤1 k) (NG-s q r 0<q q≤1 0<r r≤1 k) (NB₂ k) (NB₁ k) (NP' k) (NT k) n H))
    (band-below n (a4 k) (bound-c (NG-c q r 0≤q q≤1 0≤r r≤1 k) (NG-s q r 0<q q≤1 0<r r≤1 k) (NB₂ k) (NB₁ k) (NP' k) (NT k) n H) (bound-d (NG-c q r 0≤q q≤1 0≤r r≤1 k) (NG-s q r 0<q q≤1 0<r r≤1 k) (NB₂ k) (NB₁ k) (NP' k) (NT k) n H))
    (prod-gap-below q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤1 (a1 (a2 k)) n (bound-e (NG-c q r 0≤q q≤1 0≤r r≤1 k) (NG-s q r 0<q q≤1 0<r r≤1 k) (NB₂ k) (NB₁ k) (NP' k) (NT k) n H))
    (cos-tail-near q r 0≤qr qr≤1 k n (bound-f (NG-c q r 0≤q q≤1 0≤r r≤1 k) (NG-s q r 0<q q≤1 0<r r≤1 k) (NB₂ k) (NB₁ k) (NP' k) (NT k) n H))

-- The cosine of a sum is the difference of the two products.
--
-- 余弦之和等于两个积之差。
cos-add :
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (0<q : 0ℚ < q) (0<r : 0ℚ < r)
  (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ)
  → cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1
    -ℝ sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1
    ≈ℝ cosq (q + r) 0≤qr qr≤1
cos-add q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1 k =
  nest5 (NG-c q r 0≤q q≤1 0≤r r≤1 k) (NG-s q r 0<q q≤1 0<r r≤1 k) (NB₂ k) (NB₁ k) (NP' k) ⊔ NT k
  , λ n H → cos-add-step q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1 k n H
