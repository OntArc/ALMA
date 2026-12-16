------------------------------------------------------------------------
-- The gap between a convolution and the product of partial sums
--
-- 卷积与部分和之积之间的间隙
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.ConvTail where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; _∸_)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_; _*_ to _ℕ*_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; ∣_∣; _≤_; _<_)
open import Data.Rational.Properties using
  (≤-refl; <-≤-trans; <-irrefl; ≤-trans; ≤-reflexive; <⇒≤; +-assoc; +-mono-≤
  ; +-identityˡ; +-comm; +-identityʳ; +-inverseˡ; *-identityˡ; neg-distrib-+
  ; neg-distribˡ-*; 0≤p⇒∣p∣≡p; <-trans)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (ε; 2ℚ; 2ℚ≡1+1; 0<embed)
open import Real.CauchyToInterval using (K; M; μ≤M)
open import Real.IntervalEquiv using (centre; centre-l; l; u; recipPow2; n<2^n)
open import Real.Interval using (dyadic; embedℚ; δ; δ-pos)
open import Real.Interval.Atan.Core using
  (altSum; sign; altSum-bounds; altSum-tail; altSum-first)
open import Real.Interval.Kit using (recipPow2-bound; recipPow2-mono)
open import Real.Interval.Mul.Limit using (eps-add-below; eps-chunk<; sum3-below)
open import Real.Interval.Node using (mul-nonNeg; u-dyadic)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Reasoning.Nat using (beginℕ≤_; _≤ℕ⟨_⟩_; _≤ℕ∎)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≤⟨_⟩_; _≤⟨_⟩≤⟨_⟩<[_]; _≤∎)
open import Real.Interval.Trig.Coeff using (nsumQ)
open import Real.Interval.Trig.Order using
  (cosAbs-zero≡1; sinAbs-zero≡q; cosq; sinq)
open import Real.Interval.Trig.Term using
  (cosAbs; sinAbs; cosAbs-dec; sinAbs-dec; cosAbs-nonNeg; sinAbs-nonNeg
  ; cosAbs-lt-ε; cosAbs≤recipPow2; sinAbs≤recipPow2)
open import Real.Interval.Trig.SumShift using (nsumQ-cong; nsumQ-head)
open import Real.Interval.Trig.SumSquare using
  (up-term; convRow; cosRowB; nsumQ-nonNeg; altSum-nsumQ; altSum-mul-diag)
open import Real.Interval.Trig.SinStepBound
  using (convS; cosProd-sub; up-bound; le-add-nonNeg; sub-add-cancelʳ)
open import Real.Interval.Trig.Limit using (centre-altLimit)
open import Real.Interval.Trig.SinHalfSplit using (convS-zero; convS-suc)
open import Real.Interval.Trig.Series using (altLimit; altSeq; cosPair; sinPair)

------------------------------------------------------------------------
-- Non-negativity of the upper-triangle bound
--
-- 上三角界项的非负性

-- A row term of the upper-triangle bound is non-negative.
--
-- 上三角界项的行通项非负。
row-nonNeg : (a b : ℕ → ℚ) (0≤a : ∀ i → 0ℚ ≤ a i) (0≤b : ∀ i → 0ℚ ≤ b i)
             (n i : ℕ) → 0ℚ ≤ a i * b (suc (n ∸ i))
row-nonNeg a b 0≤a 0≤b n i =
  mul-nonNeg {p = a i} {q = b (suc (n ∸ i))} (0≤a i) (0≤b (suc (n ∸ i)))

-- The upper-triangle bound is non-negative when both factors are.
--
-- 两因子非负时上三角界项非负。
cosRowB-nonNeg : (a b : ℕ → ℚ) (0≤a : ∀ i → 0ℚ ≤ a i) (0≤b : ∀ i → 0ℚ ≤ b i)
                 (n : ℕ) → 0ℚ ≤ cosRowB a b n
cosRowB-nonNeg a b 0≤a 0≤b n =
  nsumQ-nonNeg (λ i → a i * b (suc (n ∸ i))) (row-nonNeg a b 0≤a 0≤b n) (suc n)

------------------------------------------------------------------------
-- Shifting a subtracted difference out of a subtrahend
--
-- 把被减项中的差移出减号

-- Negation is its own inverse.
--
-- 取负是对合运算。
neg-neg : (z : ℚ) → - (- z) ≡ z
neg-neg z = begin
  - (- z)               ≡⟨ sym (+-identityʳ (- (- z))) ⟩
  - (- z) + 0ℚ          ≡⟨ cong (- (- z) +_) (sym (+-inverseˡ z)) ⟩
  - (- z) + (- z + z)   ≡⟨ sym (+-assoc (- (- z)) (- z) z) ⟩
  (- (- z) + - z) + z   ≡⟨ cong (_+ z) (+-inverseˡ (- z)) ⟩
  0ℚ + z                ≡⟨ +-identityˡ z ⟩
  z                     ∎

-- An equality to a negation is an equality from the negation.
--
-- 等于某数的相反，等价于其相反等于该数。
neg-swap : (x y : ℚ) → x ≡ - y → y ≡ - x
neg-swap x y p = sym (trans (cong (λ z → - z) p) (neg-neg y))

-- Subtracting a difference adds its subtrahend back.
--
-- 减去一个差等于把它的减数加回来。
sub-diff-shift : (x y z : ℚ) → x - (y - z) ≡ (x - y) + z
sub-diff-shift x y z = begin
  x - (y - z)          ≡⟨ cong (x +_) (neg-distrib-+ y (- z)) ⟩
  x + (- y + - (- z))  ≡⟨ cong (λ w → x + (- y + w)) (neg-neg z) ⟩
  x + (- y + z)        ≡⟨ sym (+-assoc x (- y) z) ⟩
  (x + (- y)) + z      ∎

-- A sum of two non-negative rationals is non-negative.
--
-- 两个非负有理数之和非负。
add-nonNeg : (q r : ℚ) → 0ℚ ≤ q → 0ℚ ≤ r → 0ℚ ≤ q + r
add-nonNeg q r 0≤q 0≤r = ≤-trans 0≤q (le-add-nonNeg q r 0≤r)

-- A sum of two rationals at most one is at most two.
--
-- 两个不超过一的有理数之和不超二。
add-le-two : (q r : ℚ) → q ≤ 1ℚ → r ≤ 1ℚ → q + r ≤ 2ℚ
add-le-two q r q≤1 r≤1 =
  ≤-trans (+-mono-≤ q≤1 r≤1) (≤-reflexive (sym 2ℚ≡1+1))

------------------------------------------------------------------------
-- Uniform bounds on the partial sums
--
-- 部分和的一致界

-- A decreasing non-negative row with head at most one has partial sums
-- bounded by one in absolute value.
--
-- 首项不超过一的递减非负行，其部分和的绝对值不超过一。
altSum-abs≤one : (a : ℕ → ℚ) (dec : ∀ n → a (suc n) ≤ a n)
                 (0≤a : ∀ n → 0ℚ ≤ a n) (a0≤1 : a 0 ≤ 1ℚ) (d : ℕ)
               → ∣ altSum a d ∣ ≤ 1ℚ
altSum-abs≤one a dec 0≤a a0≤1 d =
  begin≤ (∣ altSum a d ∣)
    ≤⟨ ≤-reflexive (0≤p⇒∣p∣≡p (proj₁ (altSum-bounds a dec 0≤a d))) ⟩
    altSum a d
    ≤⟨ proj₂ (altSum-bounds a dec 0≤a d) ⟩
    a 0
    ≤⟨ a0≤1 ⟩
    1ℚ
    ≤∎

-- The cosine partial sums are bounded by one.
--
-- 余弦部分和被一界住。
cosAbs-abs≤one : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (d : ℕ)
               → ∣ altSum (cosAbs q) d ∣ ≤ 1ℚ
cosAbs-abs≤one q 0≤q q≤1 d =
  altSum-abs≤one (cosAbs q) (cosAbs-dec q 0≤q q≤1)
                 (cosAbs-nonNeg q 0≤q) (≤-reflexive (cosAbs-zero≡1 q)) d

-- The sine partial sums are bounded by one.
--
-- 正弦部分和被一界住。
sinAbs-abs≤one : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (d : ℕ)
               → ∣ altSum (sinAbs q) d ∣ ≤ 1ℚ
sinAbs-abs≤one q 0≤q q≤1 d =
  altSum-abs≤one (sinAbs q) (sinAbs-dec q 0≤q q≤1)
                 (sinAbs-nonNeg q 0≤q)
                 (≤-trans (≤-reflexive (sinAbs-zero≡q q)) q≤1) d

------------------------------------------------------------------------
-- The sine product diagonal
--
-- 正弦积的对角式

-- A sum of negated terms is the negation of the sum.
--
-- 取负通项之和等于和的取负。
nsumQ-neg : (f : ℕ → ℚ) (k : ℕ) → nsumQ (λ i → - f i) k ≡ - nsumQ f k
nsumQ-neg f zero = refl
nsumQ-neg f (suc k) =
  begin
    nsumQ (λ i → - f i) (suc k)
      ≡⟨ cong₂ _+_ (nsumQ-neg f k) refl ⟩
    (- nsumQ f k) + (- f k)
      ≡⟨ sym (neg-distrib-+ (nsumQ f k) (f k)) ⟩
    - (nsumQ f k + f k) ∎

-- The signed head of the sine convolution vanishes.
--
-- 正弦卷积的带号首项为零。
convS-head : (q r : ℚ) → sign 0 * convS q r 0 ≡ 0ℚ
convS-head q r =
  trans (cong (λ z → sign 0 * z) (convS-zero q r)) (*-identityˡ 0ℚ)

-- A signed sine row term is the negation of the signed sine row.
--
-- 带号正弦行通项等于正弦行的取负。
sign-row : (q r : ℚ) (k : ℕ)
         → sign (suc k) * convS q r (suc k)
           ≡ - (sign k * convRow (sinAbs q) (sinAbs r) k)
sign-row q r k =
  begin
    sign (suc k) * convS q r (suc k)
      ≡⟨ cong (λ z → sign (suc k) * z) (convS-suc q r k) ⟩
    sign (suc k) * convRow (sinAbs q) (sinAbs r) k
      ≡⟨ sym (neg-distribˡ-* (sign k) (convRow (sinAbs q) (sinAbs r) k)) ⟩
    - (sign k * convRow (sinAbs q) (sinAbs r) k) ∎

-- The sine convolution at a double successor negates the sine row sum.
--
-- 双后继处的正弦卷积取负等于正弦行和。
convS-neg-row : (q r : ℚ) (m : ℕ)
              → altSum (convS q r) (suc (suc m))
                ≡ - altSum (convRow (sinAbs q) (sinAbs r)) (suc m)
convS-neg-row q r m = begin
  altSum (convS q r) (suc (suc m))
    ≡⟨ altSum-nsumQ (convS q r) (suc (suc m)) ⟩
  nsumQ (λ j → sign j * convS q r j) (suc (suc m))
    ≡⟨ nsumQ-head (λ j → sign j * convS q r j) (suc m) ⟩
  sign 0 * convS q r 0
    + nsumQ (λ k → sign (suc k) * convS q r (suc k)) (suc m)
      ≡⟨ cong (_+ nsumQ (λ k → sign (suc k) * convS q r (suc k)) (suc m))
             (convS-head q r) ⟩
  0ℚ + nsumQ (λ k → sign (suc k) * convS q r (suc k)) (suc m)
      ≡⟨ +-identityˡ (nsumQ (λ k → sign (suc k) * convS q r (suc k)) (suc m)) ⟩
  nsumQ (λ k → sign (suc k) * convS q r (suc k)) (suc m)
      ≡⟨ nsumQ-cong (λ k → sign (suc k) * convS q r (suc k))
                    (λ k → - (sign k * convRow (sinAbs q) (sinAbs r) k))
                    (suc m)
                    (λ k _ → sign-row q r k) ⟩
  nsumQ (λ k → - (sign k * convRow (sinAbs q) (sinAbs r) k)) (suc m)
      ≡⟨ nsumQ-neg (λ k → sign k * convRow (sinAbs q) (sinAbs r) k) (suc m) ⟩
  - nsumQ (λ k → sign k * convRow (sinAbs q) (sinAbs r) k) (suc m)
      ≡⟨ cong (λ z → - z) (sym (altSum-nsumQ (convRow (sinAbs q) (sinAbs r)) (suc m))) ⟩
  - altSum (convRow (sinAbs q) (sinAbs r)) (suc m) ∎

-- The sine product is the sine convolution up to the upper triangle.
--
-- 正弦积等于正弦卷积，只差上三角。
sin-prod-diag : (q r : ℚ) (m : ℕ)
              → altSum (sinAbs q) (suc m) * altSum (sinAbs r) (suc m)
                ≡ up-term (sinAbs q) (sinAbs r) m
                  - altSum (convS q r) (suc (suc m))
sin-prod-diag q r m = begin
  altSum (sinAbs q) (suc m) * altSum (sinAbs r) (suc m)
    ≡⟨ altSum-mul-diag (sinAbs q) (sinAbs r) m ⟩
  altSum (convRow (sinAbs q) (sinAbs r)) (suc m)
    + up-term (sinAbs q) (sinAbs r) m
      ≡⟨ cong (_+ up-term (sinAbs q) (sinAbs r) m)
             (neg-swap (altSum (convS q r) (suc (suc m)))
                       (altSum (convRow (sinAbs q) (sinAbs r)) (suc m))
                       (convS-neg-row q r m)) ⟩
  - altSum (convS q r) (suc (suc m)) + up-term (sinAbs q) (sinAbs r) m
      ≡⟨ +-comm (- altSum (convS q r) (suc (suc m)))
                (up-term (sinAbs q) (sinAbs r) m) ⟩
  up-term (sinAbs q) (sinAbs r) m - altSum (convS q r) (suc (suc m)) ∎

------------------------------------------------------------------------
-- The cosine product gap equals the upper triangle
--
-- 余弦积间隙恰为上三角

-- The cosine product exceeds the cosine of the sum less its sine part
-- by exactly the upper triangle.
--
-- 余弦积超出「和余弦减去正弦部分」的差值正是上三角。
cos-gap-eq : (q r : ℚ) (n : ℕ)
           → altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
             - (altSum (cosAbs (q + r)) (suc n) - altSum (convS q r) (suc n))
             ≡ up-term (cosAbs q) (cosAbs r) n
cos-gap-eq q r n = begin
  altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
    - (altSum (cosAbs (q + r)) (suc n) - altSum (convS q r) (suc n))
      ≡⟨ sub-diff-shift (altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n))
                        (altSum (cosAbs (q + r)) (suc n))
                        (altSum (convS q r) (suc n)) ⟩
  (altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
    - altSum (cosAbs (q + r)) (suc n)) + altSum (convS q r) (suc n)
      ≡⟨ cong (_+ altSum (convS q r) (suc n)) (cosProd-sub q r n) ⟩
  (up-term (cosAbs q) (cosAbs r) n - altSum (convS q r) (suc n))
    + altSum (convS q r) (suc n)
      ≡⟨ sub-add-cancelʳ (up-term (cosAbs q) (cosAbs r) n)
                         (altSum (convS q r) (suc n)) ⟩
  up-term (cosAbs q) (cosAbs r) n ∎

------------------------------------------------------------------------
-- The cosine product gap vanishes
--
-- 余弦积间隙趋于零

-- Past the dyadic modulus the cosine product gap falls below the
-- given precision.
--
-- 越过二进模数后，余弦积间隙落在给定精度之下。
cos-prod-step : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k n : ℕ)
              → proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) ≤ℕ n
              → ∣ altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
                  - (altSum (cosAbs (q + r)) (suc n) - altSum (convS q r) (suc n)) ∣
                < ε k
cos-prod-step q r 0≤q q≤1 0≤r r≤1 k n N≤n =
  begin< (∣ altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
            - (altSum (cosAbs (q + r)) (suc n) - altSum (convS q r) (suc n)) ∣)
    ≤⟨ ≤-reflexive (cong ∣_∣ (cos-gap-eq q r n)) ⟩≤⟨
      up-bound q r 0≤q 0≤r r≤1 n ⟩<[
    cosAbs-lt-ε (q + r) (add-nonNeg q r 0≤q 0≤r)
                (add-le-two q r q≤1 r≤1) k n N≤n ]

-- The cosine product gap vanishes at every precision.
--
-- 余弦积间隙在每一层精度下趋于零。
cos-prod-gap : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
               (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k : ℕ)
             → Σ ℕ (λ N → ∀ n → N ≤ℕ n →
                 ∣ altSum (cosAbs q) (suc n) * altSum (cosAbs r) (suc n)
                   - (altSum (cosAbs (q + r)) (suc n) - altSum (convS q r) (suc n)) ∣
                 < ε k)
cos-prod-gap q r 0≤q q≤1 0≤r r≤1 k =
  proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k)
  , cos-prod-step q r 0≤q q≤1 0≤r r≤1 k

------------------------------------------------------------------------
-- A five-way tolerance split
--
-- 五项容差拆分

-- The first doubling of the level.
--
-- 层级的第一层加倍。
a1 : ℕ → ℕ
a1 k = suc (2 ℕ* k)

-- The second doubling of the level.
--
-- 层级的第二层加倍。
a2 : ℕ → ℕ
a2 k = suc (2 ℕ* a1 k)

-- The third doubling of the level.
--
-- 层级的第三层加倍。
a3 : ℕ → ℕ
a3 k = suc (2 ℕ* a2 k)

-- The third level is strictly finer than the second.
--
-- 第三层严格细于第二层。
eps-a3< : (k : ℕ) → ε (a3 k) < ε (a2 k)
eps-a3< k = eps-chunk< (a1 k)

-- The second level is strictly finer than the first.
--
-- 第二层严格细于第一层。
eps-a2< : (k : ℕ) → ε (a2 k) < ε (a1 k)
eps-a2< k = eps-chunk< k

-- Five pieces each below the third level sum below one tolerance.
--
-- 各自低于第三层的五项之和低于一个容差。
eps5-below : (x1 x2 x3 x4 x5 : ℚ) (k : ℕ)
           → x1 < ε (a3 k) → x2 < ε (a3 k) → x3 < ε (a3 k)
           → x4 < ε (a3 k) → x5 < ε (a3 k)
           → x1 + (x2 + x3) + (x4 + x5) < ε k
eps5-below x1 x2 x3 x4 x5 k l1 l2 l3 l4 l5 =
  eps-add-below (x1 + (x2 + x3)) (x4 + x5) k
    (sum3-below x1 x2 x3 (a1 k) l1 l2 l3)
    (eps-add-below x4 x5 (a1 k)
      (<-trans l4 (eps-a3< k)) (<-trans l5 (eps-a3< k)))

-- A partial sum differs from any later partial sum by at most one term.
--
-- 部分和与其后任意部分和之差不超过一项。
altSum-gap : (a : ℕ → ℚ) (dec : ∀ k → a (suc k) ≤ a k)
             (0≤a : ∀ k → 0ℚ ≤ a k)
             (n m : ℕ) (n≤m : n ≤ℕ m)
           → ∣ altSum a m - altSum a n ∣ ≤ a n
altSum-gap a dec 0≤a n m n≤m =
  ≤-trans
    (≤-reflexive
      (cong (λ z → ∣ z - altSum a n ∣)
        (sym (cong (altSum a) (NP.m+[n∸m]≡n {m = n} {n = m} n≤m)))))
    (altSum-tail a dec 0≤a n (m ∸ n))

-- The centre of an alternating limit differs from the shifted partial sum by
-- at most the tail term at that shift.
--
-- 交错极限的中心与平移后的部分和之差不超过平移处的尾部项。
altLimit-centre-tail :
  (a : ℕ → ℚ) (μ : ℕ → ℕ)
  (p : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
     → ∣ altSum a n - altSum a m ∣ < ε k)
  (dec : ∀ k → a (suc k) ≤ a k) (0≤a : ∀ k → 0ℚ ≤ a k)
  (n d : ℕ) (e : M (altSeq a μ p) n ≡ suc n +ℕ d)
  → ∣ centre (altLimit a μ p) n - altSum a (suc n) ∣ ≤ a (suc n)
altLimit-centre-tail a μ p dec 0≤a n d e =
  ≤-trans
    (≤-reflexive
      (cong (λ z → ∣ z - altSum a (suc n) ∣)
        (trans (centre-altLimit a μ p n) (cong (altSum a) e))))
    (altSum-tail a dec 0≤a (suc n) d)

-- The sampling index of the cosine limit at a given depth.
--
-- 给定深度上余弦极限的采样下标。
cosq-idx : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ) → ℕ
cosq-idx q 0≤q q≤1 n = M (altSeq (cosAbs q) (λ k → suc (suc k)) (cosPair q 0≤q q≤1)) n

-- The sampling index of the sine limit at a given depth.
--
-- 给定深度上正弦极限的采样下标。
sinq-idx : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ) (n : ℕ) → ℕ
sinq-idx q 0<q q≤1 n = M (altSeq (sinAbs q) (λ k → suc k) (sinPair q (<⇒≤ 0<q) q≤1)) n

-- The sampling index reaches past the depth of the centre.
--
-- 采样下标越过中心所在的深度。
altSeq-M-lower :
  (a : ℕ → ℚ) (μ : ℕ → ℕ)
  (p : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
     → ∣ altSum a n - altSum a m ∣ < ε k)
  (h : ∀ k → suc k ≤ℕ μ k) (n : ℕ)
  → suc n ≤ℕ M (altSeq a μ p) n
altSeq-M-lower a μ p h n =
  beginℕ≤ suc n
    ≤ℕ⟨ NP.n≤1+n (suc n) ⟩
      suc (suc n)
    ≤ℕ⟨ NP.<⇒≤ (n<2^n (suc (suc n))) ⟩
      K n
    ≤ℕ⟨ NP.n≤1+n (K n) ⟩
      suc (K n)
    ≤ℕ⟨ h (K n) ⟩
      μ (K n)
    ≤ℕ⟨ μ≤M (altSeq a μ p) n ⟩
      M (altSeq a μ p) n
    ≤ℕ∎

-- The cosine centre agrees with the shifted partial sum to one binary step.
--
-- 余弦中心与平移后的部分和之差不超过一个二进步。
cosq-centre-tail : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
                 → ∣ centre (cosq q 0≤q q≤1) n - altSum (cosAbs q) (suc n) ∣
                   ≤ recipPow2 n
cosq-centre-tail q 0≤q q≤1 n =
  begin≤ ∣ centre (cosq q 0≤q q≤1) n - altSum (cosAbs q) (suc n) ∣
    ≤⟨ altLimit-centre-tail (cosAbs q) (λ k → suc (suc k)) (cosPair q 0≤q q≤1)
         (cosAbs-dec q 0≤q q≤1) (cosAbs-nonNeg q 0≤q) n
         (cosq-idx q 0≤q q≤1 n ∸ suc n)
         (sym (NP.m+[n∸m]≡n {m = suc n} {n = cosq-idx q 0≤q q≤1 n}
           (altSeq-M-lower (cosAbs q) (λ k → suc (suc k)) (cosPair q 0≤q q≤1)
             (λ k → NP.n≤1+n (suc k)) n))) ⟩
    cosAbs q (suc n)
    ≤⟨ cosAbs≤recipPow2 q 0≤q q≤1 (suc n) ⟩
    recipPow2 (suc n)
    ≤⟨ recipPow2-mono {n = n} {m = suc n} (NP.n≤1+n n) ⟩
    recipPow2 n
  ≤∎

-- The sine centre agrees with the shifted partial sum to one binary step.
--
-- 正弦中心与平移后的部分和之差不超过一个二进步。
sinq-centre-tail : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
                 → ∣ centre (sinq q 0<q q≤1) n - altSum (sinAbs q) (suc n) ∣
                   ≤ recipPow2 n
sinq-centre-tail q 0<q q≤1 n =
  begin≤ ∣ centre (sinq q 0<q q≤1) n - altSum (sinAbs q) (suc n) ∣
    ≤⟨ altLimit-centre-tail (sinAbs q) (λ k → suc k) (sinPair q (<⇒≤ 0<q) q≤1)
         (sinAbs-dec q (<⇒≤ 0<q) q≤1) (sinAbs-nonNeg q (<⇒≤ 0<q)) n
         (sinq-idx q 0<q q≤1 n ∸ suc n)
         (sym (NP.m+[n∸m]≡n {m = suc n} {n = sinq-idx q 0<q q≤1 n}
           (altSeq-M-lower (sinAbs q) (λ k → suc k) (sinPair q (<⇒≤ 0<q) q≤1)
             (λ k → NP.≤-refl) n))) ⟩
    sinAbs q (suc n)
    ≤⟨ sinAbs≤recipPow2 q (<⇒≤ 0<q) q≤1 (suc n) ⟩
    recipPow2 (suc n)
    ≤⟨ recipPow2-mono {n = n} {m = suc n} (NP.n≤1+n n) ⟩
    recipPow2 n
  ≤∎

-- The lower endpoint of the sine interval stays below its rational argument.
--
-- 正弦区间的下端点不超过其有理参数。
sinq-l≤q : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
           → l (sinq q 0<q q≤1) n ≤ q
sinq-l≤q q 0<q q≤1 n =
  begin≤ l (sinq q 0<q q≤1) n
    ≤⟨ centre-l (sinq q 0<q q≤1) n ⟩
    centre (sinq q 0<q q≤1) n
    ≤⟨ ≤-reflexive (centre-altLimit (sinAbs q) (λ k → suc k)
        (sinPair q (<⇒≤ 0<q) q≤1) n) ⟩
    altSum (sinAbs q) (M (altSeq (sinAbs q) (λ k → suc k) (sinPair q (<⇒≤ 0<q) q≤1)) n)
    ≤⟨ altSum-first (sinAbs q) (sinAbs-dec q (<⇒≤ 0<q) q≤1)
        (sinAbs-nonNeg q (<⇒≤ 0<q)) (M (altSeq (sinAbs q) (λ k → suc k) (sinPair q (<⇒≤ 0<q) q≤1)) n) ⟩
    sinAbs q 0
    ≤⟨ ≤-reflexive (sinAbs-zero≡q q) ⟩
    q
  ≤∎

-- The rational argument stays below the dyadic upper endpoint.
--
-- 有理参数不超过二进区间的上端点。
dyadic-u≥q : (q : ℚ) (n : ℕ) → q ≤ u (dyadic q 0) n
dyadic-u≥q q n =
  begin≤ q
    ≤⟨ ≤-reflexive {x = q} {y = q + 0ℚ} (sym (+-identityʳ q)) ⟩
    q + 0ℚ
    ≤⟨ +-mono-≤ {x = q} {y = q} {u = 0ℚ} {v = δ n}
       ≤-refl (<⇒≤ (δ-pos n)) ⟩
    q + δ n
    ≤⟨ ≤-reflexive (+-comm q (δ n)) ⟩
    δ n + q
    ≤⟨ ≤-reflexive (sym (u-dyadic q n)) ⟩
    u (dyadic q 0) n
  ≤∎

-- The sine lower endpoint lies below the dyadic upper endpoint.
--
-- 正弦下端点位于二进上端点之下。
sinq-l≤u : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
         → l (sinq q 0<q q≤1) n ≤ u (dyadic q 0) n
sinq-l≤u q 0<q q≤1 n =
  ≤-trans (sinq-l≤q q 0<q q≤1 n) (dyadic-u≥q q n)

-- A dyadic upper endpoint cannot lie below the sine lower endpoint.
--
-- 二进上端点不可能落在正弦下端点的下方。
sinq-embed-gap : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
               → u (dyadic q 0) n < l (sinq q 0<q q≤1) n → ⊥
sinq-embed-gap q 0<q q≤1 n h =
  <-irrefl refl (<-≤-trans h (sinq-l≤u q 0<q q≤1 n))

-- The sine of a small rational stays below that rational.
--
-- 小角正弦不超过该有理数本身。
sinq-le-embed : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
              → sinq q 0<q q≤1 ≤ℝ embedℚ q
sinq-le-embed q 0<q q≤1 p =
  sinq-embed-gap q 0<q q≤1 (proj₁ p) (proj₂ p)

-- The cosine lower endpoint stays below one.
--
-- 余弦区间的下端点不超过一。
cosq-l≤1 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
           → l (cosq q 0≤q q≤1) n ≤ 1ℚ
cosq-l≤1 q 0≤q q≤1 n =
  begin≤ l (cosq q 0≤q q≤1) n
    ≤⟨ centre-l (cosq q 0≤q q≤1) n ⟩
    centre (cosq q 0≤q q≤1) n
    ≤⟨ ≤-reflexive (centre-altLimit (cosAbs q) (λ k → suc (suc k))
        (cosPair q 0≤q q≤1) n) ⟩
    altSum (cosAbs q) (M (altSeq (cosAbs q) (λ k → suc (suc k)) (cosPair q 0≤q q≤1)) n)
    ≤⟨ altSum-first (cosAbs q) (cosAbs-dec q 0≤q q≤1)
        (cosAbs-nonNeg q 0≤q) (M (altSeq (cosAbs q) (λ k → suc (suc k)) (cosPair q 0≤q q≤1)) n) ⟩
    cosAbs q 0
    ≤⟨ ≤-reflexive (cosAbs-zero≡1 q) ⟩
    1ℚ
  ≤∎

-- The cosine lower endpoint lies below the dyadic upper endpoint of one.
--
-- 余弦下端点位于一的上端点之下。
cosq-l≤u : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
         → l (cosq q 0≤q q≤1) n ≤ u (embedℚ 1ℚ) n
cosq-l≤u q 0≤q q≤1 n =
  ≤-trans (cosq-l≤1 q 0≤q q≤1 n) (dyadic-u≥q 1ℚ n)

-- A dyadic upper endpoint of one cannot lie below the cosine lower endpoint.
--
-- 一的上端点不可能落在余弦下端点的下方。
cosq-embed-gap : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
               → u (embedℚ 1ℚ) n < l (cosq q 0≤q q≤1) n → ⊥
cosq-embed-gap q 0≤q q≤1 n h =
  <-irrefl refl (<-≤-trans h (cosq-l≤u q 0≤q q≤1 n))

-- The cosine of a small rational stays below one.
--
-- 小角余弦不超过一本身。
cosq-le-embed : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
              → cosq q 0≤q q≤1 ≤ℝ embedℚ 1ℚ
cosq-le-embed q 0≤q q≤1 p =
  cosq-embed-gap q 0≤q q≤1 (proj₁ p) (proj₂ p)
