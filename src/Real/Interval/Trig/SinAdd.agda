------------------------------------------------------------------------
-- Sine addition on the unit window
--
-- 单位窗口上的正弦加法
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinAdd where

open import Data.Nat using (suc; ℕ; _∸_) renaming (_*_ to _*ℕ_; _≤_ to _≤ℕ_)
open import Data.Nat.Properties as NP using ()
open import Data.Product using (proj₁; _,_)
open import Data.Rational using (0ℚ; 1ℚ; _*_; _+_; _-_; _<_; _≤_; ℚ)
open import Data.Rational.Base using (∣_∣)
open import Data.Rational.Properties using
  (+-comm; ≤-refl; ≤-reflexive; ≤-trans; ≤-<-trans; ∣p+q∣≤∣p∣+∣q∣)
open import Relation.Binary.PropositionalEquality as PE
open ≡-Reasoning

open import Base.RationalRing using (sub-add-split)
open import Real using (2ℚ; ε)
open import Real.CauchyToInterval using (point)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Kit using (recipPow2-bound; *-mono-≤-nonNeg)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Limit using (eps-add-below)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.Rational using (add-then-drop)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Reasoning.Equiv using (_∎ℝ; _≈ℝ⟨_⟩_; beginℝ_)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.SubLaws using (sub-zero-eq)
open import Real.Interval.Tendsto using (Tendsto; Tendsto-seq; sub-cong)
open import Real.Interval.TendstoLaws using
  (Tendsto-add; Tendsto-mul; Tendsto-sub; Tendsto-unique)
open import Real.Interval.Trig.CosAddPoint using (altSum-add)
open import Real.Interval.Trig.CosWideAddWide using
  (Tendsto-shift; cosPointSeqW; sinSeqAbs; point-add; point-sub; point-zero)
open import Real.Interval.Trig.Order using (cosqW)
open import Real.Interval.Trig.SinHalfSplit using
  (sinAbs-add; sinCosHalf; sinSinHalf)
open import Real.Interval.Trig.SinUpWide using (sinAbs≤cosAbs)
open import Real.Interval.Trig.SinStepBound using
  (cosAbs-row-dec; cosConv-le; cosRowB-step; nonNeg-mul; row-tail-bound)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.Interval.Trig.SumSquare using
  (convRow; up-term; altSum-mul-diag; nsumQ-mono-≤; up-abs-le; cosRowB)
open import Real.Interval.Trig.Term using
  (cosAbs; sinAbs; cosAbs-nonNeg; sinAbs-nonNeg; sinAbs-dec; cosAbs-lt-ε)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.PointMul using (point-mul)

------------------------------------------------------------------------
-- Finite algebra
--
-- 有限代数

-- The two halves of the sine split are the two convolution rows.
--
-- 正弦劈分的两半就是两条卷积行。
sinCosHalf≡convRow : (q r : ℚ) (n : ℕ)
                   → sinCosHalf q r n ≡ convRow (cosAbs q) (sinAbs r) n
sinCosHalf≡convRow q r n = refl

sinSinHalf≡convRow : (q r : ℚ) (n : ℕ)
                   → sinSinHalf q r n ≡ convRow (sinAbs q) (cosAbs r) n
sinSinHalf≡convRow q r n = refl

-- The sine of a sum is the sum of the two mixed convolution rows.
--
-- 和的正弦等于两条混合卷积行之和。
sinAbs-add-sum : (q r : ℚ) (n : ℕ)
               → altSum (sinAbs (q + r)) (suc n)
                 ≡ altSum (convRow (sinAbs q) (cosAbs r)) (suc n)
                   + altSum (convRow (cosAbs q) (sinAbs r)) (suc n)
sinAbs-add-sum q r n = begin
  altSum (sinAbs (q + r)) (suc n)
    ≡⟨ altSum-cong (sinAbs (q + r))
         (λ j → convRow (sinAbs q) (cosAbs r) j
                + convRow (cosAbs q) (sinAbs r) j)
         (λ j → begin
           sinAbs (q + r) j
             ≡⟨ sinAbs-add q r j ⟩
           sinCosHalf q r j + sinSinHalf q r j
             ≡⟨ cong₂ _+_ (sinCosHalf≡convRow q r j) (sinSinHalf≡convRow q r j) ⟩
           convRow (cosAbs q) (sinAbs r) j + convRow (sinAbs q) (cosAbs r) j
             ≡⟨ +-comm (convRow (cosAbs q) (sinAbs r) j)
                       (convRow (sinAbs q) (cosAbs r) j) ⟩
           convRow (sinAbs q) (cosAbs r) j + convRow (cosAbs q) (sinAbs r) j
           ∎)
         (suc n) ⟩
  altSum (λ j → convRow (sinAbs q) (cosAbs r) j
                 + convRow (cosAbs q) (sinAbs r) j) (suc n)
    ≡⟨ altSum-add (convRow (sinAbs q) (cosAbs r))
                  (convRow (cosAbs q) (sinAbs r)) (suc n) ⟩
  altSum (convRow (sinAbs q) (cosAbs r)) (suc n)
    + altSum (convRow (cosAbs q) (sinAbs r)) (suc n)
  ∎

-- The mixed sine-cosine gap.
--
-- 混合正余弦间隙。
sinAddGap : (q r : ℚ) (n : ℕ) → ℚ
sinAddGap q r n =
  altSum (sinAbs q) (suc n) * altSum (cosAbs r) (suc n)
  + altSum (cosAbs q) (suc n) * altSum (sinAbs r) (suc n)
  - altSum (sinAbs (q + r)) (suc n)

-- The mixed gap is exactly the sum of the two mixed upper triangles.
--
-- 混合间隙恰为两个混合上三角之和。
sinAddGap-eq : (q r : ℚ) (n : ℕ)
             → sinAddGap q r n
               ≡ up-term (sinAbs q) (cosAbs r) n
                 + up-term (cosAbs q) (sinAbs r) n
sinAddGap-eq q r n =
  let
    P1 = altSum (sinAbs q) (suc n) * altSum (cosAbs r) (suc n)
    P2 = altSum (cosAbs q) (suc n) * altSum (sinAbs r) (suc n)
    C1 = altSum (convRow (sinAbs q) (cosAbs r)) (suc n)
    C2 = altSum (convRow (cosAbs q) (sinAbs r)) (suc n)
    U1 = up-term (sinAbs q) (cosAbs r) n
    U2 = up-term (cosAbs q) (sinAbs r) n
  in
  begin
    sinAddGap q r n
      ≡⟨ cong (λ z → (P1 + P2) - z) (sinAbs-add-sum q r n) ⟩
    (P1 + P2) - (C1 + C2)
      ≡⟨ cong₂ (λ x y → (x + y) - (C1 + C2))
             (altSum-mul-diag (sinAbs q) (cosAbs r) n)
             (altSum-mul-diag (cosAbs q) (sinAbs r) n) ⟩
    ((C1 + U1) + (C2 + U2)) - (C1 + C2)
      ≡⟨ sub-add-split (C1 + U1) C1 (C2 + U2) C2 ⟩
    ((C1 + U1) - C1) + ((C2 + U2) - C2)
      ≡⟨ cong₂ _+_ (add-then-drop C1 U1) (add-then-drop C2 U2) ⟩
    U1 + U2
    ∎

------------------------------------------------------------------------
-- Bounds on the mixed upper triangles
--
-- 混合上三角的界

-- The first mixed convolution row is dominated by the cosine row.
--
-- 第一条混合卷积行被余弦行支配。
convRow-mixed-le : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                   (0≤r : 0ℚ ≤ r) (k : ℕ)
                 → convRow (sinAbs q) (cosAbs r) k
                   ≤ convRow (cosAbs q) (cosAbs r) k
convRow-mixed-le q r 0≤q q≤1 0≤r k =
  nsumQ-mono-≤ (λ i → sinAbs q i * cosAbs r (k ∸ i))
               (λ i → cosAbs q i * cosAbs r (k ∸ i))
               (suc k)
               (λ i _ →
                 *-mono-≤-nonNeg (sinAbs-nonNeg q 0≤q i)
                                 (sinAbs≤cosAbs q 0≤q q≤1 i)
                                 (cosAbs-nonNeg r 0≤r (k ∸ i))
                                 (≤-refl {cosAbs r (k ∸ i)}))

-- The second mixed convolution row is dominated by the cosine row.
--
-- 第二条混合卷积行被同一条余弦行支配。
convRow-mixed-le' : (q r : ℚ) (0≤q : 0ℚ ≤ q)
                    (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k : ℕ)
                  → convRow (cosAbs q) (sinAbs r) k
                    ≤ convRow (cosAbs q) (cosAbs r) k
convRow-mixed-le' q r 0≤q 0≤r r≤1 k =
  nsumQ-mono-≤ (λ i → cosAbs q i * sinAbs r (k ∸ i))
               (λ i → cosAbs q i * cosAbs r (k ∸ i))
               (suc k)
               (λ i _ →
                 *-mono-≤-nonNeg (cosAbs-nonNeg q 0≤q i)
                                 (≤-refl {cosAbs q i})
                                 (sinAbs-nonNeg r 0≤r (k ∸ i))
                                 (sinAbs≤cosAbs r 0≤r r≤1 (k ∸ i)))

-- The first mixed upper triangle is bounded by the cosine of the sum.
--
-- 第一条混合上三角被和余弦界住。
up-bound-mixed : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                 (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
               → ∣ up-term (sinAbs q) (cosAbs r) n ∣
                 ≤ cosAbs (q + r) (suc n)
up-bound-mixed q r 0≤q q≤1 0≤r r≤1 n = begin≤
  ∣ up-term (sinAbs q) (cosAbs r) n ∣
    ≤⟨ up-abs-le (sinAbs q) (cosAbs r) n
         (λ k _ → row-tail-bound (cosAbs r) (cosAbs-row-dec r 0≤r r≤1)
                       (cosAbs-nonNeg r 0≤r) (n ∸ k) (n ∸ (n ∸ k)))
         (sinAbs-nonNeg q 0≤q) ⟩
  cosRowB (sinAbs q) (cosAbs r) n
    ≤⟨ cosRowB-step (sinAbs q) (cosAbs r) n
         (nonNeg-mul (sinAbs q (suc n)) (cosAbs r 0)
           (sinAbs-nonNeg q 0≤q (suc n)) (cosAbs-nonNeg r 0≤r 0)) ⟩
  convRow (sinAbs q) (cosAbs r) (suc n)
    ≤⟨ convRow-mixed-le q r 0≤q q≤1 0≤r (suc n) ⟩
  convRow (cosAbs q) (cosAbs r) (suc n)
    ≤⟨ cosConv-le q r 0≤q 0≤r (suc n) ⟩
  cosAbs (q + r) (suc n)
  ≤∎

-- The second mixed upper triangle is bounded by the cosine of the sum.
--
-- 第二条混合上三角被和余弦界住。
up-bound-mixed' : (q r : ℚ) (0≤q : 0ℚ ≤ q)
                  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
                → ∣ up-term (cosAbs q) (sinAbs r) n ∣
                  ≤ cosAbs (q + r) (suc n)
up-bound-mixed' q r 0≤q 0≤r r≤1 n = begin≤
  ∣ up-term (cosAbs q) (sinAbs r) n ∣
    ≤⟨ up-abs-le (cosAbs q) (sinAbs r) n
         (λ k _ → row-tail-bound (sinAbs r) (sinAbs-dec r 0≤r r≤1)
                       (sinAbs-nonNeg r 0≤r) (n ∸ k) (n ∸ (n ∸ k)))
         (cosAbs-nonNeg q 0≤q) ⟩
  cosRowB (cosAbs q) (sinAbs r) n
    ≤⟨ cosRowB-step (cosAbs q) (sinAbs r) n
         (nonNeg-mul (cosAbs q (suc n)) (sinAbs r 0)
           (cosAbs-nonNeg q 0≤q (suc n)) (sinAbs-nonNeg r 0≤r 0)) ⟩
  convRow (cosAbs q) (sinAbs r) (suc n)
    ≤⟨ convRow-mixed-le' q r 0≤q 0≤r r≤1 (suc n) ⟩
  convRow (cosAbs q) (cosAbs r) (suc n)
    ≤⟨ cosConv-le q r 0≤q 0≤r (suc n) ⟩
  cosAbs (q + r) (suc n)
  ≤∎

-- The first mixed upper triangle falls below the level.
--
-- 第一条混合上三角落在层级之下。
mixed-up-below : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                 (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (0≤qr : 0ℚ ≤ q + r)
                 (qr≤2 : q + r ≤ 2ℚ) (k n : ℕ)
               → proj₁ (recipPow2-bound 2ℚ 0≤2ℚ k) ≤ℕ n
               → ∣ up-term (sinAbs q) (cosAbs r) n ∣ < ε k
mixed-up-below q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 k n N≤n =
  ≤-<-trans (up-bound-mixed q r 0≤q q≤1 0≤r r≤1 n)
            (cosAbs-lt-ε (q + r) 0≤qr qr≤2 k n N≤n)

-- The second mixed upper triangle falls below the level.
--
-- 第二条混合上三角落在层级之下。
mixed-up-below' : (q r : ℚ) (0≤q : 0ℚ ≤ q)
                  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                  (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ) (k n : ℕ)
                → proj₁ (recipPow2-bound 2ℚ 0≤2ℚ k) ≤ℕ n
                → ∣ up-term (cosAbs q) (sinAbs r) n ∣ < ε k
mixed-up-below' q r 0≤q 0≤r r≤1 0≤qr qr≤2 k n N≤n =
  ≤-<-trans (up-bound-mixed' q r 0≤q 0≤r r≤1 n)
            (cosAbs-lt-ε (q + r) 0≤qr qr≤2 k n N≤n)

-- The assembled mixed gap falls below the level.
--
-- 装配后的混合间隙落在层级之下。
sinAddGap-bound : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (0≤qr : 0ℚ ≤ q + r)
                  (qr≤2 : q + r ≤ 2ℚ) (k n : ℕ)
                → proj₁ (recipPow2-bound 2ℚ 0≤2ℚ (suc (2 *ℕ k))) ≤ℕ n
                → ∣ sinAddGap q r n ∣ < ε k

-- The mixed gap is bounded by the two mixed upper triangles.
--
-- 混合间隙被两个混合上三角界住。
sinAddGap-abs-le : (q r : ℚ) (n : ℕ)
                 → ∣ sinAddGap q r n ∣
                   ≤ ∣ up-term (sinAbs q) (cosAbs r) n ∣
                     + ∣ up-term (cosAbs q) (sinAbs r) n ∣
sinAddGap-abs-le q r n =
  ≤-trans
    (≤-reflexive (cong ∣_∣ (sinAddGap-eq q r n)))
    (∣p+q∣≤∣p∣+∣q∣ (up-term (sinAbs q) (cosAbs r) n)
                     (up-term (cosAbs q) (sinAbs r) n))

sinAddGap-bound q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 k n N≤n =
  ≤-<-trans
    (sinAddGap-abs-le q r n)
    (eps-add-below _ _ k
      (mixed-up-below q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2
        (suc (2 *ℕ k)) n N≤n)
      (mixed-up-below' q r 0≤q 0≤r r≤1 0≤qr qr≤2
        (suc (2 *ℕ k)) n N≤n))

------------------------------------------------------------------------
-- Point-level convergence
--
-- 点层收敛

-- The sine gap sequence.
--
-- 正弦间隙序列。
sinGapSeq : (q r : ℚ) (n : ℕ) → RealI
sinGapSeq q r n =
  point (altSum (sinAbs q) (suc n)) *ℝ point (altSum (cosAbs r) (suc n))
  +ℝ point (altSum (cosAbs q) (suc n)) *ℝ point (altSum (sinAbs r) (suc n))
  -ℝ point (altSum (sinAbs (q + r)) (suc n))

-- The algebraic limit of the sine gap.
--
-- 正弦间隙的代数极限。
sinGapLimit : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
              (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
              (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ) → RealI
sinGapLimit q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 =
  sinqW q 0≤q (unit≤2 q q≤1) *ℝ cosqW r 0≤r (unit≤2 r r≤1)
  +ℝ cosqW q 0≤q (unit≤2 q q≤1) *ℝ sinqW r 0≤r (unit≤2 r r≤1)
  -ℝ sinqW (q + r) 0≤qr qr≤2

-- The gap sequence converges to its algebraic limit.
--
-- 间隙序列收敛到其代数极限。
sinGapT : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
          (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
          (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
        → Tendsto (sinGapSeq q r)
            (sinGapLimit q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2)
sinGapT q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 =
  Tendsto-sub
    (Tendsto-add
      (Tendsto-mul (λ n → point (altSum (sinAbs q) (suc n)))
                   (λ n → point (altSum (cosAbs r) (suc n)))
                   (sinqW q 0≤q (unit≤2 q q≤1))
                   (cosqW r 0≤r (unit≤2 r r≤1))
                   (Tendsto-shift 1 (sinSeqAbs q 0≤q (unit≤2 q q≤1)))
                   (Tendsto-shift 1 (cosPointSeqW r 0≤r (unit≤2 r r≤1))))
      (Tendsto-mul (λ n → point (altSum (cosAbs q) (suc n)))
                   (λ n → point (altSum (sinAbs r) (suc n)))
                   (cosqW q 0≤q (unit≤2 q q≤1))
                   (sinqW r 0≤r (unit≤2 r r≤1))
                   (Tendsto-shift 1 (cosPointSeqW q 0≤q (unit≤2 q q≤1)))
                   (Tendsto-shift 1 (sinSeqAbs r 0≤r (unit≤2 r r≤1)))))
    (Tendsto-shift 1 (sinSeqAbs (q + r) 0≤qr qr≤2))

-- The point of the gap is the gap sequence.
--
-- 间隙的点即间隙序列。
pointSinAddGap : (q r : ℚ) (n : ℕ)
               → point (sinAddGap q r n) ≈ℝ sinGapSeq q r n
pointSinAddGap q r n =
  let
    P1 = altSum (sinAbs q) (suc n) * altSum (cosAbs r) (suc n)
    P2 = altSum (cosAbs q) (suc n) * altSum (sinAbs r) (suc n)
    S = altSum (sinAbs (q + r)) (suc n)
  in
  beginℝ
    point (sinAddGap q r n)
      ≈ℝ⟨ ≈ℝ-sym (point-sub (P1 + P2) S) ⟩
    point (P1 + P2) -ℝ point S
      ≈ℝ⟨ sub-cong (point (P1 + P2)) (point P1 +ℝ point P2)
             (point S) (point S)
             (≈ℝ-sym (point-add P1 P2)) (≈ℝ-refl) ⟩
    (point P1 +ℝ point P2) -ℝ point S
      ≈ℝ⟨ sub-cong (point P1 +ℝ point P2)
             (point (altSum (sinAbs q) (suc n))
                *ℝ point (altSum (cosAbs r) (suc n))
              +ℝ point (altSum (cosAbs q) (suc n))
                *ℝ point (altSum (sinAbs r) (suc n)))
             (point S) (point S)
             (+ℝ-cong
               (≈ℝ-sym (point-mul (altSum (sinAbs q) (suc n))
                                  (altSum (cosAbs r) (suc n))))
               (≈ℝ-sym (point-mul (altSum (cosAbs q) (suc n))
                                  (altSum (sinAbs r) (suc n)))))
             (≈ℝ-refl) ⟩
    (point (altSum (sinAbs q) (suc n))
       *ℝ point (altSum (cosAbs r) (suc n))
     +ℝ point (altSum (cosAbs q) (suc n))
       *ℝ point (altSum (sinAbs r) (suc n)))
      -ℝ point (altSum (sinAbs (q + r)) (suc n))
      ≈ℝ⟨ ≈ℝ-refl ⟩
    sinGapSeq q r n
    ∎ℝ

-- The gap sequence tends to zero.
--
-- 间隙序列趋于零。
sinGapZero : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
             (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
             (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
           → Tendsto (λ n → sinGapSeq q r (suc n)) 0ℝ
sinGapZero q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 =
  Tendsto-seq
    (λ n → pointSinAddGap q r (suc n))
    (point-zero (λ n → sinAddGap q r (suc n))
      (λ k → proj₁ (recipPow2-bound 2ℚ 0≤2ℚ (suc (2 *ℕ k)))
        , λ n N≤n →
            sinAddGap-bound q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 k (suc n)
              (NP.≤-trans N≤n (NP.n≤1+n n))))

------------------------------------------------------------------------
-- Sine addition
--
-- 正弦加法

-- The sine of a sum on the unit window.
--
-- 单位窗口上的和正弦。
sinqW-add : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
            (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
            (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
          → sinqW (q + r) 0≤qr qr≤2
            ≈ℝ sinqW q 0≤q (unit≤2 q q≤1) *ℝ cosqW r 0≤r (unit≤2 r r≤1)
               +ℝ cosqW q 0≤q (unit≤2 q q≤1) *ℝ sinqW r 0≤r (unit≤2 r r≤1)
sinqW-add q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 =
  ≈ℝ-sym (sub-zero-eq
    (sinqW q 0≤q (unit≤2 q q≤1) *ℝ cosqW r 0≤r (unit≤2 r r≤1)
     +ℝ cosqW q 0≤q (unit≤2 q q≤1) *ℝ sinqW r 0≤r (unit≤2 r r≤1))
    (sinqW (q + r) 0≤qr qr≤2)
    (≈ℝ-sym
      (Tendsto-unique (sinGapZero q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2)
        (Tendsto-shift 1 (sinGapT q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2)))))
