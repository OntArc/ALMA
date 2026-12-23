------------------------------------------------------------------------
-- The Pythagorean identity and its upper-row estimates
--
-- 勾股恒等式及其上排估计
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Pythagoras where

open import Data.Nat using (_∸_; suc; s≤s⁻¹; zero; ℕ)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (_,_; proj₁; proj₂; Σ)
open import Data.Rational using (0ℚ; 1ℚ; _*_; _+_; _-_; _<_; _≤_; ℚ; ∣_∣)
open import Data.Rational.Base using (nonNegative; positive)
open import Data.Rational.Properties using
  (*-assoc; *-comm; *-distribʳ-+; *-identityˡ; *-monoʳ-<-pos; *-monoʳ-≤-nonNeg
  ; *-monoˡ-<-pos; *-monoˡ-≤-nonNeg; +-assoc; +-comm; +-mono-<; 0≤p⇒∣p∣≡p
  ; <-respʳ-≡; <-respˡ-≡; <-trans; <⇒≤; ∣p+q∣≤∣p∣+∣q∣; ≤-<-trans; ≤-refl
  ; ≤-reflexive; ≤-trans)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; module ≡-Reasoning; refl; sym; trans)
open ≡-Reasoning

open import Base.RationalRing using (cancel-add)
open import Real using
  (0<embed; 0≤embed; 2*embed; 2ℚ; CauchySeq; embed; embed-+-hom; ε)
open import Real.Archimedean using (ε-archimedean; ε-scale)
open import Real.CauchyAdd using (cauchy→realI-add)
open import Real.CauchyConvergence using (_+s_)
open import Real.CauchyToInterval using (cauchy→realI)
open import Real.Convergence using (Converges)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (1ℝ; _+ℝ_)
open import Real.Interval.Atan.Core using
  (altSum; altSum-bounds; altSum-cong; sign)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Kit using (add-right; add-self; recipPow2-bound)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.Node using (mul-nonNeg)
open import Real.Interval.Reasoning using (_≈⟨_⟩_; _≤∎; _≤⟨_⟩_; begin≤_)
open import Real.Interval.Series.Bounds using (0≤2ℚ; le-self-add)
open import Real.Interval.Trig.CauchyProduct using (mulSeq)
open import Real.Interval.Trig.Coeff using (nsumQ)
open import Real.Interval.Trig.CosProdLimit using
  (cosqW-prod-limit; sinqW-prod-limit)
open import Real.Interval.Trig.Order using (cosPairW; cosW-mod; cosqW)
open import Real.Interval.Trig.RowEstimate using
  (conv-row-le-C; cosRow-ceil; sumSqRow)
open import Real.Interval.Trig.Series using (altSeq)
open import Real.Interval.Trig.SinStepBound using (row-tail-bound; row-tail-eq)
open import Real.Interval.Trig.SinUpWide using (sinAbs-dec-wide; sinAbs≤twoCos)
open import Real.Interval.Trig.SinWide using
  (sinOdd; sinOdd≡sinAbs; sinPairW; sinqW)
open import Real.Interval.Trig.SumShift using (nsumQ-cong)
open import Real.Interval.Trig.SumSquare using
  (altCoef; convRow; convRow-nonNeg; cosRowB; nsumQ-mono-≤; nsumQ-mulˡ
  ; sign-mul-abs; up-abs-le; up-term)
open import Real.Interval.Trig.Term using
  (cosAbs; cosAbs-lt-ε; cosAbs-nonNeg; cosAbs-tail-dec; sinAbs; sinAbs-nonNeg)
open import Real.PointMul using (point≈dyadic)
open import Real.Pushback using (conv-≈)

-- The pointwise estimates at a fixed rational point.
--
-- 固定有理点处的逐点估计。
module At (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) where

  -- The pointwise square of the cosine series.
  --
  -- 余弦序列的逐点平方。
  cosSq : CauchySeq
  cosSq = mulSeq (altSeq (cosAbs q) (λ k → suc (cosW-mod k))
                         (cosPairW q 0≤q q≤2))
                 (altSeq (cosAbs q) (λ k → suc (cosW-mod k))
                         (cosPairW q 0≤q q≤2))

  -- The pointwise square of the sine series.
  --
  -- 正弦序列的逐点平方。
  sinSq : CauchySeq
  sinSq = mulSeq (altSeq (sinOdd q) (λ k → suc (cosW-mod k))
                         (sinPairW q 0≤q q≤2))
                 (altSeq (sinOdd q) (λ k → suc (cosW-mod k))
                         (sinPairW q 0≤q q≤2))

  -- The sum of the two square sequences.
  --
  -- 两个平方序列之和。
  sumSq : CauchySeq
  sumSq = cosSq +s sinSq

  -- The real cosine at the point.
  --
  -- 该点处的实余弦。
  cosW : RealI
  cosW = cosqW q 0≤q q≤2

  -- The real sine at the point.
  --
  -- 该点处的实正弦。
  sinW : RealI
  sinW = sinqW q 0≤q q≤2

  -- The squared real cosine.
  --
  -- 实余弦的平方。
  cosW2 : RealI
  cosW2 = cosqW q 0≤q q≤2 *ℝ cosqW q 0≤q q≤2

  -- The squared real sine.
  --
  -- 实正弦的平方。
  sinW2 : RealI
  sinW2 = sinqW q 0≤q q≤2 *ℝ sinqW q 0≤q q≤2

  ----------------------------------------------------------------------
  -- Reduction
  --
  -- 归约

  -- The squared real cosine reaches its constructed real.
  --
  -- 实余弦的平方抵达其构造实数。
  cos-step : cosW2 ≈ℝ cauchy→realI cosSq
  cos-step = cosqW-prod-limit q 0≤q q≤2 q 0≤q q≤2

  -- The squared real sine reaches its constructed real.
  --
  -- 实正弦的平方抵达其构造实数。
  sin-step : sinW2 ≈ℝ cauchy→realI sinSq
  sin-step = sinqW-prod-limit q 0≤q q≤2 q 0≤q q≤2

  -- The two real squares reach the two constructed reals.
  --
  -- 两个实平方抵达两个构造实数。
  step1 :
      cosW2 +ℝ sinW2
      ≈ℝ (cauchy→realI cosSq +ℝ cauchy→realI sinSq)
  step1 = +ℝ-cong cos-step sin-step

  -- The two constructed reals are the real of the sum sequence.
  --
  -- 两个构造实数是和序列所构造的实数。
  step2 :
      (cauchy→realI cosSq +ℝ cauchy→realI sinSq)
      ≈ℝ cauchy→realI sumSq
  step2 = ≈ℝ-sym (cauchy→realI-add cosSq sinSq)

  -- The squared real cosine plus the squared real sine is the real of the
  -- sum of the two square sequences.
  --
  -- 实余弦的平方加实正弦的平方等于两平方序列之和所构造的实数。
  pyth-reduce : cosW2 +ℝ sinW2 ≈ℝ cauchy→realI sumSq
  pyth-reduce = ≈ℝ-trans step1 step2

-- Shifting a decreasing row by one keeps it decreasing.
--
-- 递减行平移一位后仍递减。
shift-dec-one : (b : ℕ → ℚ) (dec1 : ∀ k → b (suc (suc k)) ≤ b (suc k))
                (t j : ℕ)
              → b (suc t +ℕ suc j) ≤ b (suc t +ℕ j)
shift-dec-one b dec1 t j =
  ≤-trans (≤-reflexive (cong b (NP.+-suc (suc t) j))) (dec1 (t +ℕ j))

-- A shifted alternating tail is bounded by its leading coefficient once
-- the row decreases from the first index.
--
-- 行自首下标起递减时，移位交错尾段被其首项系数界住。
tail-one : (b : ℕ → ℚ) (dec1 : ∀ k → b (suc (suc k)) ≤ b (suc k))
           (0≤b : ∀ k → 0ℚ ≤ b k) (t k : ℕ)
         → ∣ nsumQ (λ j → altCoef b (suc t +ℕ j)) k ∣ ≤ b (suc t)
tail-one b dec1 0≤b t k =
  begin≤
    ∣ nsumQ (λ j → altCoef b (suc t +ℕ j)) k ∣
  ≤⟨ ≤-reflexive (begin
      ∣ nsumQ (λ j → altCoef b (suc t +ℕ j)) k ∣
        ≡⟨ cong (λ z → ∣ z ∣) (row-tail-eq b t k) ⟩
      ∣ sign (suc t) * altSum (λ j → b (suc t +ℕ j)) k ∣
        ≡⟨ sign-mul-abs (suc t) (altSum (λ j → b (suc t +ℕ j)) k) ⟩
      ∣ altSum (λ j → b (suc t +ℕ j)) k ∣
        ≡⟨ 0≤p⇒∣p∣≡p (proj₁ (altSum-bounds (λ j → b (suc t +ℕ j))
             (λ j → shift-dec-one b dec1 t j)
             (λ j → 0≤b (suc t +ℕ j)) k)) ⟩
      altSum (λ j → b (suc t +ℕ j)) k ∎) ⟩
    altSum (λ j → b (suc t +ℕ j)) k
  ≤⟨ proj₂ (altSum-bounds (λ j → b (suc t +ℕ j))
        (λ j → shift-dec-one b dec1 t j)
        (λ j → 0≤b (suc t +ℕ j)) k) ⟩
    b (suc t +ℕ 0)
  ≤⟨ ≤-reflexive (cong b (NP.+-identityʳ (suc t))) ⟩
    b (suc t)
  ≤∎

------------------------------------------------------------------------
-- The absolute value of the upper triangle terms
--
-- 上三角项之绝对值

-- The cosine upper triangle is bounded by the cosine row.
--
-- 余弦上三角被余弦行界住。
cos-up-abs : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
           → ∣ up-term (cosAbs q) (cosAbs q) n ∣
             ≤ cosRowB (cosAbs q) (cosAbs q) n
cos-up-abs q 0≤q q≤2 n =
  up-abs-le (cosAbs q) (cosAbs q) n
    (λ k _ → tail-one (cosAbs q) (cosAbs-tail-dec q 0≤q q≤2)
      (cosAbs-nonNeg q 0≤q) (n ∸ k) (n ∸ (n ∸ k)))
    (cosAbs-nonNeg q 0≤q)

-- The sine upper triangle is bounded by the sine row.
--
-- 正弦上三角被正弦行界住。
sin-up-abs : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
           → ∣ up-term (sinAbs q) (sinAbs q) n ∣
             ≤ cosRowB (sinAbs q) (sinAbs q) n
sin-up-abs q 0≤q q≤2 n =
  up-abs-le (sinAbs q) (sinAbs q) n
    (λ k _ → row-tail-bound (sinAbs q) (sinAbs-dec-wide q 0≤q q≤2)
      (sinAbs-nonNeg q 0≤q) (n ∸ k) (n ∸ (n ∸ k)))
    (sinAbs-nonNeg q 0≤q)

------------------------------------------------------------------------
-- The cosine row as a convolution row
--
-- 余弦行作为卷积行

-- The back-shifted index of the row is the plain index of the shifted
-- range.
--
-- 行的后移下标就是移位区间的朴素下标。
cosRowB-shift : (a : ℕ → ℚ) (n : ℕ)
              → cosRowB a a n ≡ nsumQ (λ i → a i * a (suc n ∸ i)) (suc n)
cosRowB-shift a n =
  nsumQ-cong (λ i → a i * a (suc (n ∸ i)))
             (λ i → a i * a (suc n ∸ i)) (suc n)
    (λ i i<sn → cong (λ z → a i * a z) (sym (NP.∸-suc {n = n} (s≤s⁻¹ i<sn))))

-- The cosine row is dominated by the convolution row one step longer.
--
-- 余弦行被长一步的卷积行界住。
cosRowB-le-conv : (a : ℕ → ℚ) (0≤a : ∀ i → 0ℚ ≤ a i) (n : ℕ)
                → cosRowB a a n ≤ convRow a a (suc n)
cosRowB-le-conv a 0≤a n =
  ≤-trans (≤-reflexive (cosRowB-shift a n))
    (le-self-add {p = nsumQ (λ i → a i * a (suc n ∸ i)) (suc n)}
                 {q = a (suc n) * a (suc n ∸ suc n)}
                 (mul-nonNeg (0≤a (suc n)) (0≤a (suc n ∸ suc n))))

-- Every cosine upper triangle is bounded by twice the gap entry times
-- the row ceiling.
--
-- 余弦上三角被间距项与行和上界之积的两倍界住。
cos-up-ceil : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n h : ℕ)
              (2h≤n : suc h +ℕ suc h ≤ℕ n)
            → ∣ up-term (cosAbs q) (cosAbs q) n ∣
              ≤ cosAbs q (suc h) * (embed 23 + embed 23)
cos-up-ceil q 0≤q q≤2 n h 2h≤n =
  begin≤
    ∣ up-term (cosAbs q) (cosAbs q) n ∣
  ≤⟨ cos-up-abs q 0≤q q≤2 n ⟩
    cosRowB (cosAbs q) (cosAbs q) n
  ≤⟨ cosRowB-le-conv (cosAbs q) (cosAbs-nonNeg q 0≤q) n ⟩
    convRow (cosAbs q) (cosAbs q) (suc n)
  ≤⟨ conv-row-le-C (cosAbs q) (cosAbs-tail-dec q 0≤q q≤2)
       (cosAbs-nonNeg q 0≤q) (suc n) h (embed 23) (0≤embed 23)
       (NP.m≤n⇒m≤1+n 2h≤n) (cosRow-ceil q 0≤q q≤2 (suc n)) ⟩
    cosAbs q (suc h) * (embed 23 + embed 23)
  ≤∎

------------------------------------------------------------------------
-- The sine row sum
--
-- 正弦行和

-- Every sine coefficient is at most twice the matching cosine
-- coefficient, so the sine row inherits twice the cosine ceiling.
--
-- 正弦系数至多为对应余弦系数的两倍，故正弦行继承余弦上界的两倍。
sinRow-ceil : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k : ℕ)
            → nsumQ (sinAbs q) (suc k) ≤ 2ℚ * embed 23
sinRow-ceil q 0≤q q≤2 k =
  begin≤
    nsumQ (sinAbs q) (suc k)
  ≤⟨ nsumQ-mono-≤ (λ i → sinAbs q i) (λ i → 2ℚ * cosAbs q i)
       (suc k) (λ i _ → sinAbs≤twoCos q 0≤q q≤2 i) ⟩
    nsumQ (λ i → 2ℚ * cosAbs q i) (suc k)
  ≤⟨ ≤-reflexive (nsumQ-mulˡ 2ℚ (cosAbs q) (suc k)) ⟩
    2ℚ * nsumQ (cosAbs q) (suc k)
  ≤⟨ *-monoˡ-≤-nonNeg 2ℚ {{nonNegative 0≤2ℚ}} (cosRow-ceil q 0≤q q≤2 k) ⟩
    2ℚ * embed 23
  ≤∎

------------------------------------------------------------------------
-- The shifted sine row
--
-- 移位正弦行

-- The shifted sine row is bounded by the gap entry times the doubled
-- row ceiling.
--
-- 移位正弦行由间距项与加倍行和上界之积界住。
sinRowB-ceil : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n h : ℕ)
               (2h≤n : suc h +ℕ suc h ≤ℕ n)
             → cosRowB (sinAbs q) (sinAbs q) n
               ≤ sinAbs q (suc h) * (2ℚ * embed 23 + 2ℚ * embed 23)
sinRowB-ceil q 0≤q q≤2 n h 2h≤n =
  begin≤
    cosRowB (sinAbs q) (sinAbs q) n
  ≤⟨ cosRowB-le-conv (sinAbs q) (sinAbs-nonNeg q 0≤q) n ⟩
    convRow (sinAbs q) (sinAbs q) (suc n)
  ≤⟨ conv-row-le-C (sinAbs q) (λ j → sinAbs-dec-wide q 0≤q q≤2 (suc j))
       (sinAbs-nonNeg q 0≤q) (suc n) h (2ℚ * embed 23)
       (mul-nonNeg 0≤2ℚ (0≤embed 23)) (NP.m≤n⇒m≤1+n 2h≤n)
       (sinRow-ceil q 0≤q q≤2 (suc n)) ⟩
    sinAbs q (suc h) * (2ℚ * embed 23 + 2ℚ * embed 23)
  ≤∎

-- The sine upper triangle is bounded by the gap entry times the doubled
-- row ceiling.
--
-- 正弦上三角被间距项与加倍行和上界之积界住。
sin-up-ceil : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n h : ℕ)
              (2h≤n : suc h +ℕ suc h ≤ℕ n)
            → ∣ up-term (sinAbs q) (sinAbs q) n ∣
              ≤ sinAbs q (suc h) * (2ℚ * embed 23 + 2ℚ * embed 23)
sin-up-ceil q 0≤q q≤2 n h 2h≤n =
  begin≤
    ∣ up-term (sinAbs q) (sinAbs q) n ∣
  ≤⟨ sin-up-abs q 0≤q q≤2 n ⟩
    cosRowB (sinAbs q) (sinAbs q) n
  ≤⟨ sinRowB-ceil q 0≤q q≤2 n h 2h≤n ⟩
    sinAbs q (suc h) * (2ℚ * embed 23 + 2ℚ * embed 23)
  ≤∎

-- Twice twenty-three is forty-six, in embedded rationals.
--
-- 两个二十三之和为四十六，在嵌入有理数中。
cos-const : embed 23 + embed 23 ≡ embed 46
cos-const = sym (embed-+-hom 23 23)

-- The sine ceiling constant is ninety-two.
--
-- 正弦上界常数为九十二。
sin-const : 2ℚ * embed 23 + 2ℚ * embed 23 ≡ embed 92
sin-const =
  begin
    2ℚ * embed 23 + 2ℚ * embed 23
  ≡⟨ cong (λ z → z + 2ℚ * embed 23) (2*embed 23) ⟩
    embed 46 + 2ℚ * embed 23
  ≡⟨ cong (embed 46 +_) (2*embed 23) ⟩
    embed 46 + embed 46
  ≡⟨ sym (embed-+-hom 46 46) ⟩
    embed 92
  ∎

------------------------------------------------------------------------
-- The ceilings in a single constant
--
-- 单个常数形式的上界

-- The cosine upper triangle term is bounded by the cosine coefficient
-- times forty-six.
--
-- 余弦上三角项受余弦系数乘四十六所界。
cos-up-ceil46 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n h : ℕ)
                (2h≤n : suc h +ℕ suc h ≤ℕ n)
              → ∣ up-term (cosAbs q) (cosAbs q) n ∣
                ≤ cosAbs q (suc h) * embed 46
cos-up-ceil46 q 0≤q q≤2 n h 2h≤n =
  begin≤
    ∣ up-term (cosAbs q) (cosAbs q) n ∣
  ≤⟨ cos-up-ceil q 0≤q q≤2 n h 2h≤n ⟩
    cosAbs q (suc h) * (embed 23 + embed 23)
  ≈⟨ cong (cosAbs q (suc h) *_) cos-const ⟩
    cosAbs q (suc h) * embed 46
  ≤∎

-- The sine upper triangle term is bounded by the sine coefficient times
-- ninety-two.
--
-- 正弦上三角项受正弦系数乘九十二所界。
sin-up-ceil92 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n h : ℕ)
                (2h≤n : suc h +ℕ suc h ≤ℕ n)
              → ∣ up-term (sinAbs q) (sinAbs q) n ∣
                ≤ sinAbs q (suc h) * embed 92
sin-up-ceil92 q 0≤q q≤2 n h 2h≤n =
  begin≤
    ∣ up-term (sinAbs q) (sinAbs q) n ∣
  ≤⟨ sin-up-ceil q 0≤q q≤2 n h 2h≤n ⟩
    sinAbs q (suc h) * (2ℚ * embed 23 + 2ℚ * embed 23)
  ≈⟨ cong (sinAbs q (suc h) *_) sin-const ⟩
    sinAbs q (suc h) * embed 92
  ≤∎

------------------------------------------------------------------------
-- Precision selection
--
-- 精度选取

-- The halved row modulus taken from the geometric decay bound.
--
-- 由几何衰减界取出的半行模数。
row-mod : ℕ → ℕ
row-mod k = proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k)

-- The precision selected by the Archimedean scale.
--
-- 由阿基米德缩放选出的精度。
ε-witness : (N k : ℕ) → ℕ
ε-witness N k = proj₁ (ε-scale N k)

-- The scale factor dominates the selected precision.
--
-- 缩放因子压过所选精度。
ε-bound : (N k : ℕ) → embed (suc N) * ε (ε-witness N k) < ε k
ε-bound N k = proj₂ (ε-scale N k)

------------------------------------------------------------------------
-- The cosine side
--
-- 余弦侧

-- The cosine coefficient times forty-six is below the target precision
-- once the row modulus is doubled.
--
-- 行模数加倍后，余弦系数乘四十六落在目标精度之下。
cos-key : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k j : ℕ)
        → embed 46 * ε k < ε j
        → cosAbs q (suc (row-mod k)) * embed 46 < ε j
cos-key q 0≤q q≤2 k j klt =
  <-trans
    (*-monoˡ-<-pos (embed 46) {{positive (0<embed 45)}}
      (cosAbs-lt-ε q 0≤q q≤2 k (row-mod k) NP.≤-refl))
    (<-respˡ-≡ (*-comm (embed 46) (ε k)) klt)

-- Once the row modulus is doubled the cosine upper term falls below the
-- target precision.
--
-- 行模数加倍后，余弦上三角项落在目标精度之下。
cos-mod : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j k : ℕ)
        → embed 46 * ε k < ε j
        → Σ ℕ (λ N → ∀ n → N ≤ℕ n
            → ∣ up-term (cosAbs q) (cosAbs q) n ∣ < ε j)
cos-mod q 0≤q q≤2 j k klt =
  suc (row-mod k) +ℕ suc (row-mod k) , λ n N≤n →
    ≤-<-trans
      (cos-up-ceil46 q 0≤q q≤2 n (row-mod k) N≤n)
      (cos-key q 0≤q q≤2 k j klt)

-- The cosine upper term has an explicit precision modulus.
--
-- 余弦上三角项具有显式精度模数。
cos-up-ε : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j : ℕ)
         → Σ ℕ (λ N → ∀ n → N ≤ℕ n
             → ∣ up-term (cosAbs q) (cosAbs q) n ∣ < ε j)
cos-up-ε q 0≤q q≤2 j =
  cos-mod q 0≤q q≤2 j (ε-witness 45 j) (ε-bound 45 j)

------------------------------------------------------------------------
-- The sine side
--
-- 正弦侧

-- Twice the halved precision multiplied by ninety-two is ninety-two times
-- the precision.
--
-- 半精度的两倍乘九十二等于精度乘九十二。
sin-eps-shuffle : (k : ℕ) → 2ℚ * (ε k * embed 92) ≡ embed 184 * ε k
sin-eps-shuffle k =
  begin
    2ℚ * (ε k * embed 92)
  ≡⟨ sym (*-assoc 2ℚ (ε k) (embed 92)) ⟩
    (2ℚ * ε k) * embed 92
  ≡⟨ cong (_* embed 92) (*-comm 2ℚ (ε k)) ⟩
    (ε k * 2ℚ) * embed 92
  ≡⟨ *-assoc (ε k) 2ℚ (embed 92) ⟩
    ε k * (2ℚ * embed 92)
  ≡⟨ cong (ε k *_) (2*embed 92) ⟩
    ε k * embed 184
  ≡⟨ *-comm (ε k) (embed 184) ⟩
    embed 184 * ε k
  ∎

-- The sine coefficient times ninety-two is at most twice the cosine
-- coefficient times ninety-two.
--
-- 正弦系数乘九十二至多为余弦系数乘九十二的两倍。
sin-mid : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (h : ℕ)
        → sinAbs q (suc h) * embed 92 ≤ 2ℚ * (cosAbs q (suc h) * embed 92)
sin-mid q 0≤q q≤2 h =
  begin≤
    sinAbs q (suc h) * embed 92
  ≤⟨ *-monoʳ-≤-nonNeg (embed 92) {{nonNegative (0≤embed 92)}}
       (sinAbs≤twoCos q 0≤q q≤2 (suc h)) ⟩
    (2ℚ * cosAbs q (suc h)) * embed 92
  ≈⟨ *-assoc 2ℚ (cosAbs q (suc h)) (embed 92) ⟩
    2ℚ * (cosAbs q (suc h) * embed 92)
  ≤∎

-- Twice the cosine coefficient times ninety-two is below the target
-- precision.
--
-- 余弦系数的两倍乘九十二落在目标精度之下。
sin-last : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (h k j : ℕ)
         → cosAbs q (suc h) < ε k
         → embed 184 * ε k < ε j
         → 2ℚ * (cosAbs q (suc h) * embed 92) < ε j
sin-last q 0≤q q≤2 h k j Alt klt =
  <-trans
    (<-respʳ-≡ (sin-eps-shuffle k)
      (*-monoʳ-<-pos 2ℚ {{positive (0<embed 1)}}
        (*-monoˡ-<-pos (embed 92) {{positive (0<embed 91)}} Alt)))
    klt

-- The sine coefficient times ninety-two is below the target precision.
--
-- 正弦系数乘九十二落在目标精度之下。
sin-end : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (h k j : ℕ)
        → cosAbs q (suc h) < ε k
        → embed 184 * ε k < ε j
        → sinAbs q (suc h) * embed 92 < ε j
sin-end q 0≤q q≤2 h k j Alt klt =
  ≤-<-trans (sin-mid q 0≤q q≤2 h) (sin-last q 0≤q q≤2 h k j Alt klt)

-- The sine coefficient times ninety-two is below the target precision once
-- the row modulus is doubled.
--
-- 行模数加倍后，正弦系数乘九十二落在目标精度之下。
sin-key : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k j : ℕ)
        → embed 184 * ε k < ε j
        → sinAbs q (suc (row-mod k)) * embed 92 < ε j
sin-key q 0≤q q≤2 k j klt =
  <-respˡ-≡ (cong (sinAbs q (suc (row-mod k)) *_) sin-const)
    (sin-end q 0≤q q≤2 (row-mod k) k j
      (cosAbs-lt-ε q 0≤q q≤2 k (row-mod k) NP.≤-refl) klt)

-- Once the row modulus is doubled the sine upper term falls below the
-- target precision.
--
-- 行模数加倍后，正弦上三角项落在目标精度之下。
sin-mod : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j k : ℕ)
        → embed 184 * ε k < ε j
        → Σ ℕ (λ N → ∀ n → N ≤ℕ n
            → ∣ up-term (sinAbs q) (sinAbs q) n ∣ < ε j)
sin-mod q 0≤q q≤2 j k klt =
  suc (row-mod k) +ℕ suc (row-mod k) , λ n N≤n →
    ≤-<-trans
      (sin-up-ceil92 q 0≤q q≤2 n (row-mod k) N≤n)
      (sin-key q 0≤q q≤2 k j klt)

-- The sine upper term has an explicit precision modulus.
--
-- 正弦上三角项具有显式精度模数。
sin-up-ε : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j : ℕ)
         → Σ ℕ (λ N → ∀ n → N ≤ℕ n
             → ∣ up-term (sinAbs q) (sinAbs q) n ∣ < ε j)
sin-up-ε q 0≤q q≤2 j =
  sin-mod q 0≤q q≤2 j (ε-witness 183 j) (ε-bound 183 j)

-- Two plus one is three, in embedded rationals.
--
-- 二加一为三，在嵌入有理数中。
two-one-three : 2ℚ + 1ℚ ≡ embed 3
two-one-three =
  sym (embed-+-hom 2 1)

-- Two tolerances plus one more form three tolerances.
--
-- 两个容差再加一个是三个容差。
three-eps-fold : (k : ℕ) → (ε k + ε k) + ε k ≡ embed 3 * ε k
three-eps-fold k =
  begin
    (ε k + ε k) + ε k
  ≡⟨ cong (_+ ε k) (add-self (ε k)) ⟩
    2ℚ * ε k + ε k
  ≡⟨ cong (2ℚ * ε k +_) (sym (*-identityˡ (ε k))) ⟩
    2ℚ * ε k + 1ℚ * ε k
  ≡⟨ sym (*-distribʳ-+ (ε k) 2ℚ 1ℚ) ⟩
    (2ℚ + 1ℚ) * ε k
  ≡⟨ cong (_* ε k) two-one-three ⟩
    embed 3 * ε k
  ∎

-- Three tolerances below a tolerance that is itself below the target are
-- below the target.
--
-- 三个容差低于一个容差、该容差又低于目标，则三个容差低于目标。
eps-below : (k k0 : ℕ) (e : ℚ) → embed 3 * ε k < ε k0 → ε k0 < e
          → embed 3 * ε k < e
eps-below k k0 e p q = <-trans p q

------------------------------------------------------------------------
-- Reassociation of the assembled error
--
-- 组装误差的重排

-- The unit at the front can be carried past three summands.
--
-- 前端的单位可以搬到三个加数之后。
add-reassoc : (t1 t2 t3 : ℚ)
            → ((1ℚ + t1) + t2) + t3 ≡ 1ℚ + ((t1 + t2) + t3)
add-reassoc t1 t2 t3 =
  begin
    ((1ℚ + t1) + t2) + t3
  ≡⟨ +-assoc (1ℚ + t1) t2 t3 ⟩
    (1ℚ + t1) + (t2 + t3)
  ≡⟨ +-assoc 1ℚ t1 (t2 + t3) ⟩
    1ℚ + (t1 + (t2 + t3))
  ≡⟨ cong (1ℚ +_) (sym (+-assoc t1 t2 t3)) ⟩
    1ℚ + ((t1 + t2) + t3)
  ∎

-- Subtracting the unit leaves the three summands alone.
--
-- 减去单位后只剩下三个加数。
lin-reassoc : (t1 t2 t3 : ℚ)
            → (((1ℚ + t1) + t2) + t3) - 1ℚ ≡ (t1 + t2) + t3
lin-reassoc t1 t2 t3 =
  begin
    (((1ℚ + t1) + t2) + t3) - 1ℚ
  ≡⟨ cong (_- 1ℚ) (add-reassoc t1 t2 t3) ⟩
    (1ℚ + ((t1 + t2) + t3)) - 1ℚ
  ≡⟨ cong (λ z → z - 1ℚ) (+-comm 1ℚ ((t1 + t2) + t3)) ⟩
    (((t1 + t2) + t3) + 1ℚ) - 1ℚ
  ≡⟨ cancel-add ((t1 + t2) + t3) 1ℚ ⟩
    (t1 + t2) + t3
  ∎

------------------------------------------------------------------------
-- The identity at one point
--
-- 某点处的恒等式

module SumSqAt (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) where

  -- The selected precision for the row bound.
  --
  -- 行界所用的精度选取。
  conv-witness : ℕ → ℕ
  conv-witness k = ε-witness 45 k

  -- The halved row modulus at the selected precision.
  --
  -- 所选精度处的半行模数。
  conv-row-mod : ℕ → ℕ
  conv-row-mod k = row-mod (conv-witness k)

  -- The cosine row is bounded by the coefficient times forty-six.
  --
  -- 余弦行受余弦系数乘四十六所界。
  conv-abs-ceil : (n h : ℕ) (2h≤n : suc h +ℕ suc h ≤ℕ n)
                → ∣ convRow (cosAbs q) (cosAbs q) (suc n) ∣
                  ≤ cosAbs q (suc h) * embed 46
  conv-abs-ceil n h 2h≤n =
    begin≤
      ∣ convRow (cosAbs q) (cosAbs q) (suc n) ∣
    ≤⟨ ≤-reflexive (0≤p⇒∣p∣≡p
          (convRow-nonNeg (cosAbs q) (cosAbs q)
            (cosAbs-nonNeg q 0≤q) (cosAbs-nonNeg q 0≤q) (suc n))) ⟩
      convRow (cosAbs q) (cosAbs q) (suc n)
    ≤⟨ conv-row-le-C (cosAbs q) (cosAbs-tail-dec q 0≤q q≤2)
          (cosAbs-nonNeg q 0≤q) (suc n) h (embed 23) (0≤embed 23)
          (NP.m≤n⇒m≤1+n 2h≤n) (cosRow-ceil q 0≤q q≤2 (suc n)) ⟩
      cosAbs q (suc h) * (embed 23 + embed 23)
    ≈⟨ cong (cosAbs q (suc h) *_) cos-const ⟩
      cosAbs q (suc h) * embed 46
    ≤∎

  -- The cosine row has an explicit precision modulus.
  --
  -- 余弦行具有显式精度模数。
  conv-eps : (k : ℕ)
           → Σ ℕ (λ N → ∀ n → N ≤ℕ n
               → ∣ convRow (cosAbs q) (cosAbs q) (suc n) ∣ < ε k)
  conv-eps k =
    suc (conv-row-mod k) +ℕ suc (conv-row-mod k) ,
    λ n N≤n →
      ≤-<-trans
        (conv-abs-ceil n (conv-row-mod k) N≤n)
        (cos-key q 0≤q q≤2 (conv-witness k) k (ε-bound 45 k))

  -- The two sine partial sums agree.
  --
  -- 两个正弦部分和一致。
  sin-sum-eq : (n : ℕ) → altSum (sinOdd q) n ≡ altSum (sinAbs q) n
  sin-sum-eq n = altSum-cong (sinOdd q) (sinAbs q) (sinOdd≡sinAbs q) n

  -- The square sum sequence is the squared partial sums of the two rows.
  --
  -- 平方和序列即两行部分和的平方。
  sumSq-eq : (n : ℕ)
           → CauchySeq.f (At.sumSq q 0≤q q≤2) n
             ≡ altSum (cosAbs q) n * altSum (cosAbs q) n
               + altSum (sinOdd q) n * altSum (sinOdd q) n
  sumSq-eq n = refl

  -- The sine row can be read through the absolute coefficients.
  --
  -- 正弦行可以换成绝对值系数来读。
  row-eq : (n : ℕ)
         → CauchySeq.f (At.sumSq q 0≤q q≤2) n
           ≡ altSum (cosAbs q) n * altSum (cosAbs q) n
             + altSum (sinAbs q) n * altSum (sinAbs q) n
  row-eq n =
    trans (sumSq-eq n)
      (cong (altSum (cosAbs q) n * altSum (cosAbs q) n +_)
        (cong₂ _*_ (sin-sum-eq n) (sin-sum-eq n)))

  -- The error of the square sum is the signed row tail and two triangles.
  --
  -- 平方和的误差是带号行尾与两个三角。
  err-eq : (m : ℕ)
         → CauchySeq.f (At.sumSq q 0≤q q≤2) (suc m) - 1ℚ
           ≡ (sign m * convRow (cosAbs q) (cosAbs q) (suc m)
              + up-term (cosAbs q) (cosAbs q) m)
             + up-term (sinAbs q) (sinAbs q) m
  err-eq m =
    begin
      CauchySeq.f (At.sumSq q 0≤q q≤2) (suc m) - 1ℚ
    ≡⟨ cong (_- 1ℚ) (row-eq (suc m)) ⟩
      (altSum (cosAbs q) (suc m) * altSum (cosAbs q) (suc m)
       + altSum (sinAbs q) (suc m) * altSum (sinAbs q) (suc m)) - 1ℚ
    ≡⟨ cong (_- 1ℚ) (sumSqRow q m) ⟩
      (((1ℚ + sign m * convRow (cosAbs q) (cosAbs q) (suc m))
         + up-term (cosAbs q) (cosAbs q) m)
        + up-term (sinAbs q) (sinAbs q) m) - 1ℚ
    ≡⟨ lin-reassoc (sign m * convRow (cosAbs q) (cosAbs q) (suc m))
                   (up-term (cosAbs q) (cosAbs q) m)
                   (up-term (sinAbs q) (sinAbs q) m) ⟩
      (sign m * convRow (cosAbs q) (cosAbs q) (suc m)
       + up-term (cosAbs q) (cosAbs q) m)
      + up-term (sinAbs q) (sinAbs q) m
    ∎

  -- Three small summands keep the error below three tolerances.
  --
  -- 三个小加数把误差压在三个容差之下。
  err-3ε : (m k : ℕ)
         → ∣ convRow (cosAbs q) (cosAbs q) (suc m) ∣ < ε k
         → ∣ up-term (cosAbs q) (cosAbs q) m ∣ < ε k
         → ∣ up-term (sinAbs q) (sinAbs q) m ∣ < ε k
         → ∣ CauchySeq.f (At.sumSq q 0≤q q≤2) (suc m) - 1ℚ ∣
           < embed 3 * ε k
  err-3ε m k cb ub vb =
    let t1 = sign m * convRow (cosAbs q) (cosAbs q) (suc m)
        t2 = up-term (cosAbs q) (cosAbs q) m
        t3 = up-term (sinAbs q) (sinAbs q) m
        t1< : ∣ t1 ∣ < ε k
        t1< = <-respˡ-≡ (sym (sign-mul-abs m
                 (convRow (cosAbs q) (cosAbs q) (suc m)))) cb
        p1 : ∣ t1 ∣ + ∣ t2 ∣ < ε k + ε k
        p1 = +-mono-< t1< ub
        p2 : (∣ t1 ∣ + ∣ t2 ∣) + ∣ t3 ∣ < (ε k + ε k) + ε k
        p2 = +-mono-< p1 vb
        p3 : (∣ t1 ∣ + ∣ t2 ∣) + ∣ t3 ∣ < embed 3 * ε k
        p3 = <-respʳ-≡ (three-eps-fold k) p2
        sum≤ : ∣ t1 + t2 + t3 ∣ ≤ (∣ t1 ∣ + ∣ t2 ∣) + ∣ t3 ∣
        sum≤ = add-right {a = t1 + t2} {b = t3} {k = ∣ t1 ∣ + ∣ t2 ∣} {l = ∣ t3 ∣} (∣p+q∣≤∣p∣+∣q∣ t1 t2) ≤-refl
    in <-respˡ-≡ (sym (cong ∣_∣ (err-eq m))) (≤-<-trans sum≤ p3)

  -- The square sum sequence converges to one.
  --
  -- 平方和序列收敛到一。
  sumSq-converges : Converges (CauchySeq.f (At.sumSq q 0≤q q≤2)) 1ℚ
  sumSq-converges e 0<e =
    let k0 , εk0<e = ε-archimedean e 0<e
        k , 3ε<εk0 = ε-scale 2 k0
        N1 , b1 = conv-eps k
        N2 , b2 = cos-up-ε q 0≤q q≤2 k
        N3 , b3 = sin-up-ε q 0≤q q≤2 k
    in suc (N1 +ℕ N2 +ℕ N3) ,
       λ { zero ()
         ; (suc m) → λ Nm →
             <-trans (err-3ε m k
                        (b1 m (NP.≤-trans
                          (NP.≤-trans (NP.m≤m+n N1 N2)
                                      (NP.m≤m+n (N1 +ℕ N2) N3))
                          (s≤s⁻¹ Nm)))
                        (b2 m (NP.≤-trans
                          (NP.≤-trans (NP.m≤n+m N2 N1)
                                      (NP.m≤m+n (N1 +ℕ N2) N3))
                          (s≤s⁻¹ Nm)))
                        (b3 m (NP.≤-trans (NP.m≤n+m N3 (N1 +ℕ N2)) (s≤s⁻¹ Nm))))
               (eps-below k k0 e 3ε<εk0 εk0<e) }

  ----------------------------------------------------------------------
  -- The Pythagorean identity
  --
  -- 勾股恒等式

  -- The constructed square sum is one.
  --
  -- 所构造的平方和等于一。
  sumSq≈1 : cauchy→realI (At.sumSq q 0≤q q≤2) ≈ℝ 1ℝ
  sumSq≈1 =
    ≈ℝ-trans (conv-≈ (At.sumSq q 0≤q q≤2) 1ℚ sumSq-converges)
      (point≈dyadic 1ℚ)

  -- The squared real cosine plus the squared real sine is one.
  --
  -- 实余弦的平方加实正弦的平方等于一。
  pyth : At.cosW2 q 0≤q q≤2 +ℝ At.sinW2 q 0≤q q≤2 ≈ℝ 1ℝ
  pyth = ≈ℝ-trans (At.pyth-reduce q 0≤q q≤2) sumSq≈1
