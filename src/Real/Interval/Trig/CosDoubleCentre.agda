------------------------------------------------------------------------
-- The double angle of the wide cosine in centre form
--
-- 宽域余弦倍角的中心形
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosDoubleCentre where

open import Data.Nat using (ℕ; suc; _⊔_) renaming (_≤_ to _≤ℕ_; _*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _*_; _+_; _-_; _≤_; _<_; ∣_∣)
open import Data.Rational.Base using (_÷_; nonNegative)
open import Data.Rational.Properties using
  (0≤∣p∣; ≤-refl; ≤-trans; ≤-reflexive; ≤-<-trans; <⇒≤; +-mono-≤; +-identityˡ
  ; +-identityʳ; +-comm; +-assoc; *-comm; *-identityˡ; *-monoˡ-≤-nonNeg
  ; *-monoʳ-≤-nonNeg; ∣p+q∣≤∣p∣+∣q∣; <-respˡ-≡)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong)

open import Base.RationalRing using (0≤1; telescope)
open import Real using (ε; 0<ε; half; 2ℚ; embed; 0<embed; embed-mono-≤)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (_-ℝ_)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-trans)
open import Real.Interval.Kit using
  (abs-swap; tri-diff; sq-gap; le-plus; 0≤recipPow2; 0≤half; pick
  ; recipPow2-bound; *-mono-≤-nonNeg)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Core using (term1)
open import Real.Interval.Mul.Limit using
  (centre-product-gap; eps-add-below; sum3-below; div6-below; prod-shift)
open import Real.Interval.Node using (centre-sub; mul-nonNeg; 0≤width-n)
open import Real.Interval.Reasoning using
  (begin≤_; _≤⟨_⟩_; _≤∎; _≤⟨_⟩≤⟨_⟩<[_])
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.Trig.CentreAlign using (cosW-align; sinW-align)
open import Real.Interval.Trig.CosAdd using (prod-gap-below; prod-gap-below-q2)
open import Real.Interval.Trig.ConvTail using (a2)
open import Real.Archimedean using (ε-≤-1; ε-scale)
open import Real.Interval.Trig.CosAddGap using (diff-diff-le)
open import Real.Interval.Trig.CosDiaClose using (abs-double; cosqW-eq)
open import Real.Interval.Trig.CosDiagPoint using (centre-cosqW; cosqW-idx)
open import Real.Interval.Trig.CosWideAddWide using (cosqW-add-wide)
open import Real.Interval.Trig.Order using
  (cosqW; cosW-mod; cosPairW; width-lim-n)
open import Real.Interval.Trig.Series using (altSeq)
open import Real.Interval.Trig.SinPoint using (centre-sinqW; sinqW-idx)
open import Real.Interval.Trig.SinWide using
  (sinqW; sinOdd; sinPairW; sinOdd≡sinAbs)
open import Real.Interval.Trig.Term using (cosAbs; sinAbs)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.Interval.Trig.WideUpper using
  (cosAbs-abs≤one-q2; sinOdd-abs≤two-q2)
open import Real.IntervalEquiv using (bound-w; centre; width; recipPow2)

------------------------------------------------------------------------
-- The difference form at a unit-window point
--
-- 单位窗口内点处的差式

-- The product difference at a point equals the cosine of the double
-- point, read off the wide addition identity at equal arguments.
--
-- 点处的乘积差等于二倍点处的余弦，由宽域加法恒等式在两自变量相等处读出。
cosqW-double-diff :
  (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤2q : 0ℚ ≤ q + q) (2q≤2 : q + q ≤ 2ℚ)
  → cosqW q 0≤q (unit≤2 q q≤1) *ℝ cosqW q 0≤q (unit≤2 q q≤1)
    -ℝ sinqW q 0≤q (unit≤2 q q≤1) *ℝ sinqW q 0≤q (unit≤2 q q≤1)
  ≈ℝ cosqW (q + q) 0≤2q 2q≤2
cosqW-double-diff q 0≤q q≤1 0≤2q 2q≤2 =
  cosqW-add-wide q q 0≤q (unit≤2 q q≤1) 0≤q (unit≤2 q q≤1) 0≤2q 2q≤2

------------------------------------------------------------------------
-- The difference form at an absolute value
--
-- 绝对值处的差式

-- The doubled absolute value is non negative.
--
-- 加倍的绝对值非负。
0≤double-abs : (q : ℚ) → 0ℚ ≤ ∣ q ∣ + ∣ q ∣
0≤double-abs q =
  ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
    (+-mono-≤ (0≤∣p∣ q) (0≤∣p∣ q))

-- The difference form holds at the absolute value, with the doubled
-- argument written as the absolute value of the doubled point.
--
-- 差式在绝对值处成立，其自变量写作二倍点的绝对值。
cosqW-double-abs :
  (q : ℚ) (q≤1 : ∣ q ∣ ≤ 1ℚ) (d≤2 : ∣ q + q ∣ ≤ 2ℚ)
  → cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)
      *ℝ cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)
    -ℝ sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)
      *ℝ sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)
  ≈ℝ cosqW (∣ q + q ∣) (0≤∣p∣ (q + q)) d≤2
cosqW-double-abs q q≤1 d≤2 =
  let a = ∣ q ∣
      d≡ : ∣ q + q ∣ ≡ a + a
      d≡ = abs-double q
      2a≤2 : a + a ≤ 2ℚ
      2a≤2 = ≤-trans (≤-reflexive (sym d≡)) d≤2
  in ≈ℝ-trans
       (cosqW-double-diff a (0≤∣p∣ q) q≤1 (0≤double-abs q) 2a≤2)
       (cosqW-eq (a + a) (∣ q + q ∣)
         (0≤double-abs q) 2a≤2
         (0≤∣p∣ (q + q)) d≤2
         (sym d≡))

------------------------------------------------------------------------
-- The difference of squares against the centre of the product
--
-- 平方差对照乘积的中心

-- The squared difference of the centres bounds the centre of the squared
-- difference by the two product gaps.
--
-- 中心之平方差以两个乘积间隙控制平方差的中心。
prodSq-le : (a : ℚ) (0≤a : 0ℚ ≤ a) (a≤2 : a ≤ 2ℚ) (n : ℕ)
  → ∣ centre (cosqW a 0≤a a≤2 *ℝ cosqW a 0≤a a≤2
          -ℝ sinqW a 0≤a a≤2 *ℝ sinqW a 0≤a a≤2) n
      - (centre (cosqW a 0≤a a≤2) n * centre (cosqW a 0≤a a≤2) n
         - centre (sinqW a 0≤a a≤2) n * centre (sinqW a 0≤a a≤2) n) ∣
    ≤ ∣ centre (cosqW a 0≤a a≤2 *ℝ cosqW a 0≤a a≤2) n
          - centre (cosqW a 0≤a a≤2) n * centre (cosqW a 0≤a a≤2) n ∣
      + ∣ centre (sinqW a 0≤a a≤2 *ℝ sinqW a 0≤a a≤2) n
          - centre (sinqW a 0≤a a≤2) n * centre (sinqW a 0≤a a≤2) n ∣
prodSq-le a 0≤a a≤2 n =
  ≤-trans
    (≤-reflexive
      (cong (λ z → ∣ z
        - (centre (cosqW a 0≤a a≤2) n * centre (cosqW a 0≤a a≤2) n
           - centre (sinqW a 0≤a a≤2) n * centre (sinqW a 0≤a a≤2) n) ∣)
        (centre-sub (cosqW a 0≤a a≤2 *ℝ cosqW a 0≤a a≤2)
          (sinqW a 0≤a a≤2 *ℝ sinqW a 0≤a a≤2) n)))
    (diff-diff-le
      (centre (cosqW a 0≤a a≤2 *ℝ cosqW a 0≤a a≤2) n)
      (centre (sinqW a 0≤a a≤2 *ℝ sinqW a 0≤a a≤2) n)
      (centre (cosqW a 0≤a a≤2) n * centre (cosqW a 0≤a a≤2) n)
      (centre (sinqW a 0≤a a≤2) n * centre (sinqW a 0≤a a≤2) n))

-- The centre of the squared difference is the squared difference of the
-- centres, up to two product gaps.
--
-- 平方差的中心与中心之平方差相差两个乘积间隙。
prodSq-gap : (a : ℚ) (0≤a : 0ℚ ≤ a) (a≤2 : a ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → (n : ℕ) → N ≤ℕ n
      → ∣ centre (cosqW a 0≤a a≤2 *ℝ cosqW a 0≤a a≤2
              -ℝ sinqW a 0≤a a≤2 *ℝ sinqW a 0≤a a≤2) n
          - (centre (cosqW a 0≤a a≤2) n * centre (cosqW a 0≤a a≤2) n
             - centre (sinqW a 0≤a a≤2) n * centre (sinqW a 0≤a a≤2) n) ∣
        < ε k)
prodSq-gap a 0≤a a≤2 k =
  let
    j = suc (2 *ℕ k)
    NC = proj₁ (centre-product-gap (cosqW a 0≤a a≤2) (cosqW a 0≤a a≤2) j)
    hC = proj₂ (centre-product-gap (cosqW a 0≤a a≤2) (cosqW a 0≤a a≤2) j)
    NS = proj₁ (centre-product-gap (sinqW a 0≤a a≤2) (sinqW a 0≤a a≤2) j)
    hS = proj₂ (centre-product-gap (sinqW a 0≤a a≤2) (sinqW a 0≤a a≤2) j)
  in NC ⊔ NS , λ n N≤n →
       ≤-<-trans
         (prodSq-le a 0≤a a≤2 n)
         (eps-add-below _ _ k
           (hC n (NP.≤-trans (NP.m≤m⊔n NC NS) N≤n))
           (hS n (NP.≤-trans (NP.m≤n⊔m NC NS) N≤n)))

------------------------------------------------------------------------
-- The double angle in centre form
--
-- 倍角的中心形

-- The centre of the doubled wide cosine is the squared difference of the
-- centres at the argument, up to a tolerance.
--
-- 二倍自变量的宽域余弦中心，等于该自变量处中心之平方差，误差在容差之内。
cosqW-double-centred :
  (q : ℚ) (q≤1 : ∣ q ∣ ≤ 1ℚ) (d≤2 : ∣ q + q ∣ ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → (n : ℕ) → N ≤ℕ n
      → ∣ centre (cosqW (∣ q + q ∣) (0≤∣p∣ (q + q)) d≤2) n
          - (centre (cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n
               * centre (cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n
             - centre (sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n
               * centre (sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n) ∣
        < ε k)
cosqW-double-centred q q≤1 d≤2 k =
  let
    j = suc (2 *ℕ k)
    NW = proj₁ (cosqW-double-abs q q≤1 d≤2 j)
    hW = proj₂ (cosqW-double-abs q q≤1 d≤2 j)
    NP₀ = proj₁ (prodSq-gap (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1) j)
    hP = proj₂ (prodSq-gap (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1) j)
  in NW ⊔ NP₀ , λ n N≤n →
       ≤-<-trans
         (tri-diff
           (centre (cosqW (∣ q + q ∣) (0≤∣p∣ (q + q)) d≤2) n)
           (centre (cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1) *ℝ
                     cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)
                   -ℝ sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1) *ℝ
                     sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n)
           (centre (cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n
              * centre (cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n
            - centre (sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n
              * centre (sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n))
         (eps-add-below
           ∣ centre (cosqW (∣ q + q ∣) (0≤∣p∣ (q + q)) d≤2) n
             - centre (cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1) *ℝ
                       cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)
                     -ℝ sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1) *ℝ
                       sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n ∣
           ∣ centre (cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1) *ℝ
                     cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)
                   -ℝ sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1) *ℝ
                     sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n
             - (centre (cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n
                  * centre (cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n
                - centre (sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n
                  * centre (sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n) ∣
           k
           (≤-<-trans
             (≤-reflexive
               (abs-swap (centre (cosqW (∣ q + q ∣) (0≤∣p∣ (q + q)) d≤2) n)
                 (centre (cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1) *ℝ
                           cosqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)
                         -ℝ sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1) *ℝ
                           sinqW (∣ q ∣) (0≤∣p∣ q) (unit≤2 (∣ q ∣) q≤1)) n)))
             (hW n (NP.≤-trans (NP.m≤m⊔n NW NP₀) N≤n)))
           (hP n (NP.≤-trans (NP.m≤n⊔m NW NP₀) N≤n)))

------------------------------------------------------------------------
-- Magnitudes and widths uniform in the argument
--
-- 与自变量无关的幅值与宽度

-- The wide cosine centre stays within one in absolute value.
--
-- 宽域余弦中心的绝对值不超过一。
centre-mag-cosqW : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
  → ∣ centre (cosqW q 0≤q q≤2) m ∣ ≤ 1ℚ
centre-mag-cosqW q 0≤q q≤2 m =
  ≤-trans (≤-reflexive (cong ∣_∣ (centre-cosqW q 0≤q q≤2 m)))
    (cosAbs-abs≤one-q2 q 0≤q q≤2 (cosqW-idx q 0≤q q≤2 m))

-- The wide sine centre stays within two in absolute value.
--
-- 宽域正弦中心的绝对值不超过二。
centre-mag-sinqW : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
  → ∣ centre (sinqW q 0≤q q≤2) m ∣ ≤ 2ℚ
centre-mag-sinqW q 0≤q q≤2 m =
  ≤-trans (≤-reflexive (cong ∣_∣ (centre-sinqW q 0≤q q≤2 m)))
    (sinOdd-abs≤two-q2 q 0≤q q≤2 (sinqW-idx q 0≤q q≤2 m))

-- The cosine bracket is no wider than a dyadic reciprocal.
--
-- 余弦括号的宽度不超过二进倒数。
width-cosqW≤ : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  → width (cosqW q 0≤q q≤2) n ≤ recipPow2 n
width-cosqW≤ q 0≤q q≤2 n =
  width-lim-n (altSeq (cosAbs q) (λ k → suc (cosW-mod k))
    (cosPairW q 0≤q q≤2)) n

-- The sine bracket is no wider than a dyadic reciprocal.
--
-- 正弦括号的宽度不超过二进倒数。
width-sinqW≤ : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  → width (sinqW q 0≤q q≤2) n ≤ recipPow2 n
width-sinqW≤ q 0≤q q≤2 n =
  width-lim-n (altSeq (sinOdd q) (λ k → suc (cosW-mod k))
    (sinPairW q 0≤q q≤2)) n

------------------------------------------------------------------------
-- A product gap with a modulus uniform in the argument
--
-- 模数与自变量无关的乘积间隙

-- The depth that pays for a product gap at a rational magnitude.
--
-- 在有理幅值下为乘积间隙付出的深度。
productGapN : (k : ℕ) (M : ℚ) (0≤M : 0ℚ ≤ M) → ℕ
productGapN k M 0≤M = N1 ⊔ Nw
  where
  L : ℕ
  L = suc (2 *ℕ suc (2 *ℕ k))

  C : ℚ
  C = recipPow2 0 * recipPow2 0 * half

  0≤C : 0ℚ ≤ C
  0≤C =
    mul-nonNeg {p = recipPow2 0 * recipPow2 0} {q = half}
      (mul-nonNeg {p = recipPow2 0} {q = recipPow2 0}
        (0≤recipPow2 0) (0≤recipPow2 0)) 0≤half

  N1 : ℕ
  N1 = proj₁ (recipPow2-bound C 0≤C L)

  Nw : ℕ
  Nw = proj₁ (recipPow2-bound 1ℚ 0≤1 (proj₁ (pick M 0≤M L)))

-- A square of one interval differs from the square of its centres by an
-- arbitrarily small gap, with a depth that depends only on the magnitude
-- bound and the level.
--
-- 一个区间的平方与其中心之平方的差可以任意小，其深度只依赖幅值界与层。
productGap-u : (x : RealI) (M : ℚ) (0≤M : 0ℚ ≤ M)
  (mag : (m : ℕ) → ∣ centre x m ∣ ≤ M)
  (hW : (n : ℕ) → width x n ≤ recipPow2 n)
  (k : ℕ) →
  Σ ℕ (λ N → (n : ℕ) → N ≤ℕ n →
    ∣ centre (x *ℝ x) n - centre x n * centre x n ∣ < ε k)
productGap-u x M 0≤M mag hW k = productGapN k M 0≤M , step
  where
  L : ℕ
  L = suc (2 *ℕ suc (2 *ℕ k))

  C : ℚ
  C = recipPow2 0 * recipPow2 0 * half

  0≤C : 0ℚ ≤ C
  0≤C =
    mul-nonNeg {p = recipPow2 0 * recipPow2 0} {q = half}
      (mul-nonNeg {p = recipPow2 0} {q = recipPow2 0}
        (0≤recipPow2 0) (0≤recipPow2 0)) 0≤half

  w1 : Σ ℕ (λ N → (n : ℕ) → N ≤ℕ n → C * recipPow2 n < ε L)
  w1 = recipPow2-bound C 0≤C L

  N1 : ℕ
  N1 = proj₁ w1

  h1-b : (n : ℕ) → N1 ≤ℕ n → C * recipPow2 n < ε L
  h1-b = proj₂ w1

  p : Σ ℕ (λ m → ε m * (M + 1ℚ) ≤ (ε L) ÷ embed 6)
  p = pick M 0≤M L

  mm : ℕ
  mm = proj₁ p

  hm : ε mm * (M + 1ℚ) ≤ (ε L) ÷ embed 6
  hm = proj₂ p

  wb : Σ ℕ (λ N → (n : ℕ) → N ≤ℕ n → 1ℚ * recipPow2 n < ε mm)
  wb = recipPow2-bound 1ℚ 0≤1 mm

  Nw : ℕ
  Nw = proj₁ wb

  hw-b : (n : ℕ) → Nw ≤ℕ n → recipPow2 n < ε mm
  hw-b n N≤n =
    ≤-<-trans (≤-reflexive (sym (*-identityˡ (recipPow2 n))))
      (proj₂ wb n N≤n)

  N1≤N : N1 ≤ℕ productGapN k M 0≤M
  N1≤N = NP.m≤m⊔n N1 Nw

  Nw≤N : Nw ≤ℕ productGapN k M 0≤M
  Nw≤N = NP.m≤n⊔m N1 Nw

  M≤Mp : M ≤ M + 1ℚ
  M≤Mp =
    ≤-trans (≤-reflexive (sym (+-identityʳ M)))
      (+-mono-≤ (≤-refl {M}) 0≤1)

  0≤w0 : 0ℚ ≤ width x 0
  0≤w0 = 0≤width-n x 0

  0≤w0w0 : 0ℚ ≤ width x 0 * width x 0
  0≤w0w0 = mul-nonNeg {p = width x 0} {q = width x 0} 0≤w0 0≤w0

  sq≤ : width x 0 * width x 0 ≤ recipPow2 0 * recipPow2 0
  sq≤ = *-mono-≤-nonNeg 0≤w0 (hW 0) 0≤w0 (hW 0)

  W0≤P0 : width x 0 * width x 0 * half ≤ C
  W0≤P0 = *-mono-≤-nonNeg 0≤w0w0 sq≤ 0≤half (≤-refl {half})

  step : (n : ℕ) → productGapN k M 0≤M ≤ℕ n →
    ∣ centre (x *ℝ x) n - centre x n * centre x n ∣ < ε k
  step n N≤n =
    ≤-<-trans total (sum3-below ∣ d1 ∣ (M * w) (M * w) k c1 c2 c3)
    where
    nn : ℕ
    nn = 2 *ℕ n

    cxy Q1 Q d1 : ℚ
    cxy = centre (x *ℝ x) n
    Q1 = centre x nn * centre x nn
    Q = centre x n * centre x n
    d1 = cxy - Q1

    w : ℚ
    w = width x n

    N1≤n : N1 ≤ℕ n
    N1≤n = NP.≤-trans N1≤N N≤n

    Nw≤n : Nw ≤ℕ n
    Nw≤n = NP.≤-trans Nw≤N N≤n

    w≤t : w ≤ ε mm
    w≤t = <⇒≤ (≤-<-trans (hW n) (hw-b n Nw≤n))

    c1 : ∣ d1 ∣ < ε L
    c1 =
      _≤⟨_⟩≤⟨_⟩<[_] ∣ d1 ∣
        (term1 x x n)
        (*-monoʳ-≤-nonNeg (recipPow2 n)
          {{nonNegative (0≤recipPow2 n)}} W0≤P0)
        (h1-b n N1≤n)

    c2 : M * w < ε L
    c2 =
      ≤-<-trans
        (begin≤
          M * w
            ≤⟨ *-monoˡ-≤-nonNeg M {{nonNegative 0≤M}} w≤t ⟩
          M * ε mm
            ≤⟨ *-monoʳ-≤-nonNeg (ε mm)
                 {{nonNegative (<⇒≤ (0<ε mm))}} M≤Mp ⟩
          (M + 1ℚ) * ε mm
            ≤⟨ ≤-reflexive (*-comm (M + 1ℚ) (ε mm)) ⟩
          ε mm * (M + 1ℚ)
            ≤⟨ hm ⟩
          (ε L) ÷ embed 6
        ≤∎)
        (div6-below (ε L) (0<ε L))

    c3 : M * w < ε L
    c3 = c2

    absQ1Q : ∣ Q1 - Q ∣ ≤ M * w + M * w
    absQ1Q = prod-shift x x n M M mag mag

    total : ∣ cxy - Q ∣ ≤ ∣ d1 ∣ + (M * w + M * w)
    total =
      begin≤ ∣ cxy - Q ∣
        ≤⟨ ≤-reflexive (cong ∣_∣ (sym (telescope cxy Q1 Q))) ⟩
        ∣ d1 + (Q1 - Q) ∣
        ≤⟨ ∣p+q∣≤∣p∣+∣q∣ d1 (Q1 - Q) ⟩
        ∣ d1 ∣ + ∣ Q1 - Q ∣
        ≤⟨ +-mono-≤ (≤-refl {∣ d1 ∣}) absQ1Q ⟩
        ∣ d1 ∣ + (M * w + M * w)
      ≤∎

------------------------------------------------------------------------
-- The square difference with a modulus uniform in the argument
--
-- 模数与自变量无关的平方差

-- The squared difference of the wide cosine against the centres' square
-- difference, with a single depth for every argument in the unit square.
--
-- 宽域余弦的平方差对照中心之平方差，单位方内的所有自变量共用同一深度。
productGap-cosqW-u :
  (k : ℕ) →
  Σ ℕ (λ N → (a : ℚ) (0≤a : 0ℚ ≤ a) (a≤2 : a ≤ 2ℚ) (n : ℕ) → N ≤ℕ n →
    ∣ centre (cosqW a 0≤a a≤2 *ℝ cosqW a 0≤a a≤2
            -ℝ sinqW a 0≤a a≤2 *ℝ sinqW a 0≤a a≤2) n
      - (centre (cosqW a 0≤a a≤2) n * centre (cosqW a 0≤a a≤2) n
         - centre (sinqW a 0≤a a≤2) n * centre (sinqW a 0≤a a≤2) n) ∣
      < ε k)
productGap-cosqW-u k =
  productGapN j 1ℚ 0≤1 ⊔ productGapN j 2ℚ 0≤2ℚ , step
  where
  j : ℕ
  j = suc (2 *ℕ k)

  step : (a : ℚ) (0≤a : 0ℚ ≤ a) (a≤2 : a ≤ 2ℚ) (n : ℕ)
    → productGapN j 1ℚ 0≤1 ⊔ productGapN j 2ℚ 0≤2ℚ ≤ℕ n →
    ∣ centre (cosqW a 0≤a a≤2 *ℝ cosqW a 0≤a a≤2
            -ℝ sinqW a 0≤a a≤2 *ℝ sinqW a 0≤a a≤2) n
      - (centre (cosqW a 0≤a a≤2) n * centre (cosqW a 0≤a a≤2) n
         - centre (sinqW a 0≤a a≤2) n * centre (sinqW a 0≤a a≤2) n) ∣
      < ε k
  step a 0≤a a≤2 n N≤n =
    ≤-<-trans (prodSq-le a 0≤a a≤2 n)
      (eps-add-below _ _ k (hC n N≤nC) (hS n N≤nS))
    where
    N≤nC : productGapN j 1ℚ 0≤1 ≤ℕ n
    N≤nC = NP.≤-trans
      (NP.m≤m⊔n (productGapN j 1ℚ 0≤1) (productGapN j 2ℚ 0≤2ℚ)) N≤n

    N≤nS : productGapN j 2ℚ 0≤2ℚ ≤ℕ n
    N≤nS = NP.≤-trans
      (NP.m≤n⊔m (productGapN j 1ℚ 0≤1) (productGapN j 2ℚ 0≤2ℚ)) N≤n

    hC : (m : ℕ) → productGapN j 1ℚ 0≤1 ≤ℕ m →
      ∣ centre (cosqW a 0≤a a≤2 *ℝ cosqW a 0≤a a≤2) m
        - centre (cosqW a 0≤a a≤2) m * centre (cosqW a 0≤a a≤2) m ∣
      < ε j
    hC = proj₂
      (productGap-u (cosqW a 0≤a a≤2) 1ℚ 0≤1
        (centre-mag-cosqW a 0≤a a≤2) (width-cosqW≤ a 0≤a a≤2) j)

    hS : (m : ℕ) → productGapN j 2ℚ 0≤2ℚ ≤ℕ m →
      ∣ centre (sinqW a 0≤a a≤2 *ℝ sinqW a 0≤a a≤2) m
        - centre (sinqW a 0≤a a≤2) m * centre (sinqW a 0≤a a≤2) m ∣
      < ε j
    hS = proj₂
      (productGap-u (sinqW a 0≤a a≤2) 2ℚ 0≤2ℚ
        (centre-mag-sinqW a 0≤a a≤2) (width-sinqW≤ a 0≤a a≤2) j)

------------------------------------------------------------------------
-- The double angle on the unit window, with a modulus free of the point
--
-- 单位窗口上的倍角，模数与点无关

-- The centre form of the double angle holds at a single depth for every
-- point whose double stays inside the unit interval. The depth is built from
-- the partial-sum alignments, the product gaps and the scaled constant, so it
-- never mentions the point.
--
-- 倍角的中心形，在双倍仍落于单位区间的每个点处由同一深度给出。该深度由部分和
-- 对齐、乘积间隙与缩放常数拼成，故不提及该点。
cosqW-double-centre-unit : (k : ℕ)
  → Σ ℕ (λ N → (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
      (0≤2q : 0ℚ ≤ q + q) (2q≤1 : q + q ≤ 1ℚ) (n : ℕ) → N ≤ℕ n
      → ∣ centre (cosqW (q + q) 0≤2q (unit≤2 (q + q) 2q≤1)) n
          - (centre (cosqW q 0≤q (unit≤2 q q≤1)) n
               * centre (cosqW q 0≤q (unit≤2 q q≤1)) n
             - centre (sinqW q 0≤q (unit≤2 q q≤1)) n
               * centre (sinqW q 0≤q (unit≤2 q q≤1)) n) ∣
        < ε k)
cosqW-double-centre-unit k = N , step
  where
  k1 : ℕ
  k1 = suc (2 *ℕ k)

  J : ℕ
  J = suc (2 *ℕ k1)

  nJ : ℕ
  nJ = proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) (a2 J))

  cst1 : ℚ
  cst1 = 1ℚ + (1ℚ + 1ℚ)

  0≤cst1 : 0ℚ ≤ cst1
  0≤cst1 = +-mono-≤ 0≤1 (+-mono-≤ 0≤1 0≤1)

  cst2 : ℚ
  cst2 = 2ℚ + (2ℚ + 1ℚ)

  0≤cst2 : 0ℚ ≤ cst2
  0≤cst2 = +-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤1)

  cst : ℚ
  cst = cst1 + cst2

  0≤cst : 0ℚ ≤ cst
  0≤cst = +-mono-≤ 0≤cst1 0≤cst2

  bd : ℕ
  bd = proj₁ (bound-w cst 0≤cst)

  cst≤bd : cst ≤ embed bd
  cst≤bd = proj₂ (bound-w cst 0≤cst)

  cst≤sbd : cst ≤ embed (suc bd)
  cst≤sbd = ≤-trans cst≤bd (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  l : ℕ
  l = proj₁ (ε-scale bd J)

  bε : embed (suc bd) * ε l < ε J
  bε = proj₂ (ε-scale bd J)

  nL : ℕ
  nL = proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) (a2 l))

  N : ℕ
  N = cosW-mod J ⊔ (cosW-mod l ⊔ (nJ ⊔ nL))

  step : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
         (0≤2q : 0ℚ ≤ q + q) (2q≤1 : q + q ≤ 1ℚ) (n : ℕ)
       → N ≤ℕ n
       → ∣ centre (cosqW (q + q) 0≤2q (unit≤2 (q + q) 2q≤1)) n
           - (centre (cosqW q 0≤q (unit≤2 q q≤1)) n
                * centre (cosqW q 0≤q (unit≤2 q q≤1)) n
              - centre (sinqW q 0≤q (unit≤2 q q≤1)) n
                * centre (sinqW q 0≤q (unit≤2 q q≤1)) n) ∣
         < ε k
  step q 0≤q q≤1 0≤2q 2q≤1 n N≤n =
    ≤-<-trans main≤ both<
    where
    rest : ℕ
    rest = cosW-mod l ⊔ (nJ ⊔ nL)

    N1≤n : cosW-mod J ≤ℕ n
    N1≤n = NP.≤-trans (NP.m≤m⊔n (cosW-mod J) rest) N≤n

    hrest : rest ≤ℕ n
    hrest = NP.≤-trans (NP.m≤n⊔m (cosW-mod J) rest) N≤n

    rest2 : ℕ
    rest2 = nJ ⊔ nL

    N3≤n : cosW-mod l ≤ℕ n
    N3≤n = NP.≤-trans (NP.m≤m⊔n (cosW-mod l) rest2) hrest

    hrest2 : rest2 ≤ℕ n
    hrest2 = NP.≤-trans (NP.m≤n⊔m (cosW-mod l) rest2) hrest

    N2≤n : nJ ≤ℕ n
    N2≤n = NP.≤-trans (NP.m≤m⊔n nJ nL) hrest2

    N4≤n : nL ≤ℕ n
    N4≤n = NP.≤-trans (NP.m≤n⊔m nJ nL) hrest2

    X : ℚ
    X = centre (cosqW (q + q) 0≤2q (unit≤2 (q + q) 2q≤1)) n

    A : ℚ
    A = altSum (cosAbs (q + q)) (suc n)

    B : ℚ
    B = altSum (cosAbs q) (suc n)

    S : ℚ
    S = altSum (sinAbs q) (suc n)

    c : ℚ
    c = centre (cosqW q 0≤q (unit≤2 q q≤1)) n

    d : ℚ
    d = centre (sinqW q 0≤q (unit≤2 q q≤1)) n

    Y : ℚ
    Y = B * B - S * S

    Z : ℚ
    Z = c * c - d * d

    e1 : ∣ X - A ∣ < ε J
    e1 = proj₂ (cosW-align (q + q) 0≤2q (unit≤2 (q + q) 2q≤1) J) n N1≤n

    eY : ∣ Y - A ∣ < ε J
    eY = prod-gap-below q q 0≤q q≤1 0≤q q≤1 0≤2q 2q≤1 J n N2≤n

    eA : ∣ A - Y ∣ < ε J
    eA = ≤-<-trans (≤-reflexive (abs-swap A Y)) eY

    ec : ∣ c - B ∣ ≤ ε l
    ec = <⇒≤ (proj₂ (cosW-align q 0≤q (unit≤2 q q≤1) l) n N3≤n)

    eqd : ∣ d - S ∣ ≡ ∣ d - altSum (sinOdd q) (suc n) ∣
    eqd = cong (λ z → ∣ d - z ∣)
      (altSum-cong (sinAbs q) (sinOdd q)
        (λ i → sym (sinOdd≡sinAbs q i)) (suc n))

    ed : ∣ d - S ∣ ≤ ε l
    ed = ≤-trans (≤-reflexive eqd)
      (<⇒≤ (proj₂ (sinW-align q 0≤q (unit≤2 q q≤1) l) n N3≤n))

    c≤1 : ∣ c ∣ ≤ 1ℚ
    c≤1 = centre-mag-cosqW q 0≤q (unit≤2 q q≤1) n

    d≤2 : ∣ d ∣ ≤ 2ℚ
    d≤2 = centre-mag-sinqW q 0≤q (unit≤2 q q≤1) n

    0≤εl : 0ℚ ≤ ε l
    0≤εl = <⇒≤ (0<ε l)

    mc1 : ℚ
    mc1 = 1ℚ + (1ℚ + ε l)

    0≤mc1 : 0ℚ ≤ mc1
    0≤mc1 = +-mono-≤ 0≤1 (+-mono-≤ 0≤1 0≤εl)

    mc1≤cst1 : mc1 ≤ cst1
    mc1≤cst1 = +-mono-≤ (≤-refl {1ℚ}) (+-mono-≤ (≤-refl {1ℚ}) (ε-≤-1 l))

    cst1≤cst : cst1 ≤ cst
    cst1≤cst = le-plus cst1 cst2 0≤cst2

    mc1≤cst : mc1 ≤ cst
    mc1≤cst = ≤-trans mc1≤cst1 cst1≤cst

    mc2 : ℚ
    mc2 = 2ℚ + (2ℚ + ε l)

    0≤mc2 : 0ℚ ≤ mc2
    0≤mc2 = +-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤εl)

    mc2≤cst2 : mc2 ≤ cst2
    mc2≤cst2 = +-mono-≤ (≤-refl {2ℚ}) (+-mono-≤ (≤-refl {2ℚ}) (ε-≤-1 l))

    cst2≤cst : cst2 ≤ cst
    cst2≤cst = ≤-trans (le-plus cst2 cst1 0≤cst1) (≤-reflexive (sym (+-comm cst2 cst1)))

    mc2≤cst : mc2 ≤ cst
    mc2≤cst = ≤-trans mc2≤cst2 cst2≤cst

    cs≤bs : ε l * cst ≤ embed (suc bd) * ε l
    cs≤bs = ≤-trans
      (*-mono-≤-nonNeg 0≤εl (≤-refl {ε l}) 0≤cst cst≤sbd)
      (≤-reflexive (*-comm (ε l) (embed (suc bd))))

    sq3 : ∣ c * c - B * B ∣ ≤ ε l * cst
    sq3 = ≤-trans (sq-gap c B 1ℚ (ε l) c≤1 ec)
            (*-mono-≤-nonNeg 0≤εl (≤-refl {ε l}) 0≤mc1 mc1≤cst)

    sq4 : ∣ d * d - S * S ∣ ≤ ε l * cst
    sq4 = ≤-trans (sq-gap d S 2ℚ (ε l) d≤2 ed)
            (*-mono-≤-nonNeg 0≤εl (≤-refl {ε l}) 0≤mc2 mc2≤cst)

    sq3b : ∣ c * c - B * B ∣ ≤ embed (suc bd) * ε l
    sq3b = ≤-trans sq3 cs≤bs

    sq4b : ∣ d * d - S * S ∣ ≤ embed (suc bd) * ε l
    sq4b = ≤-trans sq4 cs≤bs

    q3 : ∣ c * c - B * B ∣ < ε J
    q3 = ≤-<-trans sq3b bε

    q4 : ∣ d * d - S * S ∣ < ε J
    q4 = ≤-<-trans sq4b bε

    g12 : ∣ X - A ∣ + ∣ A - Y ∣ < ε k1
    g12 = eps-add-below _ _ k1 e1 eA

    g34 : ∣ c * c - B * B ∣ + ∣ d * d - S * S ∣ < ε k1
    g34 = eps-add-below _ _ k1 q3 q4

    both< : (∣ X - A ∣ + ∣ A - Y ∣)
              + (∣ c * c - B * B ∣ + ∣ d * d - S * S ∣) < ε k
    both< = eps-add-below _ _ k g12 g34

    dd : ∣ Y - Z ∣ ≤ ∣ B * B - c * c ∣ + ∣ S * S - d * d ∣
    dd = diff-diff-le (B * B) (S * S) (c * c) (d * d)

    main≤ : ∣ X - Z ∣
          ≤ (∣ X - A ∣ + ∣ A - Y ∣)
            + (∣ c * c - B * B ∣ + ∣ d * d - S * S ∣)
    main≤ = begin≤ ∣ X - Z ∣
      ≤⟨ tri-diff X A Z ⟩
      ∣ X - A ∣ + ∣ A - Z ∣
      ≤⟨ +-mono-≤ (≤-refl {∣ X - A ∣}) (tri-diff A Y Z) ⟩
      ∣ X - A ∣ + (∣ A - Y ∣ + ∣ Y - Z ∣)
      ≤⟨ +-mono-≤ (≤-refl {∣ X - A ∣})
           (+-mono-≤ (≤-refl {∣ A - Y ∣}) dd) ⟩
      ∣ X - A ∣ + (∣ A - Y ∣ + (∣ B * B - c * c ∣ + ∣ S * S - d * d ∣))
      ≤⟨ +-mono-≤ (≤-refl {∣ X - A ∣})
           (+-mono-≤ (≤-refl {∣ A - Y ∣})
             (+-mono-≤ (≤-reflexive (abs-swap (B * B) (c * c)))
                       (≤-reflexive (abs-swap (S * S) (d * d))))) ⟩
      ∣ X - A ∣ + (∣ A - Y ∣ + (∣ c * c - B * B ∣ + ∣ d * d - S * S ∣))
      ≤⟨ ≤-reflexive (sym (+-assoc (∣ X - A ∣) (∣ A - Y ∣)
            (∣ c * c - B * B ∣ + ∣ d * d - S * S ∣))) ⟩
      (∣ X - A ∣ + ∣ A - Y ∣) + (∣ c * c - B * B ∣ + ∣ d * d - S * S ∣)
      ≤∎

------------------------------------------------------------------------
-- The double angle on the window two, with a modulus free of the point
--
-- 窗口二上的倍角，模数与点无关

-- The centre form of the double angle holds at a single depth for every
-- point whose double stays inside the window two. The depth is built from
-- the partial-sum alignments, the product gaps and the scaled constant, so it
-- never mentions the point.
--
-- 倍角的中心形，在双倍仍落于窗口二的每个点处由同一深度给出。该深度由部分和
-- 对齐、乘积间隙与缩放常数拼成，故不提及该点。
cosqW-double-centre-wide : (k : ℕ)
  → Σ ℕ (λ N → (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
      (0≤2q : 0ℚ ≤ q + q) (2q≤2 : q + q ≤ 2ℚ) (n : ℕ) → N ≤ℕ n
      → ∣ centre (cosqW (q + q) 0≤2q (2q≤2)) n
          - (centre (cosqW q 0≤q (unit≤2 q q≤1)) n
               * centre (cosqW q 0≤q (unit≤2 q q≤1)) n
             - centre (sinqW q 0≤q (unit≤2 q q≤1)) n
               * centre (sinqW q 0≤q (unit≤2 q q≤1)) n) ∣
        < ε k)
cosqW-double-centre-wide k = N , step
  where
  k1 : ℕ
  k1 = suc (2 *ℕ k)

  J : ℕ
  J = suc (2 *ℕ k1)

  nJ : ℕ
  nJ = proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) (a2 J))

  cst1 : ℚ
  cst1 = 1ℚ + (1ℚ + 1ℚ)

  0≤cst1 : 0ℚ ≤ cst1
  0≤cst1 = +-mono-≤ 0≤1 (+-mono-≤ 0≤1 0≤1)

  cst2 : ℚ
  cst2 = 2ℚ + (2ℚ + 1ℚ)

  0≤cst2 : 0ℚ ≤ cst2
  0≤cst2 = +-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤1)

  cst : ℚ
  cst = cst1 + cst2

  0≤cst : 0ℚ ≤ cst
  0≤cst = +-mono-≤ 0≤cst1 0≤cst2

  bd : ℕ
  bd = proj₁ (bound-w cst 0≤cst)

  cst≤bd : cst ≤ embed bd
  cst≤bd = proj₂ (bound-w cst 0≤cst)

  cst≤sbd : cst ≤ embed (suc bd)
  cst≤sbd = ≤-trans cst≤bd (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  l : ℕ
  l = proj₁ (ε-scale bd J)

  bε : embed (suc bd) * ε l < ε J
  bε = proj₂ (ε-scale bd J)

  nL : ℕ
  nL = proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) (a2 l))

  N : ℕ
  N = cosW-mod J ⊔ (cosW-mod l ⊔ (nJ ⊔ nL))

  step : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
         (0≤2q : 0ℚ ≤ q + q) (2q≤2 : q + q ≤ 2ℚ) (n : ℕ)
       → N ≤ℕ n
       → ∣ centre (cosqW (q + q) 0≤2q (2q≤2)) n
           - (centre (cosqW q 0≤q (unit≤2 q q≤1)) n
                * centre (cosqW q 0≤q (unit≤2 q q≤1)) n
              - centre (sinqW q 0≤q (unit≤2 q q≤1)) n
                * centre (sinqW q 0≤q (unit≤2 q q≤1)) n) ∣
         < ε k
  step q 0≤q q≤1 0≤2q 2q≤2 n N≤n =
    ≤-<-trans main≤ both<
    where
    rest : ℕ
    rest = cosW-mod l ⊔ (nJ ⊔ nL)

    N1≤n : cosW-mod J ≤ℕ n
    N1≤n = NP.≤-trans (NP.m≤m⊔n (cosW-mod J) rest) N≤n

    hrest : rest ≤ℕ n
    hrest = NP.≤-trans (NP.m≤n⊔m (cosW-mod J) rest) N≤n

    rest2 : ℕ
    rest2 = nJ ⊔ nL

    N3≤n : cosW-mod l ≤ℕ n
    N3≤n = NP.≤-trans (NP.m≤m⊔n (cosW-mod l) rest2) hrest

    hrest2 : rest2 ≤ℕ n
    hrest2 = NP.≤-trans (NP.m≤n⊔m (cosW-mod l) rest2) hrest

    N2≤n : nJ ≤ℕ n
    N2≤n = NP.≤-trans (NP.m≤m⊔n nJ nL) hrest2

    N4≤n : nL ≤ℕ n
    N4≤n = NP.≤-trans (NP.m≤n⊔m nJ nL) hrest2

    X : ℚ
    X = centre (cosqW (q + q) 0≤2q (2q≤2)) n

    A : ℚ
    A = altSum (cosAbs (q + q)) (suc n)

    B : ℚ
    B = altSum (cosAbs q) (suc n)

    S : ℚ
    S = altSum (sinAbs q) (suc n)

    c : ℚ
    c = centre (cosqW q 0≤q (unit≤2 q q≤1)) n

    d : ℚ
    d = centre (sinqW q 0≤q (unit≤2 q q≤1)) n

    Y : ℚ
    Y = B * B - S * S

    Z : ℚ
    Z = c * c - d * d

    e1 : ∣ X - A ∣ < ε J
    e1 = proj₂ (cosW-align (q + q) 0≤2q (2q≤2) J) n N1≤n

    eY : ∣ Y - A ∣ < ε J
    eY = prod-gap-below-q2 q q 0≤q q≤1 0≤q q≤1 0≤2q 2q≤2 J n N2≤n

    eA : ∣ A - Y ∣ < ε J
    eA = ≤-<-trans (≤-reflexive (abs-swap A Y)) eY

    ec : ∣ c - B ∣ ≤ ε l
    ec = <⇒≤ (proj₂ (cosW-align q 0≤q (unit≤2 q q≤1) l) n N3≤n)

    eqd : ∣ d - S ∣ ≡ ∣ d - altSum (sinOdd q) (suc n) ∣
    eqd = cong (λ z → ∣ d - z ∣)
      (altSum-cong (sinAbs q) (sinOdd q)
        (λ i → sym (sinOdd≡sinAbs q i)) (suc n))

    ed : ∣ d - S ∣ ≤ ε l
    ed = ≤-trans (≤-reflexive eqd)
      (<⇒≤ (proj₂ (sinW-align q 0≤q (unit≤2 q q≤1) l) n N3≤n))

    c≤1 : ∣ c ∣ ≤ 1ℚ
    c≤1 = centre-mag-cosqW q 0≤q (unit≤2 q q≤1) n

    d≤2 : ∣ d ∣ ≤ 2ℚ
    d≤2 = centre-mag-sinqW q 0≤q (unit≤2 q q≤1) n

    0≤εl : 0ℚ ≤ ε l
    0≤εl = <⇒≤ (0<ε l)

    mc1 : ℚ
    mc1 = 1ℚ + (1ℚ + ε l)

    0≤mc1 : 0ℚ ≤ mc1
    0≤mc1 = +-mono-≤ 0≤1 (+-mono-≤ 0≤1 0≤εl)

    mc1≤cst1 : mc1 ≤ cst1
    mc1≤cst1 = +-mono-≤ (≤-refl {1ℚ}) (+-mono-≤ (≤-refl {1ℚ}) (ε-≤-1 l))

    cst1≤cst : cst1 ≤ cst
    cst1≤cst = le-plus cst1 cst2 0≤cst2

    mc1≤cst : mc1 ≤ cst
    mc1≤cst = ≤-trans mc1≤cst1 cst1≤cst

    mc2 : ℚ
    mc2 = 2ℚ + (2ℚ + ε l)

    0≤mc2 : 0ℚ ≤ mc2
    0≤mc2 = +-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤εl)

    mc2≤cst2 : mc2 ≤ cst2
    mc2≤cst2 = +-mono-≤ (≤-refl {2ℚ}) (+-mono-≤ (≤-refl {2ℚ}) (ε-≤-1 l))

    cst2≤cst : cst2 ≤ cst
    cst2≤cst = ≤-trans (le-plus cst2 cst1 0≤cst1) (≤-reflexive (sym (+-comm cst2 cst1)))

    mc2≤cst : mc2 ≤ cst
    mc2≤cst = ≤-trans mc2≤cst2 cst2≤cst

    cs≤bs : ε l * cst ≤ embed (suc bd) * ε l
    cs≤bs = ≤-trans
      (*-mono-≤-nonNeg 0≤εl (≤-refl {ε l}) 0≤cst cst≤sbd)
      (≤-reflexive (*-comm (ε l) (embed (suc bd))))

    sq3 : ∣ c * c - B * B ∣ ≤ ε l * cst
    sq3 = ≤-trans (sq-gap c B 1ℚ (ε l) c≤1 ec)
            (*-mono-≤-nonNeg 0≤εl (≤-refl {ε l}) 0≤mc1 mc1≤cst)

    sq4 : ∣ d * d - S * S ∣ ≤ ε l * cst
    sq4 = ≤-trans (sq-gap d S 2ℚ (ε l) d≤2 ed)
            (*-mono-≤-nonNeg 0≤εl (≤-refl {ε l}) 0≤mc2 mc2≤cst)

    sq3b : ∣ c * c - B * B ∣ ≤ embed (suc bd) * ε l
    sq3b = ≤-trans sq3 cs≤bs

    sq4b : ∣ d * d - S * S ∣ ≤ embed (suc bd) * ε l
    sq4b = ≤-trans sq4 cs≤bs

    q3 : ∣ c * c - B * B ∣ < ε J
    q3 = ≤-<-trans sq3b bε

    q4 : ∣ d * d - S * S ∣ < ε J
    q4 = ≤-<-trans sq4b bε

    g12 : ∣ X - A ∣ + ∣ A - Y ∣ < ε k1
    g12 = eps-add-below _ _ k1 e1 eA

    g34 : ∣ c * c - B * B ∣ + ∣ d * d - S * S ∣ < ε k1
    g34 = eps-add-below _ _ k1 q3 q4

    both< : (∣ X - A ∣ + ∣ A - Y ∣)
              + (∣ c * c - B * B ∣ + ∣ d * d - S * S ∣) < ε k
    both< = eps-add-below _ _ k g12 g34

    dd : ∣ Y - Z ∣ ≤ ∣ B * B - c * c ∣ + ∣ S * S - d * d ∣
    dd = diff-diff-le (B * B) (S * S) (c * c) (d * d)

    main≤ : ∣ X - Z ∣
          ≤ (∣ X - A ∣ + ∣ A - Y ∣)
            + (∣ c * c - B * B ∣ + ∣ d * d - S * S ∣)
    main≤ = begin≤ ∣ X - Z ∣
      ≤⟨ tri-diff X A Z ⟩
      ∣ X - A ∣ + ∣ A - Z ∣
      ≤⟨ +-mono-≤ (≤-refl {∣ X - A ∣}) (tri-diff A Y Z) ⟩
      ∣ X - A ∣ + (∣ A - Y ∣ + ∣ Y - Z ∣)
      ≤⟨ +-mono-≤ (≤-refl {∣ X - A ∣})
           (+-mono-≤ (≤-refl {∣ A - Y ∣}) dd) ⟩
      ∣ X - A ∣ + (∣ A - Y ∣ + (∣ B * B - c * c ∣ + ∣ S * S - d * d ∣))
      ≤⟨ +-mono-≤ (≤-refl {∣ X - A ∣})
           (+-mono-≤ (≤-refl {∣ A - Y ∣})
             (+-mono-≤ (≤-reflexive (abs-swap (B * B) (c * c)))
                       (≤-reflexive (abs-swap (S * S) (d * d))))) ⟩
      ∣ X - A ∣ + (∣ A - Y ∣ + (∣ c * c - B * B ∣ + ∣ d * d - S * S ∣))
      ≤⟨ ≤-reflexive (sym (+-assoc (∣ X - A ∣) (∣ A - Y ∣)
            (∣ c * c - B * B ∣ + ∣ d * d - S * S ∣))) ⟩
      (∣ X - A ∣ + ∣ A - Y ∣) + (∣ c * c - B * B ∣ + ∣ d * d - S * S ∣)
      ≤∎
