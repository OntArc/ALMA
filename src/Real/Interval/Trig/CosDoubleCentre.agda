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
open import Data.Rational.Properties using
  (0≤∣p∣; ≤-trans; ≤-reflexive; ≤-<-trans; +-mono-≤; +-identityˡ)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong)

open import Real using (ε; 2ℚ)
open import Real.Interval.Arith using (_-ℝ_)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-trans)
open import Real.Interval.Kit using (abs-swap; tri-diff)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Limit using (centre-product-gap; eps-add-below)
open import Real.Interval.Node using (centre-sub)
open import Real.Interval.Trig.CosAddGap using (diff-diff-le)
open import Real.Interval.Trig.CosDiaClose using (abs-double; cosqW-eq)
open import Real.Interval.Trig.CosWideAddWide using (cosqW-add-wide)
open import Real.Interval.Trig.Order using (cosqW)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.IntervalEquiv using (centre)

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
