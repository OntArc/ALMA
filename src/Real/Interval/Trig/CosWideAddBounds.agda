------------------------------------------------------------------------
-- Wide cosine addition: core, zero endpoint, and bounds
--
-- 宽域余弦加法：核、零端点与界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosWideAddBounds where

open import Data.Product.Base using (_,_; _×_; proj₂)
open import Data.Rational using (0ℚ; 1ℚ; _+_; _<_; _≤_; ℚ)
open import Data.Rational.Properties using (<⇒≤; ≤-refl; ≤-trans)

open import Base.RationalRing using (0≤1)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _-ℝ_)
open import Real.Interval.ArithLaws using (-ℝ-identity)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-identityˡ; *ℝ-zeroˡ)
open import Real.Interval.Mul.Order using
  (*ℝ-≤-mono; pos*pos; ≤-resp-≈ʳ; ≤-resp-≈ˡ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (<⇒≤ℝ; sub-pos-lt; ≤ℝ-resp-≈)
open import Real.Interval.Tendsto using (sub-cong)
open import Real.Interval.Trig.CosAddGap using (cos-add)
open import Real.Interval.Trig.CosPoint using (cosq-zero)
open import Real.Interval.Trig.Order using (cosq; cosqW; sinq)
open import Real.Interval.Trig.SinWide using (sinqW; sinqW≈sinq)
open import Real.Interval.Trig.SinWideLower using (sinqW-pos)
open import Real.Interval.Trig.SinWideNonNeg using (sinqW-zero)
open import Real.Interval.Trig.TanWide using (cosqW-irr)
open import Real.Interval.Trig.Wide using
  (cosqW-nonNeg; cosqW-pos; cosqW≈cosq; unit≤2)
open import Real.Interval.Trig.WideMono using (cosqW-antitone)
open import Real.Interval.Trig.Zero using (cosqW≤one)

------------------------------------------------------------------------
-- Left-factor bound
--
-- 左因子界

-- The product of two wide cosines is at most its left factor.
--
-- 两个宽域余弦的乘积不超过其左因子。
cosqW-mul≤left : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → cosqW q 0≤q (unit≤2 q q≤1)
    *ℝ cosqW r 0≤r (unit≤2 r r≤1)
  ≤ℝ cosqW q 0≤q (unit≤2 q q≤1)
cosqW-mul≤left q r 0≤q q≤1 0≤r r≤1 =
  ≤-resp-≈ʳ
    {x = (cosqW q 0≤q (unit≤2 q q≤1))
      *ℝ (cosqW r 0≤r (unit≤2 r r≤1))}
    {y = 1ℝ *ℝ (cosqW q 0≤q (unit≤2 q q≤1))}
    {z = cosqW q 0≤q (unit≤2 q q≤1)}
    (≤-resp-≈ˡ
      {x = (cosqW r 0≤r (unit≤2 r r≤1))
        *ℝ (cosqW q 0≤q (unit≤2 q q≤1))}
      {y = (cosqW q 0≤q (unit≤2 q q≤1))
        *ℝ (cosqW r 0≤r (unit≤2 r r≤1))}
      {z = 1ℝ *ℝ (cosqW q 0≤q (unit≤2 q q≤1))}
      (≈ℝ-sym
        (*ℝ-comm (cosqW q 0≤q (unit≤2 q q≤1))
          (cosqW r 0≤r (unit≤2 r r≤1))))
      (*ℝ-≤-mono
        (cosqW r 0≤r (unit≤2 r r≤1))
        1ℝ
        (cosqW q 0≤q (unit≤2 q q≤1))
        (cosqW≤one r 0≤r (unit≤2 r r≤1))
        (cosqW-nonNeg q 0≤q q≤1)))
    (*ℝ-identityˡ (cosqW q 0≤q (unit≤2 q q≤1)))

------------------------------------------------------------------------
-- Two-sided bound
--
-- 双侧界

-- The product of two wide cosines is at most each of its factors.
--
-- 两个宽域余弦的乘积不超过它的两个因子。
cosqW-mul≤both : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → (cosqW q 0≤q (unit≤2 q q≤1)
      *ℝ cosqW r 0≤r (unit≤2 r r≤1)
      ≤ℝ cosqW q 0≤q (unit≤2 q q≤1))
    × (cosqW q 0≤q (unit≤2 q q≤1)
        *ℝ cosqW r 0≤r (unit≤2 r r≤1)
        ≤ℝ cosqW r 0≤r (unit≤2 r r≤1))
cosqW-mul≤both q r 0≤q q≤1 0≤r r≤1 =
  cosqW-mul≤left q r 0≤q q≤1 0≤r r≤1
  , ≤-resp-≈ˡ
      (≈ℝ-sym
        (*ℝ-comm (cosqW q 0≤q (unit≤2 q q≤1))
          (cosqW r 0≤r (unit≤2 r r≤1))))
      (cosqW-mul≤left r q 0≤r r≤1 0≤q q≤1)

------------------------------------------------------------------------
-- Product sign on the unit window
--
-- 单位窗口上的乘积符号

-- The product of two wide cosines is non-negative on the unit window.
--
-- 两个宽域余弦在单位窗口上的乘积非负。
cosqW-mul-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → 0ℝ ≤ℝ cosqW q 0≤q (unit≤2 q q≤1)
    *ℝ cosqW r 0≤r (unit≤2 r r≤1)
cosqW-mul-nonNeg q r 0≤q q≤1 0≤r r≤1 =
  <⇒≤ℝ (pos*pos _ _ (cosqW-pos q 0≤q q≤1) (cosqW-pos r 0≤r r≤1))

------------------------------------------------------------------------
-- Strict product sign on the unit window
--
-- 单位窗口上的严格乘积符号

-- The product of two wide cosines is positive on the unit window.
--
-- 两个宽域余弦在单位窗口上的乘积为正。
cosqW-mul-pos : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → 0ℝ <ℝ cosqW q 0≤q (unit≤2 q q≤1)
    *ℝ cosqW r 0≤r (unit≤2 r r≤1)
cosqW-mul-pos q r 0≤q q≤1 0≤r r≤1 =
  pos*pos _ _ (cosqW-pos q 0≤q q≤1) (cosqW-pos r 0≤r r≤1)

------------------------------------------------------------------------
-- Product upper bound
--
-- 乘积上界

-- The product of two wide cosines is at most one on the unit window.
--
-- 两个宽域余弦在单位窗口上的乘积不超过一。
cosqW-mul≤1 : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → cosqW q 0≤q (unit≤2 q q≤1)
    *ℝ cosqW r 0≤r (unit≤2 r r≤1)
  ≤ℝ 1ℝ
cosqW-mul≤1 q r 0≤q q≤1 0≤r r≤1 =
  ≤ℝ-trans
    (*ℝ-≤-mono
      (cosqW q 0≤q (unit≤2 q q≤1))
      1ℝ
      (cosqW r 0≤r (unit≤2 r r≤1))
      (cosqW≤one q 0≤q (unit≤2 q q≤1))
      (cosqW-nonNeg r 0≤r r≤1))
    (≤-resp-≈ʳ
      (≤-resp-≈ˡ
        (≈ℝ-sym (*ℝ-comm 1ℝ (cosqW r 0≤r (unit≤2 r r≤1))))
        (*ℝ-≤-mono
          (cosqW r 0≤r (unit≤2 r r≤1))
          1ℝ
          1ℝ
          (cosqW≤one r 0≤r (unit≤2 r r≤1))
          (<⇒≤ℝ 0ℝ<ℝ1ℝ)))
      (*ℝ-identityˡ 1ℝ))

------------------------------------------------------------------------
-- Product antitonicity
--
-- 乘积反单调性

-- On the unit box the product of two wide cosines decreases as either base
-- grows.
--
-- 单位方框上两个宽余弦的乘积随任一底数增大而减小。
cosqW-mul-antitone : (q q' r r' : ℚ)
  (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤r' : r ≤ r') (r'≤1 : r' ≤ 1ℚ)
  → cosqW q' (≤-trans 0≤q q≤q') (unit≤2 q' q'≤1)
      *ℝ cosqW r' (≤-trans 0≤r r≤r') (unit≤2 r' r'≤1)
    ≤ℝ cosqW q 0≤q (≤-trans q≤q' (unit≤2 q' q'≤1))
        *ℝ cosqW r 0≤r (≤-trans r≤r' (unit≤2 r' r'≤1))
cosqW-mul-antitone q q' r r' 0≤q q≤q' q'≤1 0≤r r≤r' r'≤1 =
  ≤ℝ-trans step₁ step₂
  where
    a = cosqW q 0≤q (≤-trans q≤q' (unit≤2 q' q'≤1))
    a' = cosqW q' (≤-trans 0≤q q≤q') (unit≤2 q' q'≤1)
    b = cosqW r 0≤r (≤-trans r≤r' (unit≤2 r' r'≤1))
    b' = cosqW r' (≤-trans 0≤r r≤r') (unit≤2 r' r'≤1)

    h₁ : a' ≤ℝ a
    h₁ = cosqW-antitone q q' 0≤q (≤-trans 0≤q q≤q') q≤q' (unit≤2 q' q'≤1)

    h₂ : b' ≤ℝ b
    h₂ = cosqW-antitone r r' 0≤r (≤-trans 0≤r r≤r') r≤r' (unit≤2 r' r'≤1)

    0≤a : 0ℝ ≤ℝ a
    0≤a = ≤-resp-≈ʳ
      (cosqW-nonNeg q 0≤q (≤-trans q≤q' q'≤1))
      (cosqW-irr q 0≤q 0≤q
        (unit≤2 q (≤-trans q≤q' q'≤1))
        (≤-trans q≤q' (unit≤2 q' q'≤1)))

    step₁ : a' *ℝ b' ≤ℝ a *ℝ b'
    step₁ = *ℝ-≤-mono a' a b' h₁
      (cosqW-nonNeg r' (≤-trans 0≤r r≤r') r'≤1)

    step₂ : a *ℝ b' ≤ℝ a *ℝ b
    step₂ = ≤ℝ-resp-≈
      {x = b' *ℝ a} {x' = a *ℝ b'}
      {y = b *ℝ a} {y' = a *ℝ b}
      (≈ℝ-sym (*ℝ-comm a b'))
      (*ℝ-comm b a)
      (*ℝ-≤-mono b' b a h₂ 0≤a)

------------------------------------------------------------------------
-- Unit-window assembly
--
-- 单位窗口装配

-- Replacing the wide cosine and sine by their unit-interval versions
-- reduces the wide product difference to the unit addition identity.
--
-- 把宽域余弦与正弦换成单位区间版本，宽域积差即化为单位加法恒等式。
cosqW-add-core : 
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (0<q : 0ℚ < q) (0<r : 0ℚ < r)
  (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ)
  → cosqW q 0≤q (unit≤2 q q≤1) *ℝ cosqW r 0≤r (unit≤2 r r≤1)
    -ℝ sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
      *ℝ sinqW r (<⇒≤ 0<r) (unit≤2 r r≤1)
    ≈ℝ cosq (q + r) 0≤qr qr≤1
cosqW-add-core q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1 =
  ≈ℝ-trans
    (sub-cong
      (cosqW q 0≤q (unit≤2 q q≤1) *ℝ cosqW r 0≤r (unit≤2 r r≤1))
      (cosq q 0≤q q≤1 *ℝ cosq r 0≤r r≤1)
      (sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1) *ℝ sinqW r (<⇒≤ 0<r) (unit≤2 r r≤1))
      (sinq q 0<q q≤1 *ℝ sinq r 0<r r≤1)
      (*ℝ-cong (cosqW≈cosq q 0≤q q≤1) (cosqW≈cosq r 0≤r r≤1))
      (*ℝ-cong (sinqW≈sinq q 0<q q≤1) (sinqW≈sinq r 0<r r≤1)))
    (cos-add q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1)

------------------------------------------------------------------------
-- Wide addition
--
-- 宽域加法

-- On the unit interval the wide cosine and sine satisfy the addition
-- identity for the cosine of a sum.
--
-- 在单位区间上，宽域余弦与正弦满足余弦之和的加法恒等式。
cosqW-add : 
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (0<q : 0ℚ < q) (0<r : 0ℚ < r)
  (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ)
  → cosqW q 0≤q (unit≤2 q q≤1) *ℝ cosqW r 0≤r (unit≤2 r r≤1)
    -ℝ sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
      *ℝ sinqW r (<⇒≤ 0<r) (unit≤2 r r≤1)
    ≈ℝ cosqW (q + r) 0≤qr (unit≤2 (q + r) qr≤1)
cosqW-add q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1 =
  ≈ℝ-trans
    (cosqW-add-core q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1)
    (≈ℝ-sym (cosqW≈cosq (q + r) 0≤qr qr≤1))

------------------------------------------------------------------------
-- Zero value and zero endpoint
--
-- 零值与零端点

-- The wide cosine equals one at the origin.
--
-- 宽余弦在原点处等于一。
cosqW-zero : cosqW 0ℚ (≤-refl {0ℚ}) (unit≤2 0ℚ 0≤1) ≈ℝ 1ℝ
cosqW-zero =
  ≈ℝ-trans (cosqW≈cosq 0ℚ (≤-refl {0ℚ}) 0≤1) cosq-zero

-- The corrected product with zero sine vanishes on the right-hand side.
--
-- 零正弦的修正乘积在右端消失。
cosqW-add-zero-core : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → 1ℝ *ℝ cosqW r 0≤r (unit≤2 r r≤1)
    -ℝ 0ℝ *ℝ sinqW r 0≤r (unit≤2 r r≤1)
    ≈ℝ cosqW r 0≤r (unit≤2 r r≤1)
cosqW-add-zero-core r 0≤r r≤1 =
  ≈ℝ-trans
    (sub-cong
      (1ℝ *ℝ cosqW r 0≤r (unit≤2 r r≤1))
      (cosqW r 0≤r (unit≤2 r r≤1))
      (0ℝ *ℝ sinqW r 0≤r (unit≤2 r r≤1))
      0ℝ
      (*ℝ-identityˡ (cosqW r 0≤r (unit≤2 r r≤1)))
      (*ℝ-zeroˡ (sinqW r 0≤r (unit≤2 r r≤1))))
    (-ℝ-identity (cosqW r 0≤r (unit≤2 r r≤1)))

-- Cosine addition holds when the first argument is zero.
--
-- 第一个参数为零时余弦加法成立。
cosqW-add-zero : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → cosqW 0ℚ (≤-refl {0ℚ}) (unit≤2 0ℚ 0≤1)
      *ℝ cosqW r 0≤r (unit≤2 r r≤1)
    -ℝ sinqW 0ℚ (≤-refl {0ℚ}) (unit≤2 0ℚ 0≤1)
      *ℝ sinqW r 0≤r (unit≤2 r r≤1)
    ≈ℝ cosqW r 0≤r (unit≤2 r r≤1)
cosqW-add-zero r 0≤r r≤1 =
  ≈ℝ-trans
    (sub-cong
      (cosqW 0ℚ (≤-refl {0ℚ}) (unit≤2 0ℚ 0≤1)
        *ℝ cosqW r 0≤r (unit≤2 r r≤1))
      (1ℝ *ℝ cosqW r 0≤r (unit≤2 r r≤1))
      (sinqW 0ℚ (≤-refl {0ℚ}) (unit≤2 0ℚ 0≤1)
        *ℝ sinqW r 0≤r (unit≤2 r r≤1))
      (0ℝ *ℝ sinqW r 0≤r (unit≤2 r r≤1))
      (*ℝ-cong cosqW-zero ≈ℝ-refl)
      (*ℝ-cong sinqW-zero ≈ℝ-refl))
    (cosqW-add-zero-core r 0≤r r≤1)

------------------------------------------------------------------------
-- Positive-sum bound
--
-- 正和界

-- For positive arguments with sum at most one, the cosine of the sum is
-- at most the cosine of the left argument.
--
-- 对正参数且和不超过一，和的余弦不超过左参数的余弦。
cosqW-add≤left-pos : 
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (0<q : 0ℚ < q) (0<r : 0ℚ < r)
  (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ)
  → cosqW (q + r) 0≤qr (unit≤2 (q + r) qr≤1)
  ≤ℝ cosqW q 0≤q (unit≤2 q q≤1)
cosqW-add≤left-pos q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1 =
  ≤ℝ-trans
    (≤ℝ-resp-≈
      (cosqW-add q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1)
      (≈ℝ-refl)
      (<⇒≤ℝ
        (sub-pos-lt
          (cosqW q 0≤q (unit≤2 q q≤1)
            *ℝ cosqW r 0≤r (unit≤2 r r≤1))
          (sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
            *ℝ sinqW r (<⇒≤ 0<r) (unit≤2 r r≤1))
          (pos*pos
            (sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1))
            (sinqW r (<⇒≤ 0<r) (unit≤2 r r≤1))
            (sinqW-pos q 0<q (unit≤2 q q≤1))
            (sinqW-pos r 0<r (unit≤2 r r≤1))))))
    (cosqW-mul≤left q r 0≤q q≤1 0≤r r≤1)

------------------------------------------------------------------------
-- Positive-sum product bound
--
-- 正和乘积界

-- For positive arguments with sum at most one, the cosine of the sum is
-- at most the product of the two cosines.
--
-- 对正参数且和不超过一，和的余弦不超过两个余弦之积。
cosqW-add≤mul-pos : 
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (0<q : 0ℚ < q) (0<r : 0ℚ < r)
  (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ)
  → cosqW (q + r) 0≤qr (unit≤2 (q + r) qr≤1)
  ≤ℝ cosqW q 0≤q (unit≤2 q q≤1)
    *ℝ cosqW r 0≤r (unit≤2 r r≤1)
cosqW-add≤mul-pos q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1 =
  ≤ℝ-resp-≈
    {x = cosqW q 0≤q (unit≤2 q q≤1)
      *ℝ cosqW r 0≤r (unit≤2 r r≤1)
      -ℝ sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
        *ℝ sinqW r (<⇒≤ 0<r) (unit≤2 r r≤1)}
    {x' = cosqW (q + r) 0≤qr (unit≤2 (q + r) qr≤1)}
    {y = cosqW q 0≤q (unit≤2 q q≤1)
      *ℝ cosqW r 0≤r (unit≤2 r r≤1)}
    {y' = cosqW q 0≤q (unit≤2 q q≤1)
      *ℝ cosqW r 0≤r (unit≤2 r r≤1)}
    (cosqW-add q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1)
    ≈ℝ-refl
    (<⇒≤ℝ
      (sub-pos-lt
        (cosqW q 0≤q (unit≤2 q q≤1)
          *ℝ cosqW r 0≤r (unit≤2 r r≤1))
        (sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1)
          *ℝ sinqW r (<⇒≤ 0<r) (unit≤2 r r≤1))
        (pos*pos
          (sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1))
          (sinqW r (<⇒≤ 0<r) (unit≤2 r r≤1))
          (sinqW-pos q 0<q (unit≤2 q q≤1))
          (sinqW-pos r 0<r (unit≤2 r r≤1)))))

------------------------------------------------------------------------
-- Sign of the sum cosine
--
-- 和余弦的符号

-- The cosine of a positive sum of two unit-interval bases is non-negative.
--
-- 两个单位区间底数之和的余弦非负。
cosqW-add-nonNeg : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (0<q : 0ℚ < q) (0<r : 0ℚ < r)
  (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ)
  → 0ℝ ≤ℝ cosqW (q + r) 0≤qr (unit≤2 (q + r) qr≤1)
cosqW-add-nonNeg q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1 =
  cosqW-nonNeg (q + r) 0≤qr qr≤1

------------------------------------------------------------------------
-- Positivity of the sum cosine
--
-- 和余弦的正性

-- The cosine of a positive sum of two unit-interval bases is positive.
--
-- 两个单位区间底数之和的余弦为正。
cosqW-add-pos : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (0<q : 0ℚ < q) (0<r : 0ℚ < r)
  (0<qr : 0ℚ < q + r) (qr≤1 : q + r ≤ 1ℚ)
  → 0ℝ <ℝ cosqW (q + r) (<⇒≤ 0<qr) (unit≤2 (q + r) qr≤1)
cosqW-add-pos q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0<qr qr≤1 =
  cosqW-pos (q + r) (<⇒≤ 0<qr) qr≤1

------------------------------------------------------------------------
-- Sum upper bound
--
-- 和上界

-- On the unit window the cosine of a positive sum is at most one.
--
-- 在单位窗口上，正和的余弦不超过一。
cosqW-add≤1 : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (0<q : 0ℚ < q) (0<r : 0ℚ < r)
  (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ)
  → cosqW (q + r) 0≤qr (unit≤2 (q + r) qr≤1) ≤ℝ 1ℝ
cosqW-add≤1 q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1 =
  ≤ℝ-trans
    (cosqW-add≤mul-pos q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1)
    (cosqW-mul≤1 q r 0≤q q≤1 0≤r r≤1)

-- The cosine of a positive sum is at most each of the two cosines.
--
-- 正和的余弦不超过两个余弦中的任一个。
cosqW-add≤both : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (0<q : 0ℚ < q) (0<r : 0ℚ < r)
  (0≤qr : 0ℚ ≤ q + r) (qr≤1 : q + r ≤ 1ℚ)
  → (cosqW (q + r) 0≤qr (unit≤2 (q + r) qr≤1)
      ≤ℝ cosqW q 0≤q (unit≤2 q q≤1))
    × (cosqW (q + r) 0≤qr (unit≤2 (q + r) qr≤1)
        ≤ℝ cosqW r 0≤r (unit≤2 r r≤1))
cosqW-add≤both q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1 =
  cosqW-add≤left-pos q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1
  , ≤ℝ-trans
      (cosqW-add≤mul-pos q r 0≤q q≤1 0≤r r≤1 0<q 0<r 0≤qr qr≤1)
      (proj₂ (cosqW-mul≤both q r 0≤q q≤1 0≤r r≤1))
