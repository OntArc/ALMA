------------------------------------------------------------------------
-- Closeness of the diagonal sine to its frozen point value
--
-- 对角正弦与冻结点值的靠近性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinDiaClose where

open import Data.Nat using (suc; s≤s; z≤n; ℕ)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (_,_; Σ; proj₁; proj₂)
open import Data.Rational using (0ℚ; _-_; _*_; _+_; _<_; _≤_; ℚ; ∣_∣)
open import Data.Rational.Properties using
  (0≤∣p∣; +-mono-≤; <-respˡ-≡; ≤-reflexive; ≤-trans; <⇒≤)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; sym; trans)

open import Real using (2ℚ; ε)
open import Real.CauchyToInterval using (K; K-dom; M; centre-cauchy→realI; μ≤M)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using (tri-diff)
open import Real.Interval.Rational using (mag)
open import Real.Interval.Reasoning.Nat using (_≤ℕ∎; _≤ℕ⟨_⟩_; beginℕ≤_)
open import Real.Interval.Trig.CosTotal using (cosBoundN)
open import Real.Interval.Trig.Limit using (altLimit-cong-eq; centre-altLimit)
open import Real.Interval.Trig.Order using (cosW-mod)
open import Real.Interval.Trig.RepBound using (abs-centre≤two-mag)
open import Real.Interval.Trig.SinDiag using (sinDiaTerm)
open import Real.Interval.Trig.SinDiaReal using (sinDia; sinDiaMu-suc; sinDiaSeq)
open import Real.Interval.Trig.SinGap using (sinDiaMidSym; sinDiaSumConst)
open import Real.Interval.Trig.SinPoint using
  (centre-sinqW; sinqW-idx; sinqW-idx-suc)
open import Real.Interval.Trig.SinWide using
  (sinOdd; sinOdd≡sinAbs; sinPairW; sinqW)
open import Real.Interval.Trig.Term using (sinAbs)
open import Real.IntervalEquiv using (centre)

------------------------------------------------------------------------
-- The diagonal sampling index dominates the level
--
-- 对角采样下标压住层号

-- The diagonal sine samples beyond its own level at every stage.
--
-- 对角正弦在每一层都采样到该层之后。
sinDia-lb : (x : RealI) (n : ℕ) → suc n ≤ℕ M (sinDiaSeq x) n
sinDia-lb x n =
  NP.≤-trans (s≤s (K-dom n))
    (NP.≤-trans (sinDiaMu-suc x (K n)) (μ≤M (sinDiaSeq x) n))

-- The sampling index itself dominates the level.
--
-- 采样下标本身压住层号。
sinDia-≤ : (x : RealI) (n : ℕ) → n ≤ℕ M (sinDiaSeq x) n
sinDia-≤ x n = NP.≤-trans (NP.n≤1+n n) (sinDia-lb x n)

------------------------------------------------------------------------
-- The gap to the frozen point value
--
-- 与冻结点值的差界

-- The frozen point sine of the n-th sampled centre, in the absolute sine
-- coefficients of the diagonal truncation.
--
-- 第 n 个采样中心处的冻结点正弦，取对角截断所用的正弦系数绝对值形式。
sinqWAt-c : (x : RealI) (cb : (m : ℕ) → ∣ centre x m ∣ ≤ 2ℚ) (n : ℕ) → ℚ
sinqWAt-c x cb n =
  altSum (sinAbs ∣ centre x (M (sinDiaSeq x) n) ∣)
    (sinqW-idx ∣ centre x (M (sinDiaSeq x) n) ∣
      (0≤∣p∣ (centre x (M (sinDiaSeq x) n)))
      (cb (M (sinDiaSeq x) n)) n)

-- The endpoint-window form of `sinqWAt`.
--
-- `sinqWAt` 的端点窗口写法。
sinqWAt : (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (n : ℕ) → ℚ
sinqWAt x xb n =
  sinqWAt-c x (λ m → abs-centre≤two-mag x m xb) n

-- The frozen point sine is a centre of the wide sine of the same centre.
-- The two only differ by renaming the coefficients to the recursive odd
-- index, which the wide limit uses.
--
-- 冻结点正弦就是同一中心宽域正弦的一个中心。两者只差一层系数改名：宽域极限取
-- 递归奇下标，冻结值取正弦系数的绝对值形式。
sinqWAt-centre-c : (y : RealI) (cb : (m : ℕ) → ∣ centre y m ∣ ≤ 2ℚ) (n : ℕ)
  → sinqWAt-c y cb n
      ≡ centre (sinqW ∣ centre y (M (sinDiaSeq y) n) ∣
                 (0≤∣p∣ (centre y (M (sinDiaSeq y) n)))
                 (cb (M (sinDiaSeq y) n))) n
sinqWAt-centre-c y cb n =
  trans
    (altSum-cong (sinAbs ∣ centre y (M (sinDiaSeq y) n) ∣)
      (sinOdd ∣ centre y (M (sinDiaSeq y) n) ∣)
      (λ j → sym (sinOdd≡sinAbs ∣ centre y (M (sinDiaSeq y) n) ∣ j))
      (sinqW-idx ∣ centre y (M (sinDiaSeq y) n) ∣
        (0≤∣p∣ (centre y (M (sinDiaSeq y) n)))
        (cb (M (sinDiaSeq y) n)) n))
    (sym (centre-altLimit (sinOdd ∣ centre y (M (sinDiaSeq y) n) ∣)
      (λ k → suc (cosW-mod k))
      (sinPairW ∣ centre y (M (sinDiaSeq y) n) ∣
        (0≤∣p∣ (centre y (M (sinDiaSeq y) n)))
        (cb (M (sinDiaSeq y) n)))
      n))

-- The endpoint-window form of `sinqWAt-centre`.
--
-- `sinqWAt-centre` 的端点窗口写法。
sinqWAt-centre : (y : RealI) (yb : mag (RealI.l y) (RealI.u y) ≤ 2ℚ) (n : ℕ)
  → sinqWAt y yb n
      ≡ centre (sinqW ∣ centre y (M (sinDiaSeq y) n) ∣
                 (0≤∣p∣ (centre y (M (sinDiaSeq y) n)))
                 (abs-centre≤two-mag y (M (sinDiaSeq y) n) yb)) n
sinqWAt-centre y yb n =
  sinqWAt-centre-c y (λ m → abs-centre≤two-mag y m yb) n

-- At each level past the modulus, the frozen prefix and the wide prefix of
-- the same centre differ by less than the tolerance. The frozen prefix uses
-- the absolute sine coefficients and the wide estimate the recursive odd
-- ones, so both ends are renamed before the estimate is read off.
--
-- 在模数之后的每一层，同一中心的冻结前缀与宽域前缀之差小于容差。冻结前缀取正弦
-- 系数的绝对值形式、宽域估计取递归奇下标，故两端各改名一次后再读出该估计。
sinDia-gap-at-c : (x : RealI) (cb : (m : ℕ) → ∣ centre x m ∣ ≤ 2ℚ) (k n : ℕ)
  → cosW-mod k ≤ℕ n
  → ∣ sinDiaTerm x (M (sinDiaSeq x) n) - sinqWAt-c x cb n ∣ < ε k
sinDia-gap-at-c x cb k n N≤n =
  let
    c = centre x (M (sinDiaSeq x) n)
    0≤c = 0≤∣p∣ c
    c≤2 = cb (M (sinDiaSeq x) n)
    X = 3 +ℕ cosBoundN x +ℕ M (sinDiaSeq x) n
    Y = sinqW-idx ∣ c ∣ 0≤c c≤2 n
    N≤M : cosW-mod k ≤ℕ M (sinDiaSeq x) n
    N≤M = beginℕ≤ cosW-mod k
      ≤ℕ⟨ N≤n ⟩
      n
      ≤ℕ⟨ NP.n≤1+n n ⟩
      suc n
      ≤ℕ⟨ sinDia-lb x n ⟩
      M (sinDiaSeq x) n
      ≤ℕ∎
    hX : suc (cosW-mod k) ≤ℕ X
    hX = NP.≤-trans (s≤s N≤M)
      (s≤s (NP.m≤n+m (M (sinDiaSeq x) n) (2 +ℕ cosBoundN x)))
    hY : suc (cosW-mod k) ≤ℕ Y
    hY = NP.≤-trans (s≤s N≤n) (sinqW-idx-suc ∣ c ∣ 0≤c c≤2 n)
    wide : ∣ altSum (sinOdd ∣ c ∣) X - altSum (sinOdd ∣ c ∣) Y ∣ < ε k
    wide = sinPairW ∣ c ∣ 0≤c c≤2 k X Y hX hY
    rename-X : altSum (sinOdd ∣ c ∣) X ≡ altSum (sinAbs ∣ c ∣) X
    rename-X = altSum-cong (sinOdd ∣ c ∣) (sinAbs ∣ c ∣)
      (sinOdd≡sinAbs ∣ c ∣) X
    rename-Y : altSum (sinOdd ∣ c ∣) Y ≡ altSum (sinAbs ∣ c ∣) Y
    rename-Y = altSum-cong (sinOdd ∣ c ∣) (sinAbs ∣ c ∣)
      (sinOdd≡sinAbs ∣ c ∣) Y
  in <-respˡ-≡
       (cong (λ z → ∣ altSum (sinAbs ∣ c ∣) X - z ∣) rename-Y)
       (<-respˡ-≡
         (cong (λ z → ∣ z - altSum (sinOdd ∣ c ∣) Y ∣) rename-X)
         wide)

-- The gap is uniform from the modulus on.
--
-- 自模数起，该差界一致成立。
sinDia-gap-c : (x : RealI) (cb : (m : ℕ) → ∣ centre x m ∣ ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ sinDiaTerm x (M (sinDiaSeq x) n) - sinqWAt-c x cb n ∣ < ε k)
sinDia-gap-c x cb k = cosW-mod k , sinDia-gap-at-c x cb k

-- The same gap read on the centres of the diagonal sine.
--
-- 同一差界在对角正弦的中心上读出。
sinDia-gap-centre-c : (x : RealI) (cb : (m : ℕ) → ∣ centre x m ∣ ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (sinDia x) n - sinqWAt-c x cb n ∣ < ε k)
sinDia-gap-centre-c x cb k =
  let
    N = proj₁ (sinDia-gap-c x cb k)
    h = proj₂ (sinDia-gap-c x cb k)
  in N , λ n N≤n →
       <-respˡ-≡
         (sym (cong (λ z → ∣ z - sinqWAt-c x cb n ∣)
           (centre-cauchy→realI (sinDiaSeq x) n)))
         (h n N≤n)

-- The endpoint-window form of `sinDia-gap-centre`.
--
-- `sinDia-gap-centre` 的端点窗口写法。
sinDia-gap-centre : (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (sinDia x) n - sinqWAt x xb n ∣ < ε k)
sinDia-gap-centre x xb k =
  sinDia-gap-centre-c x (λ m → abs-centre≤two-mag x m xb) k

------------------------------------------------------------------------
-- Two nearby rational points have nearby wide sine centres
--
-- 两个相近有理点的宽域正弦中心相近

-- The wide sine centres of two nearby rational points differ by the
-- tolerance plus the gap times the truncation-free sine constant.
--
-- 两个相近有理点的宽域正弦中心之差不超过容差加上间距乘以截断无关的正弦常数。
sinqW-centre-gap :
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r)
  (q≤2 : q ≤ 2ℚ) (r≤2 : r ≤ 2ℚ) (k n : ℕ)
  (N≤n : cosW-mod k ≤ℕ n)
  → ∣ centre (sinqW q 0≤q q≤2) n - centre (sinqW r 0≤r r≤2) n ∣
    ≤ ε k + (∣ q - r ∣ * sinDiaSumConst 2 + ε k)
sinqW-centre-gap q r 0≤q 0≤r q≤2 r≤2 k n N≤n = ≤-trans first rest
  where
  Tq : ℕ
  Tq = sinqW-idx q 0≤q q≤2 n

  Tr : ℕ
  Tr = sinqW-idx r 0≤r r≤2 n

  T : ℕ
  T = Tq +ℕ Tr

  Oq : ℚ
  Oq = altSum (sinOdd q) Tq

  OqT : ℚ
  OqT = altSum (sinOdd q) T

  Or : ℚ
  Or = altSum (sinOdd r) Tr

  OrT : ℚ
  OrT = altSum (sinOdd r) T

  N≤Tq : suc (cosW-mod k) ≤ℕ Tq
  N≤Tq = NP.≤-trans (s≤s N≤n) (sinqW-idx-suc q 0≤q q≤2 n)

  N≤Tr : suc (cosW-mod k) ≤ℕ Tr
  N≤Tr = NP.≤-trans (s≤s N≤n) (sinqW-idx-suc r 0≤r r≤2 n)

  Tq≤T : Tq ≤ℕ T
  Tq≤T = NP.m≤m+n Tq Tr

  N≤T : suc (cosW-mod k) ≤ℕ T
  N≤T = NP.≤-trans N≤Tq Tq≤T

  1≤T : 1 ≤ℕ T
  1≤T = NP.≤-trans (NP.≤-trans (s≤s z≤n) N≤Tq) Tq≤T

  pairq : ∣ Oq - OqT ∣ < ε k
  pairq = sinPairW q 0≤q q≤2 k Tq T N≤Tq N≤T

  pairr : ∣ OrT - Or ∣ < ε k
  pairr = sinPairW r 0≤r r≤2 k T Tr N≤T N≤Tr

  ren-q : OqT ≡ altSum (sinAbs q) T
  ren-q = altSum-cong (sinOdd q) (sinAbs q) (sinOdd≡sinAbs q) T

  ren-r : OrT ≡ altSum (sinAbs r) T
  ren-r = altSum-cong (sinOdd r) (sinAbs r) (sinOdd≡sinAbs r) T

  mid : ∣ OqT - OrT ∣ ≤ ∣ q - r ∣ * sinDiaSumConst 2
  mid = ≤-trans (≤-reflexive (cong₂ (λ a b → ∣ a - b ∣) ren-q ren-r))
          (sinDiaMidSym q r 0≤q 0≤r 2 q≤2 r≤2 T 1≤T)

  second : ∣ OqT - Or ∣ ≤ ∣ q - r ∣ * sinDiaSumConst 2 + ε k
  second = ≤-trans (tri-diff OqT OrT Or) (+-mono-≤ mid (<⇒≤ pairr))

  first :
    ∣ centre (sinqW q 0≤q q≤2) n - centre (sinqW r 0≤r r≤2) n ∣
      ≤ ∣ Oq - Or ∣
  first = ≤-reflexive
    (cong₂ (λ a b → ∣ a - b ∣)
      (centre-sinqW q 0≤q q≤2 n) (centre-sinqW r 0≤r r≤2 n))

  rest : ∣ Oq - Or ∣ ≤ ε k + (∣ q - r ∣ * sinDiaSumConst 2 + ε k)
  rest = ≤-trans (tri-diff Oq OqT Or) (+-mono-≤ (<⇒≤ pairq) second)

------------------------------------------------------------------------
-- Transporting the wide sine along numeric equality
--
-- 沿数值相等搬运宽域正弦

-- Numerically equal arguments give equal wide sines: the odd coefficients
-- agree pointwise and the limits inherit the equality.
--
-- 数值相等的自变量给出相等的宽域正弦：奇系数逐点相等，极限继承该相等。
sinqW-eq : (a b : ℚ) (0≤a : 0ℚ ≤ a) (a≤2 : a ≤ 2ℚ)
           (0≤b : 0ℚ ≤ b) (b≤2 : b ≤ 2ℚ)
         → a ≡ b → sinqW a 0≤a a≤2 ≈ℝ sinqW b 0≤b b≤2
sinqW-eq a b 0≤a a≤2 0≤b b≤2 e =
  altLimit-cong-eq (sinOdd a) (sinOdd b)
    (λ k → suc (cosW-mod k)) (λ k → suc (cosW-mod k))
    (sinPairW a 0≤a a≤2) (sinPairW b 0≤b b≤2)
    agree
  where
  mid : ∀ j → sinAbs a j ≡ sinOdd b j
  mid j = trans (cong (λ z → sinAbs z j) e) (sym (sinOdd≡sinAbs b j))

  agree : ∀ j → sinOdd a j ≡ sinOdd b j
  agree j = trans (sinOdd≡sinAbs a j) (mid j)
