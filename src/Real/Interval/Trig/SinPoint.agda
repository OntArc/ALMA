------------------------------------------------------------------------
-- Point values of the diagonal sine
--
-- 对角正弦的点值
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinPoint where

open import Data.Nat using (_+_)
open import Data.Nat using (suc; s≤s; z≤n; ℕ)
  renaming (_+_ to _+ℕ_; _*_ to _*ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Rational using (0ℚ; 1ℚ; _-_; _<_; _≤_; ℚ; ∣_∣)
  renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
open import Data.Rational.Properties using
  (0≤p⇒∣p∣≡p; <-respˡ-≡; ≤-<-trans; ≤-refl; ≤-reflexive; ≤-trans; <⇒≤
  ; +-identityʳ; +-mono-≤; *-identityˡ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; module ≡-Reasoning; sym; trans)
open ≡-Reasoning

open import Base.RationalRing using (0<1; sub-zero)
open import Real using
  (0<ε; 2ℚ; ε; embed; 0≤embed; embed-mono-≤; embed-mono-<; embed1≡1)
open import Real.CauchyToInterval using
  (K; K-dom; M; centre-cauchy→realI; centre-point; point; μ≤M)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.ContinuityRecipBasic using (≤-from-embed-<)
open import Real.Interval.Embed using (centre-embedℚ)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Exp.Core using (term-zero-suc)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Node using (mul-nonNeg; 0≤width-n)
open import Real.Interval.Rational using (0≤sum)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.ConvTail using (altSeq-M-lower)
open import Real.Interval.Trig.CosCompare using (altSum-zero)
open import Real.Interval.Trig.CosDiagBound using (one≤pow)
open import Real.Interval.Trig.CosDiagPoint using (X-lb; k≤cosW-mod)
open import Real.Interval.Trig.CosTotal using (cosBoundN; cosGeo-const)
open import Real.Interval.Trig.Limit using (centre-altLimit)
open import Real.Interval.Trig.Order using (cosW-mod)
open import Real.Interval.Trig.Series using (altSeq)
open import Real.Interval.Trig.SinDiaReal using
  (sinDia; sinDiaMu-suc; sinDiaSeq; sinDiaConst; 0≤sinDiaConst; sinDiaSeqMod)
open import Real.Interval.Trig.SinDiag using
  (sinDiaTerm; sinDiaTailConst; 0≤sinDiaTailConst)
open import Real.Interval.Trig.SinGap using (sinDiaSumConst; 0≤sinDiaSumConst)
open import Real.Interval.Trig.SinWide using
  (sinOdd; sinOdd≡sinAbs; sinPairW; sinqW)
open import Real.Interval.Trig.Term using (sinAbs)
open import Real.IntervalEquiv using (centre; bound-w; width)

------------------------------------------------------------------------
-- Coefficient alignment at an embedded point
--
-- 嵌入点上的系数对齐

-- At a nonnegative rational the sine coefficient does not see the absolute value.
--
-- 非负有理数处正弦系数看不见绝对值。
sinAbs-abs : (r : ℚ) (0≤r : 0ℚ ≤ r) (i : ℕ)
  → sinAbs r i ≡ sinAbs ∣ r ∣ i
sinAbs-abs r 0≤r i = cong (λ z → sinAbs z i) (sym (0≤p⇒∣p∣≡p {r} 0≤r))

-- The frozen sine coefficient at an embedded point is the coefficient of that rational.
--
-- 嵌入点上被冻结的正弦系数就是该有理数的系数。
sinAbs-point : (r : ℚ) (0≤r : 0ℚ ≤ r) (j i : ℕ)
  → sinAbs ∣ centre (point r) j ∣ i ≡ sinAbs r i
sinAbs-point r 0≤r j i =
  cong (λ z → sinAbs z i)
    (trans (cong (λ z → ∣ z ∣) (centre-point r j))
      (0≤p⇒∣p∣≡p {r} 0≤r))

-- The sine prefix at a nonnegative rational is unchanged by the absolute value.
--
-- 非负有理数处的正弦前缀不受绝对值影响。
sinAbs-abs-sum : (r : ℚ) (0≤r : 0ℚ ≤ r) (n : ℕ)
  → altSum (sinAbs r) n ≡ altSum (sinAbs ∣ r ∣) n
sinAbs-abs-sum r 0≤r n =
  altSum-cong (sinAbs r) (sinAbs ∣ r ∣) (λ j → sinAbs-abs r 0≤r j) n

-- The odd sine prefix agrees with the absolute sine prefix.
--
-- 奇正弦前缀与绝对正弦前缀一致。
sinOdd-abs-sum : (r : ℚ) (0≤r : 0ℚ ≤ r) (n : ℕ)
  → altSum (sinOdd r) n ≡ altSum (sinAbs ∣ r ∣) n
sinOdd-abs-sum r 0≤r n =
  trans (altSum-cong (sinOdd r) (sinAbs r) (sinOdd≡sinAbs r) n)
    (sinAbs-abs-sum r 0≤r n)

-- The diagonal sine term at an embedded point is the frozen sine prefix.
--
-- 嵌入点上的对角正弦项就是冻结的正弦前缀。
sinDiaTerm-point : (r : ℚ) (0≤r : 0ℚ ≤ r) (n : ℕ)
  → sinDiaTerm (point r) n
    ≡ altSum (sinAbs r) ((3 +ℕ cosBoundN (point r)) +ℕ n)
sinDiaTerm-point r 0≤r n =
  altSum-cong (sinAbs ∣ centre (point r) n ∣) (sinAbs r)
    (λ j → sinAbs-point r 0≤r n j) ((3 +ℕ cosBoundN (point r)) +ℕ n)

-- The centre of the point sine is its sampled index.
--
-- 点正弦的中心就是其采样下标。
sinDiaPointCentre : (r : ℚ) (0≤r : 0ℚ ≤ r) (n : ℕ)
  → centre (sinDia (point r)) n
    ≡ altSum (sinAbs r) ((3 +ℕ cosBoundN (point r)) +ℕ M (sinDiaSeq (point r)) n)
sinDiaPointCentre r 0≤r n =
  trans (centre-cauchy→realI (sinDiaSeq (point r)) n) (sinDiaTerm-point r 0≤r (M (sinDiaSeq (point r)) n))

------------------------------------------------------------------------
-- The wide sine sampling index
--
-- 宽域正弦采样下标

-- The sampling index of the wide sine limit at a given depth.
--
-- 给定深度上宽域正弦极限的采样下标。
sinqW-idx : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ) → ℕ
sinqW-idx q 0≤q q≤2 n =
  M (altSeq (sinOdd q) (λ k → suc (cosW-mod k)) (sinPairW q 0≤q q≤2)) n

-- The sampling index reaches past the successor of the depth.
--
-- 采样下标越过深度的后继。
sinqW-idx-suc : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  → suc n ≤ℕ sinqW-idx q 0≤q q≤2 n
sinqW-idx-suc q 0≤q q≤2 n =
  altSeq-M-lower (sinOdd q) (λ k → suc (cosW-mod k)) (sinPairW q 0≤q q≤2)
    (λ k → s≤s (k≤cosW-mod k)) n

-- The wide sine centre is the shifted prefix at the sampling index.
--
-- 宽域正弦中心是该采样下标处的平移前缀。
centre-sinqW : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  → centre (sinqW q 0≤q q≤2) n ≡ altSum (sinOdd q) (sinqW-idx q 0≤q q≤2 n)
centre-sinqW q 0≤q q≤2 n =
  centre-altLimit (sinOdd q) (λ k → suc (cosW-mod k)) (sinPairW q 0≤q q≤2) n

------------------------------------------------------------------------
-- Lower bounds on the sampling indices
--
-- 采样下标的下界

-- The diagonal sampling index is at least the successor of the level.
--
-- 对角采样下标不小于层号的后继。
sinM-dia-lb : (r : ℚ) (n : ℕ) → suc n ≤ℕ M (sinDiaSeq (point r)) n
sinM-dia-lb r n =
  NP.≤-trans (s≤s (K-dom n))
    (NP.≤-trans (sinDiaMu-suc (point r) (K n)) (μ≤M (sinDiaSeq (point r)) n))

------------------------------------------------------------------------
-- Wide tail estimate for the diagonal sine at a point
--
-- 点处对角正弦的宽域尾部估计

-- Difference of the frozen sine prefixes at a wide point is small.
--
-- 宽域点处冻结正弦前缀之差很小。
sinDiaPointTail-wide : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ) (k n : ℕ)
  → suc (suc (cosW-mod k)) ≤ℕ n
  → ∣ altSum (sinAbs ∣ r ∣) ((3 +ℕ cosBoundN (point r)) +ℕ M (sinDiaSeq (point r)) n)
      - altSum (sinAbs ∣ r ∣) (sinqW-idx r 0≤r r≤2 n) ∣ < ε k
sinDiaPointTail-wide r 0≤r r≤2 k n h =
  let N = cosW-mod k
      X = (3 +ℕ cosBoundN (point r)) +ℕ M (sinDiaSeq (point r)) n
      Y = sinqW-idx r 0≤r r≤2 n
      N≤n = NP.≤-trans (NP.m≤n⇒m≤1+n {suc N} (NP.≤-refl)) h
      N≤M = NP.≤-trans (s≤s N≤n) (sinM-dia-lb r n)
      N≤M0 = NP.≤-trans
               (NP.m≤n⇒m≤1+n {N} (NP.m≤n⇒m≤1+n {N} NP.≤-refl))
               N≤M
      N≤BM = NP.≤-trans (NP.≤-reflexive (sym (NP.+-identityˡ N)))
               (NP.+-mono-≤ {0} {cosBoundN (point r)} {N} {M (sinDiaSeq (point r)) n}
                 z≤n N≤M0)
      sN≤M = NP.≤-trans (NP.m≤n⇒m≤1+n {suc N} NP.≤-refl)
               (NP.≤-trans h
                 (NP.≤-trans (NP.m≤n⇒m≤1+n {n} NP.≤-refl) (sinM-dia-lb r n)))
      sN≤BM = NP.≤-trans (NP.≤-reflexive (sym (NP.+-identityˡ (suc N))))
                (NP.+-mono-≤ {0} {cosBoundN (point r)} {suc N} {M (sinDiaSeq (point r)) n}
                  z≤n sN≤M)
      sN≤X = NP.≤-trans (NP.m≤n+m (suc N) 3)
               (X-lb (cosBoundN (point r)) (M (sinDiaSeq (point r)) n) (suc N) sN≤BM)
      N≤X = sN≤X
      N≤Y = NP.≤-trans N≤n
               (NP.≤-trans (NP.m≤n⇒m≤1+n {n} NP.≤-refl)
                 (sinqW-idx-suc r 0≤r r≤2 n))
      sameX = sinOdd-abs-sum r 0≤r X
      sameY = sinOdd-abs-sum r 0≤r Y
      pre = sinPairW r 0≤r r≤2 k X Y N≤X N≤Y
  in <-respˡ-≡
       (cong₂ (λ z w → ∣ z - w ∣) sameX sameY)
       pre

------------------------------------------------------------------------
-- The wide point bridge
--
-- 宽域点值桥

-- The diagonal sine agrees with the wide sine at an embedded point
--
-- 对角正弦在嵌入点上与宽域正弦一致。
sinDiaPoint≈sinqW : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ)
  → sinDia (point r) ≈ℝ sinqW r 0≤r r≤2
sinDiaPoint≈sinqW r 0≤r r≤2 k =
  suc (suc (cosW-mod k)) ,
  (λ n N≤n →
    let X = (3 +ℕ cosBoundN (point r)) +ℕ M (sinDiaSeq (point r)) n
        Y = sinqW-idx r 0≤r r≤2 n
        same-left = sinAbs-abs-sum r 0≤r X
        same-right = sinOdd-abs-sum r 0≤r Y
    in
    <-respˡ-≡
      (sym (cong (λ z → ∣ z ∣)
        (cong₂ (λ z w → z - w)
          (trans (sinDiaPointCentre r 0≤r n) (sinAbs-abs-sum r 0≤r X))
          (trans (centre-sinqW r 0≤r r≤2 n) (sinOdd-abs-sum r 0≤r Y)))))
      (sinDiaPointTail-wide r 0≤r r≤2 k n N≤n))

------------------------------------------------------------------------
-- Vanishing coefficients and centres
--
-- 消失的系数与中心

-- Every sine coefficient at zero vanishes.
--
-- 零处的每个正弦系数都消失。
sinAbs-zero : (j : ℕ) → sinAbs 0ℚ j ≡ 0ℚ
sinAbs-zero j = term-zero-suc (j + j)

-- Every sine partial sum at zero vanishes.
--
-- 零处的每个正弦部分和都消失。
altSum-sin-zero : (n : ℕ) → altSum (sinAbs 0ℚ) n ≡ 0ℚ
altSum-sin-zero n =
  trans (altSum-cong (sinAbs 0ℚ) (λ _ → 0ℚ) (sinAbs-zero) n)
    (altSum-zero n)

-- Every centre of the diagonal sine at the zero point vanishes.
--
-- 零点上对角正弦的每个中心都消失。
sinDiaZeroCentre : (n : ℕ) → centre (sinDia (point 0ℚ)) n ≡ 0ℚ
sinDiaZeroCentre n =
  trans (sinDiaPointCentre 0ℚ ≤-refl n)
    (altSum-sin-zero (3 + cosBoundN (point 0ℚ) + M (sinDiaSeq (point 0ℚ)) n))

-- The diagonal sine vanishes at the point zero.
--
-- 对角正弦在零点处消失。
sinDiaPoint-zero : sinDia (point 0ℚ) ≈ℝ 0ℝ
sinDiaPoint-zero k = 0 , λ n _ →
  ≤-<-trans (≤-reflexive (begin
    ∣ centre (sinDia (point 0ℚ)) n - centre 0ℝ n ∣
      ≡⟨ cong₂ (λ a b → ∣ a - b ∣)
           (sinDiaZeroCentre n) (centre-embedℚ 0ℚ n) ⟩
    ∣ 0ℚ - 0ℚ ∣
      ≡⟨ cong ∣_∣ (sub-zero 0ℚ) ⟩
    ∣ 0ℚ ∣
      ≡⟨ 0≤p⇒∣p∣≡p {0ℚ} ≤-refl ⟩
    0ℚ ∎)) (0<ε k)

------------------------------------------------------------------------
-- The diagonal sine tail constant is at least two.
--
-- 对角正弦尾常数至少为二。

2≤sinDiaTailConst : (x : RealI) → 2ℚ ≤ sinDiaTailConst x
2≤sinDiaTailConst x =
  let B = cosBoundN x
      1≤B : 1 ≤ℕ B
      1≤B = s≤s z≤n
      1≤e : 1ℚ ≤ embed B
      1≤e = ≤-trans (≤-reflexive (sym embed1≡1)) (embed-mono-≤ 1≤B)
      1≤g : 1ℚ ≤ cosGeo-const B
      1≤g = ≤-trans (≤-reflexive (sym embed1≡1))
              (embed-mono-≤ (one≤pow B (2 *ℕ (3 +ℕ B)) 1≤B))
      2≤e : 2ℚ ≤ embed B *ℚ 2ℚ
      2≤e = ≤-trans (≤-reflexive (sym (*-identityˡ 2ℚ)))
              (*-mono-≤-nonNeg {a = 1ℚ} {a' = embed B} {b = 2ℚ} {b' = 2ℚ}
                (<⇒≤ 0<1) 1≤e (0≤embed 2) (≤-refl {2ℚ}))
      2≤g2 : 2ℚ ≤ cosGeo-const B *ℚ 2ℚ
      2≤g2 = ≤-trans (≤-reflexive (sym (*-identityˡ 2ℚ)))
               (*-mono-≤-nonNeg {a = 1ℚ} {a' = cosGeo-const B}
                 {b = 2ℚ} {b' = 2ℚ}
                 (<⇒≤ 0<1) 1≤g (0≤embed 2) (≤-refl {2ℚ}))
  in ≤-trans 2≤e
       (*-mono-≤-nonNeg {a = embed B} {a' = embed B}
         {b = 2ℚ} {b' = cosGeo-const B *ℚ 2ℚ}
         (0≤embed B) (≤-refl {embed B}) (0≤embed 2) 2≤g2)

-- The diagonal sine constant is at least two.
--
-- 对角正弦常数至少为二。
2≤sinDiaConst : (x : RealI) → 2ℚ ≤ sinDiaConst x
2≤sinDiaConst x =
  let rest = sinDiaSumConst (cosBoundN x) *ℚ width x 0 +ℚ sinDiaTailConst x
      0≤rest : 0ℚ ≤ rest
      0≤rest =
        0≤sum (sinDiaSumConst (cosBoundN x) *ℚ width x 0)
          (sinDiaTailConst x)
          (mul-nonNeg (0≤sinDiaSumConst (cosBoundN x)) (0≤width-n x 0))
          (0≤sinDiaTailConst x)
  in begin≤ 2ℚ
       ≤⟨ 2≤sinDiaTailConst x ⟩
         sinDiaTailConst x
       ≤⟨ ≤-reflexive (sym (+-identityʳ (sinDiaTailConst x))) ⟩
         sinDiaTailConst x +ℚ 0ℚ
       ≤⟨ +-mono-≤ (≤-refl {sinDiaTailConst x}) 0≤rest ⟩
         sinDiaTailConst x +ℚ rest
     ≤∎

-- The base factor of the diagonal sine modulus is at least two.
--
-- 对角正弦模数的底因子至少为二。
2≤sinDiaBase : (x : RealI)
  → 2 ≤ℕ proj₁ (bound-w (sinDiaConst x) (0≤sinDiaConst x))
2≤sinDiaBase x =
  let b = proj₁ (bound-w (sinDiaConst x) (0≤sinDiaConst x))
      2≤eb : 2ℚ ≤ embed b
      2≤eb = ≤-trans (2≤sinDiaConst x)
               (proj₂ (bound-w (sinDiaConst x) (0≤sinDiaConst x)))
  in ≤-from-embed-< 2 b
       (≤-<-trans 2≤eb (embed-mono-< (NP.n<1+n b)))

-- The diagonal sine modulus is at least the doubled successor.
--
-- 对角正弦模数不小于双倍后继。
sinDiaSeqMod-lb : (x : RealI) (n : ℕ)
  → suc (2 *ℕ suc n) ≤ℕ sinDiaSeqMod x n
sinDiaSeqMod-lb x n =
  s≤s (NP.*-mono-≤
    {2} {proj₁ (bound-w (sinDiaConst x) (0≤sinDiaConst x))}
    {suc n} {suc n} (2≤sinDiaBase x) (NP.≤-refl {suc n}))
