------------------------------------------------------------------------
-- The diagonal sine respects real equality
--
-- 对角正弦尊重实数相等
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinDiaCong where

open import Data.Nat using (ℕ; suc; _∸_; _⊔_)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_; _*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _<_; _*_; _+_; _-_; ∣_∣)
open import Data.Rational.Properties using
  (≤-trans; ≤-reflexive; ≤-refl; ≤-<-trans; <-≤-trans; +-mono-≤; +-mono-<; <⇒≤
  ; 0≤∣p∣)
open import Relation.Binary.Morphism.Bundles using (SetoidHomomorphism)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (embed-mono-≤; ε; 0<ε; ε-half; _≈_)
open import Real.Archimedean using (rat-shrink)
open import Real.Interval using (RealI)
open import Real.Interval.AbsMul using (abs-lip)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Equiv using (_≈ℝ_; RealSetoid)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; tri-diff; abs-swap; recipPow2-bound)
open import Real.Interval.Rational using (0≤sum)
open import Real.Interval.RetractCauchy using (cauchy→realI-cong)
open import Real.Interval.Trig.CosDiagCong using
  (1≤cosDiaTB; cosDiaTruncEq; cosDiaShuffle; s≈-from-abs)
open import Real.Interval.Trig.CosTotal using (cosBoundN; centre≤cosBoundN)
open import Real.Interval.Trig.SinDiaReal
open import Real.Interval.Trig.SinDiag using
  (sinDiaTerm; sinDiaTail; sinDiaTailConst; 0≤sinDiaTailConst)
open import Real.Interval.Trig.SinGap
open import Real.Interval.Trig.Term using (sinAbs)
open import Real.IntervalEquiv using (centre; recipPow2)

------------------------------------------------------------------------
-- The diagonal sine respects the real equality
--
-- 对角正弦尊重实数相等

-- The common bound of two representatives.
--
-- 两个代表元的公共界。
sinDiaBase : (x y : RealI) → ℕ
sinDiaBase x y = cosBoundN x ⊔ cosBoundN y

-- The sine partial sum at a given base, value and truncation.
--
-- 给定底数、取值与截断的正弦部分和。
sinDiaShared : (B : ℕ) (z : RealI) (n : ℕ) → ℚ
sinDiaShared B z n = altSum (sinAbs ∣ centre z n ∣) (3 +ℕ B +ℕ n)

-- Extending one side to the common truncation costs one tail.
--
-- 把一侧延长到公共截断的代价是一段尾巴。
sinDiaExtendEq : (x y z : RealI) (Bz≤ : cosBoundN z ≤ℕ sinDiaBase x y) (n : ℕ)
  → ∣ altSum (sinAbs ∣ centre z n ∣) (3 +ℕ cosBoundN z +ℕ n)
      - sinDiaShared (sinDiaBase x y) z n ∣
    ≡ ∣ altSum (sinAbs ∣ centre z n ∣)
        ((3 +ℕ cosBoundN z +ℕ n)
         +ℕ ((3 +ℕ sinDiaBase x y +ℕ n) ∸ (3 +ℕ cosBoundN z +ℕ n)))
      - altSum (sinAbs ∣ centre z n ∣) (3 +ℕ cosBoundN z +ℕ n) ∣
sinDiaExtendEq x y z Bz≤ n =
  let base = sinAbs ∣ centre z n ∣
      aw = altSum base (3 +ℕ cosBoundN z +ℕ n)
      ext = altSum base ((3 +ℕ cosBoundN z +ℕ n)
        +ℕ ((3 +ℕ sinDiaBase x y +ℕ n) ∸ (3 +ℕ cosBoundN z +ℕ n)))
      trunc = cosDiaTruncEq (cosBoundN z) (sinDiaBase x y) n Bz≤
  in begin
    ∣ aw - sinDiaShared (sinDiaBase x y) z n ∣
      ≡⟨ sym (cong (λ (r : ℚ) → ∣ aw - r ∣) (cong (altSum base) trunc)) ⟩
    ∣ aw - ext ∣
      ≡⟨ abs-swap aw ext ⟩
    ∣ ext - aw ∣
    ∎

-- Extending one side to the common truncation costs the scaled tail.
--
-- 把一侧延长到公共截断的代价是缩放的尾部余项。
sinDiaExtend : (x y z : RealI) (Bz≤ : cosBoundN z ≤ℕ sinDiaBase x y) (n : ℕ)
  → ∣ altSum (sinAbs ∣ centre z n ∣) (3 +ℕ cosBoundN z +ℕ n)
      - sinDiaShared (sinDiaBase x y) z n ∣
    ≤ sinDiaTailConst z * recipPow2 n
sinDiaExtend x y z Bz≤ n =
  ≤-trans (≤-reflexive (sinDiaExtendEq x y z Bz≤ n))
    (sinDiaTail z n ((3 +ℕ sinDiaBase x y +ℕ n) ∸ (3 +ℕ cosBoundN z +ℕ n)))

-- The sine sum constant of the common base.
--
-- 公共底数的正弦和常数。
sinDiaSumPair : (x y : RealI) → ℚ
sinDiaSumPair x y = sinDiaSumConst (sinDiaBase x y)

-- The sine sum constant of the common base is non-negative.
--
-- 公共底数的正弦和常数非负。
0≤sinDiaSumPair : (x y : RealI) → 0ℚ ≤ sinDiaSumPair x y
0≤sinDiaSumPair x y = 0≤sinDiaSumConst (sinDiaBase x y)

-- The shared truncation comparison is controlled by the centre gap.
--
-- 公共截断的比较由中心间距控制。
sinDiaMidB : (x y : RealI) (n j : ℕ)
  → ∣ ∣ centre x n ∣ - ∣ centre y n ∣ ∣ < ε j
  → ∣ sinDiaShared (sinDiaBase x y) x n - sinDiaShared (sinDiaBase x y) y n ∣
    ≤ ε j * sinDiaSumPair x y
sinDiaMidB x y n j h =
  let B = sinDiaBase x y
      q = ∣ centre x n ∣
      r = ∣ centre y n ∣
      T = 3 +ℕ B +ℕ n
      S = sinDiaSumConst B
      q≤B = ≤-trans (centre≤cosBoundN x n)
        (embed-mono-≤ (NP.m≤m⊔n (cosBoundN x) (cosBoundN y)))
      r≤B = ≤-trans (centre≤cosBoundN y n)
        (embed-mono-≤ (NP.m≤n⊔m (cosBoundN x) (cosBoundN y)))
  in ≤-trans
    (sinDiaMidSym q r (0≤∣p∣ (centre x n)) (0≤∣p∣ (centre y n)) B q≤B r≤B T
      (1≤cosDiaTB B n))
    (*-mono-≤-nonNeg {a = ∣ q - r ∣} {a' = ε j} {b = S} {b' = S}
      (0≤∣p∣ (q - r)) (<⇒≤ h) (0≤sinDiaSumConst B) ≤-refl)

-- The combined tail constant.
--
-- 合并的尾常数。
sinDiaTailSum : (x y : RealI) → ℚ
sinDiaTailSum x y = sinDiaTailConst x + sinDiaTailConst y

-- The combined tail constant is non-negative.
--
-- 合并的尾常数非负。
0≤sinDiaTailSum : (x y : RealI) → 0ℚ ≤ sinDiaTailSum x y
0≤sinDiaTailSum x y =
  0≤sum (sinDiaTailConst x) (sinDiaTailConst y)
    (0≤sinDiaTailConst x) (0≤sinDiaTailConst y)

-- The right side is measured from the shared middle at its own centre.
--
-- 右侧以自身中心的公共中段为基准度量。
sinDiaTailY : (x y : RealI) (n : ℕ)
  → ∣ sinDiaShared (sinDiaBase x y) y n - sinDiaTerm y n ∣
    ≤ sinDiaTailConst y * recipPow2 n
sinDiaTailY x y n =
  ≤-trans
    (≤-reflexive (sym (abs-swap (sinDiaTerm y n) (sinDiaShared (sinDiaBase x y) y n))))
    (sinDiaExtend x y y (NP.m≤n⊔m (cosBoundN x) (cosBoundN y)) n)

-- The middle gap falls below the shared sum bound plus one tail.
--
-- 中段差落在公共和界加一段尾巴之下。
sinDiaMidPart : (x y : RealI) (n j : ℕ)
  → ∣ centre x n - centre y n ∣ < ε j
  → ∣ sinDiaShared (sinDiaBase x y) x n - sinDiaTerm y n ∣
    ≤ ε j * sinDiaSumPair x y + sinDiaTailConst y * recipPow2 n
sinDiaMidPart x y n j h =
  ≤-trans
    (tri-diff (sinDiaShared (sinDiaBase x y) x n)
      (sinDiaShared (sinDiaBase x y) y n) (sinDiaTerm y n))
    (+-mono-≤
      (sinDiaMidB x y n j (≤-<-trans (abs-lip (centre x n) (centre y n)) h))
      (sinDiaTailY x y n))

-- The diagonal gap splits into the two halves around the shared middle.
--
-- 对角差拆成围绕公共中段的两半。
sinDiaCongGapA : (x y : RealI) (n : ℕ)
  → ∣ sinDiaTerm x n - sinDiaTerm y n ∣
    ≤ ∣ sinDiaTerm x n - sinDiaShared (sinDiaBase x y) x n ∣
      + ∣ sinDiaShared (sinDiaBase x y) x n - sinDiaTerm y n ∣
sinDiaCongGapA x y n =
  tri-diff (sinDiaTerm x n) (sinDiaShared (sinDiaBase x y) x n) (sinDiaTerm y n)

-- The two halves combine into a tail sum and a scaled middle gap.
--
-- 两半合并成尾和与缩放的中段差。
sinDiaCongGapB : (x y : RealI) (n j : ℕ)
  → ∣ centre x n - centre y n ∣ < ε j
  → ∣ sinDiaTerm x n - sinDiaShared (sinDiaBase x y) x n ∣
      + ∣ sinDiaShared (sinDiaBase x y) x n - sinDiaTerm y n ∣
    ≤ sinDiaTailSum x y * recipPow2 n + ε j * sinDiaSumPair x y
sinDiaCongGapB x y n j h =
  ≤-trans
    (+-mono-≤
      (sinDiaExtend x y x (NP.m≤m⊔n (cosBoundN x) (cosBoundN y)) n)
      (sinDiaMidPart x y n j h))
    (≤-reflexive (sym (cosDiaShuffle (sinDiaTailConst x) (sinDiaTailConst y)
      (recipPow2 n) (ε j * sinDiaSumPair x y))))

-- The diagonal sine gap is bounded by the combined tail and the middle gap.
--
-- 对角正弦差由合并尾项与中段差界住。
sinDiaCongGap : (x y : RealI) (n j : ℕ)
  → ∣ centre x n - centre y n ∣ < ε j
  → ∣ sinDiaTerm x n - sinDiaTerm y n ∣
    ≤ sinDiaTailSum x y * recipPow2 n + ε j * sinDiaSumPair x y
sinDiaCongGap x y n j h =
  ≤-trans (sinDiaCongGapA x y n) (sinDiaCongGapB x y n j h)

-- The precision modulus of the combined tail bound.
--
-- 合并尾界的精度模数。
sinDiaCongRhoΣ : (x y : RealI) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n → sinDiaTailSum x y * recipPow2 n < ε k)
sinDiaCongRhoΣ x y k =
  recipPow2-bound (sinDiaTailSum x y) (0≤sinDiaTailSum x y) k

-- The modulus itself.
--
-- 模数本体。
sinDiaCongRhoN : (x y : RealI) (k : ℕ) → ℕ
sinDiaCongRhoN x y k = proj₁ (sinDiaCongRhoΣ x y k)

-- From the modulus on, the combined tail bound falls below the precision.
--
-- 自模数起，合并尾界落在精度之下。
sinDiaCongRho : (x y : RealI) (n k : ℕ) → sinDiaCongRhoN x y k ≤ℕ n
  → sinDiaTailSum x y * recipPow2 n < ε k
sinDiaCongRho x y n k = proj₂ (sinDiaCongRhoΣ x y k) n

-- The level at which the two representatives are compared, chosen so
-- that the scaled sum bound falls below half the precision.
--
-- 代表比较所取层，使缩放和界落在一半精度之下。
abstract
  sinDiaCongShrink : (x y : RealI) (k : ℕ)
    → Σ ℕ (λ j → ε j * sinDiaSumPair x y < ε (suc (2 *ℕ k)))
  sinDiaCongShrink x y k =
    rat-shrink (sinDiaSumPair x y) (0≤sinDiaSumPair x y)
      (ε (suc (2 *ℕ k))) (0<ε (suc (2 *ℕ k)))

-- The comparison level.
--
-- 比较层数。
sinDiaCongJ : (x y : RealI) (k : ℕ) → ℕ
sinDiaCongJ x y k = proj₁ (sinDiaCongShrink x y k)

-- The middle gap falls below one half of the precision at that level.
--
-- 中段差在该层落在一半精度之下。
sinDiaCongEps : (x y : RealI) (k : ℕ)
  → ε (sinDiaCongJ x y k) * sinDiaSumPair x y < ε (suc (2 *ℕ k))
sinDiaCongEps x y k = proj₂ (sinDiaCongShrink x y k)

-- The gap sits strictly under the doubled half precision.
--
-- 该差严格落在双份半精度之下。
sinDiaCongHalf : (x y : RealI) (n k : ℕ)
  → ∣ centre x n - centre y n ∣ < ε (sinDiaCongJ x y k)
  → sinDiaCongRhoN x y (suc (2 *ℕ k)) ≤ℕ n
  → ∣ sinDiaTerm x n - sinDiaTerm y n ∣
    < ε (suc (2 *ℕ k)) + ε (suc (2 *ℕ k))
sinDiaCongHalf x y n k h N≤n =
  ≤-<-trans
    (sinDiaCongGap x y n (sinDiaCongJ x y k) h)
    (+-mono-< (sinDiaCongRho x y n (suc (2 *ℕ k)) N≤n) (sinDiaCongEps x y k))

-- The gap is under the target precision.
--
-- 该差落在目标精度之下。
sinDiaCongBound : (x y : RealI) (n k : ℕ)
  → ∣ centre x n - centre y n ∣ < ε (sinDiaCongJ x y k)
  → sinDiaCongRhoN x y (suc (2 *ℕ k)) ≤ℕ n
  → ∣ sinDiaTerm x n - sinDiaTerm y n ∣ < ε k
sinDiaCongBound x y n k h N≤n =
  <-≤-trans (sinDiaCongHalf x y n k h N≤n) (≤-reflexive (ε-half k))

-- The diagonal sine sequences respect the real equality.
--
-- 对角正弦序列尊重实数相等。
sinDiaSeq-cong : (x y : RealI) → x ≈ℝ y → sinDiaSeq x ≈ sinDiaSeq y
sinDiaSeq-cong x y x≈y k =
  let j = sinDiaCongJ x y k
      Nb = sinDiaCongRhoN x y (suc (2 *ℕ k))
      Na = proj₁ (x≈y j)
      N = Nb ⊔ Na
  in N , λ n N≤n →
    s≈-from-abs (sinDiaTerm x n) (sinDiaTerm y n) k
      (sinDiaCongBound x y n k
        (proj₂ (x≈y j) n (NP.≤-trans (NP.m≤n⊔m Nb Na) N≤n))
        (NP.≤-trans (NP.m≤m⊔n Nb Na) N≤n))

-- The diagonal sine respects the real equality.
--
-- 对角正弦尊重实数相等。
sinDia-cong : (x y : RealI) → x ≈ℝ y → sinDia x ≈ℝ sinDia y
sinDia-cong x y x≈y = cauchy→realI-cong (sinDiaSeq-cong x y x≈y)

------------------------------------------------------------------------
-- The diagonal sine as a setoid endomorphism
--
-- 对角正弦作为 setoid 自同态

-- The diagonal sine, packaged with its compatibility proof as a standard
-- setoid homomorphism. The bare function is not a morphism of the real
-- setoid.
--
-- 对角正弦连同其相容性证明打包为标准 setoid 同态。
-- 裸函数不是实数 setoid 的态射。
sinOp : SetoidHomomorphism RealSetoid RealSetoid
sinOp = record
  { ⟦_⟧ = sinDia
  ; isRelHomomorphism = record { cong = λ {x} {y} → sinDia-cong x y }
  }
