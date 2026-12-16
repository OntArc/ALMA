------------------------------------------------------------------------
-- Cauchy step, modulus and absolute closeness of the cosine base
--
-- 余弦底数序列的柯西步、模数与绝对接近
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosBase where

open import Data.Nat using (ℕ; zero; suc; _^_; _≥_; z≤n; s≤s)
  renaming (_*_ to _*ℕ_; _+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _-_; _+_; _*_; ∣_∣; Positive) renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-<-trans; <⇒≤; +-mono-≤; neg-antimono-≤; ∣-p∣≡∣p∣
  ; ∣p*q∣≡∣p∣*∣q∣; +-comm; ≤-reflexive; *-zeroˡ; 0≤∣p∣; *-assoc; *-comm
  ; *-distribʳ-+; 0≤p⇒∣p∣≡p; *-identityʳ; positive⁻¹; 1/pos⇒pos)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂)

open import Base.RationalRing using (neg-sub; neg-0; *ʳ-sub; 0≤1)
open import Real using
  (ε; 0<ε; CauchySeq; embed; 2ℚ; embed-mono-≤; embed-*-hom; embed-+-hom; 0≤embed)
open import Real.IntervalEquiv using
  (node; l; u; width; width-n; recipPow2; centre; recip≤1; l≤u; 1≤embed-suc)
open import Real.Interval using (RealI)
open import Real.Interval.Bounded using (bound)
open import Real.Interval.CloseEquiv using (abs-of-lt)
open import Real.Interval.Exp.Factorial using
  (prod; invProd; prod-nonZero;term-factorial; invProd-nonNeg)
open import Real.Interval.Kit using
  (0≤diff; recipPow2-bound; *-mono-≤-nonNeg; abs-swap; powQ-nonNeg
  ; sub-lt-add; diff-lt; powQ-mono; powQ-diff-abs)
open import Real.Interval.Order using (u-mono'; l-mono')
open import Real.Interval.Rational using (powQ; powQ-suc)
open import Real.Interval.RegTendsto using (ε-suc-strict)
open import Real.Interval.Reasoning
open import Real.Interval.Trig.Term using (cosAbs; cosIdx)
open import Real.Interval.Trig.RepBound using (centre-abs≤bound)

------------------------------------------------------------------------
-- Width of a level
--
-- 一层的宽度

-- The level-zero width is non-negative.
--
-- 零层宽度非负。
0≤width0 : (x : RealI) → 0ℚ ≤ width x 0
0≤width0 x = 0≤diff (l≤u x 0)

------------------------------------------------------------------------
-- The base sequence is Cauchy
--
-- 底数序列柯西

-- Lower endpoints at two comparable levels differ by at most a width.
--
-- 两个可比层上的下端点之差不超过一个宽度。
l-diff≤width : (x : RealI) (n m : ℕ) → n ≤ℕ m →
  l x m - l x n ≤ width x n
l-diff≤width x n m n≤m =
  +-mono-≤ (≤-trans (l≤u x m) (u-mono' x n≤m)) ≤-refl

-- The same difference is bounded by the geometric model at the lower level.
--
-- 同一差值由低层的几何模型控制。
l-diff≤geo : (x : RealI) (n m : ℕ) → n ≤ℕ m →
  l x m - l x n ≤ width x 0 * recipPow2 n
l-diff≤geo x n m n≤m = ≤-trans (l-diff≤width x n m n≤m) (width-n x n)

-- A geometric threshold turns the difference into the cosine tolerance.
--
-- 几何阈值把该差值压到余弦容差之下。
base-diff-lt : (x : RealI) (j n m : ℕ) → n ≤ℕ m →
  width x 0 * recipPow2 n < ε j →
  l x m - l x n < ε j
base-diff-lt x j n m n≤m h = ≤-<-trans (l-diff≤geo x n m n≤m) h

------------------------------------------------------------------------
-- The modulus
--
-- 模数

-- The geometric threshold for a cosine tolerance index.
--
-- 给定余弦容差下标时的几何阈值。
cos-base-mod : (x : RealI) (j : ℕ) → Σ ℕ (λ N → ∀ n → N ≤ℕ n →
  width x 0 * recipPow2 n < ε j)
cos-base-mod x j = recipPow2-bound (width x 0) (0≤width0 x) j

-- The same threshold bounds the oriented difference of lower endpoints.
--
-- 同一阈值给出下端点定向差的界。
base-diff-mod : (x : RealI) (j : ℕ) → Σ ℕ (λ N → ∀ n m → N ≤ℕ n → n ≤ℕ m →
  l x m - l x n < ε j)
base-diff-mod x j =
  proj₁ (cos-base-mod x j) ,
  (λ n m N≤n n≤m →
    base-diff-lt x j n m n≤m (proj₂ (cos-base-mod x j) n N≤n))

------------------------------------------------------------------------
-- Absolute closeness of two lower endpoints
--
-- 两个下端点的绝对接近

-- For an ordered pair the absolute difference is inside the tolerance.
--
-- 对有序的一对，绝对差落在容差之内。
l-abs≤ : (x : RealI) (j n m : ℕ) → n ≤ℕ m →
  width x 0 * recipPow2 n < ε j →
  ∣ l x n - l x m ∣ ≤ ε j
l-abs≤ x j n m n≤m h =
  abs-of-lt (ε j) (l x n) (l x m)
    (sub-lt-add (l x n) (l x m) (ε j)
      (diff-lt (l x n) (l x m) j (l-mono' x n≤m)))
    (sub-lt-add (l x m) (l x n) (ε j) (base-diff-lt x j n m n≤m h))

-- The unordered case splits on which index is smaller.
--
-- 无序情形按哪个下标更小分支。
cos-base-abs-go : (x : RealI) (j : ℕ) (N : ℕ)
  (w : ∀ n → N ≤ℕ n → width x 0 * recipPow2 n < ε j)
  (n m : ℕ) → N ≤ℕ n → N ≤ℕ m → n ≤ℕ m ⊎ m ≤ℕ n →
  ∣ l x n - l x m ∣ ≤ ε j
cos-base-abs-go x j N w n m N≤n N≤m (inj₁ n≤m) =
  l-abs≤ x j n m n≤m (w n N≤n)
cos-base-abs-go x j N w n m N≤n N≤m (inj₂ m≤n) =
  begin≤
    ∣ l x n - l x m ∣
      ≈⟨ abs-swap (l x n) (l x m) ⟩
    ∣ l x m - l x n ∣
      ≤⟨ l-abs≤ x j m n m≤n (w m N≤m) ⟩
    ε j
  ≤∎

-- Every pair past the threshold is absolutely close.
--
-- 阈值之后的每一对都绝对接近。
cos-base-abs : (x : RealI) (j : ℕ) → Σ ℕ (λ N → ∀ n m → N ≤ℕ n → N ≤ℕ m →
  ∣ l x n - l x m ∣ ≤ ε j)
cos-base-abs x j =
  proj₁ (cos-base-mod x j) ,
  (λ n m N≤n N≤m →
    cos-base-abs-go x j (proj₁ (cos-base-mod x j)) (proj₂ (cos-base-mod x j))
      n m N≤n N≤m (NP.≤-total n m))

------------------------------------------------------------------------
-- The base sequence as a Cauchy sequence
--
-- 底数序列作为柯西序列

-- The modulus of the base sequence at level k.
--
-- 底数序列在第 k 层的模数。
cos-base-mu : (x : RealI) (k : ℕ) → ℕ
cos-base-mu x k = proj₁ (cos-base-abs x (suc k))

-- The base sequence is Cauchy at the modulus read off from the absolute
-- closeness threshold.
--
-- 底数序列在绝对接近阈值读出的模数下是柯西的。
cos-base-cauchy : (x : RealI) (k n m : ℕ)
  → n ≥ cos-base-mu x k → m ≥ cos-base-mu x k
  → ∣ l x n - l x m ∣ < ε k
cos-base-cauchy x k n m n≥ m≥ =
  ≤-<-trans (proj₂ (cos-base-abs x (suc k)) n m n≥ m≥) (ε-suc-strict k)

-- The lower endpoints of a reals interval form a Cauchy sequence, with the
-- modulus read off from the absolute closeness threshold.
--
-- 实数区间各层的下端点构成柯西序列，模数取自绝对接近的阈值。
cos-base-seq : (x : RealI) → CauchySeq
cos-base-seq x = record
  { f = λ n → l x n
  ; μ = cos-base-mu x
  ; cauchy = cos-base-cauchy x
  }

------------------------------------------------------------------------
-- Domain premises for the cosine base
--
-- 余弦底数的域前提

-- A uniform bound of two caps the absolute centre at two.
--
-- 一致界不超过二时，中心绝对值也不超过二。
abs-centre≤two : (x : RealI) (n : ℕ) → bound x ≤ 2ℚ →
  ∣ centre x n ∣ ≤ 2ℚ
abs-centre≤two x n xb = ≤-trans (centre-abs≤bound x n) xb

-- Cosine terms of two bases below two differ by the geometric multiple
-- of the gap, divided by the factorial of the index.
--
-- 二以下两底数的余弦项之差由间隙的几何倍除以阶乘控制。
cosAbs-diff-abs : (q r d : ℚ) (0≤r : 0ℚ ≤ r) (r≤q : r ≤ q) (q≤2 : q ≤ 2ℚ)
                (qrd : q - r ≤ d) (n : ℕ) →
                ∣ cosAbs q n - cosAbs r n ∣
                ≤ embed ((cosIdx n +ℕ 2) *ℕ 2 ^ cosIdx n) * d
                  * invProd (cosIdx n)
cosAbs-diff-abs q r d 0≤r r≤q q≤2 qrd n =
  begin≤ ∣ cosAbs q n - cosAbs r n ∣
    ≈⟨ cong₂ (λ a b → ∣ a - b ∣)
        (term-factorial q (cosIdx n)) (term-factorial r (cosIdx n)) ⟩
  ∣ powQ q (cosIdx n) * invProd (cosIdx n)
    - powQ r (cosIdx n) * invProd (cosIdx n) ∣
    ≈⟨ cong ∣_∣ (sym (*ʳ-sub (powQ q (cosIdx n)) (powQ r (cosIdx n))
        (invProd (cosIdx n)))) ⟩
  ∣ (powQ q (cosIdx n) - powQ r (cosIdx n)) * invProd (cosIdx n) ∣
    ≈⟨ ∣p*q∣≡∣p∣*∣q∣ (powQ q (cosIdx n) - powQ r (cosIdx n))
        (invProd (cosIdx n)) ⟩
  ∣ powQ q (cosIdx n) - powQ r (cosIdx n) ∣ * ∣ invProd (cosIdx n) ∣
    ≈⟨ cong (λ z →
          ∣ powQ q (cosIdx n) - powQ r (cosIdx n) ∣ * z)
        (0≤p⇒∣p∣≡p (invProd-nonNeg (cosIdx n))) ⟩
  ∣ powQ q (cosIdx n) - powQ r (cosIdx n) ∣ * invProd (cosIdx n)
    ≤⟨ *-mono-≤-nonNeg
        (0≤∣p∣ (powQ q (cosIdx n) - powQ r (cosIdx n)))
        (powQ-diff-abs q r d 0≤r r≤q q≤2 qrd (cosIdx n))
        (invProd-nonNeg (cosIdx n)) (≤-refl {x = invProd (cosIdx n)}) ⟩
  (embed ((cosIdx n +ℕ 2) *ℕ 2 ^ cosIdx n) * d) * invProd (cosIdx n)
  ≤∎
