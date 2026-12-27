------------------------------------------------------------------------
-- The sampling range of the arctangent of one
--
-- 一的反正切的采样区间
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.AtanOneRange where

open import Data.Nat using (ℕ; suc)
import Data.Nat as NB
import Data.Nat.Properties as NP
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational using (0ℚ; 1ℚ; _≤_)
open import Data.Rational.Properties using (≤-trans; ≤-reflexive)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Base.RationalRing using (0≤1)
open import Real using (CauchySeq)
open import Real.CauchyToInterval using
  (K; K-dom; M; cauchy→realI; centre-cauchy→realI; μ≤M)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using
  (altSum-bounds; atan-pair; atanTerm; atanTerm-dec; atanTerm-nonNeg
  ; atanTerm-zero)
open import Real.Interval.CentreBound using (centre-lower)
open import Real.Interval.Pi.Core using (atan1; atanPartial; sample; one-le-one)
open import Real.Interval.Trig.AtanCentre using (AtanDom; atanSeqNest)
open import Real.Interval.Trig.AtanCos using (atan1-l-nonNeg)
open import Real.Interval.Reasoning.Nat using (beginℕ≤_; _≤ℕ⟨_⟩_; _≤ℕ∎)
open import Real.IntervalEquiv using (centre)

-- The centre of the arctangent of one is non-negative at every level: the
-- first lower endpoint is non-negative and the lower endpoint only rises.
--
-- 一的反正切的中心在每个层级都非负：首层下端点非负，且下端点逐层不减。
0≤centre-atan1 : (n : ℕ) → 0ℚ ≤ centre atan1 n
0≤centre-atan1 n = ≤-trans atan1-l-nonNeg (centre-lower atan1 n)

-- The alternating bounds at the modulus of the current level, stated
-- separately so that the two components are projected from one use.
--
-- 当前层级模数处的交错界，单独成条，两条分量由同一次使用投出。
atanRawBounds : (n : ℕ)
  → (0ℚ ≤ atanPartial (M sample n))
  × (atanPartial (M sample n) ≤ atanTerm 1ℚ 0)
atanRawBounds n =
  altSum-bounds (atanTerm 1ℚ)
    (atanTerm-dec 1ℚ 0≤1 one-le-one)
    (atanTerm-nonNeg 1ℚ 0≤1) (M sample n)

-- The plain samples of the arctangent of one stay in the unit interval: the
-- alternating bounds give non-negativity and the bound at the first term,
-- which is one.
--
-- 一的反正切的原样采样落在单位区间：交错界给非负性与首项处的界，而首项为一。
atanPartial-01 : (n : ℕ)
  → 0ℚ ≤ atanPartial (M sample n) × atanPartial (M sample n) ≤ 1ℚ
atanPartial-01 n =
  proj₁ (atanRawBounds n)
  , ≤-trans (proj₂ (atanRawBounds n)) (≤-reflexive (atanTerm-zero 1ℚ))

-- The sampling level of a late enough index again dominates the index: the
-- modulus of the plain samples sits at the sampled precision, which is at
-- least the index itself.
--
-- 足够靠后的下标其采样层仍支配该下标：原样采样的模数落在采样精度处，而采样
-- 精度不低于下标本身。
late : (k n : ℕ) → suc k NB.≤ n → suc k NB.≤ M sample n
late k n h =
  beginℕ≤
    suc k
      ≤ℕ⟨ h ⟩
    n
      ≤ℕ⟨ K-dom n ⟩
    K n
      ≤ℕ⟨ NP.m≤n⇒m≤1+n NP.≤-refl ⟩
    suc (K n)
      ≤ℕ⟨ μ≤M sample n ⟩
    M sample n
      ≤ℕ∎

-- The plain samples of the arctangent of one form a Cauchy sequence: the
-- modulus is the level itself, and the pair bound of the arctangent series
-- applies once the sampled depth is past the level.
--
-- 一的反正切的原样采样构成 Cauchy 序列：模数即层级本身，采样深度越过该层后
-- 反正切级数的两项界即可用。
atanRawSeq : CauchySeq
atanRawSeq = record
  { f = λ n → atanPartial (M sample n)
  ; μ = λ k → suc k
  ; cauchy = λ k n m h1 h2 →
      atan-pair 1ℚ 0≤1 one-le-one k (M sample n) (M sample m)
        (late k n h1) (late k m h2)
  }

-- The arctangent sampled at the arctangent of one: the arctangent is applied
-- layer by layer to the plain samples of atan one, and the bounds of those
-- samples are exactly the interface of the nested assembly.
--
-- 一处的反正切处取样的反正切：逐层把反正切作用在一处反正切的原样采样上，而该
-- 采样的界正合嵌套装配的接口。
atanAtAtan1Seq : CauchySeq
atanAtAtan1Seq =
  atanSeqNest atanRawSeq (λ n → proj₁ (atanPartial-01 n))
    (λ n → proj₂ (atanPartial-01 n))

-- The interval real of that sequence, closing the Cauchy layer of the real
-- level arctangent at atan one.
--
-- 该序列的区间实数，收口一处反正切处实数层反正切的 Cauchy 层。
atanOfAtan1 : RealI
atanOfAtan1 = cauchy→realI atanAtAtan1Seq

-- The centre of the arctangent of one is exactly its plain sample.
--
-- 一的反正切的中心恰是其原样采样。
centre-atan1 : (n : ℕ) → centre atan1 n ≡ atanPartial (M sample n)
centre-atan1 n = centre-cauchy→realI sample n

-- The arctangent of one lies in the domain of the levelwise arctangent: the
-- centre is non-negative by the first endpoint, and at most one by the plain
-- sample bound.
--
-- 一的反正切落在逐层反正切的定义域内：中心由首层端点非负，由原样采样的界不
-- 超过一。
atan1-dom : AtanDom atan1
atan1-dom =
  0≤centre-atan1
  , (λ n → ≤-trans (≤-reflexive (centre-atan1 n)) (proj₂ (atanPartial-01 n)))
