------------------------------------------------------------------------
-- The two logarithms agree above one
--
-- 两个对数在一以上一致
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Log.Bridge where

open import Data.Product using (_,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_)
open import Data.Rational.Properties using (≤-reflexive; <⇒≤; <-cmp)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Base.RationalRing using (0<1)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-refl)
open import Real.Interval.Exp.Full using (expq-total; expq-total-nonNeg)
import Real.Interval.Log.Core as LogCore
import Real.Interval.Log.Full as LogFull
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-resp-≈; ≤ℝ-antisym; <⇒≤ℝ; <-≤ℝ-trans)
open import Real.Interval.OrderLaws using (≈-<-resp)

------------------------------------------------------------------------
-- One is positive, so one below y makes y positive
--
-- 一为正，故一低于 y 时 y 为正

-- A point above one is positive.
--
-- 大于一的点为正。
unit-positive : (y : RealI) → 1ℝ <ℝ y → 0ℝ <ℝ y
unit-positive y 1<y =
  <-≤ℝ-trans (0<embedℚ 1ℚ 0<1) (<⇒≤ℝ 1<y)

------------------------------------------------------------------------
-- The core logarithm is non-negative above one
--
-- 一以上的核心对数非负

-- Zero is a member of the core cut and the logarithm bounds every member,
-- so the embedded zero lies below the logarithm, and the left endpoint is
-- definitionally the real zero.
--
-- 零是核心割的成员，对数从上界住每个成员，故嵌入的零落在对数之下，
-- 而左端点定义上就是实零。
core-nonNeg : (y : RealI) (1<y : 1ℝ <ℝ y) → 0ℝ ≤ℝ LogCore.logℝ y 1<y
core-nonNeg y 1<y =
  ≤ℝ-resp-≈ ≈ℝ-refl ≈ℝ-refl
    (LogCore.log-upper y 1<y (embedℚ 0ℚ) (LogCore.P-0 y 1<y))

------------------------------------------------------------------------
-- A core member lies below the total logarithm
--
-- 核心割的成员落在全对数之下

-- The member's exponential is compared with the total exponential at the
-- same point, the comparison is carried to y, and the total logarithm
-- bounds the embedded point from above.
--
-- 成员的指数与全指数在同一点比较，比较搬到 y 上，再由全对数从上界住
-- 该嵌入点。
core-upper :
  (y : RealI) (1<y : 1ℝ <ℝ y) (x : RealI) →
  LogCore.P y 1<y x → x ≤ℝ LogFull.logℝ-total y (unit-positive y 1<y)
core-upper y 1<y x (q , 0≤q , x≈q , eq<y) =
  ≤ℝ-resp-≈ (≈ℝ-sym x≈q) ≈ℝ-refl
    (LogFull.log-total-member y (unit-positive y 1<y) q
      (≈-<-resp (≈ℝ-sym (expq-total-nonNeg q 0≤q)) eq<y))

------------------------------------------------------------------------
-- A total member with a non-negative point lies below the core logarithm
--
-- 非负点的全割成员落在核心对数之下

-- A point equivalent to a positive exponent below the argument lies below the logarithm.
--
-- 等价于低于自变量的正指数的点，不超过该点的对数。
total-upper-pos :
  (y : RealI) (1<y : 1ℝ <ℝ y) (q : ℚ) (0≤q : 0ℚ ≤ q) (x : RealI) →
  x ≈ℝ embedℚ q → expq-total q <ℝ y
  → x ≤ℝ LogCore.logℝ y 1<y
total-upper-pos y 1<y q 0≤q x x≈q eq<y =
  ≤ℝ-resp-≈ (≈ℝ-sym x≈q) ≈ℝ-refl
    (LogCore.log-upper y 1<y (embedℚ q)
      (LogCore.log-member y 1<y q 0≤q
        (≈-<-resp (expq-total-nonNeg q 0≤q) eq<y)))

------------------------------------------------------------------------
-- A total member with a negative point lies below the core logarithm
--
-- 负点的全割成员落在核心对数之下

-- The embedded point is below zero and zero is below the core logarithm,
-- so the point is below the logarithm; the member is transported across
-- its own equality.
--
-- 嵌入点低于零，零低于核心对数，故该点低于对数；成员再跨其自身的
-- 等式搬过去。
total-upper-neg :
  (y : RealI) (1<y : 1ℝ <ℝ y) (q : ℚ) (q<0 : q < 0ℚ) (x : RealI) →
  x ≈ℝ embedℚ q → expq-total q <ℝ y
  → x ≤ℝ LogCore.logℝ y 1<y
total-upper-neg y 1<y q q<0 x x≈q _ =
  ≤ℝ-resp-≈ (≈ℝ-sym x≈q) ≈ℝ-refl
    (≤ℝ-trans (<⇒≤ℝ (embedℚ-mono q 0ℚ q<0)) (core-nonNeg y 1<y))

------------------------------------------------------------------------
-- Sign case analysis for a total member
--
-- 全割成员的符号分案

-- The upper bound holds in each trichotomy case on the exponent.
--
-- 上界在指数的每种三分情形下都成立。
total-upper-case :
  (y : RealI) (1<y : 1ℝ <ℝ y) (x : RealI) (q : ℚ) →
  x ≈ℝ embedℚ q → expq-total q <ℝ y →
  Tri (0ℚ < q) (0ℚ ≡ q) (q < 0ℚ) → x ≤ℝ LogCore.logℝ y 1<y
total-upper-case y 1<y x q x≈q eq<y (tri< 0<q _ _) =
  total-upper-pos y 1<y q (<⇒≤ 0<q) x x≈q eq<y
total-upper-case y 1<y x q x≈q eq<y (tri≈ _ 0≡q _) =
  total-upper-pos y 1<y q (≤-reflexive 0≡q) x x≈q eq<y
total-upper-case y 1<y x q x≈q eq<y (tri> _ _ q<0) =
  total-upper-neg y 1<y q q<0 x x≈q eq<y

------------------------------------------------------------------------
-- Every total member lies below the core logarithm
--
-- 全割的每个成员落在核心对数之下

-- Every point of the predicate lies below the logarithm.
--
-- 谓词中的每一点都不超过该对数。
total-upper :
  (y : RealI) (1<y : 1ℝ <ℝ y) (x : RealI) →
  LogFull.P y (unit-positive y 1<y) x → x ≤ℝ LogCore.logℝ y 1<y
total-upper y 1<y x (q , x≈q , eq<y) =
  total-upper-case y 1<y x q x≈q eq<y (<-cmp 0ℚ q)

------------------------------------------------------------------------
-- The two suprema coincide
--
-- 两个上确界重合

-- The core logarithm is below the total one, by its least upper bound.
--
-- 核心对数低于全对数，由其上确界最小性给出。
core≤full : (y : RealI) (1<y : 1ℝ <ℝ y) →
  LogCore.logℝ y 1<y ≤ℝ LogFull.logℝ-total y (unit-positive y 1<y)
core≤full y 1<y =
  LogCore.log-least y 1<y (LogFull.logℝ-total y (unit-positive y 1<y))
    (core-upper y 1<y)

-- The total logarithm is below the core one, by its least upper bound.
--
-- 全对数低于核心对数，由其上确界最小性给出。
full≤core : (y : RealI) (1<y : 1ℝ <ℝ y) →
  LogFull.logℝ-total y (unit-positive y 1<y) ≤ℝ LogCore.logℝ y 1<y
full≤core y 1<y =
  LogFull.log-total-least y (unit-positive y 1<y) (LogCore.logℝ y 1<y)
    (total-upper y 1<y)

-- Antisymmetry of the non-strict order turns the two bounds into equality.
--
-- 非严格序的反对称性把两条界变成等式。
log-total≈core : (y : RealI) (1<y : 1ℝ <ℝ y) →
  LogFull.logℝ-total y (unit-positive y 1<y) ≈ℝ LogCore.logℝ y 1<y
log-total≈core y 1<y = ≈ℝ-sym (≤ℝ-antisym (core≤full y 1<y) (full≤core y 1<y))
