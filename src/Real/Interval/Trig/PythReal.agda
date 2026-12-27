------------------------------------------------------------------------
-- The Pythagorean identity for the diagonal pair
--
-- 对角一对的勾股恒等式
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.PythReal where

open import Data.Nat using (ℕ) renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _<_; _≤_; _+_; _-_; _*_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-<-trans; <⇒≤; +-mono-≤; <-respˡ-≡; ∣p+q∣≤∣p∣+∣q∣)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; sym; trans)

open import Base.RationalRing using (sub-add-split)
open import Real using (ε; half; 2ℚ)
open import Real.CauchyToInterval using (point)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (1ℝ; _+ℝ_)
open import Real.Interval.AbsMul using (term1')
open import Real.Interval.Bounded using (bound)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using (0≤half; recipPow2-bound)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.Node using
  (0≤width-n; mul-nonNeg; centre-add; centre-1ℝ)
open import Real.Interval.Rational using (diff-chain)
open import Real.Interval.Reasoning using (begin≤_; _≤∎; _≈⟨_⟩_; _≤⟨_⟩_)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Nat using (beginℕ≤_; _≤ℕ⟨_⟩_; _≤ℕ∎)
open import Real.Interval.Trig.CosDiag using (cosDia)
open import Real.Interval.Trig.CosDiagPoint using (cosDiaPoint≈cosqW)
open import Real.Interval.Trig.DiaSqCentre using (diaSqLevel)
open import Real.Interval.Trig.Limit using (ε-level; ε-triple)
open import Real.Interval.Trig.Order using (cosqW)
import Real.Interval.Trig.Pythagoras as SSL
open import Real.Interval.Trig.SinDiaReal using (sinDia)
open import Real.Interval.Trig.SinPoint using (sinDiaPoint≈sinqW)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.IntervalEquiv using (centre; width)

------------------------------------------------------------------------
-- The square of a real number
--
-- 实数的平方

-- The centre of a square, taken at the layer itself, is the product of the
-- two doubled centres up to a geometrically decaying gap. The constant is
-- the square of the layer-zero width, halved.
--
-- 平方在自身层上的中心，与两个二倍下标中心之积相差一个几何衰减的差。常数取
-- 零层宽度之平方的一半。
sqCentreGap : (y : RealI) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (y *ℝ y) n - centre y (n +ℕ n) * centre y (n +ℕ n) ∣ < ε k)
sqCentreGap y k =
  let
    w = width y 0
    C = w * w * half
    0≤C : 0ℚ ≤ C
    0≤C = mul-nonNeg {w * w} {half}
      (mul-nonNeg {w} {w} (0≤width-n y 0) (0≤width-n y 0)) 0≤half
    N , bound = recipPow2-bound C 0≤C k
  in N , λ n N≤n → ≤-<-trans (term1' y y n) (bound n N≤n)

------------------------------------------------------------------------
-- The identity at rational points
--
-- 有理点上的恒等式

-- At a rational point of the width-two window, the square sum of the
-- diagonal cosine and sine is one. Both squares are carried to the window
-- layer by the point bridges, where the Pythagorean identity already holds.
--
-- 在宽度二窗口的有理点上，对角余弦与对角正弦的平方和等于一。
-- 两个平方各经点桥搬到窗口层，那里已成立勾股恒等式。
pyth-point : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → cosDia (point q) *ℝ cosDia (point q)
    +ℝ sinDia (point q) *ℝ sinDia (point q) ≈ℝ 1ℝ
pyth-point q 0≤q q≤2 =
  beginℝ
    cosDia (point q) *ℝ cosDia (point q)
      +ℝ sinDia (point q) *ℝ sinDia (point q)
  ≈ℝ⟨ +ℝ-cong (*ℝ-cong c-bridge c-bridge) (*ℝ-cong s-bridge s-bridge) ⟩
    cosqW q 0≤q q≤2 *ℝ cosqW q 0≤q q≤2
      +ℝ sinqW q 0≤q q≤2 *ℝ sinqW q 0≤q q≤2
  ≈ℝ⟨ SSL.SumSqAt.pyth q 0≤q q≤2 ⟩
    1ℝ
  ∎ℝ

  where
  -- 余弦与正弦在点上的读出桥。
  --
  -- The point bridges for the cosine and the sine.
  c-bridge : cosDia (point q) ≈ℝ cosqW q 0≤q q≤2
  c-bridge = cosDiaPoint≈cosqW q 0≤q q≤2

  s-bridge : sinDia (point q) ≈ℝ sinqW q 0≤q q≤2
  s-bridge = sinDiaPoint≈sinqW q 0≤q q≤2

------------------------------------------------------------------------
-- The assembly at the real level
--
-- 实数层的装配

-- The sum of the two squares of the diagonal pair is equivalent to one at
-- the real level. The three tolerances are the two carry-over gaps of the
-- squares and the squared pair itself, all sampled at the same layer and
-- closed by one three-fold tolerance estimate.
--
-- 对角一对的两个平方之和在实数层等价于一。三份容差分别是两次平方的搬运差
-- 与平方对本身，同层采样，由一次三份容差估计统一收口。
pyth-real : (x : RealI) (xb : bound x ≤ 2ℚ)
  → cosDia x *ℝ cosDia x +ℝ sinDia x *ℝ sinDia x ≈ℝ 1ℝ
pyth-real x xb k =
  let
    j : ℕ
    j = ε-level k
    N1 : ℕ
    N1 = proj₁ (sqCentreGap (cosDia x) j)
    N2 : ℕ
    N2 = proj₁ (sqCentreGap (sinDia x) j)
    N3 : ℕ
    N3 = proj₁ (diaSqLevel x xb j)
    N : ℕ
    N = N1 +ℕ N2 +ℕ N3
  in N ,
     λ n N≤n →
       let
         n1 : N1 ≤ℕ n
         n1 = beginℕ≤ N1
           ≤ℕ⟨ NP.m≤m+n N1 N2 ⟩
           N1 +ℕ N2
           ≤ℕ⟨ NP.m≤m+n (N1 +ℕ N2) N3 ⟩
           N
           ≤ℕ⟨ N≤n ⟩
           n
           ≤ℕ∎
         n2 : N2 ≤ℕ n
         n2 = beginℕ≤ N2
           ≤ℕ⟨ NP.m≤n+m N2 N1 ⟩
           N1 +ℕ N2
           ≤ℕ⟨ NP.m≤m+n (N1 +ℕ N2) N3 ⟩
           N
           ≤ℕ⟨ N≤n ⟩
           n
           ≤ℕ∎
         n3 : N3 ≤ℕ n
         n3 = beginℕ≤ N3
           ≤ℕ⟨ NP.m≤n+m N3 (N1 +ℕ N2) ⟩
           N
           ≤ℕ⟨ N≤n ⟩
           n
           ≤ℕ∎
         C1 : ℚ
         C1 = centre (cosDia x) (n +ℕ n)
         C2 : ℚ
         C2 = centre (sinDia x) (n +ℕ n)
         P : ℚ
         P = centre (cosDia x *ℝ cosDia x) n
         Q : ℚ
         Q = centre (sinDia x *ℝ sinDia x) n
         A : ℚ
         A = P - C1 * C1
         B : ℚ
         B = Q - C2 * C2
         E : ℚ
         E = C1 * C1 + C2 * C2 - 1ℚ
         g1 : ∣ A ∣ < ε j
         g1 = proj₂ (sqCentreGap (cosDia x) j) n n1
         g2 : ∣ B ∣ < ε j
         g2 = proj₂ (sqCentreGap (sinDia x) j) n n2
         g3 : ∣ E ∣ < ε j
         g3 = proj₂ (diaSqLevel x xb j) n n3
         lh : centre (cosDia x *ℝ cosDia x +ℝ sinDia x *ℝ sinDia x) n ≡ P + Q
         lh = centre-add (cosDia x *ℝ cosDia x) (sinDia x *ℝ sinDia x) n
         rh : centre 1ℝ n ≡ 1ℚ
         rh = centre-1ℝ n
         tot : centre (cosDia x *ℝ cosDia x +ℝ sinDia x *ℝ sinDia x) n - centre 1ℝ n
               ≡ P + Q - 1ℚ
         tot = cong₂ (λ a b → a - b) lh rh
         split : P + Q - 1ℚ ≡ (A + B) + E
         split = trans (sym (diff-chain (P + Q) (C1 * C1 + C2 * C2) 1ℚ))
                       (cong (λ t → t + E) (sub-add-split P (C1 * C1) Q (C2 * C2)))
         tri1 : ∣ (A + B) + E ∣ ≤ ∣ A + B ∣ + ∣ E ∣
         tri1 = ∣p+q∣≤∣p∣+∣q∣ (A + B) E
         tri2 : ∣ A + B ∣ + ∣ E ∣ ≤ (∣ A ∣ + ∣ B ∣) + ∣ E ∣
         tri2 = +-mono-≤ (∣p+q∣≤∣p∣+∣q∣ A B) ≤-refl
         tri3 : (∣ A ∣ + ∣ B ∣) + ∣ E ∣ ≤ (ε j + ε j) + ε j
         tri3 = +-mono-≤ (+-mono-≤ (<⇒≤ g1) (<⇒≤ g2)) (<⇒≤ g3)
         fin : ∣ P + Q - 1ℚ ∣ ≤ (ε j + ε j) + ε j
         fin = begin≤ ∣ P + Q - 1ℚ ∣
                 ≈⟨ cong ∣_∣ split ⟩
                 ∣ (A + B) + E ∣
                 ≤⟨ tri1 ⟩
                 ∣ A + B ∣ + ∣ E ∣
                 ≤⟨ tri2 ⟩
                 (∣ A ∣ + ∣ B ∣) + ∣ E ∣
                 ≤⟨ tri3 ⟩
                 (ε j + ε j) + ε j
               ≤∎
         last : ∣ P + Q - 1ℚ ∣ < ε k
         last = ≤-<-trans fin (ε-triple k)
       in <-respˡ-≡ (sym (cong ∣_∣ tot)) last
