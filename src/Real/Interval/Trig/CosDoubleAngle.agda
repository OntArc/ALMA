------------------------------------------------------------------------
-- The double-angle layer for the diagonal cosine
--
-- 对角余弦的倍角层
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosDoubleAngle where

open import Data.Nat using (ℕ; suc)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; _≤_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (2ℚ)
open import Real.CauchyToInterval using (point)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-identityʳ; x-ℝx)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.Reasoning.Equiv using (_≈ℝ⟨_⟩_; _∎ℝ; beginℝ_)
open import Real.Interval.SubLaws using (add-sub-assoc; sub-distrib-sum)
open import Real.Interval.Tendsto using (sub-cong)
open import Real.Interval.Trig.CosAddPoint using
  (altSum-convRow-prod; altSum-convT-even)
open import Real.Interval.Trig.CosDiag using (cosDia)
open import Real.Interval.Trig.CosDiagCong using (cosDia-cong)
open import Real.Interval.Trig.CosDiagPoint using (cosDiaPoint≈cosqW)
open import Real.Interval.Trig.CosWideAddWide using (cosqW-add-wide; point-add)
open import Real.Interval.Trig.Order using (cosqW)
import Real.Interval.Trig.Pythagoras as SSL
open import Real.Interval.Trig.RowConv using (convId; convT)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.Interval.Trig.SumSquare using (convRow; up-term)
open import Real.Interval.Trig.Term using (cosAbs; sinAbs)
open import Real.Interval.Trig.Wide using (unit≤2)

-- Doubling then subtracting the original returns the original.
--
-- 加倍后再减去原值仍得原值。
sub-double-self : (a : RealI) → (a +ℝ a) -ℝ a ≈ℝ a
sub-double-self a =
  beginℝ
    (a +ℝ a) -ℝ a
  ≈ℝ⟨ ≈ℝ-sym (add-sub-assoc a a a) ⟩
    a +ℝ (a -ℝ a)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (x-ℝx a) ⟩
    a +ℝ 0ℝ
  ≈ℝ⟨ +ℝ-identityʳ a ⟩
    a
  ∎ℝ

-- The cosine of twice a point is twice the square of the cosine minus one.
--
-- 两倍点的余弦等于该点余弦平方的两倍减一。
cosqW-double :
  (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤2q : 0ℚ ≤ q + q) (2q≤2 : q + q ≤ 2ℚ)
  → cosqW (q + q) 0≤2q 2q≤2
    ≈ℝ (cosqW q 0≤q (unit≤2 q q≤1)) *ℝ (cosqW q 0≤q (unit≤2 q q≤1))
       +ℝ (cosqW q 0≤q (unit≤2 q q≤1)) *ℝ (cosqW q 0≤q (unit≤2 q q≤1))
       -ℝ 1ℝ
cosqW-double q 0≤q q≤1 0≤2q 2q≤2 =
  let
    c = cosqW q 0≤q (unit≤2 q q≤1)
    s = sinqW q 0≤q (unit≤2 q q≤1)
    a = c *ℝ c
    b = s *ℝ s
    h = SSL.SumSqAt.pyth q 0≤q (unit≤2 q q≤1)
    rearrange =
      beginℝ
        a +ℝ a -ℝ 1ℝ
      ≈ℝ⟨ sub-cong (a +ℝ a) (a +ℝ a) 1ℝ (a +ℝ b) ≈ℝ-refl (≈ℝ-sym h) ⟩
        a +ℝ a -ℝ (a +ℝ b)
      ≈ℝ⟨ sub-distrib-sum (a +ℝ a) a b ⟩
        ((a +ℝ a) -ℝ a) -ℝ b
      ≈ℝ⟨ sub-cong ((a +ℝ a) -ℝ a) a b b (sub-double-self a) ≈ℝ-refl ⟩
        a -ℝ b
      ∎ℝ
  in
    beginℝ
      cosqW (q + q) 0≤2q 2q≤2
    ≈ℝ⟨ ≈ℝ-sym (cosqW-add-wide q q 0≤q (unit≤2 q q≤1) 0≤q (unit≤2 q q≤1) 0≤2q 2q≤2) ⟩
      a -ℝ b
    ≈ℝ⟨ ≈ℝ-sym rearrange ⟩
      a +ℝ a -ℝ 1ℝ
    ∎ℝ

-- The double angle holds for the diagonal cosine at an embedded point.
--
-- 对角余弦在嵌入点上也满足倍角关系。
cosDia-double-point :
  (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤2q : 0ℚ ≤ q + q) (2q≤2 : q + q ≤ 2ℚ)
  → cosDia (point q +ℝ point q)
    ≈ℝ (cosDia (point q) *ℝ cosDia (point q))
       +ℝ (cosDia (point q) *ℝ cosDia (point q)) -ℝ 1ℝ
cosDia-double-point q 0≤q q≤1 0≤2q 2q≤2 =
  let
    c = cosqW q 0≤q (unit≤2 q q≤1)
    d = cosDia (point q)
    h = cosDiaPoint≈cosqW q 0≤q (unit≤2 q q≤1)
    sqc = ≈ℝ-sym (+ℝ-cong (*ℝ-cong h h) (*ℝ-cong h h))
  in
    beginℝ
      cosDia (point q +ℝ point q)
    ≈ℝ⟨ cosDia-cong (point q +ℝ point q) (point (q + q)) (point-add q q) ⟩
      cosDia (point (q + q))
    ≈ℝ⟨ cosDiaPoint≈cosqW (q + q) 0≤2q 2q≤2 ⟩
      cosqW (q + q) 0≤2q 2q≤2
    ≈ℝ⟨ cosqW-double q 0≤q q≤1 0≤2q 2q≤2 ⟩
      (c *ℝ c) +ℝ (c *ℝ c) -ℝ 1ℝ
    ≈ℝ⟨ sub-cong ((c *ℝ c) +ℝ (c *ℝ c)) ((d *ℝ d) +ℝ (d *ℝ d)) 1ℝ 1ℝ sqc ≈ℝ-refl ⟩
      (d *ℝ d) +ℝ (d *ℝ d) -ℝ 1ℝ
    ∎ℝ

------------------------------------------------------------------------
-- Doubled argument as a convolution
--
-- 加倍自变量写成卷积

-- The partial sums of the doubled cosine equal the convolution partial sums.
--
-- 加倍余弦的部分和等于卷积的部分和。
altSum-double-conv : (q : ℚ) (n : ℕ)
  → altSum (cosAbs (q + q)) n ≡ altSum (convT q q) n
altSum-double-conv q n =
  altSum-cong (cosAbs (q + q)) (convT q q) (λ j → convId q q j) n

------------------------------------------------------------------------
-- The double angle at even partial sums
--
-- 偶数部分和上的倍角

-- At an even length the doubled cosine is the squared cosine sum minus
-- twice the upper triangle and the sine row.
--
-- 偶数长度上，加倍余弦等于余弦部分和之平方减去两倍上三角与正弦行。
double-angle-partial : (q : ℚ) (n : ℕ)
  → altSum (cosAbs (q + q)) (suc (suc n))
    ≡ (altSum (cosAbs q) (suc (suc n)) * altSum (cosAbs q) (suc (suc n))
        - up-term (cosAbs q) (cosAbs q) (suc n))
      - altSum (convRow (sinAbs q) (sinAbs q)) (suc n)
double-angle-partial q n =
  begin
    altSum (cosAbs (q + q)) (suc (suc n))
      ≡⟨ altSum-double-conv q (suc (suc n)) ⟩
    altSum (convT q q) (suc (suc n))
      ≡⟨ altSum-convT-even q q n ⟩
    altSum (convRow (cosAbs q) (cosAbs q)) (suc (suc n))
      - altSum (convRow (sinAbs q) (sinAbs q)) (suc n)
      ≡⟨ cong (λ z → z - altSum (convRow (sinAbs q) (sinAbs q)) (suc n))
              (altSum-convRow-prod q q (suc n)) ⟩
    (altSum (cosAbs q) (suc (suc n)) * altSum (cosAbs q) (suc (suc n))
       - up-term (cosAbs q) (cosAbs q) (suc n))
      - altSum (convRow (sinAbs q) (sinAbs q)) (suc n)
      ∎
