------------------------------------------------------------------------
-- The addition formulas at the diagonal level on rational points
--
-- 对角余弦与对角正弦在有理点上的加法定理
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaAddPoint where

open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _≤_)

open import Real using (2ℚ)
open import Real.CauchyToInterval using (point)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Tendsto using (sub-cong)
open import Real.Interval.Trig.CosDiag using (cosDia)
open import Real.Interval.Trig.CosDiagCong using (cosDia-cong)
open import Real.Interval.Trig.CosDiagPoint using (cosDiaPoint≈cosqW)
open import Real.Interval.Trig.CosWideAddWide using (cosqW-add-wide; point-add)
open import Real.Interval.Trig.Order using (cosqW)
open import Real.Interval.Trig.SinAdd using (sinqW-add)
open import Real.Interval.Trig.SinDiaCong using (sinDia-cong)
open import Real.Interval.Trig.SinDiaReal using (sinDia)
open import Real.Interval.Trig.SinPoint using (sinDiaPoint≈sinqW)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.Interval.Trig.Wide using (unit≤2)

------------------------------------------------------------------------
-- The cosine addition formula at rational points
--
-- 有理点上的余弦加法公式

-- On rational points of the width-two window, the diagonal cosine of a
-- sum is the product of the cosines minus the product of the sines
-- The two point bridges and the congruences carry the whole statement to
-- the window layer, where the wide addition formula holds
--
-- 在宽度二窗口的有理点上，和的对角余弦等于余弦之积减正弦之积
-- 两个点桥与同余把整个命题搬到窗口层，那里成立宽加法公式
cosDia-add-point : (q r : ℚ)
  (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ)
  (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
  → cosDia (point q +ℝ point r)
    ≈ℝ cosDia (point q) *ℝ cosDia (point r)
      -ℝ sinDia (point q) *ℝ sinDia (point r)
cosDia-add-point q r 0≤q q≤2 0≤r r≤2 0≤qr qr≤2 =
  beginℝ
    cosDia (point q +ℝ point r)
  ≈ℝ⟨ cosDia-cong (point q +ℝ point r) (point (q + r)) (point-add q r) ⟩
    cosDia (point (q + r))
  ≈ℝ⟨ cosDiaPoint≈cosqW (q + r) 0≤qr qr≤2 ⟩
    cosqW (q + r) 0≤qr qr≤2
  ≈ℝ⟨ ≈ℝ-sym (cosqW-add-wide q r 0≤q q≤2 0≤r r≤2 0≤qr qr≤2) ⟩
    cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r r≤2
      -ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2
  ≈ℝ⟨ sub-cong
         (cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r r≤2)
         (cosDia (point q) *ℝ cosDia (point r))
         (sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2)
         (sinDia (point q) *ℝ sinDia (point r))
         (*ℝ-cong (≈ℝ-sym (cosDiaPoint≈cosqW q 0≤q q≤2))
                  (≈ℝ-sym (cosDiaPoint≈cosqW r 0≤r r≤2)))
         (*ℝ-cong (≈ℝ-sym (sinDiaPoint≈sinqW q 0≤q q≤2))
                  (≈ℝ-sym (sinDiaPoint≈sinqW r 0≤r r≤2))) ⟩
    cosDia (point q) *ℝ cosDia (point r)
      -ℝ sinDia (point q) *ℝ sinDia (point r)
  ∎ℝ

------------------------------------------------------------------------
-- The sine addition formula at rational points
--
-- 有理点上的正弦加法公式

-- On rational points of the unit window, the diagonal sine of a sum is
-- the cross sum of the sine and the cosine
-- The unit window is the one the window-level sine addition is stated on;
-- the two occurrences of the width-two cap are supplied by monotonicity of
-- the window bounds
--
-- 在单位窗口的有理点上，和的对角正弦是正弦与余弦的交叉和
-- 单位窗口正是窗口层正弦加法所用的窗口；两处宽度二的上界由窗口上界的单调性
-- 提供
sinDia-add-point : (q r : ℚ)
  (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
  → sinDia (point q +ℝ point r)
    ≈ℝ sinDia (point q) *ℝ cosDia (point r)
      +ℝ cosDia (point q) *ℝ sinDia (point r)
sinDia-add-point q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 =
  beginℝ
    sinDia (point q +ℝ point r)
  ≈ℝ⟨ sinDia-cong (point q +ℝ point r) (point (q + r)) (point-add q r) ⟩
    sinDia (point (q + r))
  ≈ℝ⟨ sinDiaPoint≈sinqW (q + r) 0≤qr qr≤2 ⟩
    sinqW (q + r) 0≤qr qr≤2
  ≈ℝ⟨ sinqW-add q r 0≤q q≤1 0≤r r≤1 0≤qr qr≤2 ⟩
    sinqW q 0≤q (unit≤2 q q≤1) *ℝ cosqW r 0≤r (unit≤2 r r≤1)
      +ℝ cosqW q 0≤q (unit≤2 q q≤1) *ℝ sinqW r 0≤r (unit≤2 r r≤1)
  ≈ℝ⟨ +ℝ-cong
         (*ℝ-cong (≈ℝ-sym (sinDiaPoint≈sinqW q 0≤q (unit≤2 q q≤1)))
                  (≈ℝ-sym (cosDiaPoint≈cosqW r 0≤r (unit≤2 r r≤1))))
         (*ℝ-cong (≈ℝ-sym (cosDiaPoint≈cosqW q 0≤q (unit≤2 q q≤1)))
                  (≈ℝ-sym (sinDiaPoint≈sinqW r 0≤r (unit≤2 r r≤1)))) ⟩
    sinDia (point q) *ℝ cosDia (point r)
      +ℝ cosDia (point q) *ℝ sinDia (point r)
  ∎ℝ
