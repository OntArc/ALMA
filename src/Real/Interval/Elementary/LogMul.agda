------------------------------------------------------------------------
-- The multiplication law of the logarithm
--
-- 对数的乘法律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.LogMul where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.Log using (exp-log-roundtrip)
open import Real.Interval.Elementary.LogInverse using (log-exp-roundtrip)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-pos)
open import Real.Interval.Exp.AddReal using (0≤add; expℝ-add-real)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-cong; log-total-nonNeg)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using (pos*pos)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- The law
--
-- 定律

-- The logarithm of a product is the sum of the logarithms. The two factors
-- are first written as the exponentials of their logarithms, the addition
-- law of the exponential turns the product into one exponential, and the
-- logarithm of that exponential is the sum again.
--
-- 乘积的对数是两对数之和。先把两个因子写成各自对数的指数，指数的加法律
-- 把乘积合成一个指数，再取该指数的对数便回到和。
log-mul :
  (a b : RealI) (0<a : 0ℝ <ℝ a) (1<a : 1ℝ <ℝ a)
  (0<b : 0ℝ <ℝ b) (1<b : 1ℝ <ℝ b) →
  logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b)
    ≈ℝ logℝ-total a 0<a +ℝ logℝ-total b 0<b
log-mul a b 0<a 1<a 0<b 1<b =
  let
    x     = logℝ-total a 0<a
    y     = logℝ-total b 0<b
    0≤x   = log-total-nonNeg a 0<a (<⇒≤ℝ 1<a)
    0≤y   = log-total-nonNeg b 0<b (<⇒≤ℝ 1<b)
    Ex    = expℝ x 0≤x
    Ey    = expℝ y 0≤y
    s     = x +ℝ y
    0≤s   = 0≤add x y 0≤x 0≤y
    Es    = expℝ s 0≤s
    0<Es  = expℝ-pos s 0≤s
    0<ab  = pos*pos a b 0<a 0<b
    ab≈Es : a *ℝ b ≈ℝ Es
    ab≈Es =
      beginℝ
        a *ℝ b   ≈ℝ⟨ ≈ℝ-sym (*ℝ-cong (exp-log-roundtrip a 0<a 1<a)
                                     (exp-log-roundtrip b 0<b 1<b)) ⟩
        Ex *ℝ Ey ≈ℝ⟨ ≈ℝ-sym (expℝ-add-real x 0≤x y 0≤y) ⟩
        Es       ∎ℝ
  in
  beginℝ
    logℝ-total (a *ℝ b) 0<ab  ≈ℝ⟨ log-total-cong (a *ℝ b) Es 0<ab 0<Es ab≈Es ⟩
    logℝ-total Es 0<Es        ≈ℝ⟨ log-exp-roundtrip s 0≤s ⟩
    x +ℝ y                    ∎ℝ
