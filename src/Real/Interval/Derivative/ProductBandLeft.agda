------------------------------------------------------------------------
-- The six product residual terms at a negative increment
--
-- 负增量下的乘积残差六项
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.ProductBandLeft where

open import Data.Product using (_,_; proj₁; proj₂)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using (negℝ-negℝ)
open import Real.Interval.Derivative.Band using (InBand; band-pre; zero-sub)
open import Real.Interval.Derivative.ProductBand using (prod-band)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using (+ℝ-cong; ≈-neg; *ℝ-neg; negℝ-*ℝ)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (≤ℝ-neg; ≤ℝ-resp-≈)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Bands are blind to the sign of the value
--
-- 带对取值的符号无感

-- A band around zero contains a value exactly when it contains its
-- negation, since both sides of the band are compared with the same
-- radius.
--
-- 以零为中心的带含一个值当且仅当含其取负，因为带的两侧都与同一半径比较。
band-neg : (x r : RealI) → InBand x r → InBand (negℝ x) r
band-neg x r (x≤r , low) = upper , lower
  where
    low' : negℝ r ≤ℝ x
    low' = ≤ℝ-resp-≈ (zero-sub r) ≈ℝ-refl low

    upper : negℝ x ≤ℝ r
    upper =
      ≤ℝ-resp-≈ ≈ℝ-refl (negℝ-negℝ r)
        (≤ℝ-neg {x = negℝ r} {y = x} low')

    upper' : negℝ r ≤ℝ negℝ x
    upper' = ≤ℝ-neg {x = x} {y = r} x≤r

    lower : 0ℝ -ℝ r ≤ℝ negℝ x
    lower = ≤ℝ-resp-≈ (≈ℝ-sym (zero-sub r)) ≈ℝ-refl upper'

------------------------------------------------------------------------
-- Sign bookkeeping between the two readings
--
-- 两种读法之间的符号记账

-- The increment and its negation have the same square.
--
-- 增量与其取负有相同的平方。
neg-square-size : (h u : RealI) → h ≈ℝ negℝ u → h *ℝ h ≈ℝ u *ℝ u
neg-square-size h u h≈ =
  ≈ℝ-trans
    (*ℝ-cong h≈ h≈)
    (beginℝ
      (negℝ u) *ℝ (negℝ u)
        ≈ℝ⟨ ≈ℝ-sym (negℝ-*ℝ u (negℝ u)) ⟩
      negℝ (u *ℝ negℝ u)
        ≈ℝ⟨ ≈-neg (*ℝ-neg u u) ⟩
      negℝ (negℝ (u *ℝ u))
        ≈ℝ⟨ negℝ-negℝ (u *ℝ u) ⟩
      u *ℝ u
      ∎ℝ)

-- Two slopes multiplied by the negated increment carry the sign of the
-- product of the two negated slopes.
--
-- 两个斜率乘上取负的增量，带的是两个取负斜率之积的符号。
neg-slope-pair : (l m : RealI) → l *ℝ m ≈ℝ (negℝ l) *ℝ (negℝ m)
neg-slope-pair l m =
  ≈ℝ-sym
    (beginℝ
      (negℝ l) *ℝ (negℝ m)
        ≈ℝ⟨ ≈ℝ-sym (negℝ-*ℝ l (negℝ m)) ⟩
      negℝ (l *ℝ negℝ m)
        ≈ℝ⟨ ≈-neg (*ℝ-neg l m) ⟩
      negℝ (negℝ (l *ℝ m))
        ≈ℝ⟨ negℝ-negℝ (l *ℝ m) ⟩
      l *ℝ m
      ∎ℝ)

-- A slope carried by the negated increment equals the negated slope
-- carried by the increment.
--
-- 斜率乘取负的增量等于取负的斜率乘增量。
neg-slope-shift : (l h u : RealI) → h ≈ℝ negℝ u → l *ℝ h ≈ℝ (negℝ l) *ℝ u
neg-slope-shift l h u h≈ =
  beginℝ
    l *ℝ h
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl h≈ ⟩
    l *ℝ negℝ u
      ≈ℝ⟨ *ℝ-neg l u ⟩
    negℝ (l *ℝ u)
      ≈ℝ⟨ negℝ-*ℝ l u ⟩
    (negℝ l) *ℝ u
    ∎ℝ

-- A residual multiplied by the slope and then by the negated increment
-- equals the same product read with the negated slope.
--
-- 残差先乘斜率再乘取负的增量，等于用取负的斜率读出的同一乘积。
neg-res-shift :
  (ef m h u : RealI) → h ≈ℝ negℝ u →
  (ef *ℝ m) *ℝ h ≈ℝ (ef *ℝ (negℝ m)) *ℝ u
neg-res-shift ef m h u h≈ =
  beginℝ
    (ef *ℝ m) *ℝ h
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl h≈ ⟩
    (ef *ℝ m) *ℝ negℝ u
      ≈ℝ⟨ *ℝ-neg (ef *ℝ m) u ⟩
    negℝ ((ef *ℝ m) *ℝ u)
      ≈ℝ⟨ negℝ-*ℝ (ef *ℝ m) u ⟩
    (negℝ (ef *ℝ m)) *ℝ u
      ≈ℝ⟨ *ℝ-cong (≈ℝ-sym (*ℝ-neg ef m)) ≈ℝ-refl ⟩
    (ef *ℝ negℝ m) *ℝ u
    ∎ℝ

------------------------------------------------------------------------
-- The six-term band at a negative increment
--
-- 负增量下的六项带

-- The residual tree of the product rule, read at a negative increment,
-- lies in the band computed at the size of that increment: the three
-- linear terms flip their sign, the square of the increment and the
-- product of the two slopes do not. The engine of the positive reading is
-- applied to the two negated slopes, and the four sign identities carry
-- the result back to the residual as it stands.
--
-- 乘积律的残差树在负增量处读出，落在按该增量大小算出的带内：三个线性项换号，
-- 增量的平方与两个斜率之积不换号。正读法的引擎作用于两个取负的斜率，四条
-- 符号恒等式把结果搬回原样的残差。
prod-bandˡ :
  (X Y Xb Yb l L m M h u ef eg Ef Eg : RealI) →
  0ℝ ≤ℝ L → 0ℝ ≤ℝ M → 0ℝ ≤ℝ Xb → 0ℝ ≤ℝ Yb →
  0ℝ ≤ℝ u → 0ℝ ≤ℝ Ef → 0ℝ ≤ℝ Eg →
  h ≈ℝ negℝ u →
  InBand X Xb → InBand Y Yb →
  InBand ef (Ef *ℝ u) → InBand eg (Eg *ℝ u) →
  InBand l L → InBand m M →
  InBand
    ((X *ℝ eg +ℝ ef *ℝ Y)
      +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
          +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)))
    (((Xb *ℝ Eg) *ℝ u +ℝ (Ef *ℝ Yb) *ℝ u)
      +ℝ (((L *ℝ M) *ℝ (u *ℝ u) +ℝ (L *ℝ Eg) *ℝ (u *ℝ u))
          +ℝ ((Ef *ℝ M) *ℝ (u *ℝ u) +ℝ (Ef *ℝ Eg) *ℝ (u *ℝ u))))
prod-bandˡ X Y Xb Yb l L m M h u ef eg Ef Eg
           0≤L 0≤M 0≤Xb 0≤Yb 0≤u 0≤Ef 0≤Eg h≈
           bx by bef beg bl bm =
  band-pre sxE sxL bt (≈ℝ-sym bridge) engine
  where
    sxL : RealI
    sxL = (X *ℝ eg +ℝ ef *ℝ Y)
            +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))

    sxE : RealI
    sxE = (X *ℝ eg +ℝ ef *ℝ Y)
            +ℝ ((((negℝ l) *ℝ (negℝ m)) *ℝ (u *ℝ u)
                  +ℝ ((negℝ l) *ℝ u) *ℝ eg)
                +ℝ ((ef *ℝ (negℝ m)) *ℝ u +ℝ ef *ℝ eg))

    bt : RealI
    bt = ((Xb *ℝ Eg) *ℝ u +ℝ (Ef *ℝ Yb) *ℝ u)
           +ℝ (((L *ℝ M) *ℝ (u *ℝ u) +ℝ (L *ℝ Eg) *ℝ (u *ℝ u))
               +ℝ ((Ef *ℝ M) *ℝ (u *ℝ u) +ℝ (Ef *ℝ Eg) *ℝ (u *ℝ u)))

    e1 : (l *ℝ m) *ℝ (h *ℝ h) ≈ℝ ((negℝ l) *ℝ (negℝ m)) *ℝ (u *ℝ u)
    e1 = *ℝ-cong (neg-slope-pair l m) (neg-square-size h u h≈)

    e2 : (l *ℝ h) *ℝ eg ≈ℝ ((negℝ l) *ℝ u) *ℝ eg
    e2 = *ℝ-cong (neg-slope-shift l h u h≈) ≈ℝ-refl

    e3 : (ef *ℝ m) *ℝ h ≈ℝ (ef *ℝ (negℝ m)) *ℝ u
    e3 = neg-res-shift ef m h u h≈

    bridge : sxL ≈ℝ sxE
    bridge =
      +ℝ-cong ≈ℝ-refl
        (+ℝ-cong (+ℝ-cong e1 e2) (+ℝ-cong e3 ≈ℝ-refl))

    engine : InBand sxE bt
    engine =
      prod-band X Y Xb Yb (negℝ l) L (negℝ m) M u ef eg Ef Eg
        0≤L 0≤M 0≤Xb 0≤Yb 0≤u 0≤Ef 0≤Eg
        bx by bef beg (band-neg l L bl) (band-neg m M bm)
