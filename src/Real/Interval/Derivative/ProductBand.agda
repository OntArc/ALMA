------------------------------------------------------------------------
-- The six product residual terms inside bands
--
-- 乘积残差六项的带估计
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.ProductBand where

open import Data.Product using (_,_; proj₁; proj₂)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using (negℝ-0ℝ)
open import Real.Interval.Derivative.Bounds using (≈⇒≤-l)
open import Real.Interval.Derivative.Band using
  (InBand; zero-sub; band-add; band-weaken; band-scale; band-mul)
open import Real.Interval.Derivative.Product using (mul4-shuffle)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Infimum using (≤ℝ-neg)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-assoc; *ℝ-identityˡ)
open import Real.Interval.Mul.Order using (*ℝ-≤-mono; *ℝ-nonNeg; +ℝ-cong)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-refl; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ)

------------------------------------------------------------------------
-- Negation, zero, and self-bands
--
-- 取负、零与自身带

-- A negation of a nonnegative value is nonpositive.
--
-- 非负值取负后非正。
neg-nonPos : (w : RealI) → 0ℝ ≤ℝ w → negℝ w ≤ℝ 0ℝ
neg-nonPos w 0≤w = ≤ℝ-resp-≈ ≈ℝ-refl negℝ-0ℝ
                     (≤ℝ-neg {x = 0ℝ} {y = w} 0≤w)

-- A nonnegative value lies inside the band of its own size.
--
-- 非负值落在以自身为半径的带内。
band-self : (w : RealI) → 0ℝ ≤ℝ w → InBand w w
band-self w 0≤w = ≤ℝ-refl , lower
  where
    lower : 0ℝ -ℝ w ≤ℝ w
    lower = ≤ℝ-trans (≈⇒≤-l (0ℝ -ℝ w) (negℝ w) (zero-sub w))
              (≤ℝ-trans (neg-nonPos w 0≤w) 0≤w)

-- An increment at most one has its square inside the band of itself.
--
-- 不超过一的增量，其平方落在以自身为半径的带内。
band-square : (h : RealI) → 0ℝ ≤ℝ h → h ≤ℝ 1ℝ → InBand (h *ℝ h) h
band-square h 0≤h h≤1 = upper , lower
  where
    upper1 : h *ℝ h ≤ℝ 1ℝ *ℝ h
    upper1 = *ℝ-≤-mono h 1ℝ h h≤1 0≤h

    upper2 : 1ℝ *ℝ h ≈ℝ h
    upper2 = *ℝ-identityˡ h

    upper : h *ℝ h ≤ℝ h
    upper = ≤ℝ-trans upper1 (≈⇒≤-l (1ℝ *ℝ h) h upper2)

    lower : 0ℝ -ℝ h ≤ℝ h *ℝ h
    lower = ≤ℝ-trans (≈⇒≤-l (0ℝ -ℝ h) (negℝ h) (zero-sub h))
              (≤ℝ-trans (neg-nonPos h 0≤h) (*ℝ-nonNeg h h 0≤h 0≤h))

-- A nonnegative factor multiplies an order on the left.
--
-- 非负因子从左乘一个序关系。
mul-le-l : (c x y : RealI) → x ≤ℝ y → 0ℝ ≤ℝ c → c *ℝ x ≤ℝ c *ℝ y
mul-le-l c x y x≤y 0≤c =
  ≤ℝ-resp-≈ {x = x *ℝ c} {x' = c *ℝ x} {y = y *ℝ c} {y' = c *ℝ y}
    (*ℝ-comm x c) (*ℝ-comm y c)
    (*ℝ-≤-mono x y c x≤y 0≤c)

------------------------------------------------------------------------
-- Shuffles of three and four factors
--
-- 三个与四个因子的重排

-- The outer slope moves past the increment.
--
-- 外侧的斜率越过增量。
mul3-shift : (a h x : RealI) → (a *ℝ h) *ℝ x ≈ℝ (a *ℝ x) *ℝ h
mul3-shift a h x =
  ≈ℝ-trans (*ℝ-assoc a h x)
    (≈ℝ-trans (*ℝ-cong ≈ℝ-refl (*ℝ-comm h x))
      (≈ℝ-sym (*ℝ-assoc a x h)))

-- The same shuffle inside a squared increment.
--
-- 平方增量内部的同一种重排。
mul3-square : (c h : RealI) → (c *ℝ h) *ℝ h ≈ℝ c *ℝ (h *ℝ h)
mul3-square c h = *ℝ-assoc c h h

------------------------------------------------------------------------
-- The six terms and their radii
--
-- 六项与其半径

-- Each of the six terms of the product residual lies in a band whose
-- radius is a coefficient times the increment: the two crossed increments
-- and the two residual products are first bounded by a squared increment
-- and then reduced with `h ≤ 1`.
--
-- 乘积残差的六项各自落在半径为“系数乘增量”的带内：两个交叉增量与两个残差
-- 乘积先用平方增量界住，再用 `h ≤ 1` 收缩。
prod-band :
  (X Y Xb Yb l m h ef eg Ef Eg : RealI) →
  0ℝ ≤ℝ l → 0ℝ ≤ℝ m → 0ℝ ≤ℝ Xb → 0ℝ ≤ℝ Yb →
  0ℝ ≤ℝ h → 0ℝ ≤ℝ Ef → 0ℝ ≤ℝ Eg →
  InBand X Xb → InBand Y Yb →
  InBand ef (Ef *ℝ h) → InBand eg (Eg *ℝ h) →
  InBand
    ((X *ℝ eg +ℝ ef *ℝ Y)
      +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
          +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)))
    (((Xb *ℝ Eg) *ℝ h +ℝ (Ef *ℝ Yb) *ℝ h)
      +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ Eg) *ℝ (h *ℝ h))
          +ℝ ((Ef *ℝ m) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h))))
prod-band X Y Xb Yb l m h ef eg Ef Eg
         0≤l 0≤m 0≤Xb 0≤Yb 0≤h 0≤Ef 0≤Eg bx by bef beg = total
  where
    0≤lm : 0ℝ ≤ℝ l *ℝ m
    0≤lm = *ℝ-nonNeg l m 0≤l 0≤m

    0≤lh : 0ℝ ≤ℝ l *ℝ h
    0≤lh = *ℝ-nonNeg l h 0≤l 0≤h

    0≤Efh : 0ℝ ≤ℝ Ef *ℝ h
    0≤Efh = *ℝ-nonNeg Ef h 0≤Ef 0≤h

    0≤Egh : 0ℝ ≤ℝ Eg *ℝ h
    0≤Egh = *ℝ-nonNeg Eg h 0≤Eg 0≤h

    -- The increment part of the product of the slopes.
    --
    -- 两个斜率之积中的增量项。
    t1 : InBand ((l *ℝ m) *ℝ (h *ℝ h)) ((l *ℝ m) *ℝ (h *ℝ h))
    t1 = band-scale (l *ℝ m) (h *ℝ h) (h *ℝ h) 0≤lm
           (band-self (h *ℝ h) (*ℝ-nonNeg h h 0≤h 0≤h))

    -- The crossed slope-and-residual term.
    --
    -- 斜率与残差交叉的一项。
    t2-raw : InBand ((l *ℝ h) *ℝ eg) ((l *ℝ h) *ℝ (Eg *ℝ h))
    t2-raw = band-mul (l *ℝ h) (l *ℝ h) eg (Eg *ℝ h)
               0≤lh 0≤Egh (band-self (l *ℝ h) 0≤lh) beg

    t2-le : (l *ℝ h) *ℝ (Eg *ℝ h) ≈ℝ (l *ℝ Eg) *ℝ (h *ℝ h)
    t2-le = mul4-shuffle l Eg h

    t2 : InBand ((l *ℝ h) *ℝ eg) ((l *ℝ Eg) *ℝ (h *ℝ h))
    t2 = band-weaken ((l *ℝ h) *ℝ eg) ((l *ℝ h) *ℝ (Eg *ℝ h))
           ((l *ℝ Eg) *ℝ (h *ℝ h))
           (≈⇒≤-l ((l *ℝ h) *ℝ (Eg *ℝ h))
             ((l *ℝ Eg) *ℝ (h *ℝ h)) t2-le)
           t2-raw

    -- The residual against the other value.
    --
    -- 残差乘另一侧取值。
    t3-raw : InBand (ef *ℝ Y) ((Ef *ℝ h) *ℝ Yb)
    t3-raw = band-mul ef (Ef *ℝ h) Y Yb 0≤Efh 0≤Yb bef by

    t3-le : (Ef *ℝ h) *ℝ Yb ≈ℝ (Ef *ℝ Yb) *ℝ h
    t3-le = mul3-shift Ef h Yb

    t3 : InBand (ef *ℝ Y) ((Ef *ℝ Yb) *ℝ h)
    t3 = band-weaken (ef *ℝ Y) ((Ef *ℝ h) *ℝ Yb) ((Ef *ℝ Yb) *ℝ h)
           (≈⇒≤-l ((Ef *ℝ h) *ℝ Yb) ((Ef *ℝ Yb) *ℝ h) t3-le)
           t3-raw

    -- The residual against the other slope, carrying the increment.
    --
    -- 残差乘另一侧斜率，再乘增量。
    t4-raw : InBand ((ef *ℝ m) *ℝ h) (((Ef *ℝ h) *ℝ m) *ℝ h)
    t4-raw = band-mul (ef *ℝ m) ((Ef *ℝ h) *ℝ m) h h
               (*ℝ-nonNeg (Ef *ℝ h) m 0≤Efh 0≤m) 0≤h
               (band-mul ef (Ef *ℝ h) m m 0≤Efh 0≤m bef (band-self m 0≤m))
               (band-self h 0≤h)

    t4-sq : ((Ef *ℝ h) *ℝ m) *ℝ h ≈ℝ (Ef *ℝ m) *ℝ (h *ℝ h)
    t4-sq = ≈ℝ-trans (*ℝ-cong (mul3-shift Ef h m) ≈ℝ-refl)
             (*ℝ-assoc (Ef *ℝ m) h h)

    t4 : InBand ((ef *ℝ m) *ℝ h) ((Ef *ℝ m) *ℝ (h *ℝ h))
    t4 = band-weaken ((ef *ℝ m) *ℝ h) (((Ef *ℝ h) *ℝ m) *ℝ h)
           ((Ef *ℝ m) *ℝ (h *ℝ h))
           (≈⇒≤-l (((Ef *ℝ h) *ℝ m) *ℝ h)
             ((Ef *ℝ m) *ℝ (h *ℝ h)) t4-sq)
           t4-raw

    -- The product of the two residuals.
    --
    -- 两个残差之积。
    t5-raw : InBand (ef *ℝ eg) ((Ef *ℝ h) *ℝ (Eg *ℝ h))
    t5-raw = band-mul ef (Ef *ℝ h) eg (Eg *ℝ h) 0≤Efh 0≤Egh bef beg

    t5-sq : (Ef *ℝ h) *ℝ (Eg *ℝ h) ≈ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h)
    t5-sq = mul4-shuffle Ef Eg h

    t5 : InBand (ef *ℝ eg) ((Ef *ℝ Eg) *ℝ (h *ℝ h))
    t5 = band-weaken (ef *ℝ eg) ((Ef *ℝ h) *ℝ (Eg *ℝ h))
           ((Ef *ℝ Eg) *ℝ (h *ℝ h))
           (≈⇒≤-l ((Ef *ℝ h) *ℝ (Eg *ℝ h))
             ((Ef *ℝ Eg) *ℝ (h *ℝ h)) t5-sq)
           t5-raw

    -- The value against the other residual.
    --
    -- 取值乘另一侧残差。
    t6-raw : InBand (X *ℝ eg) (Xb *ℝ (Eg *ℝ h))
    t6-raw = band-mul X Xb eg (Eg *ℝ h) 0≤Xb 0≤Egh bx beg

    t6-le : Xb *ℝ (Eg *ℝ h) ≈ℝ (Xb *ℝ Eg) *ℝ h
    t6-le = ≈ℝ-sym (*ℝ-assoc Xb Eg h)

    t6 : InBand (X *ℝ eg) ((Xb *ℝ Eg) *ℝ h)
    t6 = band-weaken (X *ℝ eg) (Xb *ℝ (Eg *ℝ h)) ((Xb *ℝ Eg) *ℝ h)
           (≈⇒≤-l (Xb *ℝ (Eg *ℝ h)) ((Xb *ℝ Eg) *ℝ h) t6-le)
           t6-raw

    -- Assembling the six bands into the tree of the residual.
    --
    -- 把六条带拼成残差的树。
    pair6 : InBand (X *ℝ eg +ℝ ef *ℝ Y)
                    ((Xb *ℝ Eg) *ℝ h +ℝ (Ef *ℝ Yb) *ℝ h)
    pair6 = band-add (X *ℝ eg) ((Xb *ℝ Eg) *ℝ h) (ef *ℝ Y)
              ((Ef *ℝ Yb) *ℝ h) t6 t3

    pair12 : InBand ((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                     ((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ Eg) *ℝ (h *ℝ h))
    pair12 = band-add ((l *ℝ m) *ℝ (h *ℝ h)) ((l *ℝ m) *ℝ (h *ℝ h))
               ((l *ℝ h) *ℝ eg) ((l *ℝ Eg) *ℝ (h *ℝ h)) t1 t2

    pair45 : InBand ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)
                     ((Ef *ℝ m) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h))
    pair45 = band-add ((ef *ℝ m) *ℝ h) ((Ef *ℝ m) *ℝ (h *ℝ h))
               (ef *ℝ eg) ((Ef *ℝ Eg) *ℝ (h *ℝ h)) t4 t5

    inner : InBand
              (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))
              (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ Eg) *ℝ (h *ℝ h))
                +ℝ ((Ef *ℝ m) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h)))
    inner = band-add
              ((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
              ((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ Eg) *ℝ (h *ℝ h))
              ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)
              ((Ef *ℝ m) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h))
              pair12 pair45

    total : InBand
              ((X *ℝ eg +ℝ ef *ℝ Y)
                +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                    +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)))
              (((Xb *ℝ Eg) *ℝ h +ℝ (Ef *ℝ Yb) *ℝ h)
                +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ Eg) *ℝ (h *ℝ h))
                    +ℝ ((Ef *ℝ m) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h))))
    total = band-add
              (X *ℝ eg +ℝ ef *ℝ Y)
              ((Xb *ℝ Eg) *ℝ h +ℝ (Ef *ℝ Yb) *ℝ h)
              (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))
              (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ Eg) *ℝ (h *ℝ h))
                +ℝ ((Ef *ℝ m) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h)))
              pair6 inner
