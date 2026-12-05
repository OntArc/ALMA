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
  (InBand; zero-sub; band-add; band-weaken; band-mul)
open import Real.Interval.Derivative.Product using (mul3-shift; mul4-shuffle)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Infimum using (≤ℝ-neg)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-assoc; *ℝ-identityˡ)
open import Real.Interval.Mul.Order using (*ℝ-≤-mono; *ℝ-nonNeg; +ℝ-cong)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-refl; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ)
open import Real.Interval.Reasoning.Order using (beginℝ≤_; _≤ℝ⟨_⟩_; _≤ℝ∎)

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
    lower = beginℝ≤
              0ℝ -ℝ w ≤ℝ⟨ ≈⇒≤-l (0ℝ -ℝ w) (negℝ w) (zero-sub w) ⟩
              negℝ w ≤ℝ⟨ neg-nonPos w 0≤w ⟩
              0ℝ ≤ℝ⟨ 0≤w ⟩
              w ≤ℝ∎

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
    lower = beginℝ≤
              0ℝ -ℝ h ≤ℝ⟨ ≈⇒≤-l (0ℝ -ℝ h) (negℝ h) (zero-sub h) ⟩
              negℝ h ≤ℝ⟨ neg-nonPos h 0≤h ⟩
              0ℝ ≤ℝ⟨ *ℝ-nonNeg h h 0≤h 0≤h ⟩
              h *ℝ h ≤ℝ∎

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
-- The two slopes enter only through their bands, so the estimate covers
-- negative slopes as well.
--
-- 乘积残差的六项各自落在半径为“系数乘增量”的带内：两个交叉增量与两个残差
-- 乘积先用平方增量界住，再用 `h ≤ 1` 收缩。
-- 两个斜率只通过各自的带进入，故该估计对负斜率同样有效。
prod-band :
  (X Y Xb Yb l L m M h ef eg Ef Eg : RealI) →
  0ℝ ≤ℝ L → 0ℝ ≤ℝ M → 0ℝ ≤ℝ Xb → 0ℝ ≤ℝ Yb →
  0ℝ ≤ℝ h → 0ℝ ≤ℝ Ef → 0ℝ ≤ℝ Eg →
  InBand X Xb → InBand Y Yb →
  InBand ef (Ef *ℝ h) → InBand eg (Eg *ℝ h) →
  InBand l L → InBand m M →
  InBand
    ((X *ℝ eg +ℝ ef *ℝ Y)
      +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
          +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)))
    (((Xb *ℝ Eg) *ℝ h +ℝ (Ef *ℝ Yb) *ℝ h)
      +ℝ (((L *ℝ M) *ℝ (h *ℝ h) +ℝ (L *ℝ Eg) *ℝ (h *ℝ h))
          +ℝ ((Ef *ℝ M) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h))))
prod-band X Y Xb Yb l L m M h ef eg Ef Eg
         0≤L 0≤M 0≤Xb 0≤Yb 0≤h 0≤Ef 0≤Eg bx by bef beg bl bm = total
  where
    0≤LM : 0ℝ ≤ℝ L *ℝ M
    0≤LM = *ℝ-nonNeg L M 0≤L 0≤M

    0≤Lh : 0ℝ ≤ℝ L *ℝ h
    0≤Lh = *ℝ-nonNeg L h 0≤L 0≤h

    0≤Efh : 0ℝ ≤ℝ Ef *ℝ h
    0≤Efh = *ℝ-nonNeg Ef h 0≤Ef 0≤h

    0≤Egh : 0ℝ ≤ℝ Eg *ℝ h
    0≤Egh = *ℝ-nonNeg Eg h 0≤Eg 0≤h

    0≤hh : 0ℝ ≤ℝ h *ℝ h
    0≤hh = *ℝ-nonNeg h h 0≤h 0≤h

    -- The increment part of the product of the slopes.
    --
    -- 两个斜率之积中的增量项。
    t1 : InBand ((l *ℝ m) *ℝ (h *ℝ h)) ((L *ℝ M) *ℝ (h *ℝ h))
    t1 = band-mul (l *ℝ m) (L *ℝ M) (h *ℝ h) (h *ℝ h) 0≤LM 0≤hh
           (band-mul l L m M 0≤L 0≤M bl bm)
           (band-self (h *ℝ h) 0≤hh)

    -- One slope carried by the increment.
    --
    -- 乘上增量的一侧斜率。
    blh : InBand (l *ℝ h) (L *ℝ h)
    blh = band-mul l L h h 0≤L 0≤h bl (band-self h 0≤h)

    -- The crossed slope-and-residual term.
    --
    -- 斜率与残差交叉的一项。
    t2-raw : InBand ((l *ℝ h) *ℝ eg) ((L *ℝ h) *ℝ (Eg *ℝ h))
    t2-raw = band-mul (l *ℝ h) (L *ℝ h) eg (Eg *ℝ h)
               0≤Lh 0≤Egh blh beg

    t2-le : (L *ℝ h) *ℝ (Eg *ℝ h) ≈ℝ (L *ℝ Eg) *ℝ (h *ℝ h)
    t2-le = mul4-shuffle L Eg h

    t2 : InBand ((l *ℝ h) *ℝ eg) ((L *ℝ Eg) *ℝ (h *ℝ h))
    t2 = band-weaken ((l *ℝ h) *ℝ eg) ((L *ℝ h) *ℝ (Eg *ℝ h))
           ((L *ℝ Eg) *ℝ (h *ℝ h))
           (≈⇒≤-l ((L *ℝ h) *ℝ (Eg *ℝ h))
             ((L *ℝ Eg) *ℝ (h *ℝ h)) t2-le)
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
    t4-raw : InBand ((ef *ℝ m) *ℝ h) (((Ef *ℝ h) *ℝ M) *ℝ h)
    t4-raw = band-mul (ef *ℝ m) ((Ef *ℝ h) *ℝ M) h h
               (*ℝ-nonNeg (Ef *ℝ h) M 0≤Efh 0≤M) 0≤h
               (band-mul ef (Ef *ℝ h) m M 0≤Efh 0≤M bef bm)
               (band-self h 0≤h)

    t4-sq : ((Ef *ℝ h) *ℝ M) *ℝ h ≈ℝ (Ef *ℝ M) *ℝ (h *ℝ h)
    t4-sq = ≈ℝ-trans (*ℝ-cong (mul3-shift Ef h M) ≈ℝ-refl)
             (*ℝ-assoc (Ef *ℝ M) h h)

    t4 : InBand ((ef *ℝ m) *ℝ h) ((Ef *ℝ M) *ℝ (h *ℝ h))
    t4 = band-weaken ((ef *ℝ m) *ℝ h) (((Ef *ℝ h) *ℝ M) *ℝ h)
           ((Ef *ℝ M) *ℝ (h *ℝ h))
           (≈⇒≤-l (((Ef *ℝ h) *ℝ M) *ℝ h)
             ((Ef *ℝ M) *ℝ (h *ℝ h)) t4-sq)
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
                     ((L *ℝ M) *ℝ (h *ℝ h) +ℝ (L *ℝ Eg) *ℝ (h *ℝ h))
    pair12 = band-add ((l *ℝ m) *ℝ (h *ℝ h)) ((L *ℝ M) *ℝ (h *ℝ h))
               ((l *ℝ h) *ℝ eg) ((L *ℝ Eg) *ℝ (h *ℝ h)) t1 t2

    pair45 : InBand ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)
                     ((Ef *ℝ M) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h))
    pair45 = band-add ((ef *ℝ m) *ℝ h) ((Ef *ℝ M) *ℝ (h *ℝ h))
               (ef *ℝ eg) ((Ef *ℝ Eg) *ℝ (h *ℝ h)) t4 t5

    inner : InBand
              (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))
              (((L *ℝ M) *ℝ (h *ℝ h) +ℝ (L *ℝ Eg) *ℝ (h *ℝ h))
                +ℝ ((Ef *ℝ M) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h)))
    inner = band-add
              ((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
              ((L *ℝ M) *ℝ (h *ℝ h) +ℝ (L *ℝ Eg) *ℝ (h *ℝ h))
              ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)
              ((Ef *ℝ M) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h))
              pair12 pair45

    total : InBand
              ((X *ℝ eg +ℝ ef *ℝ Y)
                +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                    +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)))
              (((Xb *ℝ Eg) *ℝ h +ℝ (Ef *ℝ Yb) *ℝ h)
                +ℝ (((L *ℝ M) *ℝ (h *ℝ h) +ℝ (L *ℝ Eg) *ℝ (h *ℝ h))
                    +ℝ ((Ef *ℝ M) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h))))
    total = band-add
              (X *ℝ eg +ℝ ef *ℝ Y)
              ((Xb *ℝ Eg) *ℝ h +ℝ (Ef *ℝ Yb) *ℝ h)
              (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
                +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))
              (((L *ℝ M) *ℝ (h *ℝ h) +ℝ (L *ℝ Eg) *ℝ (h *ℝ h))
                +ℝ ((Ef *ℝ M) *ℝ (h *ℝ h) +ℝ (Ef *ℝ Eg) *ℝ (h *ℝ h)))
              pair6 inner
