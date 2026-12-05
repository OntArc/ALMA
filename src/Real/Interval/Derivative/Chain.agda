------------------------------------------------------------------------
-- The derivative of a composition with a monotone inner function
--
-- 单调内层复合的导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Chain where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _*_)
open import Data.Rational.Properties using (<⇒≤)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (rat-shrink)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; +ℝ-identityˡ; sub-add-cancelℝ; x-ℝx)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.Derivative.Bounds using
  (rat-above; rat-min; scale-cap; scale-upper; cap-mul; ≈⇒≤-l)
open import Real.Interval.Derivative.Band using
  (InBand; band-mul; band-weaken; band-pre)
open import Real.Interval.Derivative.ProductBand using (band-self)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Precision using (k1)
open import Real.Interval.Derivative.Laws using (sum-sides)
open import Real.Interval.Exp.AddReal using (0≤add)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Infimum using (≤ℝ-neg)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-distribˡ-+; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using
  (+ℝ-cong; ≈-neg; *ℝ-neg; *ℝ-≤-mono; *ℝ-nonNeg)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-resp-≈; <⇒≤ℝ; ≤ℝ-<trans; <-≤ℝ-trans; ≤ℝ-refl; ≤ℝ-+-mono)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎; _≤ℝ⟨_⟩<[_])
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect; embedℚ-≤)

------------------------------------------------------------------------
-- Absorbing a shared factor
--
-- 吸收共享因子

-- An error bounded by a product of a factor and the increment is
-- squeezed by a cap on that factor alone.
--
-- 误差被因子与增量之积界住时，只要把因子单独封顶即可收紧。
scale-up-mul : (c B E orig h : RealI)
  (0≤c : 0ℝ ≤ℝ c) (0≤B : 0ℝ ≤ℝ B) (0≤h : 0ℝ ≤ℝ h) →
  c *ℝ B ≤ℝ E → orig ≤ℝ B *ℝ h → c *ℝ orig ≤ℝ E *ℝ h
scale-up-mul c B E orig h 0≤c 0≤B 0≤h cap b =
  beginℝ≤ c *ℝ orig
    ≈ℝ⟨ *ℝ-comm c orig ⟩≤
      orig *ℝ c
    ≤ℝ⟨ *ℝ-≤-mono orig (B *ℝ h) c b 0≤c ⟩
      (B *ℝ h) *ℝ c
    ≈ℝ⟨ *ℝ-comm (B *ℝ h) c ⟩≤
      c *ℝ (B *ℝ h)
    ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc c B h) ⟩≤
      (c *ℝ B) *ℝ h
    ≤ℝ⟨ *ℝ-≤-mono (c *ℝ B) E h cap 0≤h ⟩
      E *ℝ h
  ≤ℝ∎

------------------------------------------------------------------------
-- Splitting and rescaling the residual
--
-- 拆残差并重新缩放

-- Removing and reinserting a common term splits the residual into two
-- parts, one of which carries the inner increment as its prediction.
--
-- 把一个公共项先减去再加回，残差便拆成两段，其中一段以内层增量作为预测。
split-two : (u mk tH : RealI) →
  (u -ℝ tH) ≈ℝ ((u -ℝ mk) +ℝ (mk -ℝ tH))
split-two u mk tH =
  let
    a : (negℝ mk +ℝ mk) ≈ℝ 0ℝ
    a = ≈ℝ-trans (+ℝ-comm (negℝ mk) mk) (x-ℝx mk)

    s1 : (u +ℝ negℝ mk) +ℝ (mk +ℝ negℝ tH)
       ≈ℝ u +ℝ (negℝ mk +ℝ (mk +ℝ negℝ tH))
    s1 = +ℝ-assoc u (negℝ mk) (mk +ℝ negℝ tH)

    s2 : u +ℝ (negℝ mk +ℝ (mk +ℝ negℝ tH))
       ≈ℝ u +ℝ ((negℝ mk +ℝ mk) +ℝ negℝ tH)
    s2 = +ℝ-cong ≈ℝ-refl (≈ℝ-sym (+ℝ-assoc (negℝ mk) mk (negℝ tH)))

    s3 : u +ℝ ((negℝ mk +ℝ mk) +ℝ negℝ tH) ≈ℝ u +ℝ (0ℝ +ℝ negℝ tH)
    s3 = +ℝ-cong ≈ℝ-refl (+ℝ-cong a ≈ℝ-refl)

    s4 : u +ℝ (0ℝ +ℝ negℝ tH) ≈ℝ u +ℝ negℝ tH
    s4 = +ℝ-cong ≈ℝ-refl (+ℝ-identityˡ (negℝ tH))
  in
    beginℝ
      u +ℝ negℝ tH
        ≈ℝ⟨ ≈ℝ-sym s4 ⟩
      u +ℝ (0ℝ +ℝ negℝ tH)
        ≈ℝ⟨ ≈ℝ-sym s3 ⟩
      u +ℝ ((negℝ mk +ℝ mk) +ℝ negℝ tH)
        ≈ℝ⟨ ≈ℝ-sym s2 ⟩
      u +ℝ (negℝ mk +ℝ (mk +ℝ negℝ tH))
        ≈ℝ⟨ ≈ℝ-sym s1 ⟩
      (u +ℝ negℝ mk) +ℝ (mk +ℝ negℝ tH)
      ∎ℝ

-- The second part is the inner residual scaled by the outer slope.
--
-- 第二段是内层残差乘上外层斜率。
gr-shape : (m kk l h : RealI) →
  ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h)) ≈ℝ m *ℝ (kk -ℝ (l *ℝ h))
gr-shape m kk l h =
  let
    g1 : (m *ℝ kk) +ℝ negℝ ((m *ℝ l) *ℝ h) ≈ℝ (m *ℝ kk) +ℝ negℝ (m *ℝ (l *ℝ h))
    g1 = +ℝ-cong ≈ℝ-refl (≈-neg (*ℝ-assoc m l h))

    g2 : (m *ℝ kk) +ℝ negℝ (m *ℝ (l *ℝ h)) ≈ℝ (m *ℝ kk) +ℝ (m *ℝ negℝ (l *ℝ h))
    g2 = +ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-neg m (l *ℝ h)))

    g3 : (m *ℝ kk) +ℝ (m *ℝ negℝ (l *ℝ h)) ≈ℝ m *ℝ (kk +ℝ negℝ (l *ℝ h))
    g3 = ≈ℝ-sym (*ℝ-distribˡ-+ m kk (negℝ (l *ℝ h)))
  in
    beginℝ
      (m *ℝ kk) +ℝ negℝ ((m *ℝ l) *ℝ h)
        ≈ℝ⟨ g1 ⟩
      (m *ℝ kk) +ℝ negℝ (m *ℝ (l *ℝ h))
        ≈ℝ⟨ g2 ⟩
      (m *ℝ kk) +ℝ (m *ℝ negℝ (l *ℝ h))
        ≈ℝ⟨ g3 ⟩
      m *ℝ (kk +ℝ negℝ (l *ℝ h))
      ∎ℝ

-- The first part is insensitive to which representative of the shifted
-- inner value the outer function receives.
--
-- 第一段与内层移位点的代表选取无关。
fr-shift :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (X gh gx kk m : RealI)
  (pgH : 0ℝ ≤ℝ gh) (pAdd : 0ℝ ≤ℝ gx +ℝ kk)
  (f-ext : ∀ (y y' : RealI) (p : 0ℝ ≤ℝ y) (q : 0ℝ ≤ℝ y') →
             y ≈ℝ y' → f y p ≈ℝ f y' q)
  (arg≈ : gx +ℝ kk ≈ℝ gh) →
  ((f gh pgH -ℝ X) -ℝ (m *ℝ kk))
  ≈ℝ ((f (gx +ℝ kk) pAdd -ℝ X) -ℝ (m *ℝ kk))
fr-shift f X gh gx kk m pgH pAdd f-ext arg≈ =
  let
    fA≈ : f gh pgH ≈ℝ f (gx +ℝ kk) pAdd
    fA≈ = ≈ℝ-sym (f-ext (gx +ℝ kk) gh pAdd pgH arg≈)
  in
    +ℝ-cong (+ℝ-cong fA≈ ≈ℝ-refl) ≈ℝ-refl

------------------------------------------------------------------------
-- The inner increment stays under the outer radius
--
-- 内层增量不越过外层半径

-- The inner increment inherits a rational ceiling from the inner
-- derivative and the inner slope.
--
-- 内层增量从内层导数与内层斜率继承一个有理上界。
kk-rise : (l h kk eεB : RealI) →
  (kk -ℝ (l *ℝ h) ≤ℝ eεB *ℝ h) → kk ≤ℝ (l +ℝ eεB) *ℝ h
kk-rise l h kk eεB bdg-u =
  beginℝ≤ kk
    ≈ℝ⟨ ≈ℝ-sym (sub-add-cancelℝ kk (l *ℝ h)) ⟩≤
      (kk -ℝ (l *ℝ h)) +ℝ (l *ℝ h)
    ≤ℝ⟨ ≤ℝ-+-mono {x = kk -ℝ (l *ℝ h)} {y = eεB *ℝ h}
                   {z = l *ℝ h} bdg-u ⟩
      (eεB *ℝ h) +ℝ (l *ℝ h)
    ≈ℝ⟨ ≈ℝ-trans (≈ℝ-sym (*ℝ-distribʳ-+ h eεB l))
                   (*ℝ-cong (+ℝ-comm eεB l) ≈ℝ-refl) ⟩≤
      (l +ℝ eεB) *ℝ h
  ≤ℝ∎

-- The inner increment stays under the radius read off the slope band.
--
-- 内层增量不越过由斜率带读出的半径。
kk-rise-band : (l L h kk eεB : RealI) →
  0ℝ ≤ℝ h → l ≤ℝ L → 0ℝ ≤ℝ eεB →
  (kk -ℝ (l *ℝ h) ≤ℝ eεB *ℝ h) → kk ≤ℝ (L +ℝ eεB) *ℝ h
kk-rise-band l L h kk eεB 0≤h l≤L 0≤eεB bdg-u =
  ≤ℝ-trans (kk-rise l h kk eεB bdg-u)
    (*ℝ-≤-mono (l +ℝ eεB) (L +ℝ eεB) h (≤ℝ-+-mono l≤L) 0≤h)

-- A ceiling on the inner increment keeps it strictly under the outer
-- radius once the increment is small enough.
--
-- 内层增量的上界使它一旦足够小就严格落在外层半径之内。
kk-le-dF : (qL dF : ℚ) (n : ℕ) (h kk Lh : RealI)
  (0≤Lh : 0ℝ ≤ℝ Lh) (0≤h : 0ℝ ≤ℝ h)
  (h≤εn : h ≤ℝ embedℚ (ε n)) (Lh≤qL : Lh ≤ℝ embedℚ qL)
  (εnqL<dF : ε n * qL < dF) (kk≤Lh : kk ≤ℝ Lh *ℝ h) →
  kk <ℝ embedℚ dF
kk-le-dF qL dF n h kk Lh 0≤Lh 0≤h h≤εn Lh≤qL εnqL<dF kk≤Lh =
  let
    0≤eεn : 0ℝ ≤ℝ embedℚ (ε n)
    0≤eεn = <⇒≤ℝ (0<embedℚ (ε n) (0<ε n))

    hL≤ : h *ℝ Lh ≤ℝ embedℚ (ε n * qL)
    hL≤ = cap-mul h Lh (ε n) qL 0≤Lh 0≤eεn h≤εn Lh≤qL

    Lh*≤ : Lh *ℝ h ≤ℝ embedℚ (ε n * qL)
    Lh*≤ = ≤ℝ-resp-≈ (*ℝ-comm h Lh) ≈ℝ-refl hL≤

    kk≤en : kk ≤ℝ embedℚ (ε n * qL)
    kk≤en = ≤ℝ-trans kk≤Lh Lh*≤

    en<dF : embedℚ (ε n * qL) <ℝ embedℚ dF
    en<dF = embedℚ-mono (ε n * qL) dF εnqL<dF
  in
    ≤ℝ-<trans kk≤en en<dF

------------------------------------------------------------------------
-- The bounds of the two brackets
--
-- 两段残差的界

-- The outer bracket is bounded above at the shared precision.
--
-- 外层那一段在共享精度上有上界。
fr-hitop :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (X gh gx kk m h e1 eεA Lh : RealI)
  (pgH : 0ℝ ≤ℝ gh) (pAdd : 0ℝ ≤ℝ gx +ℝ kk)
  (0≤eεA : 0ℝ ≤ℝ eεA) (0≤Lh : 0ℝ ≤ℝ Lh) (0≤h : 0ℝ ≤ℝ h)
  (f-ext : ∀ (y y' : RealI) (p : 0ℝ ≤ℝ y) (q : 0ℝ ≤ℝ y') →
             y ≈ℝ y' → f y p ≈ℝ f y' q)
  (arg≈ : gx +ℝ kk ≈ℝ gh)
  (capA′ : eεA *ℝ Lh ≤ℝ e1) (kk≤Lh : kk ≤ℝ Lh *ℝ h)
  (up : ((f (gx +ℝ kk) pAdd -ℝ X) -ℝ (m *ℝ kk)) ≤ℝ eεA *ℝ kk) →
  ((f gh pgH -ℝ X) -ℝ (m *ℝ kk)) ≤ℝ e1 *ℝ h
fr-hitop f X gh gx kk m h e1 eεA Lh pgH pAdd 0≤eεA 0≤Lh 0≤h
  f-ext arg≈ capA′ kk≤Lh up =
  let
    fr≈ = fr-shift f X gh gx kk m pgH pAdd f-ext arg≈

    cap-up : eεA *ℝ kk ≤ℝ e1 *ℝ h
    cap-up = scale-up-mul eεA Lh e1 kk h 0≤eεA 0≤Lh 0≤h capA′ kk≤Lh
  in
  beginℝ≤ ((f gh pgH -ℝ X) -ℝ (m *ℝ kk))
    ≈ℝ⟨ fr≈ ⟩≤
      ((f (gx +ℝ kk) pAdd -ℝ X) -ℝ (m *ℝ kk))
    ≤ℝ⟨ up ⟩
      eεA *ℝ kk
    ≤ℝ⟨ cap-up ⟩
      e1 *ℝ h
  ≤ℝ∎

-- The outer bracket is bounded below at the shared precision.
--
-- 外层那一段在共享精度下有下界。
fr-hitop-lower :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (X gh gx kk m h e1 eεA Lh : RealI)
  (pgH : 0ℝ ≤ℝ gh) (pAdd : 0ℝ ≤ℝ gx +ℝ kk)
  (0≤eεA : 0ℝ ≤ℝ eεA) (0≤Lh : 0ℝ ≤ℝ Lh) (0≤h : 0ℝ ≤ℝ h)
  (f-ext : ∀ (y y' : RealI) (p : 0ℝ ≤ℝ y) (q : 0ℝ ≤ℝ y') →
             y ≈ℝ y' → f y p ≈ℝ f y' q)
  (arg≈ : gx +ℝ kk ≈ℝ gh)
  (capA′ : eεA *ℝ Lh ≤ℝ e1) (kk≤Lh : kk ≤ℝ Lh *ℝ h)
  (lo : (0ℝ -ℝ (eεA *ℝ kk))
        ≤ℝ ((f (gx +ℝ kk) pAdd -ℝ X) -ℝ (m *ℝ kk))) →
  (0ℝ -ℝ (e1 *ℝ h)) ≤ℝ ((f gh pgH -ℝ X) -ℝ (m *ℝ kk))
fr-hitop-lower f X gh gx kk m h e1 eεA Lh pgH pAdd 0≤eεA 0≤Lh 0≤h
  f-ext arg≈ capA′ kk≤Lh lo =
  let
    fr≈ = fr-shift f X gh gx kk m pgH pAdd f-ext arg≈

    cap-up : eεA *ℝ kk ≤ℝ e1 *ℝ h
    cap-up = scale-up-mul eεA Lh e1 kk h 0≤eεA 0≤Lh 0≤h capA′ kk≤Lh

    shift-lo : (0ℝ -ℝ (e1 *ℝ h)) ≤ℝ (0ℝ -ℝ (eεA *ℝ kk))
    shift-lo =
      ≤ℝ-resp-≈ (≈ℝ-sym (+ℝ-identityˡ (negℝ (e1 *ℝ h))))
        (≈ℝ-sym (+ℝ-identityˡ (negℝ (eεA *ℝ kk))))
        (≤ℝ-neg cap-up)
  in
  beginℝ≤ (0ℝ -ℝ (e1 *ℝ h))
    ≤ℝ⟨ shift-lo ⟩
      (0ℝ -ℝ (eεA *ℝ kk))
    ≤ℝ⟨ lo ⟩
      ((f (gx +ℝ kk) pAdd -ℝ X) -ℝ (m *ℝ kk))
    ≈ℝ⟨ ≈ℝ-sym fr≈ ⟩≤
      ((f gh pgH -ℝ X) -ℝ (m *ℝ kk))
  ≤ℝ∎

-- The inner bracket lies in a band read from the inner residual band and
-- the band of the outer slope, so neither slope needs a sign.
--
-- 内层那一段落在由内层残差带与外层斜率带读出的带内，两个斜率都不必带符号。
gr-band :
  (m M kk l h : RealI) (ck jB : ℕ)
  (bm : InBand m M) (0≤M : 0ℝ ≤ℝ M) (0≤h : 0ℝ ≤ℝ h)
  (capB : M *ℝ embedℚ (ε jB) ≤ℝ embedℚ (ε ck)) →
  InBand (kk -ℝ (l *ℝ h)) (embedℚ (ε jB) *ℝ h) →
  InBand ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h)) (embedℚ (ε ck) *ℝ h)
gr-band m M kk l h ck jB bm 0≤M 0≤h capB bin =
  let
    0≤eεB : 0ℝ ≤ℝ embedℚ (ε jB)
    0≤eεB = <⇒≤ℝ (0<embedℚ (ε jB) (0<ε jB))

    prod : InBand (m *ℝ (kk -ℝ (l *ℝ h)))
                  (M *ℝ (embedℚ (ε jB) *ℝ h))
    prod = band-mul m M (kk -ℝ (l *ℝ h)) (embedℚ (ε jB) *ℝ h)
             0≤M (*ℝ-nonNeg (embedℚ (ε jB)) h 0≤eεB 0≤h) bm bin

    cap : M *ℝ (embedℚ (ε jB) *ℝ h) ≤ℝ embedℚ (ε ck) *ℝ h
    cap = ≤ℝ-trans
            (≈⇒≤-l (M *ℝ (embedℚ (ε jB) *ℝ h))
              ((M *ℝ embedℚ (ε jB)) *ℝ h)
              (≈ℝ-sym (*ℝ-assoc M (embedℚ (ε jB)) h)))
            (*ℝ-≤-mono (M *ℝ embedℚ (ε jB)) (embedℚ (ε ck)) h capB 0≤h)

    back : m *ℝ (kk -ℝ (l *ℝ h)) ≈ℝ ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h))
    back = ≈ℝ-sym (gr-shape m kk l h)
  in
    band-pre (m *ℝ (kk -ℝ (l *ℝ h)))
      ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h)) (embedℚ (ε ck) *ℝ h) back
      (band-weaken (m *ℝ (kk -ℝ (l *ℝ h)))
        (M *ℝ (embedℚ (ε jB) *ℝ h)) (embedℚ (ε ck) *ℝ h) cap prod)

------------------------------------------------------------------------
-- The two bounds of the composite residual
--
-- 复合残差的两条界

-- At one level the composite residual is squeezed between the shared
-- precision and its negation.
--
-- 在一个层级上，复合残差被共享精度及其取负两头夹住。
chain-body : (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (0≤g : ∀ (y : RealI) (p : 0ℝ ≤ℝ y) → 0ℝ ≤ℝ g y p) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l m : RealI) (k : ℕ) (d : ℚ) → Set
chain-body f g 0≤g x 0≤x l m k d =
  ∀ (h : RealI) (0<h : 0ℝ <ℝ h) (h<d : h <ℝ embedℚ d)
    (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
    (((f (g (x +ℝ h) 0≤x+h) (0≤g (x +ℝ h) 0≤x+h)
        -ℝ f (g x 0≤x) (0≤g x 0≤x)) -ℝ ((m *ℝ l) *ℝ h))
     ≤ℝ embedℚ (ε k) *ℝ h)
    × ((0ℝ -ℝ (embedℚ (ε k) *ℝ h))
       ≤ℝ ((f (g (x +ℝ h) 0≤x+h) (0≤g (x +ℝ h) 0≤x+h)
             -ℝ f (g x 0≤x) (0≤g x 0≤x)) -ℝ ((m *ℝ l) *ℝ h)))

------------------------------------------------------------------------
-- One level of the chain rule
--
-- 链式律的一个层级

-- Given the two derivatives at the chosen levels, one level of the
-- composite derivative is assembled: the radius is the smaller of the
-- inner radius and the shared tolerance, and the two brackets are
-- bounded at the shared precision.
--
-- 两份导数在选定层级上给出后，复合导数的一个层级即可装配：半径取内层
-- 半径与共享容差的较小者，两段残差在共享精度上各得一条界。
chain-at :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l L m M : RealI) (bl : InBand l L) (bm : InBand m M)
  (0≤L : 0ℝ ≤ℝ L) (0≤M : 0ℝ ≤ℝ M)
  (f-ext : ∀ (y y' : RealI) (p : 0ℝ ≤ℝ y) (q : 0ℝ ≤ℝ y') →
             y ≈ℝ y' → f y p ≈ℝ f y' q)
  (0≤g : ∀ (y : RealI) (p : 0ℝ ≤ℝ y) → 0ℝ ≤ℝ g y p)
  (rise : ∀ (h : RealI) (0<h : 0ℝ <ℝ h) (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
            0ℝ <ℝ (g (x +ℝ h) 0≤x+h -ℝ g x 0≤x))
  (dg : DerivAtʳ-dom g x 0≤x l)
  (df : DerivAtʳ-dom f (g x 0≤x) (0≤g x 0≤x) m)
  (k jA jB n : ℕ) (qL : ℚ)
  (εnqL<dF : ε n * qL < proj₁ (df jA))
  (Lh<qL : L +ℝ embedℚ (ε jB) <ℝ embedℚ qL)
  (capA′ : embedℚ (ε jA) *ℝ (L +ℝ embedℚ (ε jB)) ≤ℝ embedℚ (ε (k1 k)))
  (capB≤ : M *ℝ embedℚ (ε jB) ≤ℝ embedℚ (ε (k1 k))) →
  Σ ℚ (λ d → (0ℚ < d) × chain-body f g 0≤g x 0≤x l m k d)
chain-at f g x 0≤x l L m M bl bm 0≤L 0≤M f-ext 0≤g rise dg df
  k jA jB n qL εnqL<dF Lh<qL capA′ capB≤ =
  let
    Lh : RealI
    Lh = L +ℝ embedℚ (ε jB)

    0≤eεB : 0ℝ ≤ℝ embedℚ (ε jB)
    0≤eεB = <⇒≤ℝ (0<embedℚ (ε jB) (0<ε jB))

    0≤Lh : 0ℝ ≤ℝ Lh
    0≤Lh = 0≤add L (embedℚ (ε jB)) 0≤L 0≤eεB

    Lh≤qL : Lh ≤ℝ embedℚ qL
    Lh≤qL = <⇒≤ℝ Lh<qL

    e1 : RealI
    e1 = embedℚ (ε (k1 k))

    eεA : RealI
    eεA = embedℚ (ε jA)

    0≤eεA : 0ℝ ≤ℝ eεA
    0≤eεA = <⇒≤ℝ (0<embedℚ (ε jA) (0<ε jA))

    dfA = df jA

    dF : ℚ
    dF = proj₁ dfA

    bDF = proj₂ (proj₂ dfA)

    dgB = dg jB

    dG : ℚ
    dG = proj₁ dgB

    0<dG : 0ℚ < dG
    0<dG = proj₁ (proj₂ dgB)

    bDG = proj₂ (proj₂ dgB)

    pm = rat-min dG (ε n) 0<dG (0<ε n)

    d : ℚ
    d = proj₁ pm

    0<d : 0ℚ < d
    0<d = proj₁ (proj₁ (proj₂ pm))

    d≤dG : d ≤ dG
    d≤dG = proj₂ (proj₁ (proj₂ pm))

    d≤εn : d ≤ ε n
    d≤εn = proj₂ (proj₂ pm)
  in
    d , 0<d ,
      (λ h 0<h h<d 0≤x+h →
        let
          0≤h : 0ℝ ≤ℝ h
          0≤h = <⇒≤ℝ 0<h

          h<dG : h <ℝ embedℚ dG
          h<dG = <-≤ℝ-trans h<d (embedℚ-≤ d dG d≤dG)

          h<εn : h <ℝ embedℚ (ε n)
          h<εn = <-≤ℝ-trans h<d (embedℚ-≤ d (ε n) d≤εn)

          h≤εn : h ≤ℝ embedℚ (ε n)
          h≤εn = <⇒≤ℝ h<εn

          gx : RealI
          gx = g x 0≤x

          pgx : 0ℝ ≤ℝ gx
          pgx = 0≤g x 0≤x

          gh : RealI
          gh = g (x +ℝ h) 0≤x+h

          pgH : 0ℝ ≤ℝ gh
          pgH = 0≤g (x +ℝ h) 0≤x+h

          kk : RealI
          kk = gh -ℝ gx

          0<kk : 0ℝ <ℝ kk
          0<kk = rise h 0<h 0≤x+h

          0≤kk : 0ℝ ≤ℝ kk
          0≤kk = <⇒≤ℝ 0<kk

          pAdd : 0ℝ ≤ℝ gx +ℝ kk
          pAdd = 0≤add gx kk pgx 0≤kk

          arg≈ : gx +ℝ kk ≈ℝ gh
          arg≈ = ≈ℝ-trans (+ℝ-comm gx kk) (sub-add-cancelℝ gh gx)

          bdg = bDG h 0<h h<dG 0≤x+h

          kk≤Lh : kk ≤ℝ Lh *ℝ h
          kk≤Lh = kk-rise-band l L h kk (embedℚ (ε jB)) 0≤h (proj₁ bl)
                    0≤eεB (proj₁ bdg)

          kk<dF : kk <ℝ embedℚ dF
          kk<dF = kk-le-dF qL dF n h kk Lh 0≤Lh 0≤h h≤εn Lh≤qL
                    εnqL<dF kk≤Lh

          bdf = bDF kk 0<kk kk<dF pAdd

          fr≤ : ((f gh pgH -ℝ f gx pgx) -ℝ (m *ℝ kk)) ≤ℝ e1 *ℝ h
          fr≤ = fr-hitop f (f gx pgx) gh gx kk m h e1 eεA Lh
                  pgH pAdd 0≤eεA 0≤Lh 0≤h f-ext arg≈ capA′ kk≤Lh (proj₁ bdf)

          fr-lo : (0ℝ -ℝ (e1 *ℝ h))
                  ≤ℝ ((f gh pgH -ℝ f gx pgx) -ℝ (m *ℝ kk))
          fr-lo = fr-hitop-lower f (f gx pgx) gh gx kk m h e1 eεA Lh
                    pgH pAdd 0≤eεA 0≤Lh 0≤h f-ext arg≈ capA′ kk≤Lh (proj₂ bdf)

          grb : InBand ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h)) (e1 *ℝ h)
          grb = gr-band m M kk l h (k1 k) jB bm 0≤M 0≤h capB≤
                  (proj₁ bdg , proj₂ bdg)

          gr≤ : ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h)) ≤ℝ e1 *ℝ h
          gr≤ = proj₁ grb

          gr-lo : (0ℝ -ℝ (e1 *ℝ h))
                  ≤ℝ ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h))
          gr-lo = proj₂ grb

          res : RealI
          res = (f gh pgH -ℝ f gx pgx) -ℝ ((m *ℝ l) *ℝ h)

          split : res
                ≈ℝ ((f gh pgH -ℝ f gx pgx) -ℝ (m *ℝ kk))
                  +ℝ ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h))
          split = split-two (f gh pgH -ℝ f gx pgx) (m *ℝ kk) ((m *ℝ l) *ℝ h)
        in
          sum-sides k h ((f gh pgH -ℝ f gx pgx) -ℝ (m *ℝ kk))
            ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h)) res split fr≤ gr≤ fr-lo gr-lo)

------------------------------------------------------------------------
-- The chain rule along a strictly rising inner function
--
-- 沿严格上升内层的链式律

-- The inner function rises strictly, so that the inner increment is a
-- legitimate right increment for the outer derivative.
-- The outer function only has to respect the equivalence of its argument
-- and of its domain proof.
--
-- 内层严格上升，故内层增量可以作为外层导数所需的右增量。
-- 外层函数只需对变元及其定义域证明的等价保持无差别。
deriv-chain-mono :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l L m M : RealI) (bl : InBand l L) (bm : InBand m M)
  (0≤L : 0ℝ ≤ℝ L) (0≤M : 0ℝ ≤ℝ M)
  (f-ext : ∀ (y y' : RealI) (p : 0ℝ ≤ℝ y) (q : 0ℝ ≤ℝ y') →
             y ≈ℝ y' → f y p ≈ℝ f y' q)
  (0≤g : ∀ (y : RealI) (p : 0ℝ ≤ℝ y) → 0ℝ ≤ℝ g y p)
  (rise : ∀ (h : RealI) (0<h : 0ℝ <ℝ h) (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
            0ℝ <ℝ (g (x +ℝ h) 0≤x+h -ℝ g x 0≤x)) →
  (dg : DerivAtʳ-dom g x 0≤x l) →
  (df : DerivAtʳ-dom f (g x 0≤x) (0≤g x 0≤x) m) →
  DerivAtʳ-dom (λ y p → f (g y p) (0≤g y p)) x 0≤x (m *ℝ l)
deriv-chain-mono f g x 0≤x l L m M bl bm 0≤L 0≤M f-ext 0≤g rise dg df k =
  let
    qb : Σ ℚ (λ q → M <ℝ embedℚ q)
    qb = rat-above M

    qm : ℚ
    qm = proj₁ qb

    M<qm : M <ℝ embedℚ qm
    M<qm = proj₂ qb

    0<qm : 0ℚ < qm
    0<qm = embedℚ-reflect 0ℚ qm (≤ℝ-<trans 0≤M M<qm)

    capB = scale-cap M (k1 k) qm 0<qm (<⇒≤ℝ M<qm)

    jB : ℕ
    jB = proj₁ capB

    capB≤ : M *ℝ embedℚ (ε jB) ≤ℝ embedℚ (ε (k1 k))
    capB≤ = proj₂ capB

    Lh : RealI
    Lh = L +ℝ embedℚ (ε jB)

    0≤eεB : 0ℝ ≤ℝ embedℚ (ε jB)
    0≤eεB = <⇒≤ℝ (0<embedℚ (ε jB) (0<ε jB))

    0≤Lh : 0ℝ ≤ℝ Lh
    0≤Lh = 0≤add L (embedℚ (ε jB)) 0≤L 0≤eεB

    qLb = rat-above Lh

    qL : ℚ
    qL = proj₁ qLb

    Lh<qL : Lh <ℝ embedℚ qL
    Lh<qL = proj₂ qLb

    0<qL : 0ℚ < qL
    0<qL = embedℚ-reflect 0ℚ qL (≤ℝ-<trans 0≤Lh Lh<qL)

    Lh≤qL : Lh ≤ℝ embedℚ qL
    Lh≤qL = <⇒≤ℝ Lh<qL

    capA = scale-cap Lh (k1 k) qL 0<qL Lh≤qL

    jA : ℕ
    jA = proj₁ capA

    capA≤ : Lh *ℝ embedℚ (ε jA) ≤ℝ embedℚ (ε (k1 k))
    capA≤ = proj₂ capA

    capA′ : embedℚ (ε jA) *ℝ Lh ≤ℝ embedℚ (ε (k1 k))
    capA′ = ≤ℝ-resp-≈ (*ℝ-comm Lh (embedℚ (ε jA))) ≈ℝ-refl capA≤

    dfA = df jA

    dF : ℚ
    dF = proj₁ dfA

    0<dF : 0ℚ < dF
    0<dF = proj₁ (proj₂ dfA)

    sh = rat-shrink qL (<⇒≤ 0<qL) dF 0<dF

    n : ℕ
    n = proj₁ sh

    εnqL<dF : ε n * qL < dF
    εnqL<dF = proj₂ sh
  in
    chain-at f g x 0≤x l L m M bl bm 0≤L 0≤M f-ext 0≤g rise dg df
      k jA jB n qL εnqL<dF Lh<qL capA′ capB≤

-- The chain rule for two slopes that are strictly positive, as a special
-- case of the band form with the value itself as radius.
--
-- 两个斜率严格为正时的链式律，即取自身为半径的带形式的特例。
deriv-chain-pos :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l m : RealI) (0<l : 0ℝ <ℝ l) (0<m : 0ℝ <ℝ m)
  (f-ext : ∀ (y y' : RealI) (p : 0ℝ ≤ℝ y) (q : 0ℝ ≤ℝ y') →
             y ≈ℝ y' → f y p ≈ℝ f y' q)
  (0≤g : ∀ (y : RealI) (p : 0ℝ ≤ℝ y) → 0ℝ ≤ℝ g y p)
  (rise : ∀ (h : RealI) (0<h : 0ℝ <ℝ h) (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
            0ℝ <ℝ (g (x +ℝ h) 0≤x+h -ℝ g x 0≤x)) →
  (dg : DerivAtʳ-dom g x 0≤x l) →
  (df : DerivAtʳ-dom f (g x 0≤x) (0≤g x 0≤x) m) →
  DerivAtʳ-dom (λ y p → f (g y p) (0≤g y p)) x 0≤x (m *ℝ l)
deriv-chain-pos f g x 0≤x l m 0<l 0<m f-ext 0≤g rise dg df =
  deriv-chain-mono f g x 0≤x l l m m
    (band-self l (<⇒≤ℝ 0<l)) (band-self m (<⇒≤ℝ 0<m))
    (<⇒≤ℝ 0<l) (<⇒≤ℝ 0<m) f-ext 0≤g rise dg df
