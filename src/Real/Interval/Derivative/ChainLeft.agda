------------------------------------------------------------------------
-- The chain rule for left derivatives
--
-- 左导数的链式律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.ChainLeft where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _*_)
open import Data.Rational.Properties using (<⇒≤)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (rat-shrink)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; -ℝ-zeroˡ; +ℝ-identityˡ; sub-add-cancelℝ; x-ℝx
  ; negℝ-negℝ; negℝ-0ℝ)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.Derivative.Band using
  (InBand; band-mul; band-weaken; band-pre; band-neg)
open import Real.Interval.Derivative.Bounds using
  (rat-above; rat-min; scale-cap; cap-mul; ≈⇒≤-l)
open import Real.Interval.Derivative.Chain using
  (scale-up-mul; split-two; gr-shape; fr-shift; kk-le-dF; deriv-chain-mono)
open import Real.Interval.Derivative.Domain using
  (DerivAtʳ-dom; DerivAtˡ-dom-at; DerivAt-dom-at; deriv-two-sided)
open import Real.Interval.Derivative.Laws using (sum-sides)
open import Real.Interval.Derivative.LawsLeft using (neg-incr-nonNeg)
open import Real.Interval.Derivative.Precision using (k1)
open import Real.Interval.Exp.AddReal using (0≤add)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-distribˡ-+; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using
  (+ℝ-cong; ≈-neg; *ℝ-neg; *ℝ-≤-mono; *ℝ-nonNeg; ≈-<-respʳ)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-neg; ≤ℝ-refl; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-<trans
  ; <-≤ℝ-trans)
open import Real.Interval.OrderLaws using (<-neg; ≈-<-resp)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤; embedℚ-reflect)

------------------------------------------------------------------------
-- The inner increment seen through its size
--
-- 由大小看出的内层增量

-- The inner band's lower side bounds the size of the inner increment by the
-- inner slope band and the increment's own size.
--
-- 内层带的下侧用内层斜率带与增量自身的大小界住内层增量的大小。
kk-sizeˡ :
  (l L h kk eεB : RealI) → 0ℝ ≤ℝ (negℝ h) → l ≤ℝ L → 0ℝ ≤ℝ eεB →
  InBand (kk -ℝ (l *ℝ h)) (eεB *ℝ negℝ h) →
  negℝ kk ≤ℝ (L +ℝ eεB) *ℝ (negℝ h)
kk-sizeˡ l L h kk eεB 0≤u l≤L 0≤eεB bin =
  let
    u : RealI
    u = negℝ h

    h≈ : h ≈ℝ negℝ u
    h≈ = ≈ℝ-sym (negℝ-negℝ h)

    lo : (0ℝ -ℝ (eεB *ℝ u)) ≤ℝ (kk -ℝ (l *ℝ h))
    lo = proj₂ bin

    step : ((0ℝ -ℝ (eεB *ℝ u)) +ℝ (l *ℝ h)) ≤ℝ kk
    step = ≤ℝ-resp-≈
             {x = (0ℝ -ℝ (eεB *ℝ u)) +ℝ (l *ℝ h)}
             {x' = (0ℝ -ℝ (eεB *ℝ u)) +ℝ (l *ℝ h)}
             {y = (kk -ℝ (l *ℝ h)) +ℝ (l *ℝ h)}
             {y' = kk}
             ≈ℝ-refl (sub-add-cancelℝ kk (l *ℝ h))
             (≤ℝ-+-mono {x = 0ℝ -ℝ (eεB *ℝ u)} {y = kk -ℝ (l *ℝ h)}
                        {z = l *ℝ h} lo)

    lh≈ : l *ℝ h ≈ℝ negℝ (l *ℝ u)
    lh≈ = ≈ℝ-trans (*ℝ-cong ≈ℝ-refl h≈) (*ℝ-neg l u)

    e0≈ : (0ℝ -ℝ (eεB *ℝ u)) ≈ℝ negℝ (eεB *ℝ u)
    e0≈ = -ℝ-zeroˡ (eεB *ℝ u)

    sum≈ : negℝ (eεB *ℝ u) +ℝ negℝ (l *ℝ u)
             ≈ℝ negℝ (eεB *ℝ u +ℝ l *ℝ u)
    sum≈ = ≈ℝ-sym (negℝ-+-distrib (eεB *ℝ u) (l *ℝ u))

    grp≈ : (eεB *ℝ u +ℝ l *ℝ u) ≈ℝ (eεB +ℝ l) *ℝ u
    grp≈ = ≈ℝ-sym (*ℝ-distribʳ-+ u eεB l)

    A≈ : ((0ℝ -ℝ (eεB *ℝ u)) +ℝ (l *ℝ h)) ≈ℝ negℝ ((eεB +ℝ l) *ℝ u)
    A≈ =
      beginℝ
        (0ℝ -ℝ (eεB *ℝ u)) +ℝ (l *ℝ h)
          ≈ℝ⟨ +ℝ-cong e0≈ lh≈ ⟩
        negℝ (eεB *ℝ u) +ℝ negℝ (l *ℝ u)
          ≈ℝ⟨ sum≈ ⟩
        negℝ (eεB *ℝ u +ℝ l *ℝ u)
          ≈ℝ⟨ ≈-neg grp≈ ⟩
        negℝ ((eεB +ℝ l) *ℝ u)
        ∎ℝ

    neg≤ : negℝ ((eεB +ℝ l) *ℝ u) ≤ℝ kk
    neg≤ = ≤ℝ-resp-≈
             {x = (0ℝ -ℝ (eεB *ℝ u)) +ℝ (l *ℝ h)}
             {x' = negℝ ((eεB +ℝ l) *ℝ u)}
             {y = kk} {y' = kk}
             A≈ ≈ℝ-refl step

    size≤ : negℝ kk ≤ℝ (eεB +ℝ l) *ℝ u
    size≤ = ≤ℝ-resp-≈ ≈ℝ-refl (negℝ-negℝ ((eεB +ℝ l) *ℝ u))
              (≤ℝ-neg {x = negℝ ((eεB +ℝ l) *ℝ u)} {y = kk} neg≤)

    eL≤ : eεB +ℝ l ≤ℝ L +ℝ eεB
    eL≤ = ≤ℝ-resp-≈ ≈ℝ-refl (+ℝ-comm eεB L)
            (≤ℝ-+-monoˡ {x = l} {y = L} {z = eεB} l≤L)
  in
    ≤ℝ-trans size≤ (*ℝ-≤-mono (eεB +ℝ l) (L +ℝ eεB) u eL≤ 0≤u)

------------------------------------------------------------------------
-- The bounds of the two brackets
--
-- 两段残差的界

-- The outer bracket is bounded above at the shared precision, with the
-- outer band read on the size of the inner increment.
--
-- 外层那一段在共享精度上有上界，外层带按内层增量的大小读出。
fr-hitopˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (X gh gx kk m h u e1 eεA Lh : RealI)
  (pgH : 0ℝ ≤ℝ gh) (pAdd : 0ℝ ≤ℝ gx +ℝ kk)
  (0≤eεA : 0ℝ ≤ℝ eεA) (0≤Lh : 0ℝ ≤ℝ Lh) (0≤u : 0ℝ ≤ℝ u)
  (f-ext : ∀ (y y' : RealI) (p : 0ℝ ≤ℝ y) (q : 0ℝ ≤ℝ y') →
             y ≈ℝ y' → f y p ≈ℝ f y' q)
  (arg≈ : gx +ℝ kk ≈ℝ gh)
  (capA′ : eεA *ℝ Lh ≤ℝ e1) (kkSize : negℝ kk ≤ℝ Lh *ℝ u)
  (up : ((f (gx +ℝ kk) pAdd -ℝ X) -ℝ (m *ℝ kk))
          ≤ℝ eεA *ℝ (negℝ kk)) →
  ((f gh pgH -ℝ X) -ℝ (m *ℝ kk)) ≤ℝ e1 *ℝ u
fr-hitopˡ f X gh gx kk m h u e1 eεA Lh pgH pAdd 0≤eεA 0≤Lh 0≤u
  f-ext arg≈ capA′ kkSize up =
  let
    fr≈ = fr-shift f X gh gx kk m pgH pAdd f-ext arg≈

    cap-up : eεA *ℝ (negℝ kk) ≤ℝ e1 *ℝ u
    cap-up = scale-up-mul eεA Lh e1 (negℝ kk) u 0≤eεA 0≤Lh 0≤u capA′ kkSize
  in
  beginℝ≤ ((f gh pgH -ℝ X) -ℝ (m *ℝ kk))
    ≈ℝ⟨ fr≈ ⟩≤
      ((f (gx +ℝ kk) pAdd -ℝ X) -ℝ (m *ℝ kk))
    ≤ℝ⟨ up ⟩
      eεA *ℝ (negℝ kk)
    ≤ℝ⟨ cap-up ⟩
      e1 *ℝ u
  ≤ℝ∎

-- The outer bracket is bounded below at the shared precision.
--
-- 外层那一段在共享精度下有下界。
fr-hitop-lowerˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (X gh gx kk m h u e1 eεA Lh : RealI)
  (pgH : 0ℝ ≤ℝ gh) (pAdd : 0ℝ ≤ℝ gx +ℝ kk)
  (0≤eεA : 0ℝ ≤ℝ eεA) (0≤Lh : 0ℝ ≤ℝ Lh) (0≤u : 0ℝ ≤ℝ u)
  (f-ext : ∀ (y y' : RealI) (p : 0ℝ ≤ℝ y) (q : 0ℝ ≤ℝ y') →
             y ≈ℝ y' → f y p ≈ℝ f y' q)
  (arg≈ : gx +ℝ kk ≈ℝ gh)
  (capA′ : eεA *ℝ Lh ≤ℝ e1) (kkSize : negℝ kk ≤ℝ Lh *ℝ u)
  (lo : (0ℝ -ℝ (eεA *ℝ (negℝ kk)))
        ≤ℝ ((f (gx +ℝ kk) pAdd -ℝ X) -ℝ (m *ℝ kk))) →
  (0ℝ -ℝ (e1 *ℝ u)) ≤ℝ ((f gh pgH -ℝ X) -ℝ (m *ℝ kk))
fr-hitop-lowerˡ f X gh gx kk m h u e1 eεA Lh pgH pAdd 0≤eεA 0≤Lh 0≤u
  f-ext arg≈ capA′ kkSize lo =
  let
    fr≈ = fr-shift f X gh gx kk m pgH pAdd f-ext arg≈

    cap-up : eεA *ℝ (negℝ kk) ≤ℝ e1 *ℝ u
    cap-up = scale-up-mul eεA Lh e1 (negℝ kk) u 0≤eεA 0≤Lh 0≤u capA′ kkSize

    shift-lo : (0ℝ -ℝ (e1 *ℝ u)) ≤ℝ (0ℝ -ℝ (eεA *ℝ (negℝ kk)))
    shift-lo = beginℝ≤ (0ℝ -ℝ (e1 *ℝ u))
      ≈ℝ⟨ -ℝ-zeroˡ (e1 *ℝ u) ⟩≤
        negℝ (e1 *ℝ u)
      ≤ℝ⟨ ≤ℝ-neg cap-up ⟩
        negℝ (eεA *ℝ (negℝ kk))
      ≈ℝ⟨ ≈ℝ-sym (-ℝ-zeroˡ (eεA *ℝ (negℝ kk))) ⟩≤
        (0ℝ -ℝ (eεA *ℝ (negℝ kk)))
      ≤ℝ∎
  in
  beginℝ≤ (0ℝ -ℝ (e1 *ℝ u))
    ≤ℝ⟨ shift-lo ⟩
      (0ℝ -ℝ (eεA *ℝ (negℝ kk)))
    ≤ℝ⟨ lo ⟩
      ((f (gx +ℝ kk) pAdd -ℝ X) -ℝ (m *ℝ kk))
    ≈ℝ⟨ ≈ℝ-sym fr≈ ⟩≤
      ((f gh pgH -ℝ X) -ℝ (m *ℝ kk))
  ≤ℝ∎

-- The inner bracket lies in a band read on the increment's size.
--
-- 内层那一段落在按增量大小读出的带内。
gr-bandˡ :
  (m M kk l h u : RealI) (ck jB : ℕ)
  (bm : InBand m M) (0≤M : 0ℝ ≤ℝ M) (0≤u : 0ℝ ≤ℝ u)
  (capB : M *ℝ embedℚ (ε jB) ≤ℝ embedℚ (ε ck)) →
  InBand (kk -ℝ (l *ℝ h)) (embedℚ (ε jB) *ℝ u) →
  InBand ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h)) (embedℚ (ε ck) *ℝ u)
gr-bandˡ m M kk l h u ck jB bm 0≤M 0≤u capB bin =
  let
    0≤eεB : 0ℝ ≤ℝ embedℚ (ε jB)
    0≤eεB = <⇒≤ℝ (0<embedℚ (ε jB) (0<ε jB))

    prod : InBand (m *ℝ (kk -ℝ (l *ℝ h)))
                  (M *ℝ (embedℚ (ε jB) *ℝ u))
    prod = band-mul m M (kk -ℝ (l *ℝ h)) (embedℚ (ε jB) *ℝ u)
             0≤M (*ℝ-nonNeg (embedℚ (ε jB)) u 0≤eεB 0≤u) bm bin

    cap : M *ℝ (embedℚ (ε jB) *ℝ u) ≤ℝ embedℚ (ε ck) *ℝ u
    cap = ≤ℝ-trans
            (≈⇒≤-l (M *ℝ (embedℚ (ε jB) *ℝ u))
              ((M *ℝ embedℚ (ε jB)) *ℝ u)
              (≈ℝ-sym (*ℝ-assoc M (embedℚ (ε jB)) u)))
            (*ℝ-≤-mono (M *ℝ embedℚ (ε jB)) (embedℚ (ε ck)) u capB 0≤u)

    back : m *ℝ (kk -ℝ (l *ℝ h)) ≈ℝ ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h))
    back = ≈ℝ-sym (gr-shape m kk l h)
  in
    band-pre (m *ℝ (kk -ℝ (l *ℝ h)))
      ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h)) (embedℚ (ε ck) *ℝ u) back
      (band-weaken (m *ℝ (kk -ℝ (l *ℝ h)))
        (M *ℝ (embedℚ (ε jB) *ℝ u)) (embedℚ (ε ck) *ℝ u) cap prod)

------------------------------------------------------------------------
-- The two bounds of the composite residual
--
-- 复合残差的两条界

-- The single step of the chain rule on the left domain.
--
-- 链式法则在左定义域上的单步陈述。
chain-bodyˡ : (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (0≤g : ∀ (y : RealI) (p : 0ℝ ≤ℝ y) → 0ℝ ≤ℝ g y p) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l m : RealI) (k : ℕ) (d : ℚ) → Set
chain-bodyˡ f g 0≤g x 0≤x l m k d =
  ∀ (h : RealI) (h<0 : h <ℝ 0ℝ) (h>negd : (negℝ h) <ℝ embedℚ d)
    (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
    (((f (g (x +ℝ h) 0≤x+h) (0≤g (x +ℝ h) 0≤x+h)
        -ℝ f (g x 0≤x) (0≤g x 0≤x)) -ℝ ((m *ℝ l) *ℝ h))
     ≤ℝ embedℚ (ε k) *ℝ (negℝ h))
    × ((0ℝ -ℝ (embedℚ (ε k) *ℝ (negℝ h)))
       ≤ℝ ((f (g (x +ℝ h) 0≤x+h) (0≤g (x +ℝ h) 0≤x+h)
             -ℝ f (g x 0≤x) (0≤g x 0≤x)) -ℝ ((m *ℝ l) *ℝ h)))

------------------------------------------------------------------------
-- One level of the chain rule
--
-- 链式律的一个层级

-- The inner increment is strictly negative, so it is a legitimate left
-- increment for the outer derivative, and every tolerance is read on its
-- size.
--
-- 内层增量严格为负，故可作为外层导数所需的左增量，每一处容差都按它的大小
-- 读出。
chain-atˡ :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l L m M : RealI) (bl : InBand l L) (bm : InBand m M)
  (0≤L : 0ℝ ≤ℝ L) (0≤M : 0ℝ ≤ℝ M)
  (f-ext : ∀ (y y' : RealI) (p : 0ℝ ≤ℝ y) (q : 0ℝ ≤ℝ y') →
             y ≈ℝ y' → f y p ≈ℝ f y' q)
  (0≤g : ∀ (y : RealI) (p : 0ℝ ≤ℝ y) → 0ℝ ≤ℝ g y p)
  (rise : ∀ (h : RealI) (h<0 : h <ℝ 0ℝ) (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
            0ℝ <ℝ (negℝ (g (x +ℝ h) 0≤x+h -ℝ g x 0≤x)))
  (dg : DerivAtˡ-dom-at g x 0≤x l)
  (df : DerivAtˡ-dom-at f (g x 0≤x) (0≤g x 0≤x) m)
  (k jA jB n : ℕ) (qL : ℚ)
  (εnqL<dF : ε n * qL < proj₁ (df jA))
  (Lh<qL : L +ℝ embedℚ (ε jB) <ℝ embedℚ qL)
  (capA′ : embedℚ (ε jA) *ℝ (L +ℝ embedℚ (ε jB)) ≤ℝ embedℚ (ε (k1 k)))
  (capB≤ : M *ℝ embedℚ (ε jB) ≤ℝ embedℚ (ε (k1 k))) →
  Σ ℚ (λ d → (0ℚ < d) × chain-bodyˡ f g 0≤g x 0≤x l m k d)
chain-atˡ f g x 0≤x l L m M bl bm 0≤L 0≤M f-ext 0≤g rise dg df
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
      (λ h h<0 h>negd 0≤x+h →
        let
          u : RealI
          u = negℝ h

          0≤u : 0ℝ ≤ℝ u
          0≤u = neg-incr-nonNeg h h<0

          u<dG : u <ℝ embedℚ dG
          u<dG = <-≤ℝ-trans h>negd (embedℚ-≤ d dG d≤dG)

          u<εn : u <ℝ embedℚ (ε n)
          u<εn = <-≤ℝ-trans h>negd (embedℚ-≤ d (ε n) d≤εn)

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

          0<uk : 0ℝ <ℝ (negℝ kk)
          0<uk = rise h h<0 0≤x+h

          kk<0 : kk <ℝ 0ℝ
          kk<0 = ≈-<-respʳ {x = kk} {y = negℝ 0ℝ} {z = 0ℝ} (negℝ-0ℝ)
                   (≈-<-resp {x = negℝ (negℝ kk)} {y = kk} {z = negℝ 0ℝ}
                     (negℝ-negℝ kk) (<-neg 0ℝ (negℝ kk) 0<uk))

          arg≈ : gx +ℝ kk ≈ℝ gh
          arg≈ = ≈ℝ-trans (+ℝ-comm gx kk) (sub-add-cancelℝ gh gx)

          pAdd : 0ℝ ≤ℝ gx +ℝ kk
          pAdd = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym arg≈) pgH

          bdg = bDG h h<0 u<dG 0≤x+h

          kkSize : negℝ kk ≤ℝ Lh *ℝ u
          kkSize = kk-sizeˡ l L h kk (embedℚ (ε jB)) 0≤u (proj₁ bl) 0≤eεB
                     (proj₁ bdg , proj₂ bdg)

          u≤εn : u ≤ℝ embedℚ (ε n)
          u≤εn = <⇒≤ℝ u<εn

          uk<dF : negℝ kk <ℝ embedℚ dF
          uk<dF = kk-le-dF qL dF n u (negℝ kk) Lh 0≤Lh 0≤u u≤εn Lh≤qL
                    εnqL<dF kkSize

          bdf = bDF kk kk<0 uk<dF pAdd

          fr≤ : ((f gh pgH -ℝ f gx pgx) -ℝ (m *ℝ kk)) ≤ℝ e1 *ℝ u
          fr≤ = fr-hitopˡ f (f gx pgx) gh gx kk m h u e1 eεA Lh
                  pgH pAdd 0≤eεA 0≤Lh 0≤u f-ext arg≈ capA′ kkSize (proj₁ bdf)

          fr-lo : (0ℝ -ℝ (e1 *ℝ u))
                  ≤ℝ ((f gh pgH -ℝ f gx pgx) -ℝ (m *ℝ kk))
          fr-lo = fr-hitop-lowerˡ f (f gx pgx) gh gx kk m h u e1 eεA Lh
                    pgH pAdd 0≤eεA 0≤Lh 0≤u f-ext arg≈ capA′ kkSize (proj₂ bdf)

          grb : InBand ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h)) (e1 *ℝ u)
          grb = gr-bandˡ m M kk l h u (k1 k) jB bm 0≤M 0≤u capB≤
                  (proj₁ bdg , proj₂ bdg)

          gr≤ : ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h)) ≤ℝ e1 *ℝ u
          gr≤ = proj₁ grb

          gr-lo : (0ℝ -ℝ (e1 *ℝ u))
                  ≤ℝ ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h))
          gr-lo = proj₂ grb

          res : RealI
          res = (f gh pgH -ℝ f gx pgx) -ℝ ((m *ℝ l) *ℝ h)

          split : res
                ≈ℝ ((f gh pgH -ℝ f gx pgx) -ℝ (m *ℝ kk))
                  +ℝ ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h))
          split = split-two (f gh pgH -ℝ f gx pgx) (m *ℝ kk) ((m *ℝ l) *ℝ h)
        in
          sum-sides k u ((f gh pgH -ℝ f gx pgx) -ℝ (m *ℝ kk))
            ((m *ℝ kk) -ℝ ((m *ℝ l) *ℝ h)) res split fr≤ gr≤ fr-lo gr-lo)

------------------------------------------------------------------------
-- The chain rule along a left-rising inner function
--
-- 沿左上升内层的链式律

-- The inner function rises on the left, and the outer function only has to
-- respect the equivalence of its argument and of its domain proof.
--
-- 内层函数在左侧上升，外层函数只需对变元及其定义域证明的等价保持无差别。
deriv-chain-monoˡ :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l L m M : RealI) (bl : InBand l L) (bm : InBand m M)
  (0≤L : 0ℝ ≤ℝ L) (0≤M : 0ℝ ≤ℝ M)
  (f-ext : ∀ (y y' : RealI) (p : 0ℝ ≤ℝ y) (q : 0ℝ ≤ℝ y') →
             y ≈ℝ y' → f y p ≈ℝ f y' q)
  (0≤g : ∀ (y : RealI) (p : 0ℝ ≤ℝ y) → 0ℝ ≤ℝ g y p)
  (rise : ∀ (h : RealI) (h<0 : h <ℝ 0ℝ) (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
            0ℝ <ℝ (negℝ (g (x +ℝ h) 0≤x+h -ℝ g x 0≤x))) →
  (dg : DerivAtˡ-dom-at g x 0≤x l) →
  (df : DerivAtˡ-dom-at f (g x 0≤x) (0≤g x 0≤x) m) →
  DerivAtˡ-dom-at (λ y p → f (g y p) (0≤g y p)) x 0≤x (m *ℝ l)
deriv-chain-monoˡ f g x 0≤x l L m M bl bm 0≤L 0≤M f-ext 0≤g rise dg df k =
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
    chain-atˡ f g x 0≤x l L m M bl bm 0≤L 0≤M f-ext 0≤g rise dg df
      k jA jB n qL εnqL<dF Lh<qL capA′ capB≤

------------------------------------------------------------------------
-- Both readings of the chain rule
--
-- 链式律的两种读法

-- The chain rule composes two differentiable maps on the left domain.
--
-- 链式法则在左定义域上复合两个可微映射。
deriv-chain-two :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l L m M : RealI) (bl : InBand l L) (bm : InBand m M)
  (0≤L : 0ℝ ≤ℝ L) (0≤M : 0ℝ ≤ℝ M)
  (f-ext : ∀ (y y' : RealI) (p : 0ℝ ≤ℝ y) (q : 0ℝ ≤ℝ y') →
             y ≈ℝ y' → f y p ≈ℝ f y' q)
  (0≤g : ∀ (y : RealI) (p : 0ℝ ≤ℝ y) → 0ℝ ≤ℝ g y p)
  (riseʳ : ∀ (h : RealI) (0<h : 0ℝ <ℝ h) (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
             0ℝ <ℝ (g (x +ℝ h) 0≤x+h -ℝ g x 0≤x))
  (riseˡ : ∀ (h : RealI) (h<0 : h <ℝ 0ℝ) (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
             0ℝ <ℝ (negℝ (g (x +ℝ h) 0≤x+h -ℝ g x 0≤x)))
  (dgr : DerivAtʳ-dom g x 0≤x l) (dgl : DerivAtˡ-dom-at g x 0≤x l)
  (dfr : DerivAtʳ-dom f (g x 0≤x) (0≤g x 0≤x) m)
  (dfl : DerivAtˡ-dom-at f (g x 0≤x) (0≤g x 0≤x) m) →
  DerivAt-dom-at (λ y p → f (g y p) (0≤g y p)) x 0≤x (m *ℝ l)
deriv-chain-two f g x 0≤x l L m M bl bm 0≤L 0≤M f-ext 0≤g riseʳ riseˡ
                dgr dgl dfr dfl =
  deriv-two-sided (λ y p → f (g y p) (0≤g y p)) x 0≤x (m *ℝ l)
    (deriv-chain-mono f g x 0≤x l L m M bl bm 0≤L 0≤M f-ext 0≤g riseʳ
       dgr dfr)
    (deriv-chain-monoˡ f g x 0≤x l L m M bl bm 0≤L 0≤M f-ext 0≤g riseˡ
       dgl dfl)
