------------------------------------------------------------------------
-- The reciprocal rule for left derivatives
--
-- 左导数的倒数律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.RecipLeft where

open import Data.Nat using (ℕ)
open import Data.Product using (_,_; Σ; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _*_; _<_)
open import Data.Rational.Properties using (<⇒≤)

open import Real using (ε; 0<ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; negℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; negℝ-negℝ; negℝ-0ℝ; sub-add-cancelℝ)
open import Real.Interval.Derivative.Band using
  (InBand; nonNeg-add; band-neg; band-add; band-mul; band-weaken; band-pre)
open import Real.Interval.Derivative.Bounds using (scale-cap; rat-min)
open import Real.Interval.Derivative.Domain using
  (DerivAtʳ-dom; DerivAtˡ-dom-at; DerivAt-dom-at; deriv-two-sided)
open import Real.Interval.Derivative.LawsLeft using (neg-incr-nonNeg)
open import Real.Interval.Derivative.Mul using (sub-cong)
open import Real.Interval.Derivative.Precision using (k1; E1; E0; halve-two)
open import Real.Interval.Derivative.ProductBand using (mul-le-l; band-self)
open import Real.Interval.Derivative.Recip using
  (recip-res-form; recip-en; neg-sub; above-pos; recip-band; recip-tight
  ; recip-cap; scale-le; star-exchange; recip-diff; deriv-recip-mono)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-identityˡ; *ℝ-identityʳ; *ℝ-distribˡ-+; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using
  (mul-sub-distrib; pos*pos; +ℝ-cong; negℝ-*ℝ; *ℝ-≤-mono; *ℝ-nonNeg; ≈-neg)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (<⇒≤ℝ; ≤ℝ-resp-≈; <-≤ℝ-trans; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-<trans)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos; recipℝ-mul)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)

------------------------------------------------------------------------
-- The certificate step at a negative increment
--
-- 负增量处的证书步

-- The right budget read on the size of the increment: every tolerance uses
-- the size, while the two algebraic factors keep the signed increment.
--
-- 以增量的大小读出的右侧预算：每一处容差都用该大小，两个代数因子保留带符号
-- 的增量。
recip-stepˡ :
  (G G' R Rg Rg' Q Qc Rgc m M : RealI)
  (0<G : 0ℝ <ℝ G) (0<G' : 0ℝ <ℝ G') →
  InBand Q Qc → 0ℝ ≤ℝ Qc → InBand Rg Rgc → 0ℝ ≤ℝ Rgc →
  InBand m M → 0ℝ ≤ℝ M →
  R ≈ℝ Rg *ℝ Rg → Q ≈ℝ Rg' *ℝ Rg →
  (Rg' -ℝ Rg) ≈ℝ (G -ℝ G') *ℝ Q →
  (j : ℕ) (h : RealI) (h<0 : h <ℝ 0ℝ) →
  InBand ((G' -ℝ G) -ℝ (m *ℝ h)) (embedℚ (ε j) *ℝ (negℝ h)) →
  (jh : ℕ) (u≤jh : (negℝ h) ≤ℝ embedℚ (ε jh)) (k : ℕ) →
  (embedℚ (ε j) *ℝ Qc ≤ℝ E1 k) →
  ((((M *ℝ (embedℚ (ε j) +ℝ M)) *ℝ Qc) *ℝ Rgc)
     *ℝ embedℚ (ε jh) ≤ℝ E1 k) →
  InBand ((((G -ℝ G') +ℝ (m *ℝ h)) *ℝ Q)
            +ℝ ((m *ℝ h) *ℝ (R -ℝ Q)))
    (E0 k *ℝ (negℝ h))
recip-stepˡ G G' R Rg Rg' Q Qc Rgc m M 0<G 0<G'
             bQ 0≤Qc bRg 0≤Rgc bM 0≤M eR eQ dRG j h h<0 beg jh u≤jh k
             capQ capB =
  let
    u : RealI
    u = negℝ h

    0≤u : 0ℝ ≤ℝ u
    0≤u = neg-incr-nonNeg h h<0

    bh : InBand h u
    bh = band-pre (negℝ u) h u (negℝ-negℝ h)
           (band-neg u u (band-self u 0≤u))

    el : RealI
    el = embedℚ (ε j)

    0≤el : 0ℝ ≤ℝ el
    0≤el = embed-nonNeg (ε j) (<⇒≤ (0<ε j))

    mh : RealI
    mh = m *ℝ h

    Mh : RealI
    Mh = M *ℝ u

    0≤Mh : 0ℝ ≤ℝ Mh
    0≤Mh = *ℝ-nonNeg M u 0≤M 0≤u

    σu : RealI
    σu = el *ℝ u +ℝ Mh

    0≤σu : 0ℝ ≤ℝ σu
    0≤σu = nonNeg-add (el *ℝ u) Mh (*ℝ-nonNeg el u 0≤el 0≤u) 0≤Mh

    W : RealI
    W = (σu *ℝ Qc) *ℝ Rgc

    0≤W : 0ℝ ≤ℝ W
    0≤W = *ℝ-nonNeg (σu *ℝ Qc) Rgc
            (*ℝ-nonNeg σu Qc 0≤σu 0≤Qc) 0≤Rgc

    bmh : InBand mh Mh
    bmh = band-mul m M h u 0≤M 0≤u bM bh

    bun : InBand ((G' -ℝ G) -ℝ mh) (el *ℝ u)
    bun = beg

    bng : InBand (negℝ ((G' -ℝ G) -ℝ mh)) (el *ℝ u)
    bng = band-neg ((G' -ℝ G) -ℝ mh) (el *ℝ u) bun

    ben : InBand ((G -ℝ G') +ℝ mh) (el *ℝ u)
    ben = band-pre (negℝ ((G' -ℝ G) -ℝ mh)) ((G -ℝ G') +ℝ mh) (el *ℝ u)
            (≈ℝ-sym (recip-en G G' mh)) bng

    bGG : InBand (G -ℝ G') σu
    bGG = band-pre (negℝ (G' -ℝ G)) (G -ℝ G') σu (neg-sub G' G)
            (band-neg (G' -ℝ G) σu
              (band-pre (((G' -ℝ G) -ℝ mh) +ℝ mh) (G' -ℝ G) σu
                (sub-add-cancelℝ (G' -ℝ G) mh)
                (band-add ((G' -ℝ G) -ℝ mh) (el *ℝ u) mh Mh bun bmh)))

    bT1 : InBand (((G -ℝ G') +ℝ mh) *ℝ Q) ((el *ℝ u) *ℝ Qc)
    bT1 = band-mul ((G -ℝ G') +ℝ mh) (el *ℝ u) Q Qc
            (*ℝ-nonNeg el u 0≤el 0≤u) 0≤Qc ben bQ

    rq0 : (R -ℝ Q) ≈ℝ ((Rg -ℝ Rg') *ℝ Rg)
    rq0 = ≈ℝ-trans (sub-cong R (Rg *ℝ Rg) Q (Rg' *ℝ Rg) eR eQ)
            (≈ℝ-sym (mul-sub-distrib Rg Rg' Rg))

    rq1 : ((Rg -ℝ Rg') *ℝ Rg) ≈ℝ ((negℝ (Rg' -ℝ Rg)) *ℝ Rg)
    rq1 = *ℝ-cong (≈ℝ-sym (neg-sub Rg' Rg)) ≈ℝ-refl

    rq2 : ((negℝ (Rg' -ℝ Rg)) *ℝ Rg)
            ≈ℝ ((negℝ ((G -ℝ G') *ℝ Q)) *ℝ Rg)
    rq2 = *ℝ-cong (≈-neg dRG) ≈ℝ-refl

    rq : (R -ℝ Q) ≈ℝ ((negℝ ((G -ℝ G') *ℝ Q)) *ℝ Rg)
    rq =
      beginℝ
        R -ℝ Q
          ≈ℝ⟨ rq0 ⟩
        (Rg -ℝ Rg') *ℝ Rg
          ≈ℝ⟨ rq1 ⟩
        (negℝ (Rg' -ℝ Rg)) *ℝ Rg
          ≈ℝ⟨ rq2 ⟩
        (negℝ ((G -ℝ G') *ℝ Q)) *ℝ Rg
        ∎ℝ

    bP : InBand ((negℝ ((G -ℝ G') *ℝ Q)) *ℝ Rg) W
    bP = band-mul (negℝ ((G -ℝ G') *ℝ Q)) (σu *ℝ Qc) Rg Rgc
           (*ℝ-nonNeg σu Qc 0≤σu 0≤Qc) 0≤Rgc
           (band-neg ((G -ℝ G') *ℝ Q) (σu *ℝ Qc)
             (band-mul (G -ℝ G') σu Q Qc 0≤σu 0≤Qc bGG bQ)) bRg

    bRQ : InBand (R -ℝ Q) W
    bRQ = band-pre ((negℝ ((G -ℝ G') *ℝ Q)) *ℝ Rg) (R -ℝ Q) W (≈ℝ-sym rq) bP

    bT2 : InBand (mh *ℝ (R -ℝ Q)) (Mh *ℝ W)
    bT2 = band-mul mh Mh (R -ℝ Q) W 0≤Mh 0≤W bmh bRQ

    d1 : (el *ℝ u +ℝ M *ℝ u) ≈ℝ (el +ℝ M) *ℝ u
    d1 = ≈ℝ-sym (*ℝ-distribʳ-+ u el M)

    0≤eM : 0ℝ ≤ℝ (el +ℝ M)
    0≤eM = nonNeg-add el M 0≤el 0≤M

    d2 : (el +ℝ M) *ℝ u ≤ℝ (el +ℝ M) *ℝ embedℚ (ε jh)
    d2 = mul-le-l (el +ℝ M) u (embedℚ (ε jh)) u≤jh 0≤eM

    σu≤ : σu ≤ℝ (el +ℝ M) *ℝ embedℚ (ε jh)
    σu≤ = ≤ℝ-resp-≈ (≈ℝ-sym d1) ≈ℝ-refl d2

    W≤ : W ≤ℝ ((((el +ℝ M) *ℝ embedℚ (ε jh)) *ℝ Qc) *ℝ Rgc)
    W≤ = *ℝ-≤-mono (σu *ℝ Qc) (((el +ℝ M) *ℝ embedℚ (ε jh)) *ℝ Qc) Rgc
           (*ℝ-≤-mono σu ((el +ℝ M) *ℝ embedℚ (ε jh)) Qc σu≤ 0≤Qc) 0≤Rgc

    capW : M *ℝ W ≤ℝ E1 k
    capW = beginℝ≤
             M *ℝ W
               ≤ℝ⟨ mul-le-l M W ((((el +ℝ M) *ℝ embedℚ (ε jh)) *ℝ Qc) *ℝ Rgc)
                      W≤ 0≤M ⟩
             M *ℝ ((((el +ℝ M) *ℝ embedℚ (ε jh)) *ℝ Qc) *ℝ Rgc)
               ≈ℝ⟨ star-exchange M (el +ℝ M) Qc Rgc (embedℚ (ε jh)) ⟩≤
             ((((M *ℝ (el +ℝ M)) *ℝ Qc) *ℝ Rgc) *ℝ embedℚ (ε jh))
               ≤ℝ⟨ capB ⟩
             E1 k
               ≤ℝ∎

    c1 : ((el *ℝ u) *ℝ Qc) ≈ℝ ((el *ℝ Qc) *ℝ u)
    c1 =
      beginℝ
        (el *ℝ u) *ℝ Qc
          ≈ℝ⟨ *ℝ-assoc el u Qc ⟩
        el *ℝ (u *ℝ Qc)
          ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm u Qc) ⟩
        el *ℝ (Qc *ℝ u)
          ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc el Qc u) ⟩
        (el *ℝ Qc) *ℝ u
        ∎ℝ

    r1≤ : ((el *ℝ u) *ℝ Qc) ≤ℝ E1 k *ℝ u
    r1≤ = ≤ℝ-resp-≈ (≈ℝ-sym c1) ≈ℝ-refl
            (*ℝ-≤-mono (el *ℝ Qc) (E1 k) u capQ 0≤u)

    c2 : Mh *ℝ W ≈ℝ (M *ℝ W) *ℝ u
    c2 =
      beginℝ
        (M *ℝ u) *ℝ W
          ≈ℝ⟨ *ℝ-assoc M u W ⟩
        M *ℝ (u *ℝ W)
          ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm u W) ⟩
        M *ℝ (W *ℝ u)
          ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc M W u) ⟩
        (M *ℝ W) *ℝ u
        ∎ℝ

    r2≤ : Mh *ℝ W ≤ℝ E1 k *ℝ u
    r2≤ = ≤ℝ-resp-≈ (≈ℝ-sym c2) ≈ℝ-refl
            (*ℝ-≤-mono (M *ℝ W) (E1 k) u capW 0≤u)

    e1u : (E1 k *ℝ u) +ℝ (E1 k *ℝ u) ≈ℝ E0 k *ℝ u
    e1u = ≈ℝ-trans (≈ℝ-sym (*ℝ-distribʳ-+ u (E1 k) (E1 k)))
            (*ℝ-cong (halve-two k) ≈ℝ-refl)

    s1 : ((el *ℝ u) *ℝ Qc) +ℝ (Mh *ℝ W)
           ≤ℝ (E1 k *ℝ u) +ℝ (Mh *ℝ W)
    s1 = ≤ℝ-+-mono {x = (el *ℝ u) *ℝ Qc} {y = E1 k *ℝ u} {z = Mh *ℝ W} r1≤

    s2 : (E1 k *ℝ u) +ℝ (Mh *ℝ W)
           ≤ℝ (E1 k *ℝ u) +ℝ (E1 k *ℝ u)
    s2 = ≤ℝ-+-monoˡ {x = Mh *ℝ W} {y = E1 k *ℝ u} {z = E1 k *ℝ u} r2≤

    rsum≤ : ((el *ℝ u) *ℝ Qc) +ℝ (Mh *ℝ W) ≤ℝ E0 k *ℝ u
    rsum≤ = ≤ℝ-resp-≈ ≈ℝ-refl e1u (≤ℝ-trans s1 s2)
  in
    band-weaken ((((G -ℝ G') +ℝ mh) *ℝ Q) +ℝ (mh *ℝ (R -ℝ Q)))
      (((el *ℝ u) *ℝ Qc) +ℝ (Mh *ℝ W)) (E0 k *ℝ u) rsum≤
      (band-add (((G -ℝ G') +ℝ mh) *ℝ Q) ((el *ℝ u) *ℝ Qc)
                (mh *ℝ (R -ℝ Q)) (Mh *ℝ W) bT1 bT2)

------------------------------------------------------------------------
-- The reciprocal rule for left derivatives
--
-- 左导数的倒数律

-- The radius search, the two caps and the algebraic rewrite are those of the
-- right reading; only the increment's size enters the tolerances.
--
-- 半径搜索、两处封顶与代数改写都沿用右读法，只有增量的大小进入容差。
deriv-recip-monoˡ :
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (m M c : RealI)
  (0<c : 0ℝ <ℝ c)
  (c≤g : (y : RealI) (p : 0ℝ ≤ℝ y) → c ≤ℝ g y p)
  (dg : DerivAtˡ-dom-at g x 0≤x m)
  (bM : InBand m M) (0≤M : 0ℝ ≤ℝ M) →
  DerivAtˡ-dom-at (λ y p → recipℝ (g y p) (above-pos c (g y p) 0<c (c≤g y p)))
    x 0≤x
    (negℝ (m *ℝ recipℝ (g x 0≤x *ℝ g x 0≤x)
      (pos*pos (g x 0≤x) (g x 0≤x)
        (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x))
        (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x)))))
deriv-recip-monoˡ g x 0≤x m M c 0<c c≤g dg bM 0≤M k =
  let
    G : RealI
    G = g x 0≤x

    0<G : 0ℝ <ℝ G
    0<G = above-pos c G 0<c (c≤g x 0≤x)

    R : RealI
    R = recipℝ (G *ℝ G) (pos*pos G G 0<G 0<G)

    Rg : RealI
    Rg = recipℝ G 0<G

    Rgc : RealI
    Rgc = recipℝ c 0<c

    0≤Rgc : 0ℝ ≤ℝ Rgc
    0≤Rgc = <⇒≤ℝ (recipℝ-pos c 0<c)

    Qc : RealI
    Qc = Rgc *ℝ Rgc

    0≤Qc : 0ℝ ≤ℝ Qc
    0≤Qc = *ℝ-nonNeg Rgc Rgc 0≤Rgc 0≤Rgc

    tl = recip-tight Qc 0≤Qc k

    j : ℕ
    j = proj₁ tl

    inn = proj₂ tl

    cq : ℚ
    cq = proj₁ inn

    rest = proj₂ inn

    0<cq : 0ℚ < cq
    0<cq = proj₁ rest

    Qc<cq : Qc <ℝ embedℚ cq
    Qc<cq = proj₁ (proj₂ rest)

    εjcq≤ : ε j * cq ≤ ε (k1 k)
    εjcq≤ = proj₂ (proj₂ rest)

    capQ : embedℚ (ε j) *ℝ Qc ≤ℝ E1 k
    capQ = scale-le j (k1 k) cq (<⇒≤ 0<cq) Qc (<⇒≤ℝ Qc<cq) εjcq≤

    cb = recip-cap M Qc Rgc (embedℚ (ε j)) k 0≤M 0≤Qc 0≤Rgc
           (embed-nonNeg (ε j) (<⇒≤ (0<ε j)))

    jh : ℕ
    jh = proj₁ cb

    capB : (((M *ℝ (embedℚ (ε j) +ℝ M)) *ℝ Qc) *ℝ Rgc)
             *ℝ embedℚ (ε jh) ≤ℝ E1 k
    capB = proj₂ cb

    mn = rat-min (proj₁ (dg j)) (ε jh) (proj₁ (proj₂ (dg j))) (0<ε jh)

    d : ℚ
    d = proj₁ mn

    0<d : 0ℚ < d
    0<d = proj₁ (proj₁ (proj₂ mn))

    d≤df : d ≤ proj₁ (dg j)
    d≤df = proj₂ (proj₁ (proj₂ mn))

    d≤jh : d ≤ ε jh
    d≤jh = proj₂ (proj₂ mn)
  in
    d , 0<d , λ h h<0 h>negd 0≤x+h →
      let
        u : RealI
        u = negℝ h

        G' : RealI
        G' = g (x +ℝ h) 0≤x+h

        0<G' : 0ℝ <ℝ G'
        0<G' = above-pos c G' 0<c (c≤g (x +ℝ h) 0≤x+h)

        Q : RealI
        Q = recipℝ (G *ℝ G') (pos*pos G G' 0<G 0<G')

        Rg' : RealI
        Rg' = recipℝ G' 0<G'

        u≤df : u <ℝ embedℚ (proj₁ (dg j))
        u≤df = <-≤ℝ-trans h>negd (embedℚ-≤ d (proj₁ (dg j)) d≤df)

        u≤jh : u ≤ℝ embedℚ (ε jh)
        u≤jh = <⇒≤ℝ (<-≤ℝ-trans h>negd (embedℚ-≤ d (ε jh) d≤jh))

        beg : InBand ((G' -ℝ G) -ℝ (m *ℝ h)) (embedℚ (ε j) *ℝ u)
        beg = proj₂ (proj₂ (dg j)) h h<0 u≤df 0≤x+h

        bRg : InBand Rg Rgc
        bRg = recip-band G c 0<c (c≤g x 0≤x)

        bRgp : InBand Rg' Rgc
        bRgp = recip-band G' c 0<c (c≤g (x +ℝ h) 0≤x+h)

        eR : R ≈ℝ Rg *ℝ Rg
        eR = recipℝ-mul G G 0<G 0<G

        eQ : Q ≈ℝ Rg' *ℝ Rg
        eQ = ≈ℝ-trans (recipℝ-mul G G' 0<G 0<G')
               (*ℝ-comm (recipℝ G 0<G) (recipℝ G' 0<G'))

        bQ : InBand Q Qc
        bQ = band-pre (Rg' *ℝ Rg) Q Qc (≈ℝ-sym eQ)
               (band-mul Rg' Rgc Rg Rgc 0≤Rgc 0≤Rgc bRgp bRg)

        dRG : (Rg' -ℝ Rg) ≈ℝ (G -ℝ G') *ℝ Q
        dRG = recip-diff G G' 0<G 0<G'

        ib = recip-stepˡ G G' R Rg Rg' Q Qc Rgc m M 0<G 0<G'
               bQ 0≤Qc bRg 0≤Rgc bM 0≤M eR eQ dRG
               j h h<0 beg jh u≤jh k capQ capB

        T : RealI
        T = (((G -ℝ G') +ℝ (m *ℝ h)) *ℝ Q) +ℝ ((m *ℝ h) *ℝ (R -ℝ Q))

        resT : RealI
        resT = ((recipℝ G' 0<G' -ℝ recipℝ G 0<G)
                  -ℝ ((negℝ (m *ℝ R)) *ℝ h))
      in
        band-pre T resT (E0 k *ℝ u)
          (≈ℝ-sym (recip-res-form G G' m h 0<G 0<G')) ib

------------------------------------------------------------------------
-- Both readings of the reciprocal rule
--
-- 倒数律的两种读法

-- A right and a left reading of a positive function give the two-sided
-- reading of its reciprocal.
--
-- 正函数的右读法与左读法给出其倒数的双侧读法。
deriv-recip-two :
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (m M c : RealI)
  (0<c : 0ℝ <ℝ c)
  (c≤g : (y : RealI) (p : 0ℝ ≤ℝ y) → c ≤ℝ g y p)
  (dr : DerivAtʳ-dom g x 0≤x m) (dl : DerivAtˡ-dom-at g x 0≤x m)
  (bM : InBand m M) (0≤M : 0ℝ ≤ℝ M) →
  DerivAt-dom-at (λ y p → recipℝ (g y p) (above-pos c (g y p) 0<c (c≤g y p)))
    x 0≤x
    (negℝ (m *ℝ recipℝ (g x 0≤x *ℝ g x 0≤x)
      (pos*pos (g x 0≤x) (g x 0≤x)
        (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x))
        (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x)))))
deriv-recip-two g x 0≤x m M c 0<c c≤g dr dl bM 0≤M =
  deriv-two-sided (λ y p → recipℝ (g y p) (above-pos c (g y p) 0<c (c≤g y p)))
    x 0≤x
    (negℝ (m *ℝ recipℝ (g x 0≤x *ℝ g x 0≤x)
      (pos*pos (g x 0≤x) (g x 0≤x)
        (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x))
        (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x)))))
    (deriv-recip-mono g x 0≤x m M c 0<c c≤g dr bM 0≤M)
    (deriv-recip-monoˡ g x 0≤x m M c 0<c c≤g dl bM 0≤M)
