------------------------------------------------------------------------
-- The reciprocal, quotient and chain rules for one-sided derivatives
--
-- 单侧导数的倒数、商与链式律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.LeftComposite where

open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂; Σ; _×_)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _*_)
open import Data.Rational.Properties using (<⇒≤)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (rat-shrink)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; negℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.ArithLaws using
  (negℝ-negℝ; sub-add-cancelℝ; +ℝ-comm; -ℝ-zeroˡ; negℝ-0ℝ)
open import Real.Interval.Continuity using (0<embedℚ)
open import Real.Interval.Derivative.BandBounds using
  (InBand; nonNeg-add; band-neg; band-add; band-mul; band-weaken; band-pre
  ; mul-le-l; band-self)
open import Real.Interval.Derivative.Base using
  (k1; E1; E0; halve-two; rat-min; rat-above;DerivAtʳ-dom; DerivAtˡ-dom-at
  ; DerivAt-dom-at ; deriv-two-sided; scale-cap; ≈⇒≤-l)
open import Real.Interval.Derivative.Chain using
  (scale-up-mul; split-two; gr-shape; fr-shift; kk-le-dF; deriv-chain-mono)
open import Real.Interval.Derivative.Laws using (sum-sides)
open import Real.Interval.Derivative.LeftAlgebra using
  (neg-incr-nonNeg; deriv-neg-domˡ; deriv-congˡ; deriv-fun-congˡ; deriv-mul-posˡ)
open import Real.Interval.Derivative.Mul using (sub-cong)
open import Real.Interval.Derivative.Quotient using
  (div-fun; div-inv; div-inv-sq; deriv-div-mono)
open import Real.Interval.Derivative.Recip using
  (recip-res-form; recip-en; neg-sub; above-pos; recip-band; recip-tight
  ; recip-cap; scale-le; star-exchange; recip-diff; deriv-recip-mono)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.AddReal using (0≤add)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-assoc; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using
  (mul-sub-distrib; pos*pos; *ℝ-≤-mono; *ℝ-nonNeg; ≈-neg; +ℝ-cong; negℝ-*ℝ
  ; *ℝ-neg; ≈-<-respʳ)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLaws using (<-neg; ≈-<-resp)
open import Real.Interval.OrderLe using
  (<⇒≤ℝ; ≤ℝ-resp-≈; <-≤ℝ-trans; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-neg; ≤ℝ-<trans)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos; recipℝ-mul)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤; embedℚ-reflect)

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

------------------------------------------------------------------------
-- The quotient rule
--
-- 商律

-- The quotient is again the product of the numerator with the negated
-- reciprocal, so the left certificate is the product law read on the left
-- with the left reciprocal law as its second factor.
--
-- 商同样是分子与取负倒数的乘积，左证书即乘积律的左读法，其第二个因子取左
-- 倒数律。
deriv-div-monoˡ :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l m : RealI)
  (0<l : 0ℝ <ℝ l) (0<m : 0ℝ <ℝ m)
  (Xb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (bx : InBand (f x 0≤x) Xb)
  (M c : RealI) (bM : InBand m M) (0≤M : 0ℝ ≤ℝ M)
  (0<c : 0ℝ <ℝ c)
  (c≤g : (y : RealI) (p : 0ℝ ≤ℝ y) → c ≤ℝ g y p)
  (df : DerivAtˡ-dom-at f x 0≤x l) (dg : DerivAtˡ-dom-at g x 0≤x m) →
  DerivAtˡ-dom-at (div-fun f g c 0<c c≤g) x 0≤x
    ((l *ℝ div-inv (g x 0≤x)
              (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x)))
      -ℝ ((f x 0≤x *ℝ m) *ℝ div-inv-sq (g x 0≤x)
              (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x))))
deriv-div-monoˡ f g x 0≤x l m 0<l 0<m Xb 0≤Xb bx M c bM 0≤M 0<c c≤g df dg k =
  let
    G : RealI
    G = g x 0≤x

    0<G : 0ℝ <ℝ G
    0<G = above-pos c G 0<c (c≤g x 0≤x)

    Rg : RealI
    Rg = div-inv G 0<G

    R : RealI
    R = div-inv-sq G 0<G

    0<R : 0ℝ <ℝ R
    0<R = recipℝ-pos (G *ℝ G) (pos*pos G G 0<G 0<G)

    mR : RealI
    mR = m *ℝ R

    0<mR : 0ℝ <ℝ mR
    0<mR = pos*pos m R 0<m 0<R

    lB : RealI
    lB = negℝ mR

    lN : RealI
    lN = negℝ lB

    0<lN : 0ℝ <ℝ lN
    0<lN = ≈-<-respʳ (≈ℝ-sym (negℝ-negℝ mR)) 0<mR

    Bg : (y : RealI) → 0ℝ ≤ℝ y → RealI
    Bg y p = recipℝ (g y p) (above-pos c (g y p) 0<c (c≤g y p))

    dB : DerivAtˡ-dom-at Bg x 0≤x lB
    dB = deriv-recip-monoˡ g x 0≤x m M c 0<c c≤g dg bM 0≤M

    N : (y : RealI) → 0ℝ ≤ℝ y → RealI
    N y p = negℝ (Bg y p)

    dN : DerivAtˡ-dom-at N x 0≤x lN
    dN = deriv-neg-domˡ Bg x 0≤x lB dB

    Rgc : RealI
    Rgc = recipℝ c 0<c

    0≤Rgc : 0ℝ ≤ℝ Rgc
    0≤Rgc = <⇒≤ℝ (recipℝ-pos c 0<c)

    bRg : InBand Rg Rgc
    bRg = recip-band G c 0<c (c≤g x 0≤x)

    bN : InBand (N x 0≤x) Rgc
    bN = band-neg Rg Rgc bRg

    slopeP : RealI
    slopeP = f x 0≤x *ℝ lN +ℝ N x 0≤x *ℝ l

    dP : DerivAtˡ-dom-at (λ y p → f y p *ℝ N y p) x 0≤x slopeP
    dP = deriv-mul-posˡ f N x 0≤x l lN 0<l 0<lN Xb Rgc 0≤Xb 0≤Rgc bx bN dN df

    dQ1 : DerivAtˡ-dom-at (λ y p → negℝ (f y p *ℝ N y p)) x 0≤x (negℝ slopeP)
    dQ1 = deriv-neg-domˡ (λ y p → f y p *ℝ N y p) x 0≤x slopeP dP

    Q : (y : RealI) → 0ℝ ≤ℝ y → RealI
    Q = div-fun f g c 0<c c≤g

    pt : ∀ y p → negℝ (f y p *ℝ N y p) ≈ℝ Q y p
    pt y p =
      ≈ℝ-trans (≈-neg (*ℝ-neg (f y p) (Bg y p)))
        (negℝ-negℝ (f y p *ℝ Bg y p))

    dQ2 : DerivAtˡ-dom-at Q x 0≤x (negℝ slopeP)
    dQ2 = deriv-fun-congˡ (λ y p → negℝ (f y p *ℝ N y p)) Q x 0≤x
            (negℝ slopeP) pt dQ1

    s1 : negℝ (f x 0≤x *ℝ lN +ℝ N x 0≤x *ℝ l)
       ≈ℝ negℝ (f x 0≤x *ℝ mR +ℝ (negℝ Rg) *ℝ l)
    s1 = ≈-neg (+ℝ-cong (*ℝ-cong ≈ℝ-refl (negℝ-negℝ mR)) ≈ℝ-refl)

    s2 : negℝ (f x 0≤x *ℝ mR +ℝ (negℝ Rg) *ℝ l)
       ≈ℝ negℝ (f x 0≤x *ℝ mR) +ℝ negℝ ((negℝ Rg) *ℝ l)
    s2 = negℝ-+-distrib (f x 0≤x *ℝ mR) ((negℝ Rg) *ℝ l)

    s3 : negℝ (f x 0≤x *ℝ mR) ≈ℝ negℝ ((f x 0≤x *ℝ m) *ℝ R)
    s3 = ≈-neg (≈ℝ-sym (*ℝ-assoc (f x 0≤x) m R))

    s4 : negℝ ((f x 0≤x *ℝ m) *ℝ R)
       ≈ℝ (negℝ (f x 0≤x *ℝ m)) *ℝ R
    s4 = negℝ-*ℝ (f x 0≤x *ℝ m) R

    s5 : negℝ ((negℝ Rg) *ℝ l) ≈ℝ Rg *ℝ l
    s5 = ≈ℝ-trans (negℝ-*ℝ (negℝ Rg) l)
           (*ℝ-cong (negℝ-negℝ Rg) ≈ℝ-refl)

    s6 : (negℝ (f x 0≤x *ℝ m)) *ℝ R +ℝ Rg *ℝ l
       ≈ℝ (negℝ (f x 0≤x *ℝ m)) *ℝ R +ℝ l *ℝ Rg
    s6 = +ℝ-cong ≈ℝ-refl (*ℝ-comm Rg l)

    s7 : (negℝ (f x 0≤x *ℝ m)) *ℝ R +ℝ l *ℝ Rg
       ≈ℝ l *ℝ Rg +ℝ (negℝ (f x 0≤x *ℝ m)) *ℝ R
    s7 = +ℝ-comm ((negℝ (f x 0≤x *ℝ m)) *ℝ R) (l *ℝ Rg)

    s8 : l *ℝ Rg +ℝ (negℝ (f x 0≤x *ℝ m)) *ℝ R
       ≈ℝ l *ℝ Rg +ℝ negℝ ((f x 0≤x *ℝ m) *ℝ R)
    s8 = +ℝ-cong ≈ℝ-refl (≈ℝ-sym (negℝ-*ℝ (f x 0≤x *ℝ m) R))

    slope≈ : negℝ slopeP
           ≈ℝ (l *ℝ Rg) -ℝ ((f x 0≤x *ℝ m) *ℝ R)
    slope≈ =
      beginℝ
        negℝ (f x 0≤x *ℝ lN +ℝ N x 0≤x *ℝ l)
          ≈ℝ⟨ s1 ⟩
        negℝ (f x 0≤x *ℝ mR +ℝ (negℝ Rg) *ℝ l)
          ≈ℝ⟨ s2 ⟩
        negℝ (f x 0≤x *ℝ mR) +ℝ negℝ ((negℝ Rg) *ℝ l)
          ≈ℝ⟨ +ℝ-cong s3 s5 ⟩
        negℝ ((f x 0≤x *ℝ m) *ℝ R) +ℝ Rg *ℝ l
          ≈ℝ⟨ +ℝ-cong s4 ≈ℝ-refl ⟩
        (negℝ (f x 0≤x *ℝ m)) *ℝ R +ℝ Rg *ℝ l
          ≈ℝ⟨ s6 ⟩
        (negℝ (f x 0≤x *ℝ m)) *ℝ R +ℝ l *ℝ Rg
          ≈ℝ⟨ s7 ⟩
        l *ℝ Rg +ℝ (negℝ (f x 0≤x *ℝ m)) *ℝ R
          ≈ℝ⟨ s8 ⟩
        l *ℝ Rg +ℝ negℝ ((f x 0≤x *ℝ m) *ℝ R)
        ∎ℝ

    dQ3 : DerivAtˡ-dom-at Q x 0≤x
            ((l *ℝ Rg) -ℝ ((f x 0≤x *ℝ m) *ℝ R))
    dQ3 = deriv-congˡ Q x 0≤x (negℝ slopeP)
            ((l *ℝ Rg) -ℝ ((f x 0≤x *ℝ m) *ℝ R)) slope≈ dQ2
  in
    dQ3 k

------------------------------------------------------------------------
-- Both readings of the quotient rule
--
-- 商律的两种读法

-- Matching one sided derivatives give the derivative of the quotient, given positive slopes.
--
-- 斜率正时，两侧导数一致给出商的导数。
deriv-div-two :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l m : RealI)
  (0<l : 0ℝ <ℝ l) (0<m : 0ℝ <ℝ m)
  (Xb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (bx : InBand (f x 0≤x) Xb)
  (M c : RealI) (bM : InBand m M) (0≤M : 0ℝ ≤ℝ M)
  (0<c : 0ℝ <ℝ c)
  (c≤g : (y : RealI) (p : 0ℝ ≤ℝ y) → c ≤ℝ g y p)
  (dfr : DerivAtʳ-dom f x 0≤x l) (dfl : DerivAtˡ-dom-at f x 0≤x l)
  (dgr : DerivAtʳ-dom g x 0≤x m) (dgl : DerivAtˡ-dom-at g x 0≤x m) →
  DerivAt-dom-at (div-fun f g c 0<c c≤g) x 0≤x
    ((l *ℝ div-inv (g x 0≤x)
              (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x)))
      -ℝ ((f x 0≤x *ℝ m) *ℝ div-inv-sq (g x 0≤x)
              (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x))))
deriv-div-two f g x 0≤x l m 0<l 0<m Xb 0≤Xb bx M c bM 0≤M 0<c c≤g
              dfr dfl dgr dgl =
  deriv-two-sided (div-fun f g c 0<c c≤g) x 0≤x
    ((l *ℝ div-inv (g x 0≤x)
              (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x)))
      -ℝ ((f x 0≤x *ℝ m) *ℝ div-inv-sq (g x 0≤x)
              (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x))))
    (deriv-div-mono f g x 0≤x l m 0<l 0<m Xb 0≤Xb bx M c bM 0≤M 0<c c≤g
      dfr dgr)
    (deriv-div-monoˡ f g x 0≤x l m 0<l 0<m Xb 0≤Xb bx M c bM 0≤M 0<c c≤g
      dfl dgl)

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
