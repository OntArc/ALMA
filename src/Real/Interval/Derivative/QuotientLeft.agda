------------------------------------------------------------------------
-- The quotient rule for left derivatives
--
-- 左导数的商律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.QuotientLeft where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; negℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-comm; negℝ-negℝ)
open import Real.Interval.Derivative.Band using (InBand; band-neg)
open import Real.Interval.Derivative.Domain using
  (DerivAtʳ-dom; DerivAtˡ-dom-at; DerivAt-dom-at; deriv-two-sided)
open import Real.Interval.Derivative.LawsLeft using
  (deriv-neg-domˡ; deriv-congˡ; deriv-fun-congˡ)
open import Real.Interval.Derivative.MulLeft using (deriv-mul-posˡ)
open import Real.Interval.Derivative.Quotient using
  (div-fun; div-inv; div-inv-sq; deriv-div-mono)
open import Real.Interval.Derivative.Recip using (above-pos; recip-band)
open import Real.Interval.Derivative.RecipLeft using (deriv-recip-monoˡ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-assoc)
open import Real.Interval.Mul.Order using
  (+ℝ-cong; negℝ-*ℝ; ≈-neg; *ℝ-neg; pos*pos; ≈-<-respʳ)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)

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
