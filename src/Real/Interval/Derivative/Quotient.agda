------------------------------------------------------------------------
-- The quotient rule for right derivatives
--
-- 右导数的商律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Quotient where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; negℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-comm; negℝ-negℝ)
open import Real.Interval.Derivative.BandBounds using (InBand; band-neg)
open import Real.Interval.Derivative.Base using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Laws using
  (deriv-neg-dom; deriv-cong; deriv-fun-cong)
open import Real.Interval.Derivative.Mul using (deriv-mul-pos)
open import Real.Interval.Derivative.Recip using
  (deriv-recip-mono; above-pos; recip-band)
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
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- The pieces of the quotient certificate
--
-- 商证书的部件

-- The quotient itself, read pointwise. Naming it keeps the reciprocal
-- argument and its positivity witness written exactly once.
--
-- 商本身按逐点读法命名，使倒数的自变量与其正性见证各只写一次。
div-fun :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (c : RealI)
  (0<c : 0ℝ <ℝ c) (c≤g : (y : RealI) (p : 0ℝ ≤ℝ y) → c ≤ℝ g y p) →
  (y : RealI) (p : 0ℝ ≤ℝ y) → RealI
div-fun f g c 0<c c≤g y p =
  f y p *ℝ recipℝ (g y p) (above-pos c (g y p) 0<c (c≤g y p))

-- The reciprocal of the denominator.
--
-- 分母的倒数。
div-inv : (G : RealI) (0<G : 0ℝ <ℝ G) → RealI
div-inv G 0<G = recipℝ G 0<G

-- The reciprocal of the squared denominator.
--
-- 分母平方的倒数。
div-inv-sq : (G : RealI) (0<G : 0ℝ <ℝ G) → RealI
div-inv-sq G 0<G = recipℝ (G *ℝ G) (pos*pos G G 0<G 0<G)

------------------------------------------------------------------------
-- The quotient rule
--
-- 商律

-- The quotient of two differentiable functions is differentiable where the
-- denominator stays above a fixed positive bound, and its slope is the slope
-- of the numerator over the denominator minus the numerator times the slope
-- of the denominator over the squared denominator. The certificate negates
-- the quotient, applies the product rule to the numerator and the negated
-- reciprocal, and carries the slope back across the two negations.
--
-- 分母有固定正下界时两个可微函数之商可微，其斜率是分子斜率除以分母，
-- 减去分子与分母斜率之积除以分母平方。证书先取负，再对分子与取负的
-- 倒数施用乘积律，最后把斜率穿过两次取负搬回。
deriv-div-mono :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l m : RealI)
  (0<l : 0ℝ <ℝ l) (0<m : 0ℝ <ℝ m)
  (Xb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (bx : InBand (f x 0≤x) Xb)
  (M c : RealI) (bM : InBand m M) (0≤M : 0ℝ ≤ℝ M)
  (0<c : 0ℝ <ℝ c)
  (c≤g : (y : RealI) (p : 0ℝ ≤ℝ y) → c ≤ℝ g y p)
  (df : DerivAtʳ-dom f x 0≤x l) (dg : DerivAtʳ-dom g x 0≤x m) →
  DerivAtʳ-dom (div-fun f g c 0<c c≤g) x 0≤x
    ((l *ℝ div-inv (g x 0≤x)
              (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x)))
      -ℝ ((f x 0≤x *ℝ m) *ℝ div-inv-sq (g x 0≤x)
              (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x))))
deriv-div-mono f g x 0≤x l m 0<l 0<m Xb 0≤Xb bx M c bM 0≤M 0<c c≤g df dg k =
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

    dB : DerivAtʳ-dom Bg x 0≤x lB
    dB = deriv-recip-mono g x 0≤x m M c 0<c c≤g dg bM 0≤M

    N : (y : RealI) → 0ℝ ≤ℝ y → RealI
    N y p = negℝ (Bg y p)

    dN : DerivAtʳ-dom N x 0≤x lN
    dN = deriv-neg-dom Bg x 0≤x lB dB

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

    dP : DerivAtʳ-dom (λ y p → f y p *ℝ N y p) x 0≤x slopeP
    dP = deriv-mul-pos f N x 0≤x l lN 0<l 0<lN Xb Rgc 0≤Xb 0≤Rgc bx bN dN df

    dQ1 : DerivAtʳ-dom (λ y p → negℝ (f y p *ℝ N y p)) x 0≤x (negℝ slopeP)
    dQ1 = deriv-neg-dom (λ y p → f y p *ℝ N y p) x 0≤x slopeP dP

    Q : (y : RealI) → 0ℝ ≤ℝ y → RealI
    Q = div-fun f g c 0<c c≤g

    pt : ∀ y p → negℝ (f y p *ℝ N y p) ≈ℝ Q y p
    pt y p =
      ≈ℝ-trans (≈-neg (*ℝ-neg (f y p) (Bg y p)))
        (negℝ-negℝ (f y p *ℝ Bg y p))

    dQ2 : DerivAtʳ-dom Q x 0≤x (negℝ slopeP)
    dQ2 = deriv-fun-cong (λ y p → negℝ (f y p *ℝ N y p)) Q x 0≤x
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

    dQ3 : DerivAtʳ-dom Q x 0≤x
            ((l *ℝ Rg) -ℝ ((f x 0≤x *ℝ m) *ℝ R))
    dQ3 = deriv-cong Q x 0≤x (negℝ slopeP)
            ((l *ℝ Rg) -ℝ ((f x 0≤x *ℝ m) *ℝ R)) slope≈ dQ2
  in
    dQ3 k
