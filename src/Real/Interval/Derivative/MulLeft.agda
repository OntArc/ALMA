------------------------------------------------------------------------
-- The product rule for left derivatives
--
-- 左导数的乘积律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.MulLeft where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _<_; _*_)
open import Data.Rational.Properties using (≤-trans; <⇒≤)

open import Real using (ε; 0<ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using (negℝ-negℝ)
open import Real.Interval.Derivative.Band using
  (InBand; band-pre; band-weaken; nonNeg-add)
open import Real.Interval.Derivative.Bounds using (rat-min)
open import Real.Interval.Derivative.Domain using
  (DerivAtˡ-dom-at; DerivAt-dom-at; DerivAtʳ-dom; deriv-two-sided)
open import Real.Interval.Derivative.LawsLeft using
  (deriv-congˡ; deriv-id-domˡ; neg-incr-nonNeg)
open import Real.Interval.Derivative.Mul using
  (mul-pad; cap-sq; mul-bt-weaken; mul-cross-cap; mul-cross-capˡ; mul-tight;
   mul-cap; mul-residual≈; deriv-mul-mono; le-add-ℝˡ)
open import Real.Interval.Derivative.Precision using (k3; E3; E0)
open import Real.Interval.Derivative.ProductBand using (band-self)
open import Real.Interval.Derivative.ProductBandLeft using (prod-bandˡ)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-identityʳ)
open import Real.Interval.Mul.Order using (*ℝ-nonNeg; +ℝ-cong)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (≤ℝ-self-add; <-≤ℝ-trans; <⇒≤ℝ)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)

------------------------------------------------------------------------
-- The radius of the left product rule
--
-- 左乘积律的半径

-- The two increment radii are stated on the size of the increment and
-- combined with the level radius, exactly as on the right.
--
-- 两个增量半径陈述在增量的大小上，并与层级半径合成，与右侧完全一致。
mul-radiusˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l m : RealI)
  (df : DerivAtˡ-dom-at f x 0≤x l) (dg : DerivAtˡ-dom-at g x 0≤x m)
  (j jh : ℕ) →
  Σ ℚ (λ d → (0ℚ < d) × (d ≤ proj₁ (df j))
              × (d ≤ proj₁ (dg j)) × (d ≤ ε jh))
mul-radiusˡ f g x 0≤x l m df dg j jh =
  let
    m1 : Σ ℚ (λ d → ((0ℚ < d) × (d ≤ proj₁ (df j)))
                          × (d ≤ proj₁ (dg j)))
    m1 = rat-min (proj₁ (df j)) (proj₁ (dg j))
           (proj₁ (proj₂ (df j))) (proj₁ (proj₂ (dg j)))

    d1 : ℚ
    d1 = proj₁ m1

    0<d1 : 0ℚ < d1
    0<d1 = proj₁ (proj₁ (proj₂ m1))

    d1≤df : d1 ≤ proj₁ (df j)
    d1≤df = proj₂ (proj₁ (proj₂ m1))

    d1≤dg : d1 ≤ proj₁ (dg j)
    d1≤dg = proj₂ (proj₂ m1)

    m2 : Σ ℚ (λ d → ((0ℚ < d) × (d ≤ d1)) × (d ≤ ε jh))
    m2 = rat-min d1 (ε jh) 0<d1 (0<ε jh)

    d : ℚ
    d = proj₁ m2

    0<d : 0ℚ < d
    0<d = proj₁ (proj₁ (proj₂ m2))

    d≤d1 : d ≤ d1
    d≤d1 = proj₂ (proj₁ (proj₂ m2))

    d≤jh : d ≤ ε jh
    d≤jh = proj₂ (proj₂ m2)

    d≤df : d ≤ proj₁ (df j)
    d≤df = ≤-trans d≤d1 d1≤df

    d≤dg : d ≤ proj₁ (dg j)
    d≤dg = ≤-trans d≤d1 d1≤dg
  in d , 0<d , d≤df , d≤dg , d≤jh

------------------------------------------------------------------------
-- The certificate step at a negative increment
--
-- 负增量处的证书步

-- The same six-term budget as on the right, with the size of the increment
-- as the variable of every tolerance and the squared-increment caps read
-- on that size, while the residual itself keeps the signed increment.
--
-- 与右侧相同的六项预算：每一处容差都以增量的大小为变量，平方增量的封顶按
-- 该大小读出，而残差本身保留带符号的增量。
mul-stepˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l L m M : RealI)
  (bl : InBand l L) (bm : InBand m M)
  (0≤L : 0ℝ ≤ℝ L) (0≤M : 0ℝ ≤ℝ M)
  (k j : ℕ)
  (Xb Yb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (0≤Yb : 0ℝ ≤ℝ Yb)
  (bx : InBand (f x 0≤x) Xb) (by : InBand (g x 0≤x) Yb)
  (d : ℚ) (0<d : 0ℚ < d)
  (df : DerivAtˡ-dom-at f x 0≤x l) (dg : DerivAtˡ-dom-at g x 0≤x m)
  (d≤df : d ≤ proj₁ (df j)) (d≤dg : d ≤ proj₁ (dg j))
  (jh : ℕ) (d≤jh : d ≤ ε jh)
  (cx cy : ℚ) (Yb<cy : Yb <ℝ embedℚ cy) (Xb<cx : Xb <ℝ embedℚ cx)
  (εjcy≤ : (ε j * cy) ≤ ε (k3 k)) (εjcx≤ : (ε j * cx) ≤ ε (k3 k))
  (agcap : (((L *ℝ M) +ℝ (L *ℝ embedℚ (ε j))) +ℝ ((embedℚ (ε j) *ℝ M) +ℝ (embedℚ (ε j) *ℝ embedℚ (ε j)))) *ℝ embedℚ (ε jh) ≤ℝ E3 k) →
  (h : RealI) (h<0 : h <ℝ 0ℝ) (h>negd : (negℝ h) <ℝ embedℚ d)
  (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
  InBand (((f (x +ℝ h) 0≤x+h *ℝ g (x +ℝ h) 0≤x+h)
             -ℝ f x 0≤x *ℝ g x 0≤x)
           -ℝ ((f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l) *ℝ h))
         (E0 k *ℝ (negℝ h))
mul-stepˡ f g x 0≤x l L m M bl bm 0≤L 0≤M k j Xb Yb 0≤Xb 0≤Yb bx by
          d 0<d df dg d≤df d≤dg jh d≤jh cx cy Yb<cy Xb<cx εjcy≤ εjcx≤
          agcap h h<0 h>negd 0≤x+h =
  let
    u : RealI
    u = negℝ h

    0≤u : 0ℝ ≤ℝ u
    0≤u = neg-incr-nonNeg h h<0

    h≈u : h ≈ℝ negℝ u
    h≈u = ≈ℝ-sym (negℝ-negℝ h)

    el : RealI
    el = embedℚ (ε j)

    0≤el : 0ℝ ≤ℝ el
    0≤el = embed-nonNeg (ε j) (<⇒≤ (0<ε j))

    0≤LM : 0ℝ ≤ℝ (L *ℝ M)
    0≤LM = *ℝ-nonNeg L M 0≤L 0≤M

    0≤LE : 0ℝ ≤ℝ (L *ℝ el)
    0≤LE = *ℝ-nonNeg L el 0≤L 0≤el

    0≤eM : 0ℝ ≤ℝ (el *ℝ M)
    0≤eM = *ℝ-nonNeg el M 0≤el 0≤M

    0≤ee : 0ℝ ≤ℝ (el *ℝ el)
    0≤ee = *ℝ-nonNeg el el 0≤el 0≤el

    0≤me : 0ℝ ≤ℝ (el *ℝ M +ℝ el *ℝ el)
    0≤me = nonNeg-add (el *ℝ M) (el *ℝ el) 0≤eM 0≤ee

    0≤ml : 0ℝ ≤ℝ (L *ℝ M +ℝ L *ℝ el)
    0≤ml = nonNeg-add (L *ℝ M) (L *ℝ el) 0≤LM 0≤LE

    c4l : RealI
    c4l = (L *ℝ M +ℝ L *ℝ el) +ℝ (el *ℝ M +ℝ el *ℝ el)

    lm≤c4 : (L *ℝ M) ≤ℝ c4l
    lm≤c4 = ≤ℝ-trans (≤ℝ-self-add (L *ℝ M) (L *ℝ el) 0≤LE)
              (≤ℝ-self-add (L *ℝ M +ℝ L *ℝ el) (el *ℝ M +ℝ el *ℝ el) 0≤me)

    lE≤c4 : (L *ℝ el) ≤ℝ c4l
    lE≤c4 = ≤ℝ-trans (le-add-ℝˡ (L *ℝ M) (L *ℝ el) 0≤LM)
              (≤ℝ-self-add (L *ℝ M +ℝ L *ℝ el) (el *ℝ M +ℝ el *ℝ el) 0≤me)

    eM≤c4 : (el *ℝ M) ≤ℝ c4l
    eM≤c4 = ≤ℝ-trans (≤ℝ-self-add (el *ℝ M) (el *ℝ el) 0≤ee)
              (le-add-ℝˡ (L *ℝ M +ℝ L *ℝ el) (el *ℝ M +ℝ el *ℝ el) 0≤ml)

    ee≤c4 : (el *ℝ el) ≤ℝ c4l
    ee≤c4 = ≤ℝ-trans (le-add-ℝˡ (el *ℝ M) (el *ℝ el) 0≤eM)
              (le-add-ℝˡ (L *ℝ M +ℝ L *ℝ el) (el *ℝ M +ℝ el *ℝ el) 0≤ml)

    e4 : RealI
    e4 = E3 k

    dsf = proj₂ (proj₂ (df j))

    dsg = proj₂ (proj₂ (dg j))

    A : RealI
    A = f (x +ℝ h) 0≤x+h

    B : RealI
    B = g (x +ℝ h) 0≤x+h

    lh : RealI
    lh = l *ℝ h

    mh : RealI
    mh = m *ℝ h

    ef : RealI
    ef = (A -ℝ f x 0≤x) -ℝ lh

    eg : RealI
    eg = (B -ℝ g x 0≤x) -ℝ mh

    DD : RealI
    DD = (f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l) *ℝ h

    R : RealI
    R = (A *ℝ B -ℝ f x 0≤x *ℝ g x 0≤x) -ℝ DD

    u<df : u <ℝ embedℚ (proj₁ (df j))
    u<df = <-≤ℝ-trans h>negd (embedℚ-≤ d (proj₁ (df j)) d≤df)

    u<dg' : u <ℝ embedℚ (proj₁ (dg j))
    u<dg' = <-≤ℝ-trans h>negd (embedℚ-≤ d (proj₁ (dg j)) d≤dg)

    u≤jh : u ≤ℝ embedℚ (ε jh)
    u≤jh = <⇒≤ℝ (<-≤ℝ-trans h>negd (embedℚ-≤ d (ε jh) d≤jh))

    bef = dsf h h<0 u<df 0≤x+h

    beg = dsg h h<0 u<dg' 0≤x+h

    cap-lm : ((L *ℝ M) *ℝ (u *ℝ u)) ≤ℝ e4 *ℝ u
    cap-lm = cap-sq (L *ℝ M) c4l e4 u jh 0≤LM lm≤c4 0≤u u≤jh agcap

    cap-lE : ((L *ℝ el) *ℝ (u *ℝ u)) ≤ℝ e4 *ℝ u
    cap-lE = cap-sq (L *ℝ el) c4l e4 u jh 0≤LE lE≤c4 0≤u u≤jh agcap

    cap-eM : ((el *ℝ M) *ℝ (u *ℝ u)) ≤ℝ e4 *ℝ u
    cap-eM = cap-sq (el *ℝ M) c4l e4 u jh 0≤eM eM≤c4 0≤u u≤jh agcap

    cap-ee : ((el *ℝ el) *ℝ (u *ℝ u)) ≤ℝ e4 *ℝ u
    cap-ee = cap-sq (el *ℝ el) c4l e4 u jh 0≤ee ee≤c4 0≤u u≤jh agcap

    cap-y : el *ℝ Yb ≤ℝ e4
    cap-y = mul-cross-cap j Yb cy (k3 k) (<⇒≤ℝ Yb<cy) εjcy≤

    cap-x : Xb *ℝ el ≤ℝ e4
    cap-x = mul-cross-capˡ j Xb cx (k3 k) (<⇒≤ℝ Xb<cx) εjcx≤

    sx : RealI
    sx = (f x 0≤x *ℝ eg +ℝ ef *ℝ g x 0≤x)
           +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
               +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))

    bt : RealI
    bt = ((Xb *ℝ el) *ℝ u +ℝ (el *ℝ Yb) *ℝ u)
           +ℝ (((L *ℝ M) *ℝ (u *ℝ u) +ℝ (L *ℝ el) *ℝ (u *ℝ u))
               +ℝ ((el *ℝ M) *ℝ (u *ℝ u) +ℝ (el *ℝ el) *ℝ (u *ℝ u)))

    six : InBand sx bt
    six = prod-bandˡ (f x 0≤x) (g x 0≤x) Xb Yb l L m M h u ef eg el el
            0≤L 0≤M 0≤Xb 0≤Yb 0≤u 0≤el 0≤el h≈u bx by
            bef beg bl bm

    sum2 : RealI
    sum2 = e4 *ℝ u +ℝ e4 *ℝ u

    bt' : RealI
    bt' = sum2 +ℝ (sum2 +ℝ sum2)

    b-weaken : bt ≤ℝ bt'
    b-weaken = mul-bt-weaken (Xb *ℝ el) (el *ℝ Yb) (L *ℝ M) (L *ℝ el)
                 (el *ℝ M) (el *ℝ el) e4 u
                 0≤u cap-x cap-y cap-lm cap-lE cap-eM cap-ee

    b-fund : bt' ≤ℝ E0 k *ℝ u
    b-fund = mul-pad k u 0≤u

    b-all : bt ≤ℝ E0 k *ℝ u
    b-all = ≤ℝ-trans b-weaken b-fund

    sixw : InBand sx (E0 k *ℝ u)
    sixw = band-weaken sx bt (E0 k *ℝ u) b-all six

    rres : R ≈ℝ sx
    rres = mul-residual≈ A B (f x 0≤x) (g x 0≤x) l m h ef eg ≈ℝ-refl ≈ℝ-refl

    rib : InBand R (E0 k *ℝ u)
    rib = band-pre sx R (E0 k *ℝ u) (≈ℝ-sym rres) sixw
  in rib

------------------------------------------------------------------------
-- The product rule for left derivatives
--
-- 左导数的乘积律

-- The certificate is the one of the right reading, with the level search
-- and the six-term budget left untouched and only the radii of the two
-- increments taken from the left readings.
--
-- 证书沿用右读法的那一套：层级搜索与六项预算不动，只有两个增量半径取自
-- 左读法的数据。
deriv-mul-monoˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l L m M : RealI)
  (bl : InBand l L) (bm : InBand m M)
  (0≤L : 0ℝ ≤ℝ L) (0≤M : 0ℝ ≤ℝ M)
  (Xb Yb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (0≤Yb : 0ℝ ≤ℝ Yb)
  (bx : InBand (f x 0≤x) Xb) (by : InBand (g x 0≤x) Yb)
  (dg : DerivAtˡ-dom-at g x 0≤x m) (df : DerivAtˡ-dom-at f x 0≤x l) →
  DerivAtˡ-dom-at (λ y p → f y p *ℝ g y p) x 0≤x
    (f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l)
deriv-mul-monoˡ f g x 0≤x l L m M bl bm 0≤L 0≤M Xb Yb 0≤Xb 0≤Yb bx by dg df k =
  let
    tg = mul-tight Xb Yb 0≤Xb 0≤Yb k

    j : ℕ
    j = proj₁ tg

    cx : ℚ
    cx = proj₁ (proj₂ tg)

    cy : ℚ
    cy = proj₁ (proj₂ (proj₂ tg))

    rs = proj₂ (proj₂ (proj₂ tg))

    Xb<cx : Xb <ℝ embedℚ cx
    Xb<cx = proj₁ rs

    Yb<cy : Yb <ℝ embedℚ cy
    Yb<cy = proj₁ (proj₂ rs)

    εjcx≤ : ε j * cx ≤ ε (k3 k)
    εjcx≤ = proj₁ (proj₂ (proj₂ rs))

    εjcy≤ : ε j * cy ≤ ε (k3 k)
    εjcy≤ = proj₂ (proj₂ (proj₂ rs))

    cs4 = mul-cap L M 0≤L 0≤M j k

    jh : ℕ
    jh = proj₁ cs4

    agcap : ((L *ℝ M +ℝ L *ℝ embedℚ (ε j))
               +ℝ (embedℚ (ε j) *ℝ M +ℝ embedℚ (ε j) *ℝ embedℚ (ε j)))
              *ℝ embedℚ (ε jh) ≤ℝ E3 k
    agcap = proj₂ cs4

    rad = mul-radiusˡ f g x 0≤x l m df dg j jh

    d : ℚ
    d = proj₁ rad

    0<d : 0ℚ < d
    0<d = proj₁ (proj₂ rad)

    d≤df : d ≤ proj₁ (df j)
    d≤df = proj₁ (proj₂ (proj₂ rad))

    d≤dg : d ≤ proj₁ (dg j)
    d≤dg = proj₁ (proj₂ (proj₂ (proj₂ rad)))

    d≤jh : d ≤ ε jh
    d≤jh = proj₂ (proj₂ (proj₂ (proj₂ rad)))

    step = mul-stepˡ f g x 0≤x l L m M bl bm 0≤L 0≤M k j Xb Yb 0≤Xb 0≤Yb
             bx by d 0<d df dg d≤df d≤dg jh d≤jh cx cy Yb<cy Xb<cx
             εjcy≤ εjcx≤ agcap
  in d , 0<d , step

-- The same with two strictly positive slopes, as the band form read at the
-- slopes themselves.
--
-- 两个斜率严格为正时的同一结论，即带形式以斜率自身为半径读出。
deriv-mul-posˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l m : RealI)
  (0<l : 0ℝ <ℝ l) (0<m : 0ℝ <ℝ m)
  (Xb Yb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (0≤Yb : 0ℝ ≤ℝ Yb)
  (bx : InBand (f x 0≤x) Xb) (by : InBand (g x 0≤x) Yb)
  (dg : DerivAtˡ-dom-at g x 0≤x m) (df : DerivAtˡ-dom-at f x 0≤x l) →
  DerivAtˡ-dom-at (λ y p → f y p *ℝ g y p) x 0≤x
    (f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l)
deriv-mul-posˡ f g x 0≤x l m 0<l 0<m Xb Yb 0≤Xb 0≤Yb bx by dg df =
  deriv-mul-monoˡ f g x 0≤x l l m m
    (band-self l (<⇒≤ℝ 0<l)) (band-self m (<⇒≤ℝ 0<m))
    (<⇒≤ℝ 0<l) (<⇒≤ℝ 0<m) Xb Yb 0≤Xb 0≤Yb bx by dg df

------------------------------------------------------------------------
-- Both readings of the product rule
--
-- 乘积律的两种读法

-- A right and a left reading of the two factors give the two-sided reading
-- of the product, each side keeping its own certificate.
--
-- 两个因子的右读法与左读法给出乘积的双侧读法，两侧各保留自己的证书。
deriv-mul-two :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l L m M : RealI)
  (bl : InBand l L) (bm : InBand m M)
  (0≤L : 0ℝ ≤ℝ L) (0≤M : 0ℝ ≤ℝ M)
  (Xb Yb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (0≤Yb : 0ℝ ≤ℝ Yb)
  (bx : InBand (f x 0≤x) Xb) (by : InBand (g x 0≤x) Yb)
  (dr : DerivAtʳ-dom g x 0≤x m) (dl : DerivAtˡ-dom-at g x 0≤x m)
  (dr' : DerivAtʳ-dom f x 0≤x l) (dl' : DerivAtˡ-dom-at f x 0≤x l) →
  DerivAt-dom-at (λ y p → f y p *ℝ g y p) x 0≤x
    (f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l)
deriv-mul-two f g x 0≤x l L m M bl bm 0≤L 0≤M Xb Yb 0≤Xb 0≤Yb bx by
               dr dl dr' dl' =
  deriv-two-sided (λ y p → f y p *ℝ g y p) x 0≤x
    (f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l)
    (deriv-mul-mono f g x 0≤x l L m M bl bm 0≤L 0≤M Xb Yb 0≤Xb 0≤Yb
       bx by dr dr')
    (deriv-mul-monoˡ f g x 0≤x l L m M bl bm 0≤L 0≤M Xb Yb 0≤Xb 0≤Yb
       bx by dl dl')

------------------------------------------------------------------------
-- The square as an instance of the product rule
--
-- 平方作为乘法律的实例

-- Both factors are the identity; the slope the rule returns is rewritten to
-- the symmetric form, the value the power engine expects at two.
--
-- 两个因子都取恒等映射，并把乘法律给出的斜率改写成对称形，
-- 即幂引擎在二处期望的值。
deriv-square-domˡ : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtˡ-dom-at (λ y p → y *ℝ y) x 0≤x (x +ℝ x)
deriv-square-domˡ x 0≤x =
  deriv-congˡ (λ y p → y *ℝ y) x 0≤x
    (x *ℝ 1ℝ +ℝ x *ℝ 1ℝ) (x +ℝ x)
    (+ℝ-cong (*ℝ-identityʳ x) (*ℝ-identityʳ x))
    (deriv-mul-monoˡ (λ y p → y) (λ y p → y) x 0≤x
      1ℝ 1ℝ 1ℝ 1ℝ
      (band-self 1ℝ (<⇒≤ℝ 0ℝ<ℝ1ℝ))
      (band-self 1ℝ (<⇒≤ℝ 0ℝ<ℝ1ℝ))
      (<⇒≤ℝ 0ℝ<ℝ1ℝ) (<⇒≤ℝ 0ℝ<ℝ1ℝ)
      x x 0≤x 0≤x
      (band-self x 0≤x) (band-self x 0≤x)
      (deriv-id-domˡ x 0≤x) (deriv-id-domˡ x 0≤x))
