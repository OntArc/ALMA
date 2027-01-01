------------------------------------------------------------------------
-- Residual accounting of the shifted diagonal cosine
--
-- 平移后对角余弦的残差记账
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaResid where

open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s; _+_; _∸_; _≤_; _⊔_)
  renaming (_*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ∣_∣; _*_; _-_; -_; _<_; _÷_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using
  (≤-trans; ≤-refl; ≤-reflexive; ≤-total; 0≤∣p∣; +-mono-≤; *-assoc; *-zeroˡ
  ; *-zeroʳ; ≤-<-trans; <⇒≤; 0≤p⇒∣p∣≡p; ∣p-q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣
  ; ∣p+q∣≤∣p∣+∣q∣; <-respˡ-≡; *-comm; ∣p*q∣≡∣p∣*∣q∣; +-assoc
  ; +-identityʳ; *-identityˡ; *-identityʳ; +-identityˡ; +-inverseˡ; +-inverseʳ
  ; *-distribˡ-+; neg-distrib-+; neg-distribʳ-*)
  renaming (+-comm to +-commℚ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (sub-shift-cancel)
open import Real using (embed; 2ℚ; embed-mono-≤; ε; 0<ε; module CauchySeq)
open import Real.Archimedean using (ε-scale)
open import Real.CauchyToInterval using (M)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.Bounded using (0≤bound; bound; m≤m+nℚ)
open import Real.Interval.Embed using (centre-embedℚ)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; abs-swap; tri-diff)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Limit using
  (centre-product-gap-mag; eps-add-below; sum3-below)
open import Real.Interval.Node using (centre-sub; centre-neg)
open import Real.Interval.Rational using
  (mag; shift-resid-rearrange; sub-cancel-left; neg-mul-absorb; shift-resid-split)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.CosAddGap using (diff-diff-le)
open import Real.Interval.Trig.CosDiag using (cosDia; cosDiaSeq)
open import Real.Interval.Trig.DiaConst
open import Real.Interval.Trig.DiaEven
open import Real.Interval.Trig.DiaGapMod
open import Real.Interval.Trig.DiaPoint using (0≤centre-of-l)
open import Real.Interval.Trig.DiaProduct using
  (0≤mag8; cosDia-shift-centre-prod; sinqW-centre-close)
open import Real.Interval.Trig.DiaShift using
  (cosqW-cosDia-shift-close; cosqW-embed-close; sinqW-embed-close)
open import Real.Interval.Trig.DiaTail
open import Real.Interval.Trig.GapMod using (centre≤two)
open import Real.Interval.Trig.Limit using (ε-level)
open import Real.Interval.Trig.Order using (cosqW)
open import Real.Interval.Trig.RepBound using (centre-abs≤bound)
open import Real.Interval.Trig.SinDiaReal using (sinDia)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.IntervalEquiv using (bound-w; centre; l)

------------------------------------------------------------------------
-- The four-factor assembly of the shift identity
--
-- 平移恒等式的四因子装配

-- The shifted diagonal cosine obeys the product rule of the diagonal pair:
-- each of the four wide-domain factors of 612-1 is read back through the
-- diagonal pair, the two lobes on the shared sample by 591-3 and 613-1, the
-- two rational factors by 594-1 and 594-2. Every product difference is
-- bounded by one tolerance weighted by the two magnitudes, the four pieces
-- fold in two nested additions, and the outer join with the wide product
-- pays one exact addition.
--
-- 平移后的对角余弦满足对角对的乘积律：612-1 的四个宽域因子逐个换回对角对，
-- 两个瓣在同一样本上由 591-3 与 613-1 读出，两个有理因子由 594-1 与 594-2
-- 读出。每个乘积差由两份量级加权的一份容差界住，四份小量按两级相加折层，
-- 与宽域乘积的外层合并只付一次精确加法。
cos-dia-shift-nn :
  (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ)
  (cb2 : (m : ℕ) → ∣ centre (x +ℝ embedℚ h) m ∣ ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosDia (x +ℝ embedℚ h)) (suc n)
          - (centre (cosDia x) (suc n) * centre (cosDia (embedℚ h)) (suc n)
             - centre (sinDia x) (suc n) * centre (sinDia (embedℚ h)) (suc n)) ∣ < ε k)
cos-dia-shift-nn x xl h 0≤h h≤2 xb cb2 k = N , step
  where
  k1 : ℕ
  k1 = suc (2 *ℕ k)

  k2 : ℕ
  k2 = suc (2 *ℕ k1)

  k3 : ℕ
  k3 = suc (2 *ℕ k2)

  Mc : ℚ
  Mc = bound (cosDia x)

  0≤Mc : 0ℚ ≤ℚ Mc
  0≤Mc = 0≤bound (cosDia x)

  magc : ∀ m → ∣ centre (cosDia x) m ∣ ≤ℚ Mc
  magc m = centre-abs≤bound (cosDia x) m

  Ms : ℚ
  Ms = bound (sinDia x)

  0≤Ms : 0ℚ ≤ℚ Ms
  0≤Ms = 0≤bound (sinDia x)

  mags : ∀ m → ∣ centre (sinDia x) m ∣ ≤ℚ Ms
  mags m = centre-abs≤bound (sinDia x) m

  0≤McMs : 0ℚ ≤ℚ Mc +ℚ Ms
  0≤McMs = ≤-trans 0≤Mc (m≤m+nℚ Mc Ms 0≤Ms)

  Bnd : ℚ
  Bnd = (Mc +ℚ Ms) +ℚ mag8

  0≤Bnd : 0ℚ ≤ℚ Bnd
  0≤Bnd = ≤-trans 0≤McMs (m≤m+nℚ (Mc +ℚ Ms) mag8 0≤mag8)

  Mc≤Bnd : Mc ≤ℚ Bnd
  Mc≤Bnd = ≤-trans (m≤m+nℚ Mc Ms 0≤Ms) (m≤m+nℚ (Mc +ℚ Ms) mag8 0≤mag8)

  Ms≤Bnd : Ms ≤ℚ Bnd
  Ms≤Bnd =
    begin≤ Ms                 ≤⟨ m≤m+nℚ Ms Mc 0≤Mc ⟩
           Ms +ℚ Mc          ≈⟨ +-commℚ Ms Mc ⟩
           Mc +ℚ Ms          ≤⟨ m≤m+nℚ (Mc +ℚ Ms) mag8 0≤mag8 ⟩
           Bnd               ≤∎

  mag8≤Bnd : mag8 ≤ℚ Bnd
  mag8≤Bnd =
    ≤-trans (m≤m+nℚ mag8 (Mc +ℚ Ms) 0≤McMs)
      (≤-reflexive (+-commℚ mag8 (Mc +ℚ Ms)))

  bnd : ℕ
  bnd = proj₁ (bound-w Bnd 0≤Bnd)

  Bnd≤b : Bnd ≤ℚ embed bnd
  Bnd≤b = proj₂ (bound-w Bnd 0≤Bnd)

  Bnd≤sb : Bnd ≤ℚ embed (suc bnd)
  Bnd≤sb = ≤-trans Bnd≤b (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  Mc≤sb : Mc ≤ℚ embed (suc bnd)
  Mc≤sb = ≤-trans Mc≤Bnd Bnd≤sb

  Ms≤sb : Ms ≤ℚ embed (suc bnd)
  Ms≤sb = ≤-trans Ms≤Bnd Bnd≤sb

  mag8≤sb : mag8 ≤ℚ embed (suc bnd)
  mag8≤sb = ≤-trans mag8≤Bnd Bnd≤sb

  j : ℕ
  j = proj₁ (ε-scale bnd k3)

  bεj : embed (suc bnd) * ε j < ε k3
  bεj = proj₂ (ε-scale bnd k3)

  pMc : Mc * ε j < ε k3
  pMc = ≤-<-trans (*-mono-≤-nonNeg 0≤Mc Mc≤sb (<⇒≤ (0<ε j)) (≤-refl)) bεj

  pMs : Ms * ε j < ε k3
  pMs = ≤-<-trans (*-mono-≤-nonNeg 0≤Ms Ms≤sb (<⇒≤ (0<ε j)) (≤-refl)) bεj

  pMg : mag8 * ε j < ε k3
  pMg = ≤-<-trans (*-mono-≤-nonNeg 0≤mag8 mag8≤sb (<⇒≤ (0<ε j)) (≤-refl)) bεj

  nc : ℕ → ℕ
  nc n = M (cosDiaSeq (x +ℝ embedℚ h)) n

  c : ℕ → ℚ
  c n = centre x (nc n)

  0≤c : ∀ n → 0ℚ ≤ℚ c n
  0≤c n = 0≤centre-of-l x xl (nc n)

  c≤2 : ∀ n → c n ≤ℚ 2ℚ
  c≤2 n = centre≤two x xl xb (nc n)

  Np : ℕ
  Np = proj₁ (cosDia-shift-centre-prod x xl h 0≤h h≤2 xb cb2 k1)

  Na : ℕ
  Na = proj₁ (cosqW-cosDia-shift-close x xl h xb j)

  Nb : ℕ
  Nb = proj₁ (sinqW-centre-close x xl h 0≤h h≤2 xb j)

  Nc : ℕ
  Nc = proj₁ (cosqW-embed-close h 0≤h h≤2 j)

  Nd : ℕ
  Nd = proj₁ (sinqW-embed-close h 0≤h h≤2 j)

  Ng1 : ℕ
  Ng1 = Na ⊔ Nb

  Ng2 : ℕ
  Ng2 = Ng1 ⊔ Nc

  Ng : ℕ
  Ng = Ng2 ⊔ Nd

  N : ℕ
  N = Np ⊔ Ng

  Np≤ : ∀ n → N ≤ n → Np ≤ n
  Np≤ n N≤n = NP.≤-trans (NP.m≤m⊔n Np Ng) N≤n

  Ng≤ : ∀ n → N ≤ n → Ng ≤ n
  Ng≤ n N≤n = NP.≤-trans (NP.m≤n⊔m Np Ng) N≤n

  Na≤ : ∀ n → N ≤ n → Na ≤ n
  Na≤ n N≤n =
    NP.≤-trans (NP.m≤m⊔n Na Nb)
      (NP.≤-trans (NP.m≤m⊔n Ng1 Nc)
        (NP.≤-trans (NP.m≤m⊔n Ng2 Nd) (Ng≤ n N≤n)))

  Nb≤ : ∀ n → N ≤ n → Nb ≤ n
  Nb≤ n N≤n =
    NP.≤-trans (NP.m≤n⊔m Na Nb)
      (NP.≤-trans (NP.m≤m⊔n Ng1 Nc)
        (NP.≤-trans (NP.m≤m⊔n Ng2 Nd) (Ng≤ n N≤n)))

  Nc≤ : ∀ n → N ≤ n → Nc ≤ n
  Nc≤ n N≤n =
    NP.≤-trans (NP.m≤n⊔m Ng1 Nc)
      (NP.≤-trans (NP.m≤m⊔n Ng2 Nd) (Ng≤ n N≤n))

  Nd≤ : ∀ n → N ≤ n → Nd ≤ n
  Nd≤ n N≤n = NP.≤-trans (NP.m≤n⊔m Ng2 Nd) (Ng≤ n N≤n)

  Nas : ∀ n → N ≤ n → Na ≤ suc n
  Nas n N≤n = NP.≤-trans (Na≤ n N≤n) (NP.n≤1+n n)

  Nbs : ∀ n → N ≤ n → Nb ≤ suc n
  Nbs n N≤n = NP.≤-trans (Nb≤ n N≤n) (NP.n≤1+n n)

  Ncs : ∀ n → N ≤ n → Nc ≤ suc n
  Ncs n N≤n = NP.≤-trans (Nc≤ n N≤n) (NP.n≤1+n n)

  Nds : ∀ n → N ≤ n → Nd ≤ suc n
  Nds n N≤n = NP.≤-trans (Nd≤ n N≤n) (NP.n≤1+n n)

  A : ℕ → ℚ
  A n = centre (cosDia (x +ℝ embedℚ h)) (suc n)

  c1 : ℕ → ℚ
  c1 n = centre (cosqW (c (suc n)) (0≤c (suc n)) (c≤2 (suc n))) (suc n)

  s1 : ℕ → ℚ
  s1 n = centre (sinqW (c (suc n)) (0≤c (suc n)) (c≤2 (suc n))) (suc n)

  ch : ℕ → ℚ
  ch n = centre (cosqW h 0≤h h≤2) (suc n)

  sh : ℕ → ℚ
  sh n = centre (sinqW h 0≤h h≤2) (suc n)

  C1 : ℕ → ℚ
  C1 n = centre (cosDia x) (suc n)

  S1 : ℕ → ℚ
  S1 n = centre (sinDia x) (suc n)

  CH : ℕ → ℚ
  CH n = centre (cosDia (embedℚ h)) (suc n)

  SH : ℕ → ℚ
  SH n = centre (sinDia (embedℚ h)) (suc n)

  Pw : ℕ → ℚ
  Pw n = c1 n * ch n - s1 n * sh n

  Qn : ℕ → ℚ
  Qn n = C1 n * CH n - S1 n * SH n

  Xn : ℕ → ℚ
  Xn n = c1 n * ch n - C1 n * CH n

  Yn : ℕ → ℚ
  Yn n = s1 n * sh n - S1 n * SH n

  a1 : ∀ n → N ≤ n → ∣ c1 n - C1 n ∣ < ε j
  a1 n N≤n =
    proj₂ (cosqW-cosDia-shift-close x xl h xb j) (suc n) (Nas n N≤n)

  a2 : ∀ n → N ≤ n → ∣ s1 n - S1 n ∣ < ε j
  a2 n N≤n =
    proj₂ (sinqW-centre-close x xl h 0≤h h≤2 xb j) (suc n) (Nbs n N≤n)

  a3 : ∀ n → N ≤ n → ∣ ch n - CH n ∣ < ε j
  a3 n N≤n =
    proj₂ (cosqW-embed-close h 0≤h h≤2 j) (suc n) (Ncs n N≤n)

  a4 : ∀ n → N ≤ n → ∣ sh n - SH n ∣ < ε j
  a4 n N≤n =
    proj₂ (sinqW-embed-close h 0≤h h≤2 j) (suc n) (Nds n N≤n)

  Xb : ∀ n → N ≤ n → ∣ Xn n ∣ < ε k2
  Xb n N≤n =
    ≤-<-trans
      (prod-diff-const (c1 n) (C1 n) (ch n) (CH n) mag8 Mc (ε j)
        (0≤mag8) 0≤Mc
        (cosqW-centre-abs-bounded h 0≤h h≤2 (suc n)) (magc (suc n))
        (<⇒≤ (a1 n N≤n)) (<⇒≤ (a3 n N≤n)))
      (eps-add-below (Mc * ε j) (mag8 * ε j) k2 pMc pMg)

  Yb : ∀ n → N ≤ n → ∣ Yn n ∣ < ε k2
  Yb n N≤n =
    ≤-<-trans
      (prod-diff-const (s1 n) (S1 n) (sh n) (SH n) mag8 Ms (ε j)
        (0≤mag8) 0≤Ms
        (sinqW-centre-abs-bounded h 0≤h h≤2 (suc n)) (mags (suc n))
        (<⇒≤ (a2 n N≤n)) (<⇒≤ (a4 n N≤n)))
      (eps-add-below (Ms * ε j) (mag8 * ε j) k2 pMs pMg)

  PQ : ∀ n → N ≤ n → ∣ Pw n - Qn n ∣ < ε k1
  PQ n N≤n =
    ≤-<-trans
      (diff-diff-le (c1 n * ch n) (s1 n * sh n) (C1 n * CH n) (S1 n * SH n))
      (eps-add-below (∣ Xn n ∣) (∣ Yn n ∣) k1 (Xb n N≤n) (Yb n N≤n))

  AP : ∀ n → N ≤ n → ∣ A n - Pw n ∣ < ε k1
  AP n N≤n =
    proj₂ (cosDia-shift-centre-prod x xl h 0≤h h≤2 xb cb2 k1) n (Np≤ n N≤n)

  step : ∀ n → N ≤ n → ∣ A n - Qn n ∣ < ε k
  step n N≤n =
    ≤-<-trans
      (tri-diff (A n) (Pw n) (Qn n))
      (eps-add-below (∣ A n - Pw n ∣) (∣ Pw n - Qn n ∣) k (AP n N≤n) (PQ n N≤n))

------------------------------------------------------------------------
-- The shift identity at the product carrier
--
-- 乘积载元上的平移恒等式

-- The shifted diagonal cosine equals the real product difference, sample by
-- sample: the diagonal form of 615-1 is transported across the centre gap of
-- the two products, and the three pieces are folded by the three-piece
-- budget. This is the carrier form of the shift identity that the derivative
-- of `cos` starts from.
--
-- 平移后的对角余弦逐样本等于实乘积之差：615-1 的对角形态经两个乘积的中心差
-- 搬运，三份小量由三份预算折层。这是 `cos` 导数起步所用的平移恒等式载元形态。

cos-dia-shift-prod :
  (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ)
  (cb2 : (m : ℕ) → ∣ centre (x +ℝ embedℚ h) m ∣ ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosDia (x +ℝ embedℚ h)) (suc n)
          - centre ((cosDia x *ℝ cosDia (embedℚ h))
                    -ℝ (sinDia x *ℝ sinDia (embedℚ h))) (suc n) ∣ < ε k)
cos-dia-shift-prod x xl h 0≤h h≤2 xb cb2 k = N , step
  where
  L : ℕ
  L = ε-level k

  Mc : ℚ
  Mc = bound (cosDia x)

  0≤Mc : 0ℚ ≤ℚ Mc
  0≤Mc = 0≤bound (cosDia x)

  magc : ∀ m → ∣ centre (cosDia x) m ∣ ≤ℚ Mc
  magc m = centre-abs≤bound (cosDia x) m

  Mch : ℚ
  Mch = bound (cosDia (embedℚ h))

  0≤Mch : 0ℚ ≤ℚ Mch
  0≤Mch = 0≤bound (cosDia (embedℚ h))

  magch : ∀ m → ∣ centre (cosDia (embedℚ h)) m ∣ ≤ℚ Mch
  magch m = centre-abs≤bound (cosDia (embedℚ h)) m

  Ms : ℚ
  Ms = bound (sinDia x)

  0≤Ms : 0ℚ ≤ℚ Ms
  0≤Ms = 0≤bound (sinDia x)

  mags : ∀ m → ∣ centre (sinDia x) m ∣ ≤ℚ Ms
  mags m = centre-abs≤bound (sinDia x) m

  Msh : ℚ
  Msh = bound (sinDia (embedℚ h))

  0≤Msh : 0ℚ ≤ℚ Msh
  0≤Msh = 0≤bound (sinDia (embedℚ h))

  magsh : ∀ m → ∣ centre (sinDia (embedℚ h)) m ∣ ≤ℚ Msh
  magsh m = centre-abs≤bound (sinDia (embedℚ h)) m

  w0 = cos-dia-shift-nn x xl h 0≤h h≤2 xb cb2 L
  w1 = centre-product-gap-mag (cosDia x) (cosDia (embedℚ h))
         Mc Mch 0≤Mc 0≤Mch magc magch L
  w2 = centre-product-gap-mag (sinDia x) (sinDia (embedℚ h))
         Ms Msh 0≤Ms 0≤Msh mags magsh L

  N0 N1 N2 : ℕ
  N0 = proj₁ w0
  N1 = proj₁ w1
  N2 = proj₁ w2

  R N : ℕ
  R = N1 ⊔ N2
  N = N0 ⊔ R

  N0≤ : N0 ≤ N
  N0≤ = NP.m≤m⊔n N0 R

  R≤ : R ≤ N
  R≤ = NP.m≤n⊔m N0 R

  N1≤R : N1 ≤ R
  N1≤R = NP.m≤m⊔n N1 N2

  N2≤R : N2 ≤ R
  N2≤R = NP.m≤n⊔m N1 N2

  N1≤ : N1 ≤ N
  N1≤ = NP.≤-trans N1≤R R≤

  N2≤ : N2 ≤ N
  N2≤ = NP.≤-trans N2≤R R≤

  A c ch s sh P1 P2 B C : ℕ → ℚ
  A n = centre (cosDia (x +ℝ embedℚ h)) (suc n)
  c n = centre (cosDia x) (suc n)
  ch n = centre (cosDia (embedℚ h)) (suc n)
  s n = centre (sinDia x) (suc n)
  sh n = centre (sinDia (embedℚ h)) (suc n)
  P1 n = centre (cosDia x *ℝ cosDia (embedℚ h)) (suc n)
  P2 n = centre (sinDia x *ℝ sinDia (embedℚ h)) (suc n)
  B n = c n * ch n - s n * sh n
  C n = P1 n - P2 n

  g0 : ∀ n → N ≤ n → ∣ A n - B n ∣ < ε L
  g0 n N≤n = proj₂ w0 n (NP.≤-trans N0≤ N≤n)

  g1 : ∀ n → N ≤ n → ∣ P1 n - c n * ch n ∣ < ε L
  g1 n N≤n = proj₂ w1 (suc n) (NP.≤-trans (NP.≤-trans N1≤ N≤n) (NP.n≤1+n n))

  g2 : ∀ n → N ≤ n → ∣ P2 n - s n * sh n ∣ < ε L
  g2 n N≤n = proj₂ w2 (suc n) (NP.≤-trans (NP.≤-trans N2≤ N≤n) (NP.n≤1+n n))

  swapc : ∀ n → ∣ c n * ch n - P1 n ∣ ≡ ∣ P1 n - c n * ch n ∣
  swapc n = abs-swap (c n * ch n) (P1 n)

  swaps : ∀ n → ∣ s n * sh n - P2 n ∣ ≡ ∣ P2 n - s n * sh n ∣
  swaps n = abs-swap (s n * sh n) (P2 n)

  inner : ∀ n → ∣ B n - C n ∣
      ≤ℚ ∣ P1 n - c n * ch n ∣ +ℚ ∣ P2 n - s n * sh n ∣
  inner n =
    ≤-trans
      (diff-diff-le (c n * ch n) (s n * sh n) (P1 n) (P2 n))
      (+-mono-≤ (≤-reflexive (swapc n)) (≤-reflexive (swaps n)))

  bound3 : ∀ n → ∣ A n - C n ∣
      ≤ℚ ∣ A n - B n ∣ +ℚ (∣ P1 n - c n * ch n ∣ +ℚ ∣ P2 n - s n * sh n ∣)
  bound3 n =
    ≤-trans (tri-diff (A n) (B n) (C n))
      (+-mono-≤ (≤-refl {∣ A n - B n ∣}) (inner n))

  subEq : ∀ n → centre ((cosDia x *ℝ cosDia (embedℚ h))
                       -ℝ (sinDia x *ℝ sinDia (embedℚ h))) (suc n) ≡ C n
  subEq n = centre-sub (cosDia x *ℝ cosDia (embedℚ h))
              (sinDia x *ℝ sinDia (embedℚ h)) (suc n)

  boundAll : ∀ n →
      ∣ A n
        - centre ((cosDia x *ℝ cosDia (embedℚ h))
                  -ℝ (sinDia x *ℝ sinDia (embedℚ h))) (suc n) ∣
      ≤ℚ ∣ A n - B n ∣ +ℚ (∣ P1 n - c n * ch n ∣ +ℚ ∣ P2 n - s n * sh n ∣)
  boundAll n =
    ≤-trans
      (≤-reflexive (cong (λ z → ∣ A n - z ∣) (subEq n)))
      (bound3 n)

  step : ∀ n → N ≤ n
      → ∣ centre (cosDia (x +ℝ embedℚ h)) (suc n)
          - centre ((cosDia x *ℝ cosDia (embedℚ h))
                    -ℝ (sinDia x *ℝ sinDia (embedℚ h))) (suc n) ∣ < ε k
  step n N≤n =
    ≤-<-trans (boundAll n)
      (sum3-below
        (∣ A n - B n ∣) (∣ P1 n - c n * ch n ∣) (∣ P2 n - s n * sh n ∣)
        k (g0 n N≤n) (g1 n N≤n) (g2 n N≤n))

------------------------------------------------------------------------
-- The difference form of the shift residual
--
-- 平移残差的差分形态

-- The increment of the shifted cosine, minus the slope term, is small: the
-- difference form reads the same residual as 615-1 once the two outer
-- centres are moved to the two decay lanes, so the estimate is the one
-- already paid there.
--
-- 平移余弦的增量减斜率项很小：差分形态把 615-1 的残差换读到两条衰减车道上，
-- 估计仍是那件已经付过的那一份。

cos-dia-shift-diff :
  (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ)
  (cb2 : (m : ℕ) → ∣ centre (x +ℝ embedℚ h) m ∣ ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ (centre (cosDia (x +ℝ embedℚ h)) (suc n)
            - centre (cosDia x) (suc n))
          - ((- (centre (sinDia x) (suc n)
                 * centre (sinDia (embedℚ h)) (suc n)))
             - centre (cosDia x) (suc n)
               * (1ℚ - centre (cosDia (embedℚ h)) (suc n))) ∣ < ε k)
cos-dia-shift-diff x xl h 0≤h h≤2 xb cb2 k = proj₁ w , step
  where
  w = cos-dia-shift-nn x xl h 0≤h h≤2 xb cb2 k

  step : ∀ n → proj₁ w ≤ n
      → ∣ (centre (cosDia (x +ℝ embedℚ h)) (suc n)
            - centre (cosDia x) (suc n))
          - ((- (centre (sinDia x) (suc n)
                 * centre (sinDia (embedℚ h)) (suc n)))
             - centre (cosDia x) (suc n)
               * (1ℚ - centre (cosDia (embedℚ h)) (suc n))) ∣ < ε k
  step n N≤n =
    ≤-<-trans
      (≤-reflexive
        (cong ∣_∣
          (shift-resid-rearrange
            (centre (cosDia (x +ℝ embedℚ h)) (suc n))
            (centre (cosDia x) (suc n))
            (centre (sinDia x) (suc n))
            (centre (sinDia (embedℚ h)) (suc n))
            (centre (cosDia (embedℚ h)) (suc n)))))
      (proj₂ w n N≤n)

------------------------------------------------------------------------
-- The residual of the shift in real notation
--
-- 平移残差的实数写法

-- A rational times the centre of an embedded increment is that rational times
-- the increment itself.
--
-- 有理数乘嵌入增量的中心，等于该有理数乘增量本身。
mul-centre-embed : ∀ (p h : ℚ) (n : ℕ)
  → p * centre (embedℚ h) (suc n) ≡ p * h
mul-centre-embed p h n = cong (λ z → p * z) (centre-embedℚ h (suc n))

-- The increment minus the slope term, at one level, is the difference form of
-- 641-4 up to the centre gap of the slope product: the two subtractions come
-- apart by `centre-sub`, the slope product is replaced by the product of its
-- two centre factors, and the negation of the sine and the embedded increment
-- are read off at the centre level.
--
-- 增量减斜率项在某一层上等于 641-4 的差分形态，只差斜率乘积的中心差：两道减法
-- 由 `centre-sub` 拆开，斜率乘积换成两个中心因子之积，正弦的取负与嵌入增量
-- 各在中心层读出。

cos-resid-real :
  (x : RealI) (h : ℚ) (j : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre ((cosDia (x +ℝ embedℚ h) -ℝ cosDia x)
                  -ℝ (negℝ (sinDia x) *ℝ embedℚ h)) (suc n)
          - ((centre (cosDia (x +ℝ embedℚ h)) (suc n)
              - centre (cosDia x) (suc n))
             - (centre (negℝ (sinDia x)) (suc n) * h)) ∣ < ε j)
cos-resid-real x h j = N , step
  where
  Mg : ℚ
  Mg = bound (negℝ (sinDia x))

  0≤Mg : 0ℚ ≤ℚ Mg
  0≤Mg = 0≤bound (negℝ (sinDia x))

  magg : ∀ m → ∣ centre (negℝ (sinDia x)) m ∣ ≤ℚ Mg
  magg m = centre-abs≤bound (negℝ (sinDia x)) m

  Mh : ℚ
  Mh = bound (embedℚ h)

  0≤Mh : 0ℚ ≤ℚ Mh
  0≤Mh = 0≤bound (embedℚ h)

  magh : ∀ m → ∣ centre (embedℚ h) m ∣ ≤ℚ Mh
  magh m = centre-abs≤bound (embedℚ h) m

  w = centre-product-gap-mag (negℝ (sinDia x)) (embedℚ h)
        Mg Mh 0≤Mg 0≤Mh magg magh j

  N : ℕ
  N = proj₁ w

  A c s P G T R Y : ℕ → ℚ
  A n = centre (cosDia (x +ℝ embedℚ h)) (suc n)
  c n = centre (cosDia x) (suc n)
  s n = centre (negℝ (sinDia x)) (suc n)
  P n = centre (negℝ (sinDia x) *ℝ embedℚ h) (suc n)
  G n = s n * centre (embedℚ h) (suc n)
  T n = s n * h
  R n = (A n - c n) - P n
  Y n = (A n - c n) - T n

  GT : ∀ n → G n ≡ T n
  GT n = mul-centre-embed (s n) h n

  gapP : ∀ n → N ≤ n → ∣ P n - T n ∣ < ε j
  gapP n N≤n =
    ≤-<-trans
      (≤-reflexive (sym (cong (λ z → ∣ P n - z ∣) (GT n))))
      (proj₂ w (suc n) (NP.≤-trans N≤n (NP.n≤1+n n)))

  subEq1 : ∀ n → centre ((cosDia (x +ℝ embedℚ h) -ℝ cosDia x)
                         -ℝ (negℝ (sinDia x) *ℝ embedℚ h)) (suc n) ≡ R n
  subEq1 n =
    trans
      (centre-sub (cosDia (x +ℝ embedℚ h) -ℝ cosDia x)
        (negℝ (sinDia x) *ℝ embedℚ h) (suc n))
      (cong (λ z → z - P n)
        (centre-sub (cosDia (x +ℝ embedℚ h)) (cosDia x) (suc n)))

  kot : ∀ n → ∣ R n - Y n ∣ ≡ ∣ P n - T n ∣
  kot n =
    trans
      (cong ∣_∣ (sub-cancel-left (A n - c n) (P n) (T n)))
      (abs-swap (T n) (P n))

  step : ∀ n → N ≤ n
      → ∣ centre ((cosDia (x +ℝ embedℚ h) -ℝ cosDia x)
                  -ℝ (negℝ (sinDia x) *ℝ embedℚ h)) (suc n)
          - ((A n - c n) - (s n * h)) ∣ < ε j
  step n N≤n =
    ≤-<-trans
      (≤-reflexive (trans (cong (λ z → ∣ z - Y n ∣) (subEq1 n)) (kot n)))
      (gapP n N≤n)

------------------------------------------------------------------------
-- The residual split: 615-1's bracket plus the two analysis lanes
--
-- 残差分裂：615-1 的括号加上两条分析车道

-- The residual at the centre level is bounded by 641-4's tolerance plus the
-- two lanes: the tolerance is paid twice (once for the residual itself, once
-- for the bracket), and the lanes carry |centre (cosDia x)| and
-- |centre (sinDia x)| as coefficients.
--
-- 中心层的残差被 641-4 的容差加上两条车道界住：容差付两次（残差本身一次、
-- 括号一次），车道的系数是 ∣centre (cosDia x)∣ 与 ∣centre (sinDia x)∣。

cos-resid-split :
  (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ)
  (cb2 : (m : ℕ) → ∣ centre (x +ℝ embedℚ h) m ∣ ≤ℚ 2ℚ) (j : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre ((cosDia (x +ℝ embedℚ h) -ℝ cosDia x)
                  -ℝ (negℝ (sinDia x) *ℝ embedℚ h)) (suc n) ∣
        ≤ℚ ε j +ℚ (ε j +ℚ (∣ centre (cosDia x) (suc n) ∣
                            * ∣ 1ℚ - centre (cosDia (embedℚ h)) (suc n) ∣
                          +ℚ ∣ centre (sinDia x) (suc n) ∣
                            * ∣ h - centre (sinDia (embedℚ h)) (suc n) ∣)))
cos-resid-split x xl h 0≤h h≤2 xb cb2 j = N , step
  where
  w1 = cos-resid-real x h j

  w2 = cos-dia-shift-diff x xl h 0≤h h≤2 xb cb2 j

  N : ℕ
  N = proj₁ w1 + proj₁ w2

  e : ℚ
  e = ε j

  A c S sh ch : ℕ → ℚ
  A n = centre (cosDia (x +ℝ embedℚ h)) (suc n)
  c n = centre (cosDia x) (suc n)
  S n = centre (sinDia x) (suc n)
  sh n = centre (sinDia (embedℚ h)) (suc n)
  ch n = centre (cosDia (embedℚ h)) (suc n)

  Rr : ℕ → ℚ
  Rr n = centre ((cosDia (x +ℝ embedℚ h) -ℝ cosDia x)
                 -ℝ (negℝ (sinDia x) *ℝ embedℚ h)) (suc n)

  Et B X Y : ℕ → ℚ
  Et n = (A n - c n) +ℚ S n * h
  B n = (A n - c n) - ((- (S n * sh n)) - c n * (1ℚ - ch n))
  X n = ∣ c n ∣ * ∣ 1ℚ - ch n ∣
  Y n = ∣ S n ∣ * ∣ h - sh n ∣

  Et0≡Et : ∀ n
    → (A n - c n) - (centre (negℝ (sinDia x)) (suc n) * h) ≡ Et n
  Et0≡Et n =
    trans
      (cong (λ z → (A n - c n) +ℚ (- (z * h)))
        (centre-neg (sinDia x) (suc n)))
      (cong (λ z → (A n - c n) +ℚ z) (neg-mul-absorb (S n) h))

  bOne : ∀ n → N ≤ n → ∣ Rr n - Et n ∣ < ε j
  bOne n N≤n =
    ≤-<-trans
      (≤-reflexive (sym (cong (λ z → ∣ Rr n - z ∣) (Et0≡Et n))))
      (proj₂ w1 n
        (NP.≤-trans (NP.m≤m+n (proj₁ w1) (proj₁ w2)) N≤n))

  bTwo : ∀ n → N ≤ n → ∣ B n ∣ < ε j
  bTwo n N≤n =
    proj₂ w2 n (NP.≤-trans (NP.m≤n+m (proj₁ w2) (proj₁ w1)) N≤n)

  uOne : ∀ n
    → ∣ Et n ∣
      ≤ℚ ∣ (B n - c n * (1ℚ - ch n)) +ℚ S n * (h - sh n) ∣
  uOne n =
    ≤-reflexive
      (cong ∣_∣ (shift-resid-split (A n) (c n) (S n) h (ch n) (sh n)))

  uTwo : ∀ n
    → ∣ (B n - c n * (1ℚ - ch n)) +ℚ S n * (h - sh n) ∣
      ≤ℚ ∣ B n - c n * (1ℚ - ch n) ∣ +ℚ ∣ S n * (h - sh n) ∣
  uTwo n =
    ∣p+q∣≤∣p∣+∣q∣ (B n - c n * (1ℚ - ch n)) (S n * (h - sh n))

  uTwoB : ∀ n
    → ∣ B n - c n * (1ℚ - ch n) ∣ ≤ℚ ∣ B n ∣ +ℚ X n
  uTwoB n =
    ≤-trans (∣p-q∣≤∣p∣+∣q∣ (B n) (c n * (1ℚ - ch n)))
      (+-mono-≤ {x = ∣ B n ∣} {y = ∣ B n ∣} (≤-refl)
        (≤-reflexive (∣p*q∣≡∣p∣*∣q∣ (c n) (1ℚ - ch n))))

  uThree : ∀ n
    → ∣ B n - c n * (1ℚ - ch n) ∣ +ℚ ∣ S n * (h - sh n) ∣
      ≤ℚ (∣ B n ∣ +ℚ X n) +ℚ Y n
  uThree n =
    +-mono-≤ {x = ∣ B n - c n * (1ℚ - ch n) ∣} {y = ∣ B n ∣ +ℚ X n} (uTwoB n)
      (≤-reflexive (∣p*q∣≡∣p∣*∣q∣ (S n) (h - sh n)))

  uFour : ∀ n → (∣ B n ∣ +ℚ X n) +ℚ Y n ≤ℚ ∣ B n ∣ +ℚ (X n +ℚ Y n)
  uFour n = ≤-reflexive (+-assoc (∣ B n ∣) (X n) (Y n))

  EtBound : ∀ n → ∣ Et n ∣ ≤ℚ ∣ B n ∣ +ℚ (X n +ℚ Y n)
  EtBound n =
    begin≤ ∣ Et n ∣
      ≤⟨ uOne n ⟩
    ∣ (B n - c n * (1ℚ - ch n)) +ℚ S n * (h - sh n) ∣
      ≤⟨ uTwo n ⟩
    ∣ B n - c n * (1ℚ - ch n) ∣ +ℚ ∣ S n * (h - sh n) ∣
      ≤⟨ uThree n ⟩
    (∣ B n ∣ +ℚ X n) +ℚ Y n
      ≤⟨ uFour n ⟩
    ∣ B n ∣ +ℚ (X n +ℚ Y n)
    ≤∎

  vOne : ∀ n → ∣ Rr n ∣ ≤ℚ ∣ Rr n - Et n ∣ +ℚ ∣ Et n ∣
  vOne n =
    ≤-trans
      (≤-reflexive (cong ∣_∣ (sym (sub-shift-cancel (Rr n) (Et n)))))
      (∣p+q∣≤∣p∣+∣q∣ (Rr n - Et n) (Et n))

  vTwo : ∀ n → N ≤ n
    → ∣ Rr n - Et n ∣ +ℚ ∣ Et n ∣ ≤ℚ e +ℚ ∣ Et n ∣
  vTwo n N≤n =
    +-mono-≤ {x = ∣ Rr n - Et n ∣} {y = e} (<⇒≤ (bOne n N≤n)) (≤-refl)

  vThree : ∀ n → e +ℚ ∣ Et n ∣ ≤ℚ e +ℚ (∣ B n ∣ +ℚ (X n +ℚ Y n))
  vThree n = +-mono-≤ {x = e} {y = e} (≤-refl) (EtBound n)

  vFour : ∀ n → N ≤ n
    → e +ℚ (∣ B n ∣ +ℚ (X n +ℚ Y n))
      ≤ℚ e +ℚ (e +ℚ (X n +ℚ Y n))
  vFour n N≤n =
    +-mono-≤ {x = e} {y = e}
      (≤-refl)
      (+-mono-≤ {x = ∣ B n ∣} {y = e} (<⇒≤ (bTwo n N≤n)) (≤-refl))

  step : ∀ n → N ≤ n
      → ∣ Rr n ∣ ≤ℚ e +ℚ (e +ℚ (X n +ℚ Y n))
  step n N≤n =
    begin≤ ∣ Rr n ∣
      ≤⟨ vOne n ⟩
    ∣ Rr n - Et n ∣ +ℚ ∣ Et n ∣
      ≤⟨ vTwo n N≤n ⟩
    e +ℚ ∣ Et n ∣
      ≤⟨ vThree n ⟩
    e +ℚ (∣ B n ∣ +ℚ (X n +ℚ Y n))
      ≤⟨ vFour n N≤n ⟩
    e +ℚ (e +ℚ (X n +ℚ Y n))
    ≤∎
