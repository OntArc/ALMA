------------------------------------------------------------------------
-- Prefix products, centre products and their magnitude constants
--
-- 前缀乘积、中心乘积与它们的量级常数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaProduct where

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

open import Base.RationalRing using (0≤1)
open import Real using (embed; 2ℚ; embed-mono-≤; ε; 0<ε; module CauchySeq)
open import Real.Archimedean using (ε-scale; rat-shrink; ε-≤-1)
open import Real.CauchyToInterval using (M)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (_+ℝ_)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.Bounded using (m≤m+nℚ)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; abs-swap; tri-diff)
open import Real.Interval.LimitLaws using (ε-mono)
open import Real.Interval.Mul.Limit using (eps-add-below; sum3-below)
open import Real.Interval.Rational using (mag)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≈⟨_⟩_; _≤⟨_⟩_; _≤⟨_⟩≤⟨_⟩<[_]; _≤∎)
open import Real.Interval.Trig.CosAdd using (sub-sub-comm)
open import Real.Interval.Trig.CosAddGap using (diff-diff-le)
open import Real.Interval.Trig.CosDiaClose using (cosqW-eq-centre; dia-lb)
open import Real.Interval.Trig.CosDiag using (cosDia; cosDiaSeq)
open import Real.Interval.Trig.CosWideAddWide using (addGap)
open import Real.Interval.Trig.DiaConst
open import Real.Interval.Trig.DiaEven
open import Real.Interval.Trig.DiaGapMod
open import Real.Interval.Trig.DiaPoint using
  (0≤centre-of-l; cosDia-gap-shift-c; shift-abs-of-l)
open import Real.Interval.Trig.DiaShift using (four-fold)
open import Real.Interval.Trig.DiaTail
open import Real.Interval.Trig.GapMod using
  (0≤shiftSample; centre≤two; shiftSample; shiftSample≤two-c)
open import Real.Interval.Trig.Limit using (ε-level)
open import Real.Interval.Trig.Order using (cosW-mod; cosqW)
open import Real.Interval.Trig.RepBound using (abs-centre≤two-mag)
open import Real.Interval.Trig.SinDiaClose using
  (sinDia-gap-centre; sinDia-lb; sinqW-centre-gap; sinqWAt; sinqWAt-centre)
open import Real.Interval.Trig.SinDiaReal using (sinDia; sinDiaSeq)
open import Real.Interval.Trig.SinGap using (sinDiaSumConst; 0≤sinDiaSumConst)
open import Real.Interval.Trig.SinWide using (sinOdd; sinOdd≡sinAbs; sinqW)
open import Real.Interval.Trig.Term using (cosAbs; sinAbs)
open import Real.IntervalEquiv using (bound-w; centre; l; realI→cauchy)

------------------------------------------------------------------------
-- The two magnitude constants
--
-- 两个量级常数

0≤mag8 : 0ℚ ≤ℚ mag8
0≤mag8 = ≤-trans 0≤twice-two (m≤m+nℚ (2ℚ * 2ℚ) (2ℚ * 2ℚ) 0≤twice-two)

0≤mag9 : 0ℚ ≤ℚ mag9
0≤mag9 = ≤-trans 0≤mag8 (m≤m+nℚ mag8 1ℚ 0≤1)

------------------------------------------------------------------------
-- The prefix product against the centre product
--
-- 前缀乘积对中心乘积

-- The product of the two window prefixes sits within a constant multiple
-- of the tolerance of the product of the two centres: each factor family
-- is within one tolerance of its centre, so each product is within the two
-- magnitudes times the tolerance, and the two products fold additively.
-- The modulus is the frozen level of the cosine alone, hence depends on
-- the tolerance only.
--
-- 两个窗口前缀的乘积落在两个中心乘积的常数倍容差之内：每个因子族都在一个容差
-- 内贴着各自中心，故每个乘积在「两个量级乘容差」之内，两个乘积再按加法相加。
-- 模数只取余弦的冻结层，因而只依赖容差。
shift-prod-prefix-gap :
  (p h : ℚ) (0≤p : 0ℚ ≤ℚ p) (p≤2 : p ≤ℚ 2ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ) (L : ℕ)
  → ε L ≤ℚ 1ℚ
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ (altSum (cosAbs p) (suc (suc n)) * altSum (cosAbs h) (suc (suc n))
           - altSum (sinAbs p) (suc n) * altSum (sinAbs h) (suc n))
         - (centre (cosqW p 0≤p p≤2) n * centre (cosqW h 0≤h h≤2) n
            - centre (sinqW p 0≤p p≤2) n * centre (sinqW h 0≤h h≤2) n) ∣
        ≤ℚ (mag9 * ε L +ℚ mag8 * ε L) +ℚ (mag9 * ε L +ℚ mag8 * ε L))
shift-prod-prefix-gap p h 0≤p p≤2 0≤h h≤2 L εL≤1 = N , step
  where
  N : ℕ
  N = cosW-mod L

  gapC : ∀ n → N ≤ n
       → ∣ centre (cosqW p 0≤p p≤2) n - altSum (cosAbs p) (suc (suc n)) ∣ < ε L
  gapC n N≤n = proj₂ (cosqW-centre-frozen p 0≤p p≤2 L) n N≤n

  gapH : ∀ n → N ≤ n
       → ∣ centre (cosqW h 0≤h h≤2) n - altSum (cosAbs h) (suc (suc n)) ∣ < ε L
  gapH n N≤n = proj₂ (cosqW-centre-frozen h 0≤h h≤2 L) n N≤n

  sinEq : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (m : ℕ)
        → altSum (sinOdd q) (suc m) ≡ altSum (sinAbs q) (suc m)
  sinEq q 0≤q q≤2 m =
    altSum-cong (sinOdd q) (sinAbs q) (sinOdd≡sinAbs q) (suc m)

  gapS : ∀ n → N ≤ n
       → ∣ centre (sinqW p 0≤p p≤2) n - altSum (sinAbs p) (suc n) ∣ < ε L
  gapS n N≤n =
    <-respˡ-≡ (cong (λ z → ∣ centre (sinqW p 0≤p p≤2) n - z ∣)
                 (sinEq p 0≤p p≤2 n))
      (proj₂ (sinqW-centre-frozen p 0≤p p≤2 L) n N≤n)

  gapS' : ∀ n → N ≤ n
        → ∣ centre (sinqW h 0≤h h≤2) n - altSum (sinAbs h) (suc n) ∣ < ε L
  gapS' n N≤n =
    <-respˡ-≡ (cong (λ z → ∣ centre (sinqW h 0≤h h≤2) n - z ∣)
                 (sinEq h 0≤h h≤2 n))
      (proj₂ (sinqW-centre-frozen h 0≤h h≤2 L) n N≤n)

  pfxC : ∀ n → N ≤ n → ∣ altSum (cosAbs p) (suc (suc n)) ∣ ≤ℚ mag9
  pfxC n N≤n =
    cosqW-prefix-abs≤ p 0≤p p≤2 L n εL≤1
      (≤-<-trans
        (≤-reflexive (abs-swap (altSum (cosAbs p) (suc (suc n)))
                       (centre (cosqW p 0≤p p≤2) n)))
        (gapC n N≤n))

  pfxS : ∀ n → N ≤ n → ∣ altSum (sinAbs p) (suc n) ∣ ≤ℚ mag9
  pfxS n N≤n =
    sinqW-prefix-abs≤ p 0≤p p≤2 L n εL≤1
      (≤-<-trans
        (≤-reflexive (abs-swap (altSum (sinAbs p) (suc n))
                       (centre (sinqW p 0≤p p≤2) n)))
        (gapS n N≤n))

  step : ∀ n → N ≤ n
       → ∣ (altSum (cosAbs p) (suc (suc n)) * altSum (cosAbs h) (suc (suc n))
            - altSum (sinAbs p) (suc n) * altSum (sinAbs h) (suc n))
          - (centre (cosqW p 0≤p p≤2) n * centre (cosqW h 0≤h h≤2) n
             - centre (sinqW p 0≤p p≤2) n * centre (sinqW h 0≤h h≤2) n) ∣
         ≤ℚ (mag9 * ε L +ℚ mag8 * ε L) +ℚ (mag9 * ε L +ℚ mag8 * ε L)
  step n N≤n =
    begin≤ ∣ (altSum (cosAbs p) (suc (suc n)) * altSum (cosAbs h) (suc (suc n))
              - altSum (sinAbs p) (suc n) * altSum (sinAbs h) (suc n))
             - (centre (cosqW p 0≤p p≤2) n * centre (cosqW h 0≤h h≤2) n
                - centre (sinqW p 0≤p p≤2) n * centre (sinqW h 0≤h h≤2) n) ∣
      ≤⟨ diff-diff-le
           (altSum (cosAbs p) (suc (suc n)) * altSum (cosAbs h) (suc (suc n)))
           (altSum (sinAbs p) (suc n) * altSum (sinAbs h) (suc n))
           (centre (cosqW p 0≤p p≤2) n * centre (cosqW h 0≤h h≤2) n)
           (centre (sinqW p 0≤p p≤2) n * centre (sinqW h 0≤h h≤2) n) ⟩
      ∣ altSum (cosAbs p) (suc (suc n)) * altSum (cosAbs h) (suc (suc n))
          - centre (cosqW p 0≤p p≤2) n * centre (cosqW h 0≤h h≤2) n ∣
        +ℚ ∣ altSum (sinAbs p) (suc n) * altSum (sinAbs h) (suc n)
             - centre (sinqW p 0≤p p≤2) n * centre (sinqW h 0≤h h≤2) n ∣
      ≤⟨ +-mono-≤
           (≤-trans
             (≤-reflexive (abs-swap
               (altSum (cosAbs p) (suc (suc n)) * altSum (cosAbs h) (suc (suc n)))
               (centre (cosqW p 0≤p p≤2) n * centre (cosqW h 0≤h h≤2) n)))
             (prod-diff-const (centre (cosqW p 0≤p p≤2) n)
               (altSum (cosAbs p) (suc (suc n)))
               (centre (cosqW h 0≤h h≤2) n) (altSum (cosAbs h) (suc (suc n)))
               mag8 mag9 (ε L) 0≤mag8 0≤mag9
               (cosqW-centre-abs-bounded h 0≤h h≤2 n) (pfxC n N≤n)
               (<⇒≤ (gapC n N≤n)) (<⇒≤ (gapH n N≤n))))
           (≤-trans
             (≤-reflexive (abs-swap
               (altSum (sinAbs p) (suc n) * altSum (sinAbs h) (suc n))
               (centre (sinqW p 0≤p p≤2) n * centre (sinqW h 0≤h h≤2) n)))
             (prod-diff-const (centre (sinqW p 0≤p p≤2) n)
               (altSum (sinAbs p) (suc n))
               (centre (sinqW h 0≤h h≤2) n) (altSum (sinAbs h) (suc n))
               mag8 mag9 (ε L) 0≤mag8 0≤mag9
               (sinqW-centre-abs-bounded h 0≤h h≤2 n) (pfxS n N≤n)
               (<⇒≤ (gapS n N≤n)) (<⇒≤ (gapS' n N≤n)))) ⟩
      (mag9 * ε L +ℚ mag8 * ε L) +ℚ (mag9 * ε L +ℚ mag8 * ε L)
      ≤∎

------------------------------------------------------------------------
-- A tolerance-only modulus for the shifted product
--
-- 移位乘积的容差模数

-- The shifted product of the wide carriers agrees with the wide cosine of
-- the sum past a modulus that reads the tolerance alone: the target centre
-- is frozen onto the cosine prefix of the sum, the prefix product pays the
-- shifted gap at the explicit index of the half-wide window, and the
-- prefix product against the centre product pays the two window
-- magnitudes. The three pieces are folded by the three-piece budget at
-- `ε-level k`, whose own level carries the four magnitude terms of the
-- product gap.
--
-- 宽域载元的移位乘积自一个只读容差的模数起与和处的宽域余弦一致：目标中心先
-- 冻结到和的余弦前缀上，前缀乘积在半宽窗口的显式下标处付移位间隙，前缀乘积对
-- 中心乘积再付两个窗口量级。三份小量由 `ε-level k` 处的三份预算折层，而该层
-- 自身的层数容纳乘积间隙的四份量级项。
cosqW-shift-prod-mod :
  (p h : ℚ) (0≤p : 0ℚ ≤ℚ p) (p≤2 : p ≤ℚ 2ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (0≤ph : 0ℚ ≤ℚ p +ℚ h) (ph≤2 : p +ℚ h ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosqW (p +ℚ h) 0≤ph ph≤2) (suc n)
          - (centre (cosqW p 0≤p p≤2) (suc n) * centre (cosqW h 0≤h h≤2) (suc n)
             - centre (sinqW p 0≤p p≤2) (suc n) * centre (sinqW h 0≤h h≤2) (suc n)) ∣
        < ε k)
cosqW-shift-prod-mod p h 0≤p p≤2 0≤h h≤2 0≤ph ph≤2 k = N , step
  where
  K0 : ℕ
  K0 = ε-level k

  K2 : ℕ
  K2 = ε-level K0

  j9 : ℕ
  j9 = proj₁ (rat-shrink mag9 0≤mag9 (ε K2) (0<ε K2))

  j8 : ℕ
  j8 = proj₁ (rat-shrink mag8 0≤mag8 (ε K2) (0<ε K2))

  L : ℕ
  L = j9 ⊔ j8

  εL≤εj9 : ε L ≤ℚ ε j9
  εL≤εj9 = ε-mono (NP.m≤m⊔n j9 j8)

  εL≤εj8 : ε L ≤ℚ ε j8
  εL≤εj8 = ε-mono (NP.m≤n⊔m j9 j8)

  εL9 : ε L * mag9 < ε K2
  εL9 = ≤-<-trans
    (*-mono-≤-nonNeg {a = ε L} {a' = ε j9} {b = mag9} {b' = mag9}
      (<⇒≤ (0<ε L)) εL≤εj9 0≤mag9 ≤-refl)
    (proj₂ (rat-shrink mag9 0≤mag9 (ε K2) (0<ε K2)))

  εL8 : ε L * mag8 < ε K2
  εL8 = ≤-<-trans
    (*-mono-≤-nonNeg {a = ε L} {a' = ε j8} {b = mag8} {b' = mag8}
      (<⇒≤ (0<ε L)) εL≤εj8 0≤mag8 ≤-refl)
    (proj₂ (rat-shrink mag8 0≤mag8 (ε K2) (0<ε K2)))

  mag9εL : mag9 * ε L < ε K2
  mag9εL = <-respˡ-≡ (sym (*-comm mag9 (ε L))) εL9

  mag8εL : mag8 * ε L < ε K2
  mag8εL = <-respˡ-≡ (sym (*-comm mag8 (ε L))) εL8

  pair< : mag9 * ε L +ℚ mag8 * ε L < ε (suc (2 *ℕ K0))
  pair< = eps-add-below (mag9 * ε L) (mag8 * ε L) (suc (2 *ℕ K0)) mag9εL mag8εL

  magSum< : (mag9 * ε L +ℚ mag8 * ε L) +ℚ (mag9 * ε L +ℚ mag8 * ε L) < ε K0
  magSum< =
    eps-add-below (mag9 * ε L +ℚ mag8 * ε L) (mag9 * ε L +ℚ mag8 * ε L)
      K0 pair< pair<

  R : ℕ
  R = addGap-mod K0 ⊔ cosW-mod L

  Mg : ℕ
  Mg = cosW-mod K0 ⊔ R

  N : ℕ
  N = suc Mg

  Mgt : ∀ n → N ≤ n → Mg ≤ n
  Mgt n N≤n = NP.≤-trans (NP.n≤1+n Mg) N≤n

  cwM : ∀ n → N ≤ n → cosW-mod K0 ≤ n
  cwM n N≤n = NP.≤-trans (NP.m≤m⊔n (cosW-mod K0) R) (Mgt n N≤n)

  agM : ∀ n → N ≤ n → addGap-mod K0 ≤ n
  agM n N≤n =
    NP.≤-trans (NP.m≤m⊔n (addGap-mod K0) (cosW-mod L))
      (NP.≤-trans (NP.m≤n⊔m (cosW-mod K0) R) (Mgt n N≤n))

  cwLM : ∀ n → N ≤ n → cosW-mod L ≤ n
  cwLM n N≤n =
    NP.≤-trans (NP.m≤n⊔m (addGap-mod K0) (cosW-mod L))
      (NP.≤-trans (NP.m≤n⊔m (cosW-mod K0) R) (Mgt n N≤n))

  T : ℕ → ℚ
  T n = centre (cosqW (p +ℚ h) 0≤ph ph≤2) (suc n)

  Fz : ℕ → ℚ
  Fz n = altSum (cosAbs (p +ℚ h)) (suc (suc (suc n)))

  Cp : ℕ → ℚ
  Cp n = altSum (cosAbs p) (suc (suc (suc n)))

  Ch : ℕ → ℚ
  Ch n = altSum (cosAbs h) (suc (suc (suc n)))

  Sp : ℕ → ℚ
  Sp n = altSum (sinAbs p) (suc (suc n))

  Sh : ℕ → ℚ
  Sh n = altSum (sinAbs h) (suc (suc n))

  Pf : ℕ → ℚ
  Pf n = Cp n * Ch n - Sp n * Sh n

  Ct : ℕ → ℚ
  Ct n = centre (cosqW p 0≤p p≤2) (suc n) * centre (cosqW h 0≤h h≤2) (suc n)
         - centre (sinqW p 0≤p p≤2) (suc n) * centre (sinqW h 0≤h h≤2) (suc n)

  pfEq : ∀ n → Pf n - Fz n ≡ addGap p h (suc n)
  pfEq n = sub-sub-comm (Cp n * Ch n) (Sp n * Sh n) (Fz n)

  freeze : ∀ n → N ≤ n → ∣ T n - Fz n ∣ < ε K0
  freeze n N≤n =
    proj₂ (cosqW-centre-frozen (p +ℚ h) 0≤ph ph≤2 K0) (suc n)
      (NP.≤-trans (cwM n N≤n) (NP.n≤1+n n))

  shiftGap : ∀ n → N ≤ n → ∣ Fz n - Pf n ∣ < ε K0
  shiftGap n N≤n =
    ≤-<-trans
      (≤-reflexive (trans (abs-swap (Fz n) (Pf n)) (cong ∣_∣ (pfEq n))))
      (addGap-below-wide p h 0≤p p≤2 0≤h h≤2 0≤ph ph≤2 K0 n (agM n N≤n))

  prodGap : ∀ n → N ≤ n → ∣ Pf n - Ct n ∣ < ε K0
  prodGap n N≤n =
    ≤-<-trans
      (proj₂ (shift-prod-prefix-gap p h 0≤p p≤2 0≤h h≤2 L (ε-≤-1 L)) (suc n)
        (NP.≤-trans (cwLM n N≤n) (NP.n≤1+n n)))
      magSum<

  step : ∀ n → N ≤ n → ∣ T n - Ct n ∣ < ε k
  step n N≤n =
    begin< ∣ T n - Ct n ∣
      ≤⟨ tri-diff (T n) (Fz n) (Ct n) ⟩≤⟨
        +-mono-≤ {x = ∣ T n - Fz n ∣} {y = ∣ T n - Fz n ∣}
          {u = ∣ Fz n - Ct n ∣} {v = ∣ Fz n - Pf n ∣ +ℚ ∣ Pf n - Ct n ∣}
          (≤-refl {x = ∣ T n - Fz n ∣}) (tri-diff (Fz n) (Pf n) (Ct n)) ⟩<[
        sum3-below (∣ T n - Fz n ∣) (∣ Fz n - Pf n ∣) (∣ Pf n - Ct n ∣) k
          (freeze n N≤n) (shiftGap n N≤n) (prodGap n N≤n) ]

------------------------------------------------------------------------
-- The shifted centre reduced to the four wide centres
--
-- 平移中心归到四个宽域中心

-- The centre of the diagonal cosine at the shifted carrier lands, past a
-- computable level, on the four wide centres read at the frozen sample of
-- the unshifted carrier and at the shift itself: the frozen gap moves the
-- carrier onto the plain shifted sample, the window identity of the
-- tolerance-only modulus replaces that sample by the product of the two
-- cosine centres minus the two sine centres, and the two steps fold by the
-- halves of the tolerance. The two carrier bounds of the sine side are the
-- one piece this statement leaves to the next row.
--
-- 平移载元的对角余弦中心自某个可算层数之后落在四个宽域中心上：冻结间隙先把
-- 载元搬到普通平移样本，只读容差的窗口恒等式再把该样本换成正弦两中心之积减
-- 余弦两中心之积，两步由容差的两半折层。正弦侧的两条载元桥是本条留给下一行的
-- 唯一一段。
cosDia-shift-centre-prod :
  (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ)
  (cb2 : (m : ℕ) → ∣ centre (x +ℝ embedℚ h) m ∣ ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosDia (x +ℝ embedℚ h)) (suc n)
          - (centre (cosqW (centre x (M (cosDiaSeq (x +ℝ embedℚ h)) (suc n)))
                  (0≤centre-of-l x xl (M (cosDiaSeq (x +ℝ embedℚ h)) (suc n)))
                  (centre≤two x xl xb (M (cosDiaSeq (x +ℝ embedℚ h)) (suc n)))) (suc n)
             * centre (cosqW h 0≤h h≤2) (suc n)
             - centre (sinqW (centre x (M (cosDiaSeq (x +ℝ embedℚ h)) (suc n)))
                 (0≤centre-of-l x xl (M (cosDiaSeq (x +ℝ embedℚ h)) (suc n)))
                 (centre≤two x xl xb (M (cosDiaSeq (x +ℝ embedℚ h)) (suc n)))) (suc n)
               * centre (sinqW h 0≤h h≤2) (suc n)) ∣
        < ε k)
cosDia-shift-centre-prod x xl h 0≤h h≤2 xb cb2 k = N , step
  where
  Mr : ℕ
  Mr = suc (2 *ℕ k)

  Lr : ℕ
  Lr = suc (2 *ℕ Mr)

  nc : ℕ → ℕ
  nc n = M (cosDiaSeq (x +ℝ embedℚ h)) n

  c : ℕ → ℚ
  c n = centre x (nc n)

  0≤c : ∀ n → 0ℚ ≤ℚ c n
  0≤c n = 0≤centre-of-l x xl (nc n)

  c≤2 : ∀ n → c n ≤ℚ 2ℚ
  c≤2 n = centre≤two x xl xb (nc n)

  smp : ℕ → ℚ
  smp n = shiftSample x h n

  0≤smp : ∀ n → 0ℚ ≤ℚ smp n
  0≤smp n = 0≤shiftSample x xl h 0≤h n

  smp≤2 : ∀ n → smp n ≤ℚ 2ℚ
  smp≤2 n = shiftSample≤two-c x xl h 0≤h cb2 n

  Nd : ℕ
  Nd = proj₁ (cosDia-gap-shift-c x h cb2 Lr)

  Ne : ℕ
  Ne = proj₁ (cosqW-eq-centre (∣ centre (x +ℝ embedℚ h) (nc 0) ∣) (smp 0)
         (0≤∣p∣ (centre (x +ℝ embedℚ h) (nc 0))) (cb2 (nc 0))
         (0≤smp 0) (smp≤2 0) (shift-abs-of-l x h xl 0≤h (nc 0)) Lr)

  Np : ℕ
  Np = proj₁ (cosqW-shift-prod-mod (c 0) h (0≤c 0) (c≤2 0) 0≤h h≤2
         (0≤smp 0) (smp≤2 0) Mr)

  Mg₂ : ℕ
  Mg₂ = Ne ⊔ Np

  Mg : ℕ
  Mg = Nd ⊔ Mg₂

  N : ℕ
  N = suc Mg

  Mgt : ∀ n → N ≤ n → Mg ≤ n
  Mgt n N≤n = NP.≤-trans (NP.n≤1+n Mg) N≤n

  NdM : ∀ n → N ≤ n → Nd ≤ n
  NdM n N≤n = NP.≤-trans (NP.m≤m⊔n Nd Mg₂) (Mgt n N≤n)

  NMM : ∀ n → N ≤ n → Ne ⊔ Np ≤ n
  NMM n N≤n = NP.≤-trans (NP.m≤n⊔m Nd Mg₂) (Mgt n N≤n)

  NeM : ∀ n → N ≤ n → Ne ≤ n
  NeM n N≤n = NP.≤-trans (NP.m≤m⊔n Ne Np) (NMM n N≤n)

  NpM : ∀ n → N ≤ n → Np ≤ n
  NpM n N≤n = NP.≤-trans (NP.m≤n⊔m Ne Np) (NMM n N≤n)

  Nd≤ : ∀ n → N ≤ n → Nd ≤ suc n
  Nd≤ n N≤n = NP.≤-trans (NdM n N≤n) (NP.n≤1+n n)

  Ne≤ : ∀ n → N ≤ n → Ne ≤ suc n
  Ne≤ n N≤n = NP.≤-trans (NeM n N≤n) (NP.n≤1+n n)

  A : ℕ → ℚ
  A n = centre (cosDia (x +ℝ embedℚ h)) (suc n)

  Bc : ℕ → ℚ
  Bc n = centre (cosqW ∣ centre (x +ℝ embedℚ h) (nc (suc n)) ∣ (0≤∣p∣ (centre (x +ℝ embedℚ h) (nc (suc n))))
           (cb2 (nc (suc n)))) (suc n)

  Bw : ℕ → ℚ
  Bw n = centre (cosqW (smp (suc n)) (0≤smp (suc n)) (smp≤2 (suc n))) (suc n)

  Pw : ℕ → ℚ
  Pw n = centre (cosqW (c (suc n)) (0≤c (suc n)) (c≤2 (suc n))) (suc n)
           * centre (cosqW h 0≤h h≤2) (suc n)
         - centre (sinqW (c (suc n)) (0≤c (suc n)) (c≤2 (suc n))) (suc n)
           * centre (sinqW h 0≤h h≤2) (suc n)

  l1 : ∀ n → N ≤ n → ∣ A n - Bc n ∣ < ε Lr
  l1 n N≤n = proj₂ (cosDia-gap-shift-c x h cb2 Lr) (suc n) (Nd≤ n N≤n)

  l2 : ∀ n → N ≤ n → ∣ Bc n - Bw n ∣ < ε Lr
  l2 n N≤n =
    proj₂ (cosqW-eq-centre (∣ centre (x +ℝ embedℚ h) (nc (suc n)) ∣) (smp (suc n))
      (0≤∣p∣ (centre (x +ℝ embedℚ h) (nc (suc n)))) (cb2 (nc (suc n)))
      (0≤smp (suc n)) (smp≤2 (suc n))
      (shift-abs-of-l x h xl 0≤h (nc (suc n))) Lr) (suc n) (Ne≤ n N≤n)

  l3 : ∀ n → N ≤ n → ∣ Bw n - Pw n ∣ < ε Mr
  l3 n N≤n =
    proj₂ (cosqW-shift-prod-mod (c (suc n)) h (0≤c (suc n)) (c≤2 (suc n))
      0≤h h≤2 (0≤smp (suc n)) (smp≤2 (suc n)) Mr) n (NpM n N≤n)

  left : ∀ n → N ≤ n → ∣ A n - Bw n ∣ < ε Mr
  left n N≤n =
    ≤-<-trans (tri-diff (A n) (Bc n) (Bw n))
      (eps-add-below (∣ A n - Bc n ∣) (∣ Bc n - Bw n ∣) Mr
        (l1 n N≤n) (l2 n N≤n))

  step : ∀ n → N ≤ n → ∣ A n - Pw n ∣ < ε k
  step n N≤n =
    ≤-<-trans (tri-diff (A n) (Bw n) (Pw n))
      (eps-add-below (∣ A n - Bw n ∣) (∣ Bw n - Pw n ∣) k
        (left n N≤n) (l3 n N≤n))

------------------------------------------------------------------------
-- The shifted sample read through the sine factor
--
-- 平移样本按正弦因子读出

-- The sine factor read at the shifted carrier's sample agrees, past a
-- computable level, with the centre of the unshifted diagonal sine: the
-- sample moves to the canonical sine sample of the same carrier, the two
-- samples of one carrier being close by the Cauchy condition, and then
-- pays the carrier gap at the quadruple level, whose four pieces fold by
-- the exact fourfold budget. The sample itself carries its sign, so the
-- one difference from the barred twin is that no Lipschitz step is paid
-- on the frozen side; the canonical side keeps its bar, since the frozen
-- bridge is stated for the barred argument.
--
-- 平移载元样本处读出的正弦因子在某个可算层数之后与未平移对角正弦的中心一致：
-- 样本先移到同一载元的标准正弦样本上——同一载元的两个样本由柯西条件彼此接近——
-- 再付四分层处的载元差，四份小量由精确的四方预算折层。样本本身携带符号，故与
-- 带绝对值的孪生件的唯一差别在冻结侧不必再付绝对值的 Lipschitz 一步；标准侧仍
-- 保留绝对值，因冻结桥是为带绝对值的自变量陈述的。
sinqW-centre-close :
  (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (sinqW (centre x (M (cosDiaSeq (x +ℝ embedℚ h)) n))
              (0≤centre-of-l x xl (M (cosDiaSeq (x +ℝ embedℚ h)) n))
              (centre≤two x xl xb (M (cosDiaSeq (x +ℝ embedℚ h)) n))) n
          - centre (sinDia x) n ∣ < ε k)
sinqW-centre-close x xl h 0≤h h≤2 xb k = N , step
  where
  J : ℕ
  J = ε-level (ε-level k)

  C : ℚ
  C = sinDiaSumConst 2

  0≤C : 0ℚ ≤ℚ C
  0≤C = 0≤sinDiaSumConst 2

  b : ℕ
  b = proj₁ (bound-w C 0≤C)

  C≤b : C ≤ℚ embed b
  C≤b = proj₂ (bound-w C 0≤C)

  C≤sb : C ≤ℚ embed (suc b)
  C≤sb = ≤-trans C≤b (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  j : ℕ
  j = proj₁ (ε-scale b J)

  bεj : embed (suc b) * ε j < ε J
  bεj = proj₂ (ε-scale b J)

  Nμ : ℕ
  Nμ = CauchySeq.μ (realI→cauchy x) j

  sample : ℕ → ℚ
  sample n = centre x (M (cosDiaSeq (x +ℝ embedℚ h)) n)

  canon : ℕ → ℚ
  canon n = centre x (M (sinDiaSeq x) n)

  gap : ∀ m → Nμ ≤ m → ∣ sample m - canon m ∣ < ε j
  gap m Nμ≤m =
    CauchySeq.cauchy (realI→cauchy x) j
      (M (cosDiaSeq (x +ℝ embedℚ h)) m) (M (sinDiaSeq x) m)
      (NP.≤-trans (NP.≤-trans Nμ≤m (NP.n≤1+n m))
        (dia-lb (x +ℝ embedℚ h) m))
      (NP.≤-trans (NP.≤-trans Nμ≤m (NP.n≤1+n m)) (sinDia-lb x m))

  Nd : ℕ
  Nd = proj₁ (sinDia-gap-centre x xb J)

  N : ℕ
  N = (Nμ ⊔ cosW-mod J) ⊔ Nd

  A≤ : (Nμ ⊔ cosW-mod J) ≤ N
  A≤ = NP.m≤m⊔n (Nμ ⊔ cosW-mod J) Nd

  Nd≤ : Nd ≤ N
  Nd≤ = NP.m≤n⊔m (Nμ ⊔ cosW-mod J) Nd

  Nμ≤ : Nμ ≤ N
  Nμ≤ = NP.≤-trans (NP.m≤m⊔n Nμ (cosW-mod J)) A≤

  WJ≤ : cosW-mod J ≤ N
  WJ≤ = NP.≤-trans (NP.m≤n⊔m Nμ (cosW-mod J)) A≤

  A : ℕ → ℚ
  A n = centre (sinqW (sample n)
          (0≤centre-of-l x xl (M (cosDiaSeq (x +ℝ embedℚ h)) n))
          (centre≤two x xl xb (M (cosDiaSeq (x +ℝ embedℚ h)) n))) n

  X : ℕ → ℚ
  X n = centre (sinqW ∣ canon n ∣ (0≤∣p∣ (canon n))
          (abs-centre≤two-mag x (M (sinDiaSeq x) n) xb)) n

  B : ℕ → ℚ
  B n = centre (sinDia x) n

  stepB : ε j * C ≤ℚ embed (suc b) * ε j
  stepB = begin≤ ε j * C
            ≈⟨ *-comm (ε j) C ⟩
          C * ε j
            ≤⟨ *-mono-≤-nonNeg 0≤C C≤sb (<⇒≤ (0<ε j)) (≤-refl) ⟩
          embed (suc b) * ε j
            ≤∎

  mid< : ∀ n → N ≤ n → ∣ sample n - ∣ canon n ∣ ∣ * C < ε J
  mid< n N≤n =
    ≤-<-trans
      (begin≤ ∣ sample n - ∣ canon n ∣ ∣ * C
        ≈⟨ cong (λ z → ∣ sample n - z ∣ * C)
             (0≤p⇒∣p∣≡p (0≤centre-of-l x xl (M (sinDiaSeq x) n))) ⟩
       ∣ sample n - canon n ∣ * C
        ≤⟨ *-mono-≤-nonNeg (0≤∣p∣ (sample n - canon n))
             (<⇒≤ (gap n (NP.≤-trans Nμ≤ N≤n))) 0≤C (≤-refl {C}) ⟩
       ε j * C
        ≤⟨ stepB ⟩
       embed (suc b) * ε j
        ≤∎)
      bεj

  p1 : ∀ n → N ≤ n → ∣ A n - X n ∣ ≤ℚ ε J +ℚ (ε J +ℚ ε J)
  p1 n N≤n =
    ≤-trans
      (sinqW-centre-gap (sample n) ∣ canon n ∣
        (0≤centre-of-l x xl (M (cosDiaSeq (x +ℝ embedℚ h)) n))
        (0≤∣p∣ (canon n))
        (centre≤two x xl xb (M (cosDiaSeq (x +ℝ embedℚ h)) n))
        (abs-centre≤two-mag x (M (sinDiaSeq x) n) xb)
        J n (NP.≤-trans WJ≤ N≤n))
      (+-mono-≤ (≤-refl {ε J})
        (+-mono-≤ (<⇒≤ (mid< n N≤n)) (≤-refl {ε J})))

  p2 : ∀ n → N ≤ n → ∣ X n - B n ∣ ≤ℚ ε J
  p2 n N≤n =
    ≤-trans
      (≤-reflexive
        (trans
          (sym (cong (λ z → ∣ z - centre (sinDia x) n ∣)
                (sinqWAt-centre x xb n)))
          (abs-swap (sinqWAt x xb n) (centre (sinDia x) n))))
      (<⇒≤ (proj₂ (sinDia-gap-centre x xb J) n (NP.≤-trans Nd≤ N≤n)))

  step : ∀ n → N ≤ n → ∣ A n - B n ∣ < ε k
  step n N≤n =
    ≤-<-trans
      (begin≤ ∣ A n - B n ∣
        ≤⟨ tri-diff (A n) (X n) (B n) ⟩
       ∣ A n - X n ∣ +ℚ ∣ X n - B n ∣
        ≤⟨ +-mono-≤ (p1 n N≤n) (p2 n N≤n) ⟩
       (ε J +ℚ (ε J +ℚ ε J)) +ℚ ε J
        ≤∎)
      (four-fold k)
