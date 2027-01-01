------------------------------------------------------------------------
-- The shift law of the diagonal pair at rational points
--
-- 对角对在有理点上的平移律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaPointShift where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s; _+_; _∸_; _≤_; _⊔_)
  renaming (_*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ∣_∣; _*_; _-_; -_; _<_; _÷_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using
  (≤-trans; ≤-refl; ≤-reflexive; ≤-total; 0≤∣p∣; +-mono-≤; *-assoc; *-zeroˡ
  ; *-zeroʳ; ≤-<-trans; <⇒≤; 0≤p⇒∣p∣≡p; ∣p-q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣
  ; ∣p+q∣≤∣p∣+∣q∣; <-respˡ-≡; *-comm; ∣p*q∣≡∣p∣*∣q∣; +-assoc
  ; +-identityʳ; *-identityˡ; *-identityʳ; +-identityˡ; +-inverseˡ; +-inverseʳ
  ; *-distribˡ-+; neg-distrib-+; neg-distribʳ-*)
  renaming (+-comm to +-commℚ)
open import Relation.Binary.PropositionalEquality using (cong; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (2ℚ; ε; module CauchySeq)
open import Real.CauchyToInterval using (point)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_)
open import Real.Interval.Bounded using (0≤bound; bound)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Kit using (abs-swap; tri-diff)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Limit using (centre-product-gap-mag)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.Node using (centre-sub)
open import Real.Interval.Rational using (mag)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Tendsto using (sub-cong)
open import Real.Interval.Trig.CosAddGap using (diff-diff-le)
open import Real.Interval.Trig.CosDiaClose using (three-parts)
open import Real.Interval.Trig.CosDiag using (cosDia)
open import Real.Interval.Trig.CosDiagCong using (cosDia-cong)
open import Real.Interval.Trig.DiaAddPoint using
  (cosDia-add-point; sinDia-add-point)
open import Real.Interval.Trig.DiaConst
open import Real.Interval.Trig.DiaEven
open import Real.Interval.Trig.DiaGapMod
open import Real.Interval.Trig.DiaPoint using (embedℚ≈point)
open import Real.Interval.Trig.DiaResid using (cos-dia-shift-nn)
open import Real.Interval.Trig.DiaTail
open import Real.Interval.Trig.Limit using (ε-level)
open import Real.Interval.Trig.RepBound using (centre-abs≤bound)
open import Real.Interval.Trig.SinDiaCong using (sinDia-cong)
open import Real.Interval.Trig.SinDiaReal using (sinDia)
open import Real.IntervalEquiv using (centre; l)

------------------------------------------------------------------------
-- The shift law at a rational point
--
-- 有理点上的平移律

-- At a rational point of the window the shifted diagonal cosine obeys the
-- product law at the level of reals, not only of the centre: the point
-- carrier splits at the rational increment, the point addition formula
-- applies to the split, and the two lobes are read back on the embedded
-- increment.
--
-- 在窗口内的有理点上，平移后的对角余弦在实数层面满足乘积律，而不只在中心层：
-- 点载元在有理增量处拆开，点层加法公式适用于拆开后的两段，再把两个瓣读回嵌入
-- 增量。
cos-dia-shift-point : (p h : ℚ)
  (0≤p : 0ℚ ≤ℚ p) (p≤2 : p ≤ℚ 2ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (0≤ph : 0ℚ ≤ℚ p +ℚ h) (ph≤2 : p +ℚ h ≤ℚ 2ℚ)
  → cosDia (point p +ℝ embedℚ h)
    ≈ℝ (cosDia (point p) *ℝ cosDia (embedℚ h)
        -ℝ sinDia (point p) *ℝ sinDia (embedℚ h))
cos-dia-shift-point p h 0≤p p≤2 0≤h h≤2 0≤ph ph≤2 =
  beginℝ
    cosDia (point p +ℝ embedℚ h)
  ≈ℝ⟨ cosDia-cong (point p +ℝ embedℚ h) (point p +ℝ point h)
         (+ℝ-cong ≈ℝ-refl (embedℚ≈point h)) ⟩
    cosDia (point p +ℝ point h)
  ≈ℝ⟨ cosDia-add-point p h 0≤p p≤2 0≤h h≤2 0≤ph ph≤2 ⟩
    cosDia (point p) *ℝ cosDia (point h)
      -ℝ sinDia (point p) *ℝ sinDia (point h)
  ≈ℝ⟨ sub-cong
         (cosDia (point p) *ℝ cosDia (point h))
         (cosDia (point p) *ℝ cosDia (embedℚ h))
         (sinDia (point p) *ℝ sinDia (point h))
         (sinDia (point p) *ℝ sinDia (embedℚ h))
         (*ℝ-cong ≈ℝ-refl
           (≈ℝ-sym (cosDia-cong (embedℚ h) (point h) (embedℚ≈point h))))
         (*ℝ-cong ≈ℝ-refl
           (≈ℝ-sym (sinDia-cong (embedℚ h) (point h) (embedℚ≈point h)))) ⟩
    cosDia (point p) *ℝ cosDia (embedℚ h)
      -ℝ sinDia (point p) *ℝ sinDia (embedℚ h)
  ∎ℝ

------------------------------------------------------------------------
-- The shift law of the sine at a rational point
--
-- 有理点上正弦的平移律

-- On the unit window the same three moves give the sine counterpart: split
-- the point carrier at the increment, apply the point cross sum, and read
-- both lobes back on the embedded increment.
--
-- 在单位窗口上，同样的三步给出正弦的对应件：点载元在增量处拆开，套用点层交叉和，
-- 再把两个瓣读回嵌入增量。
sin-dia-shift-point : (p h : ℚ)
  (0≤p : 0ℚ ≤ℚ p) (p≤1 : p ≤ℚ 1ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  (0≤ph : 0ℚ ≤ℚ p +ℚ h) (ph≤2 : p +ℚ h ≤ℚ 2ℚ)
  → sinDia (point p +ℝ embedℚ h)
    ≈ℝ (sinDia (point p) *ℝ cosDia (embedℚ h)
        +ℝ cosDia (point p) *ℝ sinDia (embedℚ h))
sin-dia-shift-point p h 0≤p p≤1 0≤h h≤1 0≤ph ph≤2 =
  beginℝ
    sinDia (point p +ℝ embedℚ h)
  ≈ℝ⟨ sinDia-cong (point p +ℝ embedℚ h) (point p +ℝ point h)
         (+ℝ-cong ≈ℝ-refl (embedℚ≈point h)) ⟩
    sinDia (point p +ℝ point h)
  ≈ℝ⟨ sinDia-add-point p h 0≤p p≤1 0≤h h≤1 0≤ph ph≤2 ⟩
    sinDia (point p) *ℝ cosDia (point h)
      +ℝ cosDia (point p) *ℝ sinDia (point h)
  ≈ℝ⟨ +ℝ-cong
         (*ℝ-cong ≈ℝ-refl
           (≈ℝ-sym (cosDia-cong (embedℚ h) (point h) (embedℚ≈point h))))
         (*ℝ-cong ≈ℝ-refl
           (≈ℝ-sym (sinDia-cong (embedℚ h) (point h) (embedℚ≈point h)))) ⟩
    sinDia (point p) *ℝ cosDia (embedℚ h)
      +ℝ cosDia (point p) *ℝ sinDia (embedℚ h)
  ∎ℝ

------------------------------------------------------------------------
-- The shift identity at the level of reals
--
-- 平移恒等式提升到实数层面

-- The centre comparison of 615-1 is joined with the two product gaps to
-- give the shift law at the level of reals: the carrier is general and
-- only the increment is rational. The lobe product is read at the
-- successor index, the difference of centres is exact by centre-sub, the
-- two product gaps fold into two tolerances, and the three tolerances are
-- summed by the three-part split.
--
-- 615-1 的中心比较与两条乘积间隙合并，给出实数层面的平移律：载元一般，只有增量
-- 有理。瓣之积在后者索引上读出，中心之差由 centre-sub 精确给出，两条乘积间隙折成
-- 两份容差，三份容差按三份拆分相加。
cos-dia-shift-centre≈ :
  (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ)
  (cb2 : (m : ℕ) → ∣ centre (x +ℝ embedℚ h) m ∣ ≤ℚ 2ℚ)
  → cosDia (x +ℝ embedℚ h)
    ≈ℝ ((cosDia x *ℝ cosDia (embedℚ h)) -ℝ (sinDia x *ℝ sinDia (embedℚ h)))
cos-dia-shift-centre≈ x xl h 0≤h h≤2 xb cb2 k = N , step
  where
  j : ℕ
  j = ε-level k

  Pc : RealI
  Pc = cosDia x *ℝ cosDia (embedℚ h)

  Qs : RealI
  Qs = sinDia x *ℝ sinDia (embedℚ h)

  L : ℕ → ℚ
  L n = centre (cosDia (x +ℝ embedℚ h)) n

  R : ℕ → ℚ
  R n = centre (Pc -ℝ Qs) n

  cX : ℕ → ℚ
  cX n = centre (cosDia x) n

  cE : ℕ → ℚ
  cE n = centre (cosDia (embedℚ h)) n

  sX : ℕ → ℚ
  sX n = centre (sinDia x) n

  sE : ℕ → ℚ
  sE n = centre (sinDia (embedℚ h)) n

  combo : ℕ → ℚ
  combo n = cX n * cE n - sX n * sE n

  shift = cos-dia-shift-nn x xl h 0≤h h≤2 xb cb2 j

  N1 : ℕ
  N1 = proj₁ shift

  shift≤ : ∀ n → N1 ≤ n → ∣ L (suc n) - combo (suc n) ∣ < ε j
  shift≤ n = proj₂ shift n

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

  gapC = centre-product-gap-mag (cosDia x) (cosDia (embedℚ h))
            Mc Mch 0≤Mc 0≤Mch magc magch j

  N2 : ℕ
  N2 = proj₁ gapC

  gapC≤ : ∀ n → N2 ≤ suc n → ∣ centre Pc (suc n) - cX (suc n) * cE (suc n) ∣ < ε j
  gapC≤ n = proj₂ gapC (suc n)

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

  gapS = centre-product-gap-mag (sinDia x) (sinDia (embedℚ h))
            Ms Msh 0≤Ms 0≤Msh mags magsh j

  N3 : ℕ
  N3 = proj₁ gapS

  gapS≤ : ∀ n → N3 ≤ suc n → ∣ centre Qs (suc n) - sX (suc n) * sE (suc n) ∣ < ε j
  gapS≤ n = proj₂ gapS (suc n)

  N₀ : ℕ
  N₀ = N1 + (N2 + N3)

  N : ℕ
  N = suc N₀

  bnd : ∀ n → N1 ≤ n → N2 ≤ suc n → N3 ≤ suc n
      → ∣ L (suc n) - R (suc n) ∣ ≤ℚ ε j +ℚ (ε j +ℚ ε j)
  bnd n h1 h2 h3 =
    begin≤ ∣ L (suc n) - R (suc n) ∣
      ≤⟨ ≤-reflexive (cong (λ z → ∣ L (suc n) - z ∣)
            (centre-sub Pc Qs (suc n))) ⟩
     ∣ L (suc n) - (centre Pc (suc n) - centre Qs (suc n)) ∣
      ≤⟨ tri-diff (L (suc n)) (combo (suc n))
            (centre Pc (suc n) - centre Qs (suc n)) ⟩
     ∣ L (suc n) - combo (suc n) ∣
       +ℚ ∣ combo (suc n) - (centre Pc (suc n) - centre Qs (suc n)) ∣
      ≤⟨ +-mono-≤ (<⇒≤ (shift≤ n h1))
           (≤-trans
             (diff-diff-le (cX (suc n) * cE (suc n)) (sX (suc n) * sE (suc n))
               (centre Pc (suc n)) (centre Qs (suc n)))
             (+-mono-≤
               (<⇒≤ (≤-<-trans (≤-reflexive (abs-swap (cX (suc n) * cE (suc n))
                             (centre Pc (suc n)))) (gapC≤ n h2)))
               (<⇒≤ (≤-<-trans (≤-reflexive (abs-swap (sX (suc n) * sE (suc n))
                             (centre Qs (suc n)))) (gapS≤ n h3))))) ⟩
     ε j +ℚ (ε j +ℚ ε j)
      ≤∎

  suc-mono : ∀ {a m : ℕ} → a ≤ m → a ≤ suc m
  suc-mono {a} {m} a≤m = NP.≤-trans a≤m (NP.m≤n+m m 1)

  stepGo : ∀ m → N₀ ≤ m → ∣ L (suc m) - R (suc m) ∣ < ε k
  stepGo m N₀≤m =
    ≤-<-trans
      (bnd m (NP.≤-trans (NP.m≤m+n N1 (N2 + N3)) N₀≤m)
             (suc-mono (NP.≤-trans (NP.m≤m+n N2 N3)
               (NP.≤-trans (NP.m≤n+m (N2 + N3) N1) N₀≤m)))
             (suc-mono (NP.≤-trans (NP.m≤n+m N3 N2)
               (NP.≤-trans (NP.m≤n+m (N2 + N3) N1) N₀≤m))))
      (three-parts k)

  step : ∀ n → N ≤ n → ∣ L n - R n ∣ < ε k
  step zero N≤0 = ⊥-elim (NP.1+n≰n {N₀} (NP.≤-trans N≤0 z≤n))
  step (suc m) N≤sm = stepGo m (NP.≤-pred N≤sm)
