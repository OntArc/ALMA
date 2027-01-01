------------------------------------------------------------------------
-- Depth closure and modular alignment of the doubling series
--
-- 倍角级数的深度闭合与模数对齐
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DoubleDepth where

open import Data.Nat using (ℕ; suc; _⊔_)
  renaming (_≤_ to _≤ℕ_; _*_ to _*ℕ_; _+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; -_; _*_; _+_; _-_; _<_; _≤_; ∣_∣)
open import Data.Rational.Properties using
  (0≤∣p∣; *-comm; ≤-refl; ≤-trans; ≤-reflexive; ≤-<-trans; <⇒≤; +-mono-≤
  ; +-identityˡ; +-inverseʳ; *-zeroˡ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; cong; trans; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1; neg-sub)
open import Real using (0<ε; 2ℚ; module CauchySeq; ε; embed; embed-mono-≤)
open import Real.Archimedean using (ε-≤-1; ε-scale)
open import Real.CauchyToInterval using (M)
open import Real.Interval using (RealI)
open import Real.Interval.AbsMul using (abs-lip)
open import Real.Interval.Arith using (_+ℝ_)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; abs-self-diff; abs-swap; le-plus; sq-gap)
open import Real.Interval.Rational using (mag)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Trig.CosAddGap using (diff-diff-eq)
open import Real.Interval.Trig.CosDiag using (cosDiaSeq)
open import Real.Interval.Trig.CosDiagBound using
  (cosDiaSumConst; 0≤cosDiaSumConst)
open import Real.Interval.Trig.CosDoubleCentre using (centre-mag-sinqW)
open import Real.Interval.Trig.CosDoubleModulus using
  (M-dom; cosDiaMod-lb; sample-align)
open import Real.Interval.Trig.CosDiaClose using (cosqW-centre-gap; three-parts)
open import Real.Interval.Trig.Limit using (ε-level; ε-triple)
open import Real.Interval.Trig.Order using (cosqW; cosW-mod)
open import Real.Interval.Trig.RepBound using (abs-centre≤two-mag)
open import Real.Interval.Trig.SinDiaClose using (sinDia-lb; sinqW-centre-gap)
open import Real.Interval.Trig.SinDiaReal using (sinDiaSeq)
open import Real.Interval.Trig.SinGap using (sinDiaSumConst; 0≤sinDiaSumConst)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.IntervalEquiv using (bound-w; centre; realI→cauchy)

-- The wide cosine centre at the doubled sampling depth agrees with the
-- natural sample, to any tolerance.
--
-- 二倍采样深度处的宽域余弦中心与自然样本之差落在任意容差内。
cosqW-depth-close :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq x) n) ∣
                    (0≤∣p∣ (centre x (M (cosDiaSeq x) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq x) n) xb)) n
          - centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n ∣
        < ε k)
cosqW-depth-close x xb k = N , step
  where
  J : ℕ
  J = ε-level k

  C : ℚ
  C = cosDiaSumConst 2

  0≤C : 0ℚ ≤ C
  0≤C = 0≤cosDiaSumConst 2

  b : ℕ
  b = proj₁ (bound-w C 0≤C)

  C≤b : C ≤ embed b
  C≤b = proj₂ (bound-w C 0≤C)

  C≤sb : C ≤ embed (suc b)
  C≤sb = ≤-trans C≤b (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  j : ℕ
  j = proj₁ (ε-scale b J)

  bεj : embed (suc b) * ε j < ε J
  bεj = proj₂ (ε-scale b J)

  N₁ : ℕ
  N₁ = proj₁ (sample-align x j)

  h₁ : ∀ m → N₁ ≤ℕ m
     → ∣ centre x (M (cosDiaSeq x) m)
         - centre x (M (cosDiaSeq (x +ℝ x)) m) ∣ < ε j
  h₁ = proj₂ (sample-align x j)

  N : ℕ
  N = N₁ ⊔ cosW-mod J

  step : ∀ n → N ≤ℕ n
       → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq x) n) ∣
                     (0≤∣p∣ (centre x (M (cosDiaSeq x) n)))
                     (abs-centre≤two-mag x (M (cosDiaSeq x) n) xb)) n
           - centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n ∣
         < ε k
  step n N≤n =
    let
      c₁ : ℚ
      c₁ = centre x (M (cosDiaSeq x) n)
      c₂ : ℚ
      c₂ = centre x (M (cosDiaSeq (x +ℝ x)) n)
      q : ℚ
      q = ∣ c₁ ∣
      r : ℚ
      r = ∣ c₂ ∣
      0≤q : 0ℚ ≤ q
      0≤q = 0≤∣p∣ c₁
      0≤r : 0ℚ ≤ r
      0≤r = 0≤∣p∣ c₂
      q≤2 : q ≤ 2ℚ
      q≤2 = abs-centre≤two-mag x (M (cosDiaSeq x) n) xb
      r≤2 : r ≤ 2ℚ
      r≤2 = abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb
      N₁≤n : N₁ ≤ℕ n
      N₁≤n = NP.≤-trans (NP.m≤m⊔n N₁ (cosW-mod J)) N≤n
      WJ≤n : cosW-mod J ≤ℕ n
      WJ≤n = NP.≤-trans (NP.m≤n⊔m N₁ (cosW-mod J)) N≤n
      gap : ∣ q - r ∣ ≤ ε j
      gap = ≤-trans (abs-lip c₁ c₂) (<⇒≤ (h₁ n N₁≤n))
      stepA : ∣ q - r ∣ * C ≤ ε j * C
      stepA = *-mono-≤-nonNeg (0≤∣p∣ (q - r)) gap 0≤C (≤-refl {C})
      stepB : ε j * C ≤ embed (suc b) * ε j
      stepB = ≤-trans (≤-reflexive (*-comm (ε j) C))
                (*-mono-≤-nonNeg 0≤C C≤sb (<⇒≤ (0<ε j)) (≤-refl {ε j}))
      mid≤ : ∣ q - r ∣ * C ≤ embed (suc b) * ε j
      mid≤ = ≤-trans stepA stepB
      mid< : ∣ q - r ∣ * C < ε J
      mid< = ≤-<-trans mid≤ bεj
      main≤ :
        ∣ centre (cosqW q 0≤q q≤2) n - centre (cosqW r 0≤r r≤2) n ∣
          ≤ ε J + (ε J + ε J)
      main≤ = ≤-trans
        (cosqW-centre-gap q r 0≤q 0≤r q≤2 r≤2 J n WJ≤n)
        (+-mono-≤ (≤-refl {ε J}) (+-mono-≤ (<⇒≤ mid<) (≤-refl {ε J})))
    in
    ≤-<-trans main≤ (three-parts k)

------------------------------------------------------------------------
-- The depth bridge of the wide sine
--
-- 宽域正弦的深度桥

-- The wide sine centre at the doubled sampling depth agrees with the
-- natural sample, to any tolerance.
--
-- 二倍采样深度处的宽域正弦中心与自然样本之差落在任意容差内。
sinqW-depth-close :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq x) n) ∣
                    (0≤∣p∣ (centre x (M (sinDiaSeq x) n)))
                    (abs-centre≤two-mag x (M (sinDiaSeq x) n) xb)) n
          - centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n ∣
        < ε k)
sinqW-depth-close x xb k = N , step
  where
  J : ℕ
  J = ε-level k

  C : ℚ
  C = sinDiaSumConst 2

  0≤C : 0ℚ ≤ C
  0≤C = 0≤sinDiaSumConst 2

  b : ℕ
  b = proj₁ (bound-w C 0≤C)

  C≤b : C ≤ embed b
  C≤b = proj₂ (bound-w C 0≤C)

  C≤sb : C ≤ embed (suc b)
  C≤sb = ≤-trans C≤b (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  j : ℕ
  j = proj₁ (ε-scale b J)

  bεj : embed (suc b) * ε j < ε J
  bεj = proj₂ (ε-scale b J)

  NJ : ℕ
  NJ = CauchySeq.μ (realI→cauchy x) j

  align : ∀ m → NJ ≤ℕ m
        → ∣ centre x (M (sinDiaSeq x) m)
            - centre x (M (sinDiaSeq (x +ℝ x)) m) ∣ < ε j
  align m NJ≤m =
    CauchySeq.cauchy (realI→cauchy x) j
      (M (sinDiaSeq x) m) (M (sinDiaSeq (x +ℝ x)) m)
      (NP.≤-trans (NP.≤-trans NJ≤m (NP.n≤1+n m)) (sinDia-lb x m))
      (NP.≤-trans (NP.≤-trans NJ≤m (NP.n≤1+n m)) (sinDia-lb (x +ℝ x) m))

  N : ℕ
  N = NJ ⊔ cosW-mod J

  step : ∀ n → N ≤ℕ n
       → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq x) n) ∣
                     (0≤∣p∣ (centre x (M (sinDiaSeq x) n)))
                     (abs-centre≤two-mag x (M (sinDiaSeq x) n) xb)) n
           - centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n ∣
         < ε k
  step n N≤n =
    let
      c₁ : ℚ
      c₁ = centre x (M (sinDiaSeq x) n)
      c₂ : ℚ
      c₂ = centre x (M (sinDiaSeq (x +ℝ x)) n)
      q : ℚ
      q = ∣ c₁ ∣
      r : ℚ
      r = ∣ c₂ ∣
      0≤q : 0ℚ ≤ q
      0≤q = 0≤∣p∣ c₁
      0≤r : 0ℚ ≤ r
      0≤r = 0≤∣p∣ c₂
      q≤2 : q ≤ 2ℚ
      q≤2 = abs-centre≤two-mag x (M (sinDiaSeq x) n) xb
      r≤2 : r ≤ 2ℚ
      r≤2 = abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb
      NJ≤n : NJ ≤ℕ n
      NJ≤n = NP.≤-trans (NP.m≤m⊔n NJ (cosW-mod J)) N≤n
      WJ≤n : cosW-mod J ≤ℕ n
      WJ≤n = NP.≤-trans (NP.m≤n⊔m NJ (cosW-mod J)) N≤n
      gap : ∣ q - r ∣ ≤ ε j
      gap = ≤-trans (abs-lip c₁ c₂) (<⇒≤ (align n NJ≤n))
      stepA : ∣ q - r ∣ * C ≤ ε j * C
      stepA = *-mono-≤-nonNeg (0≤∣p∣ (q - r)) gap 0≤C (≤-refl {C})
      stepB : ε j * C ≤ embed (suc b) * ε j
      stepB = ≤-trans (≤-reflexive (*-comm (ε j) C))
                (*-mono-≤-nonNeg 0≤C C≤sb (<⇒≤ (0<ε j)) (≤-refl {ε j}))
      mid≤ : ∣ q - r ∣ * C ≤ embed (suc b) * ε j
      mid≤ = ≤-trans stepA stepB
      mid< : ∣ q - r ∣ * C < ε J
      mid< = ≤-<-trans mid≤ bεj
      main≤ :
        ∣ centre (sinqW q 0≤q q≤2) n - centre (sinqW r 0≤r r≤2) n ∣
          ≤ ε J + (ε J + ε J)
      main≤ = ≤-trans
        (sinqW-centre-gap q r 0≤q 0≤r q≤2 r≤2 J n WJ≤n)
        (+-mono-≤ (≤-refl {ε J}) (+-mono-≤ (<⇒≤ mid<) (≤-refl {ε J})))
    in
    ≤-<-trans main≤ (three-parts k)

------------------------------------------------------------------------
-- The square gap inside the unit window
--
-- 单位窗内的平方差

-- The wide sine centre read at the cosine sample and at the sine sample
-- agree to any tolerance: the two samples are centres of the same real,
-- so the Cauchy condition of the representative bounds their gap, and the
-- frozen arguments are Lipschitz in that gap.
--
-- 余弦样本处与正弦样本处读出的宽域正弦中心落在任意容差内：两个样本是
-- 同一实数的中心，故代表元的柯西条件界住其差，冻结自变量对该差李普希茨。
sinqW-cos-index-close :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (sinqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
          - centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n ∣
        < ε k)
sinqW-cos-index-close x xb k = N , step
  where
  J : ℕ
  J = ε-level k

  C : ℚ
  C = sinDiaSumConst 2

  0≤C : 0ℚ ≤ C
  0≤C = 0≤sinDiaSumConst 2

  b : ℕ
  b = proj₁ (bound-w C 0≤C)

  C≤b : C ≤ embed b
  C≤b = proj₂ (bound-w C 0≤C)

  C≤sb : C ≤ embed (suc b)
  C≤sb = ≤-trans C≤b (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  j : ℕ
  j = proj₁ (ε-scale b J)

  bεj : embed (suc b) * ε j < ε J
  bεj = proj₂ (ε-scale b J)

  Nc : ℕ
  Nc = proj₁ (M-dom (cosDiaSeq (x +ℝ x)) (cosDiaMod-lb (x +ℝ x))
                (CauchySeq.μ (realI→cauchy x) j))

  hc : ∀ m → Nc ≤ℕ m
     → CauchySeq.μ (realI→cauchy x) j ≤ℕ M (cosDiaSeq (x +ℝ x)) m
  hc = proj₂ (M-dom (cosDiaSeq (x +ℝ x)) (cosDiaMod-lb (x +ℝ x))
                (CauchySeq.μ (realI→cauchy x) j))

  Nμ : ℕ
  Nμ = CauchySeq.μ (realI→cauchy x) j

  hs : ∀ m → Nμ ≤ℕ m
     → CauchySeq.μ (realI→cauchy x) j ≤ℕ M (sinDiaSeq (x +ℝ x)) m
  hs m Nμ≤m =
    NP.≤-trans (NP.≤-trans Nμ≤m (NP.n≤1+n m)) (sinDia-lb (x +ℝ x) m)

  align : ∀ m → Nc ⊔ Nμ ≤ℕ m
        → ∣ centre x (M (cosDiaSeq (x +ℝ x)) m)
            - centre x (M (sinDiaSeq (x +ℝ x)) m) ∣ < ε j
  align m N≤m =
    CauchySeq.cauchy (realI→cauchy x) j
      (M (cosDiaSeq (x +ℝ x)) m) (M (sinDiaSeq (x +ℝ x)) m)
      (hc m (NP.≤-trans (NP.m≤m⊔n Nc Nμ) N≤m))
      (hs m (NP.≤-trans (NP.m≤n⊔m Nc Nμ) N≤m))

  N : ℕ
  N = (Nc ⊔ Nμ) ⊔ cosW-mod J

  step : ∀ n → N ≤ℕ n
       → ∣ centre (sinqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
           - centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n ∣
         < ε k
  step n N≤n =
    let
      c₁ : ℚ
      c₁ = centre x (M (cosDiaSeq (x +ℝ x)) n)
      c₂ : ℚ
      c₂ = centre x (M (sinDiaSeq (x +ℝ x)) n)
      q : ℚ
      q = ∣ c₁ ∣
      r : ℚ
      r = ∣ c₂ ∣
      0≤q : 0ℚ ≤ q
      0≤q = 0≤∣p∣ c₁
      0≤r : 0ℚ ≤ r
      0≤r = 0≤∣p∣ c₂
      q≤2 : q ≤ 2ℚ
      q≤2 = abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb
      r≤2 : r ≤ 2ℚ
      r≤2 = abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb
      A≤n : Nc ⊔ Nμ ≤ℕ n
      A≤n = NP.≤-trans (NP.m≤m⊔n (Nc ⊔ Nμ) (cosW-mod J)) N≤n
      WJ≤n : cosW-mod J ≤ℕ n
      WJ≤n = NP.≤-trans (NP.m≤n⊔m (Nc ⊔ Nμ) (cosW-mod J)) N≤n
      gap : ∣ q - r ∣ ≤ ε j
      gap = ≤-trans (abs-lip c₁ c₂) (<⇒≤ (align n A≤n))
      stepA : ∣ q - r ∣ * C ≤ ε j * C
      stepA = *-mono-≤-nonNeg (0≤∣p∣ (q - r)) gap 0≤C (≤-refl {C})
      stepB : ε j * C ≤ embed (suc b) * ε j
      stepB = ≤-trans (≤-reflexive (*-comm (ε j) C))
                (*-mono-≤-nonNeg 0≤C C≤sb (<⇒≤ (0<ε j)) (≤-refl {ε j}))
      mid≤ : ∣ q - r ∣ * C ≤ embed (suc b) * ε j
      mid≤ = ≤-trans stepA stepB
      mid< : ∣ q - r ∣ * C < ε J
      mid< = ≤-<-trans mid≤ bεj
      main≤ :
        ∣ centre (sinqW q 0≤q q≤2) n - centre (sinqW r 0≤r r≤2) n ∣
          ≤ ε J + (ε J + ε J)
      main≤ = ≤-trans
        (sinqW-centre-gap q r 0≤q 0≤r q≤2 r≤2 J n WJ≤n)
        (+-mono-≤ (≤-refl {ε J}) (+-mono-≤ (<⇒≤ mid<) (≤-refl {ε J})))
    in
    ≤-<-trans main≤ (three-parts k)

------------------------------------------------------------------------
-- Reindexing the sine factor to its own sample
--
-- 把正弦因子换到它自己的样本上

-- The cosine sample of the doubled argument.
--
-- 二倍自变量的余弦样本。
cosSample : (x : RealI) (n : ℕ) → ℚ
cosSample x n = ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣

-- The sine sample of the doubled argument.
--
-- 二倍自变量的正弦样本。
sinSample : (x : RealI) (n : ℕ) → ℚ
sinSample x n = ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣

-- Two product differences that share their minuend cancel: the head drops
-- out and only the gap of the two subtrahends remains, up to the sign of
-- that gap.
--
-- 减去公共项的两个乘积差相消：被减项消失，只剩两个减项之差（至多相差
-- 一个符号）。
prod-cancel-eq : (a b d : ℚ) → (a - b) - (a - d) ≡ d - b
prod-cancel-eq a b d = begin
  (a - b) - (a - d)
    ≡⟨ diff-diff-eq a b a d ⟩
  (a - a) - (b - d)
    ≡⟨ cong (λ z → z - (b - d)) (+-inverseʳ a) ⟩
  0ℚ - (b - d)
    ≡⟨ +-identityˡ (-_ (b - d)) ⟩
  -_ (b - d)
    ≡⟨ neg-sub b d ⟩
  d - b
    ∎

-- The shared minuend cancels in absolute value, leaving the gap of the subtrahends.
--
-- 公共被减项在绝对值内相消，只剩两个减项之差。
prod-cancel-le : (a b d : ℚ) → ∣ (a - b) - (a - d) ∣ ≤ ∣ b - d ∣
prod-cancel-le a b d =
  ≤-reflexive (trans (cong ∣_∣ (prod-cancel-eq a b d)) (sym (abs-swap b d)))

-- Moving the sine factor of the product difference to its own sample
-- changes the difference by an arbitrarily small amount: the two sine
-- centres are close, both stay within two, and two squares differ by the
-- gap of the bases times twice two plus that gap.
--
-- 把乘积差中的正弦因子换到它自己的样本上，只使该差变化任意小的量：
-- 两个正弦中心彼此接近，二者都不超过二，而两平方之差为两底之差乘以
-- 二倍二再加该差。
prod-reindex :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ (centre (cosqW (cosSample x n)
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
             * centre (cosqW (cosSample x n)
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
           - centre (sinqW (cosSample x n)
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
             * centre (sinqW (cosSample x n)
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n)
          - (centre (cosqW (cosSample x n)
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
             * centre (cosqW (cosSample x n)
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
           - centre (sinqW (sinSample x n)
                    (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
             * centre (sinqW (sinSample x n)
                    (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n) ∣ < ε k)
prod-reindex x xb k = N , step
  where
  J : ℕ
  J = ε-level k

  Cc : ℚ
  Cc = 2ℚ + (2ℚ + 1ℚ)

  0≤Cc : 0ℚ ≤ Cc
  0≤Cc = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
           (+-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤1))

  b : ℕ
  b = proj₁ (bound-w Cc 0≤Cc)

  Cc≤b : Cc ≤ embed b
  Cc≤b = proj₂ (bound-w Cc 0≤Cc)

  Cc≤sb : Cc ≤ embed (suc b)
  Cc≤sb = ≤-trans Cc≤b (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  j : ℕ
  j = proj₁ (ε-scale b J)

  bεj : embed (suc b) * ε j < ε J
  bεj = proj₂ (ε-scale b J)

  cAt : ℕ → ℚ
  cAt n = centre (cosqW (cosSample x n)
              (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
              (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n

  b1At : ℕ → ℚ
  b1At n = centre (sinqW (cosSample x n)
              (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
              (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n

  b2At : ℕ → ℚ
  b2At n = centre (sinqW (sinSample x n)
              (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
              (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n

  N : ℕ
  N = proj₁ (sinqW-cos-index-close x xb j)

  hN : ∀ n → N ≤ℕ n
     → ∣ b1At n - b2At n ∣ < ε j
  hN = proj₂ (sinqW-cos-index-close x xb j)

  step : ∀ n → N ≤ℕ n
       → ∣ (cAt n * cAt n - b1At n * b1At n)
           - (cAt n * cAt n - b2At n * b2At n) ∣ < ε k
  step n N≤n =
    let
      c : ℚ
      c = cAt n
      b1 : ℚ
      b1 = b1At n
      b2 : ℚ
      b2 = b2At n
      δ : ℚ
      δ = ε j
      0≤δ : 0ℚ ≤ δ
      0≤δ = <⇒≤ (0<ε j)
      b1≤2 : ∣ b1 ∣ ≤ 2ℚ
      b1≤2 = centre-mag-sinqW (cosSample x n)
                (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb) n
      b1b2≤ : ∣ b1 - b2 ∣ ≤ δ
      b1b2≤ = <⇒≤ (hN n N≤n)
      K : ℚ
      K = 2ℚ + (2ℚ + δ)
      0≤K : 0ℚ ≤ K
      0≤K = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
              (+-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤δ))
      sq≤ : ∣ b1 * b1 - b2 * b2 ∣ ≤ δ * K
      sq≤ = sq-gap b1 b2 2ℚ δ b1≤2 b1b2≤
      total≤ :
        ∣ (c * c - b1 * b1) - (c * c - b2 * b2) ∣
          ≤ δ * K
      total≤ = ≤-trans (prod-cancel-le (c * c) (b1 * b1) (b2 * b2)) sq≤
      K≤Cc : K ≤ Cc
      K≤Cc = +-mono-≤ (≤-refl {2ℚ}) (+-mono-≤ (≤-refl {2ℚ}) (ε-≤-1 j))
      mult≤ : δ * K ≤ δ * Cc
      mult≤ = *-mono-≤-nonNeg 0≤δ (≤-refl {δ}) 0≤K K≤Cc
      mult2≤ : δ * Cc ≤ embed (suc b) * ε j
      mult2≤ = ≤-trans (≤-reflexive (*-comm δ Cc))
                 (*-mono-≤-nonNeg 0≤Cc Cc≤sb (<⇒≤ (0<ε j)) (≤-refl {ε j}))
      m1 : δ * K ≤ embed (suc b) * ε j
      m1 = ≤-trans mult≤ mult2≤
      mid< : δ * K < ε J
      mid< = ≤-<-trans m1 bεj
      pad≤ : ε J ≤ ε J + (ε J + ε J)
      pad≤ = le-plus (ε J) (ε J + ε J)
               (+-mono-≤ (<⇒≤ (0<ε J)) (<⇒≤ (0<ε J)))
      inner≤ :
        ∣ (c * c - b1 * b1) - (c * c - b2 * b2) ∣
          ≤ ε J
      inner≤ = ≤-trans total≤ (<⇒≤ mid<)
      main≤ :
        ∣ (c * c - b1 * b1) - (c * c - b2 * b2) ∣
          ≤ ε J + (ε J + ε J)
      main≤ = ≤-trans inner≤ pad≤
    in
    ≤-<-trans main≤ (three-parts k)

------------------------------------------------------------------------
-- Aligning the proof terms of the wide samples
--
-- 对齐宽域样本的证明项

-- The two width-two proofs of an argument give the same wide cosine
-- centre: they compute different truncation lengths, and the centre gap
-- absorbs that difference at a scaled level.
--
-- 同一自变量的两种宽度二证明给出同一个宽域余弦中心：二者算出不同的截断长度，
-- 中心差界在缩放层上吸收该差别。
cosqW-proof-align :
  (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (q≤2 : q ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW q 0≤q q≤2) n
          - centre (cosqW q 0≤q (unit≤2 q q≤1)) n ∣ < ε k)
cosqW-proof-align q 0≤q q≤1 q≤2 k = suc (cosW-mod J) , step
  where
  J : ℕ
  J = ε-level k

  two< : ε J + ε J < ε k
  two< = ≤-<-trans (le-plus (ε J + ε J) (ε J) (<⇒≤ (0<ε J))) (ε-triple k)

  vanish : ε J + (∣ q - q ∣ * cosDiaSumConst 2 + ε J) ≡ ε J + ε J
  vanish =
    trans
      (cong (λ z → ε J + (z + ε J))
        (trans (cong (λ z → z * cosDiaSumConst 2) (abs-self-diff q))
               (*-zeroˡ (cosDiaSumConst 2))))
      (cong (λ z → ε J + z) (+-identityˡ (ε J)))

  near≤ : ∀ n → suc (cosW-mod J) ≤ℕ n
        → ∣ centre (cosqW q 0≤q q≤2) n
            - centre (cosqW q 0≤q (unit≤2 q q≤1)) n ∣ ≤ ε J + ε J
  near≤ n N≤n =
    ≤-trans
      (cosqW-centre-gap q q 0≤q 0≤q q≤2 (unit≤2 q q≤1) J n
        (NP.≤-trans (NP.n≤1+n (cosW-mod J)) N≤n))
      (≤-reflexive vanish)

  step : ∀ n → suc (cosW-mod J) ≤ℕ n
       → ∣ centre (cosqW q 0≤q q≤2) n
           - centre (cosqW q 0≤q (unit≤2 q q≤1)) n ∣ < ε k
  step n N≤n = ≤-<-trans (near≤ n N≤n) two<

-- The same statement for the wide sine.
--
-- 宽域正弦的同一条陈述。
sinqW-proof-align :
  (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (q≤2 : q ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (sinqW q 0≤q q≤2) n
          - centre (sinqW q 0≤q (unit≤2 q q≤1)) n ∣ < ε k)
sinqW-proof-align q 0≤q q≤1 q≤2 k = suc (cosW-mod J) , step
  where
  J : ℕ
  J = ε-level k

  two< : ε J + ε J < ε k
  two< = ≤-<-trans (le-plus (ε J + ε J) (ε J) (<⇒≤ (0<ε J))) (ε-triple k)

  vanish : ε J + (∣ q - q ∣ * sinDiaSumConst 2 + ε J) ≡ ε J + ε J
  vanish =
    trans
      (cong (λ z → ε J + (z + ε J))
        (trans (cong (λ z → z * sinDiaSumConst 2) (abs-self-diff q))
               (*-zeroˡ (sinDiaSumConst 2))))
      (cong (λ z → ε J + z) (+-identityˡ (ε J)))

  near≤ : ∀ n → suc (cosW-mod J) ≤ℕ n
        → ∣ centre (sinqW q 0≤q q≤2) n
            - centre (sinqW q 0≤q (unit≤2 q q≤1)) n ∣ ≤ ε J + ε J
  near≤ n N≤n =
    ≤-trans
      (sinqW-centre-gap q q 0≤q 0≤q q≤2 (unit≤2 q q≤1) J n
        (NP.≤-trans (NP.n≤1+n (cosW-mod J)) N≤n))
      (≤-reflexive vanish)

  step : ∀ n → suc (cosW-mod J) ≤ℕ n
       → ∣ centre (sinqW q 0≤q q≤2) n
           - centre (sinqW q 0≤q (unit≤2 q q≤1)) n ∣ < ε k
  step n N≤n = ≤-<-trans (near≤ n N≤n) two<
