------------------------------------------------------------------------
-- Doubling at the real level: halving, and the doubled argument's unit window
--
-- 实数层的加倍：折半，以及二倍自变量的单位窗口
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosDoubleReal where

open import Data.Nat using (ℕ; suc; _⊔_)
  renaming (_≤_ to _≤ℕ_; _*_ to _*ℕ_; _+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; -_; _*_; _+_; _-_; _<_; _≤_; ∣_∣)
open import Data.Rational.Properties using
  (0≤∣p∣; *-comm; *-identityʳ; *-cancelˡ-≤-pos; ≤-refl; ≤-trans; ≤-reflexive
  ; ≤-<-trans; <⇒≤; +-mono-≤; +-identityˡ; +-inverseʳ; *-zeroˡ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; cong; trans; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1; neg-sub)
open import Real using
  (0<ε; 2ℚ; 2ℚ≡1+1; module CauchySeq; ε; embed; embed-mono-≤; embed-suc-pos)
open import Real.Archimedean using (ε-≤-1; ε-scale)
open import Real.CauchyToInterval using (M)
open import Real.Interval using (RealI)
open import Real.Interval.AbsMul using (abs-lip)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_)
open import Real.Interval.Bounded using (bound; 0≤bound)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; abs-self-diff; abs-swap; add-self; le-plus; sq-gap; tri-diff)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Limit using
  (centre-product-gap; centre-product-gap-mag; eps-add-below; sum3-below)
open import Real.Interval.Node using (centre-add; centre-sub)
open import Real.Interval.Rational using (mag)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Trig.CosAddGap using (diff-diff-eq; diff-diff-le)
open import Real.Interval.Trig.CosDiag using (cosDia; cosDiaSeq)
open import Real.Interval.Trig.CosDiagBound using
  (cosDiaSumConst; 0≤cosDiaSumConst)
open import Real.Interval.Trig.CosDoubleCentre using
  (centre-mag-cosqW; centre-mag-sinqW; 0≤double-abs; cosqW-double-centre-wide)
open import Real.Interval.Trig.CosDoubleModulus using
  (1≤2ℚ; M-dom; cosDiaMod-lb; sample-align)
open import Real.Interval.Trig.CosDiaClose using
  (abs-double; cosDia-gap-centre; cosDia-gap-double; cosqW-centre-gap; cosqW-eq
  ; cosqWAt; cosqWAt-centre; doubleCentre; doubleCentre-eq; three-parts)
open import Real.Interval.Trig.Limit using (ε-level; ε-triple)
open import Real.Interval.Trig.Order using (cosqW; cosW-mod)
open import Real.Interval.Trig.RepBound using
  (centre-abs≤bound; centre-abs≤mag; abs-centre≤two-mag)
open import Real.Interval.Trig.SinDiaClose using
  (sinDia-gap-centre; sinDia-lb; sinqW-centre-gap; sinqWAt; sinqWAt-centre)
open import Real.Interval.Trig.SinDiaReal using (sinDia; sinDiaSeq)
open import Real.Interval.Trig.SinGap using (sinDiaSumConst; 0≤sinDiaSumConst)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.IntervalEquiv using (bound-w; centre; realI→cauchy)

------------------------------------------------------------------------
-- Halving an estimate
--
-- 折半估计

-- A rational whose double is at most two is at most one: the doubling is
-- rewritten as a multiplication by two and the positive factor is cancelled.
--
-- 二倍不超过二的有理数不超过一：加倍写成乘二，再消去正因子二。
halve-of-double : (a : ℚ) → a + a ≤ 2ℚ → a ≤ 1ℚ
halve-of-double a a2≤2 =
  *-cancelˡ-≤-pos 2ℚ {{embed-suc-pos {1}}}
    (begin≤ (2ℚ * a) ≈⟨ sym (add-self a) ⟩
     a + a           ≤⟨ a2≤2 ⟩
     2ℚ              ≈⟨ sym (*-identityʳ 2ℚ) ⟩
     2ℚ * 1ℚ         ≤∎)

------------------------------------------------------------------------
-- The sampled centre at the doubled argument
--
-- 二倍自变量上的采样中心

-- The sampled centre of the argument of a doubled real lies in the unit
-- interval: the centre of the doubled argument is twice the centre of the
-- argument, and the doubled argument is within the width-two window.
--
-- 二倍自变量处，其自变量的采样中心落在单位区间内：二倍自变量的中心是自变量
-- 中心的两倍，而二倍自变量本身在宽度二的窗口内。
centre-half-of-double : (x : RealI) (xb : mag (RealI.l (x +ℝ x)) (RealI.u (x +ℝ x)) ≤ 2ℚ) (n : ℕ)
  → ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣ ≤ 1ℚ
centre-half-of-double x xb n =
  let
    m = M (cosDiaSeq (x +ℝ x)) n
    q : ℚ
    q = centre x m
  in halve-of-double ∣ q ∣
       (begin≤ (∣ q ∣ + ∣ q ∣)
          ≈⟨ sym (abs-double q) ⟩
        ∣ q + q ∣
          ≈⟨ cong ∣_∣ (sym (centre-add x x m)) ⟩
        ∣ centre (x +ℝ x) m ∣
          ≤⟨ abs-centre≤two-mag (x +ℝ x) m xb ⟩
        2ℚ
          ≤∎)

------------------------------------------------------------------------
-- The squared difference of the diagonal samples
--
-- 对角样本的平方差

-- The centre of a squared difference differs from the squared difference
-- of the centres by the two product gaps.
--
-- 平方差的中心与中心之平方差，相差两个乘积间隙。
diagSq-le : (x : RealI) (n : ℕ)
  → ∣ centre (cosDia x *ℝ cosDia x -ℝ sinDia x *ℝ sinDia x) n
      - (centre (cosDia x) n * centre (cosDia x) n
         - centre (sinDia x) n * centre (sinDia x) n) ∣
    ≤ ∣ centre (cosDia x *ℝ cosDia x) n
          - centre (cosDia x) n * centre (cosDia x) n ∣
      + ∣ centre (sinDia x *ℝ sinDia x) n
          - centre (sinDia x) n * centre (sinDia x) n ∣
diagSq-le x n =
  ≤-trans
    (≤-reflexive
      (cong (λ z → ∣ z
        - (centre (cosDia x) n * centre (cosDia x) n
           - centre (sinDia x) n * centre (sinDia x) n) ∣)
        (centre-sub (cosDia x *ℝ cosDia x) (sinDia x *ℝ sinDia x) n)))
    (diff-diff-le (centre (cosDia x *ℝ cosDia x) n)
      (centre (sinDia x *ℝ sinDia x) n)
      (centre (cosDia x) n * centre (cosDia x) n)
      (centre (sinDia x) n * centre (sinDia x) n))

-- The centre of the squared difference of two diagonal samples equals the
-- squared difference of the centres, up to a tolerance.
--
-- 对角样本平方差的中心等于其中心之平方差，误差在容差之内。
diagSq-gap : (x : RealI) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia x *ℝ cosDia x -ℝ sinDia x *ℝ sinDia x) n
          - (centre (cosDia x) n * centre (cosDia x) n
             - centre (sinDia x) n * centre (sinDia x) n) ∣
        < ε k)
diagSq-gap x k =
  NC ⊔ NS , λ n N≤n →
    ≤-<-trans (diagSq-le x n)
      (eps-add-below _ _ k
        (hC n (NP.≤-trans (NP.m≤m⊔n NC NS) N≤n))
        (hS n (NP.≤-trans (NP.m≤n⊔m NC NS) N≤n)))
  where
  j : ℕ
  j = suc (2 *ℕ k)

  NC : ℕ
  NC = proj₁ (centre-product-gap (cosDia x) (cosDia x) j)

  hC : ∀ n → NC ≤ℕ n
     → ∣ centre (cosDia x *ℝ cosDia x) n
         - centre (cosDia x) n * centre (cosDia x) n ∣ < ε j
  hC = proj₂ (centre-product-gap (cosDia x) (cosDia x) j)

  NS : ℕ
  NS = proj₁ (centre-product-gap (sinDia x) (sinDia x) j)

  hS : ∀ n → NS ≤ℕ n
     → ∣ centre (sinDia x *ℝ sinDia x) n
         - centre (sinDia x) n * centre (sinDia x) n ∣ < ε j
  hS = proj₂ (centre-product-gap (sinDia x) (sinDia x) j)

------------------------------------------------------------------------
-- The depth bridge of the wide cosine
--
-- 宽域余弦的深度桥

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

-- Inside the unit window the gap of two squares is bounded by the gap of
-- the bases times the fixed constant one plus one plus one.
--
-- 在单位窗内，两个平方之差由两底之差乘以固定常数「一加一加一」界住。
sq-close-unit : (a b δ : ℚ)
  → 0ℚ ≤ δ → δ ≤ 1ℚ
  → ∣ a ∣ ≤ 1ℚ → ∣ b ∣ ≤ 1ℚ → ∣ a - b ∣ ≤ δ
  → ∣ a * a - b * b ∣ ≤ δ * (1ℚ + (1ℚ + 1ℚ))
sq-close-unit a b δ 0≤δ δ≤1 a≤1 b≤1 ab≤δ =
  ≤-trans (sq-gap a b 1ℚ δ a≤1 ab≤δ)
    (*-mono-≤-nonNeg 0≤δ (≤-refl {δ}) 0≤K K≤3)
  where
  0≤K : 0ℚ ≤ 1ℚ + (1ℚ + δ)
  0≤K = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
          (+-mono-≤ 0≤1 (+-mono-≤ 0≤1 0≤δ))

  K≤3 : 1ℚ + (1ℚ + δ) ≤ 1ℚ + (1ℚ + 1ℚ)
  K≤3 = +-mono-≤ (≤-refl {1ℚ}) (+-mono-≤ (≤-refl {1ℚ}) δ≤1)

------------------------------------------------------------------------
-- The cosine factor at the doubled depth
--
-- 二倍深度处的余弦因子

-- The wide cosine centre at the doubled sampling depth is the centre of
-- the diagonal cosine, to any tolerance.
--
-- 二倍采样深度处的宽域余弦中心等于对角余弦的中心，误差在任意容差之内。
cos-cen-close :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
          - centre (cosDia x) n ∣ < ε k)
cos-cen-close x xb k = N , step
  where
  J : ℕ
  J = suc (2 *ℕ k)

  N₁ : ℕ
  N₁ = proj₁ (cosqW-depth-close x xb J)

  h₁ : ∀ n → N₁ ≤ℕ n
     → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq x) n) ∣
                   (0≤∣p∣ (centre x (M (cosDiaSeq x) n)))
                   (abs-centre≤two-mag x (M (cosDiaSeq x) n) xb)) n
         - centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n ∣ < ε J
  h₁ = proj₂ (cosqW-depth-close x xb J)

  N₂ : ℕ
  N₂ = proj₁ (cosDia-gap-centre x xb J)

  h₂ : ∀ n → N₂ ≤ℕ n
     → ∣ centre (cosDia x) n - cosqWAt x xb n ∣ < ε J
  h₂ = proj₂ (cosDia-gap-centre x xb J)

  N : ℕ
  N = N₁ ⊔ N₂

  step : ∀ n → N ≤ℕ n
       → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
           - centre (cosDia x) n ∣ < ε k
  step n N≤n =
    let
      c₁ : ℚ
      c₁ = centre x (M (cosDiaSeq x) n)
      c₂ : ℚ
      c₂ = centre x (M (cosDiaSeq (x +ℝ x)) n)
      W₁ : ℚ
      W₁ = centre (cosqW ∣ c₁ ∣ (0≤∣p∣ c₁)
                     (abs-centre≤two-mag x (M (cosDiaSeq x) n) xb)) n
      W₂ : ℚ
      W₂ = centre (cosqW ∣ c₂ ∣ (0≤∣p∣ c₂)
                     (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
      D : ℚ
      D = centre (cosDia x) n
      N₁≤n : N₁ ≤ℕ n
      N₁≤n = NP.≤-trans (NP.m≤m⊔n N₁ N₂) N≤n
      N₂≤n : N₂ ≤ℕ n
      N₂≤n = NP.≤-trans (NP.m≤n⊔m N₁ N₂) N≤n
      g₁a : ∣ W₁ - W₂ ∣ < ε J
      g₁a = h₁ n N₁≤n
      g₁ : ∣ W₂ - W₁ ∣ < ε J
      g₁ = ≤-<-trans (≤-reflexive (abs-swap W₂ W₁)) g₁a
      h₂' : ∣ D - W₁ ∣ < ε J
      h₂' = ≤-<-trans
              (≤-reflexive (cong (λ z → ∣ D - z ∣) (sym (cosqWAt-centre x xb n))))
              (h₂ n N₂≤n)
      g₂ : ∣ W₁ - D ∣ < ε J
      g₂ = ≤-<-trans (≤-reflexive (abs-swap W₁ D)) h₂'
      sum : ∣ W₂ - W₁ ∣ + ∣ W₁ - D ∣ < ε k
      sum = eps-add-below _ _ k g₁ g₂
    in ≤-<-trans (tri-diff W₂ W₁ D) sum

------------------------------------------------------------------------
-- The sine factor at the doubled depth
--
-- 二倍深度处的正弦因子

-- The wide sine centre at the doubled sampling depth is the centre of the
-- diagonal sine, to any tolerance.
--
-- 二倍采样深度处的宽域正弦中心等于对角正弦的中心，误差在任意容差之内。
sin-cen-close :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
          - centre (sinDia x) n ∣ < ε k)
sin-cen-close x xb k = N , step
  where
  J : ℕ
  J = suc (2 *ℕ k)

  N₁ : ℕ
  N₁ = proj₁ (sinqW-depth-close x xb J)

  N₂ : ℕ
  N₂ = proj₁ (sinDia-gap-centre x xb J)

  h₂ : ∀ n → N₂ ≤ℕ n
     → ∣ centre (sinDia x) n - sinqWAt x xb n ∣ < ε J
  h₂ = proj₂ (sinDia-gap-centre x xb J)

  N : ℕ
  N = N₁ ⊔ N₂

  step : ∀ n → N ≤ℕ n
       → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
           - centre (sinDia x) n ∣ < ε k
  step n N≤n =
    let
      c₂ : ℚ
      c₂ = centre x (M (sinDiaSeq (x +ℝ x)) n)
      W₁ : ℚ
      W₁ = centre (sinqW ∣ centre x (M (sinDiaSeq x) n) ∣
                     (0≤∣p∣ (centre x (M (sinDiaSeq x) n)))
                     (abs-centre≤two-mag x (M (sinDiaSeq x) n) xb)) n
      W₂ : ℚ
      W₂ = centre (sinqW ∣ c₂ ∣ (0≤∣p∣ c₂)
                     (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
      D : ℚ
      D = centre (sinDia x) n
      N₁≤n : N₁ ≤ℕ n
      N₁≤n = NP.≤-trans (NP.m≤m⊔n N₁ N₂) N≤n
      N₂≤n : N₂ ≤ℕ n
      N₂≤n = NP.≤-trans (NP.m≤n⊔m N₁ N₂) N≤n
      g₁a : ∣ W₁ - W₂ ∣ < ε J
      g₁a = proj₂ (sinqW-depth-close x xb J) n N₁≤n
      g₁ : ∣ W₂ - W₁ ∣ < ε J
      g₁ = ≤-<-trans (≤-reflexive (abs-swap W₂ W₁)) g₁a
      h₂' : ∣ D - W₁ ∣ < ε J
      h₂' = ≤-<-trans
              (≤-reflexive (cong (λ z → ∣ D - z ∣) (sym (sinqWAt-centre x xb n))))
              (h₂ n N₂≤n)
      g₂ : ∣ W₁ - D ∣ < ε J
      g₂ = ≤-<-trans (≤-reflexive (abs-swap W₁ D)) h₂'
      sum : ∣ W₂ - W₁ ∣ + ∣ W₁ - D ∣ < ε k
      sum = eps-add-below _ _ k g₁ g₂
    in ≤-<-trans (tri-diff W₂ W₁ D) sum

-- Doubling a unit-interval centre stays inside the width-two window.
--
-- 单位区间内的中心加倍后仍在宽度二的窗口内。
double-sum≤two : (x : RealI) (xb : mag (RealI.l (x +ℝ x)) (RealI.u (x +ℝ x)) ≤ 2ℚ) (n : ℕ)
  → ∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
      + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣ ≤ 2ℚ
double-sum≤two x xb n =
  begin≤ ∣ q + q ∣
    ≈⟨ abs-double q ⟩
    ∣ q ∣ + ∣ q ∣
    ≤⟨ +-mono-≤ q≤1 q≤1 ⟩
    1ℚ + 1ℚ
    ≈⟨ sym 2ℚ≡1+1 ⟩
    2ℚ
    ≤∎
  where
  q : ℚ
  q = centre x (M (cosDiaSeq (x +ℝ x)) n)

  q≤1 : ∣ q ∣ ≤ 1ℚ
  q≤1 = centre-half-of-double x xb n

------------------------------------------------------------------------
-- The two forms of the doubled argument
--
-- 二倍自变量的两种写法

-- The absolute sampled centre and the absolute doubled sample are the same
-- rational, so the two wide cosines have the same centres past one fixed
-- threshold.
--
-- 采样中心的绝对值与加倍样本的绝对值是同一个有理数，故两条宽域余弦在同一个
-- 固定门槛之后有相同的中心。
double-cen-align :
  (x : RealI) (xb2 : mag (RealI.l (x +ℝ x)) (RealI.u (x +ℝ x)) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW (doubleCentre x n)
                    (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n) xb2)) n
          - centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
                          + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                        (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)
                              + centre x (M (cosDiaSeq (x +ℝ x)) n)))
                        (double-sum≤two x xb2 n)) n ∣ < ε k)
double-cen-align x xb2 k = N , step
  where
  N : ℕ
  N = suc (suc (k +ℕ 1 *ℕ k +ℕ 1 *ℕ suc (k +ℕ 1 *ℕ k)))

  step : ∀ n → N ≤ℕ n
       → ∣ centre (cosqW (doubleCentre x n)
                     (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n) xb2)) n
           - centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
                           + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                         (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)
                               + centre x (M (cosDiaSeq (x +ℝ x)) n)))
                         (double-sum≤two x xb2 n)) n ∣ < ε k
  step n N≤n =
    proj₂
      (cosqW-eq (doubleCentre x n)
        ∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
          + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
        (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
        (abs-centre≤two-mag (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n) xb2)
        (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)
              + centre x (M (cosDiaSeq (x +ℝ x)) n)))
        (double-sum≤two x xb2 n)
        (doubleCentre-eq x n)
        k)
      n N≤n

------------------------------------------------------------------------
-- The squared base at the doubled depth
--
-- 二倍深度处的平方底

-- The square of the wide cosine centre at the doubled depth is the square
-- of the diagonal centre, to any tolerance.
--
-- 二倍深度处宽域余弦中心的平方等于对角中心之平方，误差在任意容差之内。
sq-cos-close :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
            * centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                        (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                        (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
          - centre (cosDia x) n * centre (cosDia x) n ∣ < ε k)
sq-cos-close x xb k = N₁ , step
  where
  J : ℕ
  J = ε-level k

  C : ℚ
  C = 1ℚ + (1ℚ + 1ℚ)

  0≤C : 0ℚ ≤ C
  0≤C = +-mono-≤ 0≤1 (+-mono-≤ 0≤1 0≤1)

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
  N₁ = proj₁ (cos-cen-close x xb j)

  h₁ : ∀ n → N₁ ≤ℕ n
     → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                   (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                   (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
         - centre (cosDia x) n ∣ < ε j
  h₁ = proj₂ (cos-cen-close x xb j)

  step : ∀ n → N₁ ≤ℕ n
       → ∣ centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
             * centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                         (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                         (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n
           - centre (cosDia x) n * centre (cosDia x) n ∣ < ε k
  step n N≤n =
    let
      q : ℚ
      q = centre x (M (cosDiaSeq (x +ℝ x)) n)
      0≤q : 0ℚ ≤ ∣ q ∣
      0≤q = 0≤∣p∣ q
      q≤2 : ∣ q ∣ ≤ 2ℚ
      q≤2 = abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb
      W : ℚ
      W = centre (cosqW ∣ q ∣ 0≤q q≤2) n
      c : ℚ
      c = centre (cosDia x) n
      0≤εj : 0ℚ ≤ ε j
      0≤εj = <⇒≤ (0<ε j)
      0≤εJ : 0ℚ ≤ ε J
      0≤εJ = <⇒≤ (0<ε J)
      W≤1 : ∣ W ∣ ≤ 1ℚ
      W≤1 = centre-mag-cosqW ∣ q ∣ 0≤q q≤2 n
      diff≤ : ∣ W - c ∣ ≤ ε j
      diff≤ = <⇒≤ (h₁ n N≤n)
      mid : ℚ
      mid = 1ℚ + (1ℚ + ε j)
      0≤mid : 0ℚ ≤ mid
      0≤mid = +-mono-≤ 0≤1 (+-mono-≤ 0≤1 0≤εj)
      mid≤C : mid ≤ C
      mid≤C = +-mono-≤ (≤-refl {1ℚ}) (+-mono-≤ (≤-refl {1ℚ}) (ε-≤-1 j))
      t₁ : ∣ W * W - c * c ∣ ≤ ε j * mid
      t₁ = sq-gap W c 1ℚ (ε j) W≤1 diff≤
      t₂ : ε j * mid ≤ ε j * C
      t₂ = *-mono-≤-nonNeg 0≤εj (≤-refl {ε j}) 0≤mid mid≤C
      t₃ : ε j * C ≤ embed (suc b) * ε j
      t₃ = ≤-trans (≤-reflexive (*-comm (ε j) C))
             (*-mono-≤-nonNeg 0≤C C≤sb 0≤εj (≤-refl {ε j}))
      main≤ : ∣ W * W - c * c ∣ ≤ ε J + (ε J + ε J)
      main≤ = begin≤ ∣ W * W - c * c ∣
        ≤⟨ t₁ ⟩
        ε j * mid
        ≤⟨ t₂ ⟩
        ε j * C
        ≤⟨ t₃ ⟩
        embed (suc b) * ε j
        ≤⟨ <⇒≤ bεj ⟩
        ε J
        ≤⟨ le-plus (ε J) (ε J + ε J) (+-mono-≤ 0≤εJ 0≤εJ) ⟩
        ε J + (ε J + ε J)
        ≤∎
    in ≤-<-trans main≤ (three-parts k)

------------------------------------------------------------------------
-- The squared base at the doubled depth, sine side
--
-- 二倍深度处的平方底（正弦侧）

-- The square of the wide sine centre at the doubled depth is the square of
-- the diagonal sine centre, to any tolerance.
--
-- 二倍深度处宽域正弦中心的平方等于对角正弦中心之平方，误差在任意容差之内。
sq-sin-close :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
            * centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                        (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                        (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
          - centre (sinDia x) n * centre (sinDia x) n ∣ < ε k)
sq-sin-close x xb k = N₁ , step
  where
  J : ℕ
  J = ε-level k

  C : ℚ
  C = 2ℚ + (2ℚ + 1ℚ)


  0≤C : 0ℚ ≤ C
  0≤C = +-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤1)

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
  N₁ = proj₁ (sin-cen-close x xb j)

  h₁ : ∀ n → N₁ ≤ℕ n
     → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                   (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                   (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
         - centre (sinDia x) n ∣ < ε j
  h₁ = proj₂ (sin-cen-close x xb j)

  step : ∀ n → N₁ ≤ℕ n
       → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                     (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                     (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
             * centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ x)) n) ∣
                         (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ x)) n)))
                         (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n
           - centre (sinDia x) n * centre (sinDia x) n ∣ < ε k
  step n N≤n =
    let
      q : ℚ
      q = centre x (M (sinDiaSeq (x +ℝ x)) n)
      0≤q : 0ℚ ≤ ∣ q ∣
      0≤q = 0≤∣p∣ q
      q≤2 : ∣ q ∣ ≤ 2ℚ
      q≤2 = abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb
      W : ℚ
      W = centre (sinqW ∣ q ∣ 0≤q q≤2) n
      c : ℚ
      c = centre (sinDia x) n
      0≤εj : 0ℚ ≤ ε j
      0≤εj = <⇒≤ (0<ε j)
      0≤εJ : 0ℚ ≤ ε J
      0≤εJ = <⇒≤ (0<ε J)
      W≤2 : ∣ W ∣ ≤ 2ℚ
      W≤2 = centre-mag-sinqW ∣ q ∣ 0≤q q≤2 n
      diff≤ : ∣ W - c ∣ ≤ ε j
      diff≤ = <⇒≤ (h₁ n N≤n)
      mid : ℚ
      mid = 2ℚ + (2ℚ + ε j)
      0≤mid : 0ℚ ≤ mid
      0≤mid = +-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤εj)
      mid≤C : mid ≤ C
      mid≤C = +-mono-≤ (≤-refl {2ℚ}) (+-mono-≤ (≤-refl {2ℚ}) (ε-≤-1 j))
      t₁ : ∣ W * W - c * c ∣ ≤ ε j * mid
      t₁ = sq-gap W c 2ℚ (ε j) W≤2 diff≤
      t₂ : ε j * mid ≤ ε j * C
      t₂ = *-mono-≤-nonNeg 0≤εj (≤-refl {ε j}) 0≤mid mid≤C
      t₃ : ε j * C ≤ embed (suc b) * ε j
      t₃ = ≤-trans (≤-reflexive (*-comm (ε j) C))
             (*-mono-≤-nonNeg 0≤C C≤sb 0≤εj (≤-refl {ε j}))
      main≤ : ∣ W * W - c * c ∣ ≤ ε J + (ε J + ε J)
      main≤ = begin≤ ∣ W * W - c * c ∣
        ≤⟨ t₁ ⟩
        ε j * mid
        ≤⟨ t₂ ⟩
        ε j * C
        ≤⟨ t₃ ⟩
        embed (suc b) * ε j
        ≤⟨ <⇒≤ bεj ⟩
        ε J
        ≤⟨ le-plus (ε J) (ε J + ε J) (+-mono-≤ 0≤εJ 0≤εJ) ⟩
        ε J + (ε J + ε J)
        ≤∎
    in ≤-<-trans main≤ (three-parts k)

------------------------------------------------------------------------
-- The doubled absolute centre and its wide cosine
--
-- 加倍的绝对中心与其宽域余弦

-- The doubled absolute centre stays inside the width-two window.
--
-- 加倍的绝对中心仍在宽度二的窗口内。
abs-sum≤two : (x : RealI) (xb : mag (RealI.l (x +ℝ x)) (RealI.u (x +ℝ x)) ≤ 2ℚ) (n : ℕ)
  → ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
    + ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣ ≤ 2ℚ
abs-sum≤two x xb n =
  begin≤ ∣ q ∣ + ∣ q ∣
    ≤⟨ +-mono-≤ q≤1 q≤1 ⟩
    1ℚ + 1ℚ
    ≈⟨ sym 2ℚ≡1+1 ⟩
    2ℚ
    ≤∎
  where
  q : ℚ
  q = centre x (M (cosDiaSeq (x +ℝ x)) n)

  q≤1 : ∣ q ∣ ≤ 1ℚ
  q≤1 = centre-half-of-double x xb n

-- The doubled cosine centre is the wide cosine centre at the doubled
-- absolute centre, to any accuracy. The two arguments are the absolute
-- sampled centre and its doubled form, which agree after the moved sign is
-- absorbed by the even cosine.
--
-- 加倍后的余弦中心即二倍绝对中心处的宽域余弦中心，误差在任意精度之内。两个自
-- 变量分别是采样中心的绝对值与其加倍形，移动的符号被偶余弦吸收后二者一致。
cosqW-double-align :
  (x : RealI) (xb2 : mag (RealI.l (x +ℝ x)) (RealI.u (x +ℝ x)) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW (doubleCentre x n)
                    (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-centre≤two-mag (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n) xb2)) n
          - centre (cosqW (∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                          + ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣)
                        (0≤double-abs (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                        (abs-sum≤two x xb2 n)) n ∣ < ε k)
cosqW-double-align x xb2 k = N , step
  where
  K : ℕ
  K = suc (2 *ℕ k)

  N₁ : ℕ
  N₁ = proj₁ (double-cen-align x xb2 K)

  N₂ : ℕ
  N₂ = suc (suc (K +ℕ 1 *ℕ K +ℕ 1 *ℕ suc (K +ℕ 1 *ℕ K)))

  N : ℕ
  N = N₁ ⊔ N₂

  A : ℕ → ℚ
  A n = centre (cosqW (doubleCentre x n)
                (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
                (abs-centre≤two-mag (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n) xb2)) n

  B : ℕ → ℚ
  B n = centre (cosqW ∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
                      + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                    (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)
                          + centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (double-sum≤two x xb2 n)) n

  C : ℕ → ℚ
  C n = centre (cosqW (∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                      + ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣)
                    (0≤double-abs (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-sum≤two x xb2 n)) n

  g₁ : (n : ℕ) → N ≤ℕ n → ∣ A n - B n ∣ < ε K
  g₁ n N≤n =
    proj₂ (double-cen-align x xb2 K) n
      (NP.≤-trans (NP.m≤m⊔n N₁ N₂) N≤n)

  g₂ : (n : ℕ) → N ≤ℕ n → ∣ B n - C n ∣ < ε K
  g₂ n N≤n =
    proj₂ (cosqW-eq (∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
                    + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣)
                    (∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
                    + ∣ centre x (M (cosDiaSeq (x +ℝ x)) n) ∣)
            (0≤∣p∣ (centre x (M (cosDiaSeq (x +ℝ x)) n)
                  + centre x (M (cosDiaSeq (x +ℝ x)) n)))
            (double-sum≤two x xb2 n)
            (0≤double-abs (centre x (M (cosDiaSeq (x +ℝ x)) n)))
            (abs-sum≤two x xb2 n)
            (abs-double (centre x (M (cosDiaSeq (x +ℝ x)) n)))
            K) n
      (NP.≤-trans (NP.m≤n⊔m N₁ N₂) N≤n)

  step : ∀ n → N ≤ℕ n → ∣ A n - C n ∣ < ε k
  step n N≤n =
    ≤-<-trans (tri-diff (A n) (B n) (C n))
      (eps-add-below _ _ k (g₁ n N≤n) (g₂ n N≤n))

------------------------------------------------------------------------
-- Cross sampling: the sine branch at the cosine sample
--
-- 交叉采样：余弦样本处的正弦支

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

-- The cosine sample stays inside the unit window whenever the sampled
-- real does.
--
-- 采样实数在单位窗内时，余弦样本也在单位窗内。
cosSample≤1 : (x : RealI) (xb1 : mag (RealI.l x) (RealI.u x) ≤ 1ℚ) (n : ℕ)
  → cosSample x n ≤ 1ℚ
cosSample≤1 x xb1 n =
  ≤-trans (centre-abs≤mag x (M (cosDiaSeq (x +ℝ x)) n)) xb1

-- The sine sample stays inside the unit window whenever the sampled real
-- does.
--
-- 采样实数在单位窗内时，正弦样本也在单位窗内。
sinSample≤1 : (x : RealI) (xb1 : mag (RealI.l x) (RealI.u x) ≤ 1ℚ) (n : ℕ)
  → sinSample x n ≤ 1ℚ
sinSample≤1 x xb1 n =
  ≤-trans (centre-abs≤mag x (M (sinDiaSeq (x +ℝ x)) n)) xb1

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

------------------------------------------------------------------------
-- The doubling brick on the assembly's own proof terms
--
-- 装配证明项上的倍增分解件

-- The doubling brick carries over to the two-window proofs used elsewhere
-- in the assembly: the outer window is the same, and the two inner factors
-- are moved onto the unit-window proofs by the alignment bounds at a
-- scaled level.
--
-- 倍增分解件可搬到装配其余部分所用的宽二证明上：外层窗口相同，两个内层因子
-- 由缩放层上的对齐界搬到单位窗证明上。
cosqW-double-ctx :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (xb1 : mag (RealI.l x) (RealI.u x) ≤ 1ℚ)
  (xb2 : mag (RealI.l (x +ℝ x)) (RealI.u (x +ℝ x)) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW (cosSample x n + cosSample x n)
                    (0≤double-abs (centre x (M (cosDiaSeq (x +ℝ x)) n)))
                    (abs-sum≤two x xb2 n)) n
          - (centre (cosqW (cosSample x n)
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
                    (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n) ∣
        < ε k)
cosqW-double-ctx x xb xb1 xb2 k = N , step
  where
  J : ℕ
  J = ε-level k

  Cw : ℚ
  Cw = 2ℚ + (2ℚ + 1ℚ)

  0≤Cw : 0ℚ ≤ Cw
  0≤Cw = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
           (+-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤1))

  b : ℕ
  b = proj₁ (bound-w Cw 0≤Cw)

  Cw≤b : Cw ≤ embed b
  Cw≤b = proj₂ (bound-w Cw 0≤Cw)

  Cw≤sb : Cw ≤ embed (suc b)
  Cw≤sb = ≤-trans Cw≤b (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  j : ℕ
  j = proj₁ (ε-scale b J)

  bεj : embed (suc b) * ε j < ε J
  bεj = proj₂ (ε-scale b J)

  δ : ℚ
  δ = ε j

  0≤δ : 0ℚ ≤ δ
  0≤δ = <⇒≤ (0<ε j)

  qc : ℕ → ℚ
  qc n = centre x (M (cosDiaSeq (x +ℝ x)) n)

  cO : ℕ → ℚ
  cO n = centre (cosqW (cosSample x n) (0≤∣p∣ (qc n))
                  (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n

  cU : ℕ → ℚ
  cU n = centre (cosqW (cosSample x n) (0≤∣p∣ (qc n))
                  (unit≤2 (cosSample x n) (cosSample≤1 x xb1 n))) n

  dO : ℕ → ℚ
  dO n = centre (sinqW (cosSample x n) (0≤∣p∣ (qc n))
                  (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n

  dU : ℕ → ℚ
  dU n = centre (sinqW (cosSample x n) (0≤∣p∣ (qc n))
                  (unit≤2 (cosSample x n) (cosSample≤1 x xb1 n))) n

  Ct : ℕ → ℚ
  Ct n = centre (cosqW (cosSample x n + cosSample x n)
                  (0≤double-abs (qc n)) (abs-sum≤two x xb2 n)) n

  uu : ℕ → ℚ
  uu n = cU n * cU n - dU n * dU n

  oo : ℕ → ℚ
  oo n = cO n * cO n - dO n * dO n

  cosWide : ℚ
  cosWide = 1ℚ + (1ℚ + δ)

  sinWide : ℚ
  sinWide = 2ℚ + (2ℚ + δ)

  0≤cosWide : 0ℚ ≤ cosWide
  0≤cosWide = +-mono-≤ 0≤1 (+-mono-≤ 0≤1 0≤δ)

  0≤sinWide : 0ℚ ≤ sinWide
  0≤sinWide = +-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤δ)

  cosWide≤Cw : cosWide ≤ Cw
  cosWide≤Cw =
    +-mono-≤ 1≤2ℚ (+-mono-≤ 1≤2ℚ (≤-trans (ε-≤-1 j) (≤-refl {1ℚ})))

  sinWide≤Cw : sinWide ≤ Cw
  sinWide≤Cw = +-mono-≤ (≤-refl {2ℚ}) (+-mono-≤ (≤-refl {2ℚ}) (ε-≤-1 j))

  tail : δ * Cw ≤ embed (suc b) * ε j
  tail = ≤-trans (≤-reflexive (*-comm δ Cw))
           (*-mono-≤-nonNeg 0≤Cw Cw≤sb 0≤δ (≤-refl {δ}))

  cMid : δ * cosWide ≤ δ * Cw
  cMid = *-mono-≤-nonNeg 0≤δ (≤-refl {δ}) 0≤cosWide cosWide≤Cw

  cBound : δ * cosWide ≤ embed (suc b) * ε j
  cBound = ≤-trans cMid tail

  sMid : δ * sinWide ≤ δ * Cw
  sMid = *-mono-≤-nonNeg 0≤δ (≤-refl {δ}) 0≤sinWide sinWide≤Cw

  sBound : δ * sinWide ≤ embed (suc b) * ε j
  sBound = ≤-trans sMid tail

  NB : ℕ
  NB = proj₁ (cosqW-double-centre-wide J)

  NL : ℕ
  NL = suc (cosW-mod (ε-level j))

  N : ℕ
  N = NB ⊔ NL

  NB≤ : NB ≤ℕ N
  NB≤ = NP.m≤m⊔n NB NL

  NL≤ : NL ≤ℕ N
  NL≤ = NP.m≤n⊔m NB NL

  hB : ∀ n → NB ≤ℕ n → ∣ Ct n - uu n ∣ < ε J
  hB n NB≤n =
    proj₂ (cosqW-double-centre-wide J) (cosSample x n)
      (0≤∣p∣ (qc n)) (cosSample≤1 x xb1 n)
      (0≤double-abs (qc n)) (abs-sum≤two x xb2 n) n NB≤n

  cAlign : ∀ n → NL ≤ℕ n → ∣ cO n - cU n ∣ < ε j
  cAlign n NL≤n =
    proj₂ (cosqW-proof-align (cosSample x n) (0≤∣p∣ (qc n))
      (cosSample≤1 x xb1 n) (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb) j)
      n NL≤n

  sAlign : ∀ n → NL ≤ℕ n → ∣ dO n - dU n ∣ < ε j
  sAlign n NL≤n =
    proj₂ (sinqW-proof-align (cosSample x n) (0≤∣p∣ (qc n))
      (cosSample≤1 x xb1 n) (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb) j)
      n NL≤n

  dc : ∀ n → NL ≤ℕ n → ∣ cU n - cO n ∣ ≤ δ
  dc n NL≤n =
    ≤-trans (≤-reflexive (abs-swap (cU n) (cO n))) (<⇒≤ (cAlign n NL≤n))

  ds : ∀ n → NL ≤ℕ n → ∣ dU n - dO n ∣ ≤ δ
  ds n NL≤n =
    ≤-trans (≤-reflexive (abs-swap (dU n) (dO n))) (<⇒≤ (sAlign n NL≤n))

  magC : ∀ n → ∣ cU n ∣ ≤ 1ℚ
  magC n =
    centre-mag-cosqW (cosSample x n) (0≤∣p∣ (qc n))
      (unit≤2 (cosSample x n) (cosSample≤1 x xb1 n)) n

  magD : ∀ n → ∣ dU n ∣ ≤ 2ℚ
  magD n =
    centre-mag-sinqW (cosSample x n) (0≤∣p∣ (qc n))
      (unit≤2 (cosSample x n) (cosSample≤1 x xb1 n)) n

  cRaw : ∀ n → NL ≤ℕ n → ∣ cU n * cU n - cO n * cO n ∣ ≤ embed (suc b) * ε j
  cRaw n NL≤n = ≤-trans (sq-gap (cU n) (cO n) 1ℚ δ (magC n) (dc n NL≤n)) cBound

  sRaw : ∀ n → NL ≤ℕ n → ∣ dU n * dU n - dO n * dO n ∣ ≤ embed (suc b) * ε j
  sRaw n NL≤n = ≤-trans (sq-gap (dU n) (dO n) 2ℚ δ (magD n) (ds n NL≤n)) sBound

  sC : ∀ n → NL ≤ℕ n → ∣ cU n * cU n - cO n * cO n ∣ ≤ ε J
  sC n NL≤n = ≤-trans (cRaw n NL≤n) (<⇒≤ bεj)

  sD : ∀ n → NL ≤ℕ n → ∣ dU n * dU n - dO n * dO n ∣ ≤ ε J
  sD n NL≤n = ≤-trans (sRaw n NL≤n) (<⇒≤ bεj)

  pair≤ : ∀ n → N ≤ℕ n → ∣ uu n - oo n ∣ ≤ ε J + ε J
  pair≤ n N≤n =
    ≤-trans
      (diff-diff-le (cU n * cU n) (dU n * dU n) (cO n * cO n) (dO n * dO n))
      (+-mono-≤ (sC n (NP.≤-trans NL≤ N≤n)) (sD n (NP.≤-trans NL≤ N≤n)))
  main≤ : ∀ n → N ≤ℕ n → ∣ Ct n - oo n ∣ ≤ ε J + (ε J + ε J)
  main≤ n N≤n =
    ≤-trans (tri-diff (Ct n) (uu n) (oo n))
      (+-mono-≤ (<⇒≤ (hB n (NP.≤-trans NB≤ N≤n))) (pair≤ n N≤n))

  step : ∀ n → N ≤ℕ n → ∣ Ct n - oo n ∣ < ε k
  step n N≤n = ≤-<-trans (main≤ n N≤n) (three-parts k)

------------------------------------------------------------------------
-- The point-layer double angle of the diagonal cosine
--
-- 对角余弦的点层倍角

-- The diagonal cosine of the doubled argument differs from the difference
-- of the squared diagonal centres by an arbitrarily small gap: the four
-- assembled gaps and the two square gaps are summed at a scaled level and
-- folded in two rounds by the three-piece budget.
--
-- 二倍自变量的对角余弦与两个对角中心平方之差相差任意小的量：四段已装配的差界
-- 与两段平方差在缩放层上求和，再由三份预算折两层。

cos-dia-double-pt :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (xb1 : mag (RealI.l x) (RealI.u x) ≤ 1ℚ)
  (xb2 : mag (RealI.l (x +ℝ x)) (RealI.u (x +ℝ x)) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia (x +ℝ x)) n
          - (centre (cosDia x) n * centre (cosDia x) n
             - centre (sinDia x) n * centre (sinDia x) n) ∣ < ε k)
cos-dia-double-pt x xb xb1 xb2 k = N , step
  where
  K : ℕ
  K = suc (2 *ℕ k)

  J : ℕ
  J = suc (2 *ℕ suc (2 *ℕ K))

  qc : ℕ → ℚ
  qc n = centre x (M (cosDiaSeq (x +ℝ x)) n)

  qs : ℕ → ℚ
  qs n = centre x (M (sinDiaSeq (x +ℝ x)) n)

  X0 : ℕ → ℚ
  X0 n = centre (cosDia (x +ℝ x)) n

  X1 : ℕ → ℚ
  X1 n = centre (cosqW (doubleCentre x n)
                (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
                (abs-centre≤two-mag (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n) xb2)) n

  X2 : ℕ → ℚ
  X2 n = centre (cosqW (cosSample x n + cosSample x n)
                (0≤double-abs (qc n)) (abs-sum≤two x xb2 n)) n

  cOn : ℕ → ℚ
  cOn n = centre (cosqW (cosSample x n) (0≤∣p∣ (qc n))
                   (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n

  dOn : ℕ → ℚ
  dOn n = centre (sinqW (cosSample x n) (0≤∣p∣ (qc n))
                   (abs-centre≤two-mag x (M (cosDiaSeq (x +ℝ x)) n) xb)) n

  dSn : ℕ → ℚ
  dSn n = centre (sinqW (sinSample x n) (0≤∣p∣ (qs n))
                   (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ x)) n) xb)) n

  Pn Qn : ℕ → ℚ
  Pn n = centre (cosDia x) n
  Qn n = centre (sinDia x) n

  X3 : ℕ → ℚ
  X3 n = cOn n * cOn n - dOn n * dOn n

  X4 : ℕ → ℚ
  X4 n = cOn n * cOn n - dSn n * dSn n

  X5 : ℕ → ℚ
  X5 n = Pn n * Pn n - Qn n * Qn n

  d1 d2 d3 d4 d5 d6 : ℕ → ℚ
  d1 n = ∣ X0 n - X1 n ∣
  d2 n = ∣ X1 n - X2 n ∣
  d3 n = ∣ X2 n - X3 n ∣
  d4 n = ∣ X3 n - X4 n ∣
  d5 n = ∣ cOn n * cOn n - Pn n * Pn n ∣
  d6 n = ∣ dSn n * dSn n - Qn n * Qn n ∣

  w1 = cosDia-gap-double x xb2 J
  w2 = cosqW-double-align x xb2 J
  w3 = cosqW-double-ctx x xb xb1 xb2 J
  w4 = prod-reindex x xb J
  w5 = sq-cos-close x xb J
  w6 = sq-sin-close x xb J

  N1 N2 N3 N4 N5 N6 : ℕ
  N1 = proj₁ w1
  N2 = proj₁ w2
  N3 = proj₁ w3
  N4 = proj₁ w4
  N5 = proj₁ w5
  N6 = proj₁ w6

  R5 R4 R3 R2 : ℕ
  R5 = N5 ⊔ N6
  R4 = N4 ⊔ R5
  R3 = N3 ⊔ R4
  R2 = N2 ⊔ R3

  N : ℕ
  N = N1 ⊔ R2

  N1≤ : N1 ≤ℕ N
  N1≤ = NP.m≤m⊔n N1 R2

  R2≤ : R2 ≤ℕ N
  R2≤ = NP.m≤n⊔m N1 R2

  R3≤R2 : R3 ≤ℕ R2
  R3≤R2 = NP.m≤n⊔m N2 R3

  R4≤R3 : R4 ≤ℕ R3
  R4≤R3 = NP.m≤n⊔m N3 R4

  R5≤R4 : R5 ≤ℕ R4
  R5≤R4 = NP.m≤n⊔m N4 R5

  N6≤R5 : N6 ≤ℕ R5
  N6≤R5 = NP.m≤n⊔m N5 N6

  R3≤ : R3 ≤ℕ N
  R3≤ = NP.≤-trans R3≤R2 R2≤

  R4≤ : R4 ≤ℕ N
  R4≤ = NP.≤-trans R4≤R3 R3≤

  R5≤ : R5 ≤ℕ N
  R5≤ = NP.≤-trans R5≤R4 R4≤

  N2≤ : N2 ≤ℕ N
  N2≤ = NP.≤-trans (NP.m≤m⊔n N2 R3) R2≤

  N3≤ : N3 ≤ℕ N
  N3≤ = NP.≤-trans (NP.m≤m⊔n N3 R4) R3≤

  N4≤ : N4 ≤ℕ N
  N4≤ = NP.≤-trans (NP.m≤m⊔n N4 R5) R4≤

  N5≤ : N5 ≤ℕ N
  N5≤ = NP.≤-trans (NP.m≤m⊔n N5 N6) R5≤

  N6≤ : N6 ≤ℕ N
  N6≤ = NP.≤-trans N6≤R5 R5≤

  h1 : ∀ n → N ≤ℕ n → d1 n < ε J
  h1 n N≤n = proj₂ w1 n (NP.≤-trans N1≤ N≤n)

  h2 : ∀ n → N ≤ℕ n → d2 n < ε J
  h2 n N≤n = proj₂ w2 n (NP.≤-trans N2≤ N≤n)

  h3 : ∀ n → N ≤ℕ n → d3 n < ε J
  h3 n N≤n = proj₂ w3 n (NP.≤-trans N3≤ N≤n)

  h4 : ∀ n → N ≤ℕ n → d4 n < ε J
  h4 n N≤n = proj₂ w4 n (NP.≤-trans N4≤ N≤n)

  h5 : ∀ n → N ≤ℕ n → d5 n < ε J
  h5 n N≤n = proj₂ w5 n (NP.≤-trans N5≤ N≤n)

  h6 : ∀ n → N ≤ℕ n → d6 n < ε J
  h6 n N≤n = proj₂ w6 n (NP.≤-trans N6≤ N≤n)

  leftB : ∀ n → ∣ X0 n - X3 n ∣ ≤ d1 n + (d2 n + d3 n)
  leftB n =
    ≤-trans (tri-diff (X0 n) (X1 n) (X3 n))
      (+-mono-≤ (≤-refl {d1 n}) (tri-diff (X1 n) (X2 n) (X3 n)))

  rightB : ∀ n → ∣ X3 n - X5 n ∣ ≤ d4 n + (d5 n + d6 n)
  rightB n =
    ≤-trans (tri-diff (X3 n) (X4 n) (X5 n))
      (+-mono-≤ (≤-refl {d4 n})
        (diff-diff-le (cOn n * cOn n) (dSn n * dSn n)
                      (Pn n * Pn n) (Qn n * Qn n)))

  boundAll : ∀ n → ∣ X0 n - X5 n ∣
      ≤ (d1 n + (d2 n + d3 n)) + (d4 n + (d5 n + d6 n))
  boundAll n =
    ≤-trans (tri-diff (X0 n) (X3 n) (X5 n)) (+-mono-≤ (leftB n) (rightB n))

  part1 : ∀ n → N ≤ℕ n → d1 n + (d2 n + d3 n) < ε K
  part1 n N≤n =
    sum3-below (d1 n) (d2 n) (d3 n) K (h1 n N≤n) (h2 n N≤n) (h3 n N≤n)

  part2 : ∀ n → N ≤ℕ n → d4 n + (d5 n + d6 n) < ε K
  part2 n N≤n =
    sum3-below (d4 n) (d5 n) (d6 n) K (h4 n N≤n) (h5 n N≤n) (h6 n N≤n)

  step : ∀ n → N ≤ℕ n
      → ∣ centre (cosDia (x +ℝ x)) n
          - (centre (cosDia x) n * centre (cosDia x) n
             - centre (sinDia x) n * centre (sinDia x) n) ∣ < ε k
  step n N≤n =
    ≤-<-trans (boundAll n)
      (eps-add-below (d1 n + (d2 n + d3 n)) (d4 n + (d5 n + d6 n)) k
        (part1 n N≤n) (part2 n N≤n))

------------------------------------------------------------------------
-- The double angle on the real level
--
-- 实数层倍角

-- The diagonal cosine of the doubled argument equals the sum of the squared
-- diagonal cosines with the squared diagonal sign flipped: the point-layer
-- identity is transported across the centre gap of the two products, and the
-- three pieces are folded by the three-piece budget.
--
-- 二倍自变量的对角余弦等于对角余弦平方与对角正弦平方之差：点层恒等式经两个
-- 乘积的中心差搬运，三份小量由三份预算折层。

cos-dia-double :
  (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (xb1 : mag (RealI.l x) (RealI.u x) ≤ 1ℚ)
  (xb2 : mag (RealI.l (x +ℝ x)) (RealI.u (x +ℝ x)) ≤ 2ℚ)
  → cosDia (x +ℝ x) ≈ℝ ((cosDia x *ℝ cosDia x) -ℝ (sinDia x *ℝ sinDia x))
cos-dia-double x xb xb1 xb2 k = N , step
  where
  L : ℕ
  L = ε-level k

  Mb : ℚ
  Mb = bound (cosDia x)

  0≤Mb : 0ℚ ≤ Mb
  0≤Mb = 0≤bound (cosDia x)

  Ms : ℚ
  Ms = bound (sinDia x)

  0≤Ms : 0ℚ ≤ Ms
  0≤Ms = 0≤bound (sinDia x)

  magc : ∀ m → ∣ centre (cosDia x) m ∣ ≤ Mb
  magc m = centre-abs≤bound (cosDia x) m

  mags : ∀ m → ∣ centre (sinDia x) m ∣ ≤ Ms
  mags m = centre-abs≤bound (sinDia x) m

  w0 = cos-dia-double-pt x xb xb1 xb2 L
  w1 = centre-product-gap-mag (cosDia x) (cosDia x) Mb Mb 0≤Mb 0≤Mb magc magc L
  w2 = centre-product-gap-mag (sinDia x) (sinDia x) Ms Ms 0≤Ms 0≤Ms mags mags L

  N0 N1 N2 : ℕ
  N0 = proj₁ w0
  N1 = proj₁ w1
  N2 = proj₁ w2

  R : ℕ
  R = N1 ⊔ N2

  N : ℕ
  N = N0 ⊔ R

  N0≤ : N0 ≤ℕ N
  N0≤ = NP.m≤m⊔n N0 R

  R≤ : R ≤ℕ N
  R≤ = NP.m≤n⊔m N0 R

  N1≤R : N1 ≤ℕ R
  N1≤R = NP.m≤m⊔n N1 N2

  N2≤R : N2 ≤ℕ R
  N2≤R = NP.m≤n⊔m N1 N2

  N1≤ : N1 ≤ℕ N
  N1≤ = NP.≤-trans N1≤R R≤

  N2≤ : N2 ≤ℕ N
  N2≤ = NP.≤-trans N2≤R R≤

  A c s P1 P2 B C : ℕ → ℚ
  A n = centre (cosDia (x +ℝ x)) n
  c n = centre (cosDia x) n
  s n = centre (sinDia x) n
  P1 n = centre (cosDia x *ℝ cosDia x) n
  P2 n = centre (sinDia x *ℝ sinDia x) n
  B n = c n * c n - s n * s n
  C n = P1 n - P2 n

  g0 : ∀ n → N ≤ℕ n → ∣ A n - B n ∣ < ε L
  g0 n N≤n = proj₂ w0 n (NP.≤-trans N0≤ N≤n)

  g1 : ∀ n → N ≤ℕ n → ∣ P1 n - c n * c n ∣ < ε L
  g1 n N≤n = proj₂ w1 n (NP.≤-trans N1≤ N≤n)

  g2 : ∀ n → N ≤ℕ n → ∣ P2 n - s n * s n ∣ < ε L
  g2 n N≤n = proj₂ w2 n (NP.≤-trans N2≤ N≤n)

  swapc : ∀ n → ∣ c n * c n - P1 n ∣ ≡ ∣ P1 n - c n * c n ∣
  swapc n = abs-swap (c n * c n) (P1 n)

  swaps : ∀ n → ∣ s n * s n - P2 n ∣ ≡ ∣ P2 n - s n * s n ∣
  swaps n = abs-swap (s n * s n) (P2 n)

  inner : ∀ n → ∣ B n - C n ∣
      ≤ ∣ P1 n - c n * c n ∣ + ∣ P2 n - s n * s n ∣
  inner n =
    ≤-trans
      (diff-diff-le (c n * c n) (s n * s n) (P1 n) (P2 n))
      (+-mono-≤ (≤-reflexive (swapc n)) (≤-reflexive (swaps n)))

  bound3 : ∀ n → ∣ A n - C n ∣
      ≤ ∣ A n - B n ∣ + (∣ P1 n - c n * c n ∣ + ∣ P2 n - s n * s n ∣)
  bound3 n =
    ≤-trans (tri-diff (A n) (B n) (C n))
      (+-mono-≤ (≤-refl {∣ A n - B n ∣}) (inner n))

  subEq : ∀ n → centre ((cosDia x *ℝ cosDia x) -ℝ (sinDia x *ℝ sinDia x)) n ≡ C n
  subEq n = centre-sub (cosDia x *ℝ cosDia x) (sinDia x *ℝ sinDia x) n

  boundAll : ∀ n →
      ∣ A n
        - centre ((cosDia x *ℝ cosDia x) -ℝ (sinDia x *ℝ sinDia x)) n ∣
      ≤ ∣ A n - B n ∣ + (∣ P1 n - c n * c n ∣ + ∣ P2 n - s n * s n ∣)
  boundAll n =
    ≤-trans
      (≤-reflexive (cong (λ z → ∣ A n - z ∣) (subEq n)))
      (bound3 n)

  step : ∀ n → N ≤ℕ n
      → ∣ centre (cosDia (x +ℝ x)) n
          - centre ((cosDia x *ℝ cosDia x) -ℝ (sinDia x *ℝ sinDia x)) n ∣ < ε k
  step n N≤n =
    ≤-<-trans (boundAll n)
      (sum3-below (∣ A n - B n ∣) (∣ P1 n - c n * c n ∣) (∣ P2 n - s n * s n ∣)
        k (g0 n N≤n) (g1 n N≤n) (g2 n N≤n))
