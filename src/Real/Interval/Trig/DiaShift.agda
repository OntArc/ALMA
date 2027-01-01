------------------------------------------------------------------------
-- The product law of a shift, at close range and at the embedded rational
--
-- 平移的乘积律：近距离与嵌入有理数两处
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaShift where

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

open import Real using (embed; 2ℚ; embed-mono-≤; ε; 0<ε; module CauchySeq)
open import Real.Archimedean using (ε-scale)
open import Real.CauchyToInterval using (M; point)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.AbsMul using (abs-lip)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_)
open import Real.Interval.Bounded using (0≤bound; bound)
open import Real.Interval.Equiv using (≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; abs-swap; tri-diff; le-plus)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Limit using (centre-product-gap-mag; sum3-below)
open import Real.Interval.Node using (centre-sub)
open import Real.Interval.Rational using (mag)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤⟨_⟩<[_]; _≤∎)
open import Real.Interval.Trig.CosAddGap using (diff-diff-le)
open import Real.Interval.Trig.CosDiaClose using
  (cosDia-gap-centre; cosqW-centre-gap; cosqWAt; cosqWAt-centre; dia-lb
  ; three-parts)
open import Real.Interval.Trig.CosDiag using (cosDia; cosDiaSeq)
open import Real.Interval.Trig.CosDiagBound using
  (cosDiaSumConst; 0≤cosDiaSumConst)
open import Real.Interval.Trig.CosDiagCong using (cosDia-cong)
open import Real.Interval.Trig.CosDiagPoint using (cosDiaPoint≈cosqW)
open import Real.Interval.Trig.CosWideAddWide using (cosqW-add-wide)
open import Real.Interval.Trig.DiaPoint using (0≤centre-of-l; embedℚ≈point)
open import Real.Interval.Trig.GapMod using (centre≤two)
open import Real.Interval.Trig.Limit using (ε-level; ε-quad)
open import Real.Interval.Trig.Order using (cosW-mod; cosqW)
open import Real.Interval.Trig.RepBound using
  (centre-abs≤bound; abs-centre≤two-mag)
open import Real.Interval.Trig.SinDiaClose using
  (sinDia-gap-centre; sinDia-lb; sinqW-centre-gap; sinqWAt; sinqWAt-centre)
open import Real.Interval.Trig.SinDiaCong using (sinDia-cong)
open import Real.Interval.Trig.SinDiaReal using (sinDia; sinDiaSeq)
open import Real.Interval.Trig.SinGap using (sinDiaSumConst; 0≤sinDiaSumConst)
open import Real.Interval.Trig.SinPoint using (sinDiaPoint≈sinqW)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.IntervalEquiv using (bound-w; centre; l; realI→cauchy)

------------------------------------------------------------------------
-- The wide product of a shift
--
-- 平移的宽域乘积

-- On the width-two window the wide cosine of a sum agrees, from a level
-- on, with the difference of the two wide products read on centres: the
-- wide addition formula is carried across the two product gaps of the
-- cosine and sine pairs, and the three pieces are folded by the
-- three-piece budget.
--
-- 在宽度二窗口上，和处的宽域余弦自某一层起与两组宽域乘积中心之差一致：宽域
-- 加法公式经余弦与正弦两对乘积的中心差搬运，三份小量由三份预算折层。
cosqW-shift-prod :
  (p h : ℚ) (0≤p : 0ℚ ≤ℚ p) (p≤2 : p ≤ℚ 2ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (0≤ph : 0ℚ ≤ℚ p +ℚ h) (ph≤2 : p +ℚ h ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosqW (p +ℚ h) 0≤ph ph≤2) n
          - (centre (cosqW p 0≤p p≤2) n * centre (cosqW h 0≤h h≤2) n
             - centre (sinqW p 0≤p p≤2) n * centre (sinqW h 0≤h h≤2) n) ∣
        < ε k)
cosqW-shift-prod p h 0≤p p≤2 0≤h h≤2 0≤ph ph≤2 k = N , step
  where
  L : ℕ
  L = ε-level k

  Mc Mc' Ms Ms' : ℚ
  Mc = bound (cosqW p 0≤p p≤2)
  Mc' = bound (cosqW h 0≤h h≤2)
  Ms = bound (sinqW p 0≤p p≤2)
  Ms' = bound (sinqW h 0≤h h≤2)

  0≤Mc : 0ℚ ≤ℚ Mc
  0≤Mc = 0≤bound (cosqW p 0≤p p≤2)

  0≤Mc' : 0ℚ ≤ℚ Mc'
  0≤Mc' = 0≤bound (cosqW h 0≤h h≤2)

  0≤Ms : 0ℚ ≤ℚ Ms
  0≤Ms = 0≤bound (sinqW p 0≤p p≤2)

  0≤Ms' : 0ℚ ≤ℚ Ms'
  0≤Ms' = 0≤bound (sinqW h 0≤h h≤2)

  w₁ = cosqW-add-wide p h 0≤p p≤2 0≤h h≤2 0≤ph ph≤2 L

  w₂ = centre-product-gap-mag (cosqW p 0≤p p≤2) (cosqW h 0≤h h≤2) Mc Mc'
         0≤Mc 0≤Mc'
         (λ m → centre-abs≤bound (cosqW p 0≤p p≤2) m)
         (λ m → centre-abs≤bound (cosqW h 0≤h h≤2) m) L

  w₃ = centre-product-gap-mag (sinqW p 0≤p p≤2) (sinqW h 0≤h h≤2) Ms Ms'
         0≤Ms 0≤Ms'
         (λ m → centre-abs≤bound (sinqW p 0≤p p≤2) m)
         (λ m → centre-abs≤bound (sinqW h 0≤h h≤2) m) L

  N₁ : ℕ
  N₁ = proj₁ w₁

  R : ℕ
  R = proj₁ w₂ ⊔ proj₁ w₃

  N : ℕ
  N = N₁ ⊔ R

  N₁≤ : N₁ ≤ N
  N₁≤ = NP.m≤m⊔n N₁ R

  R≤ : R ≤ N
  R≤ = NP.m≤n⊔m N₁ R

  N₂≤ : proj₁ w₂ ≤ N
  N₂≤ = NP.≤-trans (NP.m≤m⊔n (proj₁ w₂) (proj₁ w₃)) R≤

  N₃≤ : proj₁ w₃ ≤ N
  N₃≤ = NP.≤-trans (NP.m≤n⊔m (proj₁ w₂) (proj₁ w₃)) R≤

  P₁ P₂ : RealI
  P₁ = cosqW p 0≤p p≤2 *ℝ cosqW h 0≤h h≤2
  P₂ = sinqW p 0≤p p≤2 *ℝ sinqW h 0≤h h≤2

  A B C D : ℕ → ℚ
  A n = centre (cosqW (p +ℚ h) 0≤ph ph≤2) n
  B n = centre (cosqW p 0≤p p≤2) n * centre (cosqW h 0≤h h≤2) n
        - centre (sinqW p 0≤p p≤2) n * centre (sinqW h 0≤h h≤2) n
  C n = centre P₁ n - centre P₂ n
  D n = centre (P₁ -ℝ P₂) n

  d₁ d₂ d₃ : ℕ → ℚ
  d₁ n = ∣ A n - D n ∣
  d₂ n = ∣ centre P₁ n - centre (cosqW p 0≤p p≤2) n * centre (cosqW h 0≤h h≤2) n ∣
  d₃ n = ∣ centre P₂ n - centre (sinqW p 0≤p p≤2) n * centre (sinqW h 0≤h h≤2) n ∣

  h₁ : ∀ n → N ≤ n → d₁ n < ε L
  h₁ n N≤n =
    <-respˡ-≡ (abs-swap (D n) (A n))
      (proj₂ w₁ n (NP.≤-trans N₁≤ N≤n))

  h₂ : ∀ n → N ≤ n → d₂ n < ε L
  h₂ n N≤n = proj₂ w₂ n (NP.≤-trans N₂≤ N≤n)

  h₃ : ∀ n → N ≤ n → d₃ n < ε L
  h₃ n N≤n = proj₂ w₃ n (NP.≤-trans N₃≤ N≤n)

  subEq : ∀ n → D n ≡ C n
  subEq n = centre-sub P₁ P₂ n

  boundAll : ∀ n → ∣ A n - B n ∣ ≤ℚ d₁ n +ℚ (d₂ n +ℚ d₃ n)
  boundAll n =
    ≤-trans
      (tri-diff (A n) (D n) (B n))
      (+-mono-≤ (≤-refl {d₁ n})
        (≤-trans
          (≤-reflexive (cong (λ z → ∣ z - B n ∣) (subEq n)))
          (diff-diff-le (centre P₁ n) (centre P₂ n)
            (centre (cosqW p 0≤p p≤2) n * centre (cosqW h 0≤h h≤2) n)
            (centre (sinqW p 0≤p p≤2) n * centre (sinqW h 0≤h h≤2) n))))

  step : ∀ n → N ≤ n → ∣ A n - B n ∣ < ε k
  step n N≤n =
    ≤-<-trans (boundAll n)
      (sum3-below (d₁ n) (d₂ n) (d₃ n) k (h₁ n N≤n) (h₂ n N≤n) (h₃ n N≤n))

------------------------------------------------------------------------
-- Four copies at the doubly quadrupled level
--
-- 双重四分层处的四份容差

-- The four tolerances the shift bridge pays all sit at the doubly
-- quadrupled level: their four copies fold, by the exact fourfold budget,
-- into one copy at the quadrupled level, which stays below one copy at
-- the level. The mixed regrouping is the one the sum actually takes.
--
-- 平移桥所付的四份容差都落在双重四分层上：四份之和由精确的四方预算折成四
-- 分层处的一份，后者仍在同层一份之下。混合括号正是该和实际取的分组。
four-fold : (k : ℕ)
  → (ε (ε-level (ε-level k)) +ℚ (ε (ε-level (ε-level k))
        +ℚ ε (ε-level (ε-level k)))) +ℚ ε (ε-level (ε-level k)) < ε k
four-fold k = _≤⟨_⟩<[_] ((ε K +ℚ (ε K +ℚ ε K)) +ℚ ε K)
  (≤-reflexive (trans reshape (ε-quad (ε-level k))))
  (≤-<-trans
    (le-plus (ε (ε-level k)) (ε (ε-level k) +ℚ ε (ε-level k))
      (+-mono-≤ (<⇒≤ (0<ε (ε-level k))) (<⇒≤ (0<ε (ε-level k)))))
    (three-parts k))
  where
  K : ℕ
  K = ε-level (ε-level k)

  reshape : (ε K +ℚ (ε K +ℚ ε K)) +ℚ ε K
          ≡ (ε K +ℚ ε K) +ℚ (ε K +ℚ ε K)
  reshape =
    trans (cong (λ z → z +ℚ ε K) (sym (+-assoc (ε K) (ε K) (ε K))))
          (+-assoc (ε K +ℚ ε K) (ε K) (ε K))

------------------------------------------------------------------------
-- The cosine factor of a shift rejoins the unshifted carrier
--
-- 平移的余弦因子回到未平移的载元上

-- The cosine factor read at the shifted carrier's sample agrees, past a
-- computable level, with the centre of the unshifted diagonal cosine: the
-- frozen value moves to the canonical sample of the same carrier, the two
-- samples of one carrier being close by the Cauchy condition, and then
-- pays the carrier gap at the quadruple level, whose four pieces fold by
-- the exact fourfold budget.
--
-- 平移载元样本处读出的余弦因子在某个可算层数之后与未平移对角余弦的中心一
-- 致：冻结值先移到同一载元的标准样本上——同一载元的两个样本由柯西条件彼此
-- 接近——再付四分层处的载元差，四份小量由精确的四方预算折层。
cosqW-cosDia-shift-close :
  (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ)
  (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosqW (centre x (M (cosDiaSeq (x +ℝ embedℚ h)) n))
              (0≤centre-of-l x xl (M (cosDiaSeq (x +ℝ embedℚ h)) n))
              (centre≤two x xl xb (M (cosDiaSeq (x +ℝ embedℚ h)) n))) n
          - centre (cosDia x) n ∣ < ε k)
cosqW-cosDia-shift-close x xl h xb k = N , step
  where
  J : ℕ
  J = ε-level (ε-level k)

  C : ℚ
  C = cosDiaSumConst 2

  0≤C : 0ℚ ≤ℚ C
  0≤C = 0≤cosDiaSumConst 2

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
  canon n = centre x (M (cosDiaSeq x) n)

  gap : ∀ m → Nμ ≤ m → ∣ sample m - canon m ∣ < ε j
  gap m Nμ≤m =
    CauchySeq.cauchy (realI→cauchy x) j
      (M (cosDiaSeq (x +ℝ embedℚ h)) m) (M (cosDiaSeq x) m)
      (NP.≤-trans (NP.≤-trans Nμ≤m (NP.n≤1+n m))
        (dia-lb (x +ℝ embedℚ h) m))
      (NP.≤-trans (NP.≤-trans Nμ≤m (NP.n≤1+n m)) (dia-lb x m))

  Nd : ℕ
  Nd = proj₁ (cosDia-gap-centre x xb J)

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
  A n = centre (cosqW (sample n)
          (0≤centre-of-l x xl (M (cosDiaSeq (x +ℝ embedℚ h)) n))
          (centre≤two x xl xb (M (cosDiaSeq (x +ℝ embedℚ h)) n))) n

  X : ℕ → ℚ
  X n = centre (cosqW ∣ canon n ∣ (0≤∣p∣ (canon n))
          (abs-centre≤two-mag x (M (cosDiaSeq x) n) xb)) n

  B : ℕ → ℚ
  B n = centre (cosDia x) n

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
             (0≤p⇒∣p∣≡p (0≤centre-of-l x xl (M (cosDiaSeq x) n))) ⟩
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
      (cosqW-centre-gap (sample n) ∣ canon n ∣
        (0≤centre-of-l x xl (M (cosDiaSeq (x +ℝ embedℚ h)) n))
        (0≤∣p∣ (canon n))
        (centre≤two x xl xb (M (cosDiaSeq (x +ℝ embedℚ h)) n))
        (abs-centre≤two-mag x (M (cosDiaSeq x) n) xb)
        J n (NP.≤-trans WJ≤ N≤n))
      (+-mono-≤ (≤-refl {ε J})
        (+-mono-≤ (<⇒≤ (mid< n N≤n)) (≤-refl {ε J})))

  p2 : ∀ n → N ≤ n → ∣ X n - B n ∣ ≤ℚ ε J
  p2 n N≤n =
    ≤-trans
      (≤-reflexive
        (trans
          (sym (cong (λ z → ∣ z - centre (cosDia x) n ∣)
                (cosqWAt-centre x xb n)))
          (abs-swap (cosqWAt x xb n) (centre (cosDia x) n))))
      (<⇒≤ (proj₂ (cosDia-gap-centre x xb J) n (NP.≤-trans Nd≤ N≤n)))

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

------------------------------------------------------------------------
-- The sine factor of a shift rejoins the unshifted carrier
--
-- 平移的正弦因子回到未平移的载元上

-- The sine factor read at the shifted carrier's sample agrees, past a
-- computable level, with the centre of the unshifted diagonal sine: the
-- frozen value moves to the canonical sample of the same carrier, the two
-- samples of one carrier being close by the Cauchy condition, and then
-- pays the carrier gap at the quadruple level, whose four pieces fold by
-- the exact fourfold budget. Both arguments keep their bars, since the
-- sine side carries no sign information, and the one extra step the bars
-- cost is the Lipschitz law of the absolute value.
--
-- 平移载元样本处读出的正弦因子在某个可算层数之后与未平移对角正弦的中心一致：
-- 冻结值先移到同一载元的标准样本上——同一载元的两个样本由柯西条件彼此接近——
-- 再付四分层处的载元差，四份小量由精确的四方预算折层。两侧自变量都保留绝对值，
-- 因为正弦侧不携带符号信息，绝对值多付的那一步正是绝对值的 Lipschitz 律。
sinqW-sinDia-shift-close :
  (x : RealI) (h : ℚ) (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (sinqW ∣ centre x (M (sinDiaSeq (x +ℝ embedℚ h)) n) ∣
              (0≤∣p∣ (centre x (M (sinDiaSeq (x +ℝ embedℚ h)) n)))
              (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ embedℚ h)) n) xb)) n
          - centre (sinDia x) n ∣ < ε k)
sinqW-sinDia-shift-close x h xb k = N , step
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
  sample n = centre x (M (sinDiaSeq (x +ℝ embedℚ h)) n)

  canon : ℕ → ℚ
  canon n = centre x (M (sinDiaSeq x) n)

  gap : ∀ m → Nμ ≤ m → ∣ sample m - canon m ∣ < ε j
  gap m Nμ≤m =
    CauchySeq.cauchy (realI→cauchy x) j
      (M (sinDiaSeq (x +ℝ embedℚ h)) m) (M (sinDiaSeq x) m)
      (NP.≤-trans (NP.≤-trans Nμ≤m (NP.n≤1+n m))
        (sinDia-lb (x +ℝ embedℚ h) m))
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
  A n = centre (sinqW ∣ sample n ∣ (0≤∣p∣ (sample n))
          (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ embedℚ h)) n) xb)) n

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

  mid< : ∀ n → N ≤ n → ∣ ∣ sample n ∣ - ∣ canon n ∣ ∣ * C < ε J
  mid< n N≤n =
    ≤-<-trans
      (begin≤ ∣ ∣ sample n ∣ - ∣ canon n ∣ ∣ * C
        ≤⟨ *-mono-≤-nonNeg (0≤∣p∣ (∣ sample n ∣ - ∣ canon n ∣))
             (abs-lip (sample n) (canon n)) 0≤C (≤-refl {C}) ⟩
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
      (sinqW-centre-gap ∣ sample n ∣ ∣ canon n ∣
        (0≤∣p∣ (sample n))
        (0≤∣p∣ (canon n))
        (abs-centre≤two-mag x (M (sinDiaSeq (x +ℝ embedℚ h)) n) xb)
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

------------------------------------------------------------------------
-- The rational factor of a shift rejoins the unshifted carrier
--
-- 平移的有理因子回到未平移的载元上

-- The wide cosine at the plain rational h agrees with the diagonal cosine
-- of the embedded carrier: the embedded carrier is equivalent to the point
-- carrier of the same rational, the cosine inherits the equivalence, and
-- the point bridge reads the wide cosine off that point. The embedded
-- carrier itself cannot host the shift bridge, since its lower endpoint is
-- not known to be non-negative.
--
-- 有理点 h 处的宽域余弦与嵌入载元的对角余弦一致：嵌入载元与同一有理点的
-- 点载元等价，余弦继承该等价，再由点层桥把宽域余弦读出。嵌入载元本身不能
-- 承载平移桥，因其下端点没有非负性。
cosqW-embed-close : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosqW h 0≤h h≤2) n - centre (cosDia (embedℚ h)) n ∣ < ε k)
cosqW-embed-close h 0≤h h≤2 k =
  ≈ℝ-sym
    (≈ℝ-trans (cosDia-cong (embedℚ h) (point h) (embedℚ≈point h))
              (cosDiaPoint≈cosqW h 0≤h h≤2))
    k

-- The sine side of the same factor: the relation between the wide sine at
-- h and the diagonal sine of the embedded carrier is read off the point
-- bridge in exactly the same way, only the congruence is the sine one.
--
-- 同一因子的正弦侧：h 处的宽域正弦与嵌入载元的对角正弦之间的关系照同一方式
-- 读出，只把同余换成正弦的那条。
sinqW-embed-close : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (sinqW h 0≤h h≤2) n - centre (sinDia (embedℚ h)) n ∣ < ε k)
sinqW-embed-close h 0≤h h≤2 k =
  ≈ℝ-sym
    (≈ℝ-trans (sinDia-cong (embedℚ h) (point h) (embedℚ≈point h))
              (sinDiaPoint≈sinqW h 0≤h h≤2))
    k
