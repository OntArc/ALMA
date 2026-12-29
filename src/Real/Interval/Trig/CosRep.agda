------------------------------------------------------------------------
-- Representative independence of cosine terms
--
-- 余弦项与所取代表无关
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosRep where

open import Data.Nat using (ℕ; suc; z≤n; s≤s; _^_)
  renaming (_+_ to _+ℕ_; _*_ to _*ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _-_; _*_; _≤_; _<_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-<-trans; ≤-reflexive; ≤-total; <⇒≤; *-assoc; *-identityˡ
  ; *-zeroˡ; *-comm; 0≤∣p∣)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (ε; 0<ε; embed; 0≤embed; 2ℚ; _≈_)
open import Real.Interval using (RealI)
open import Real.Interval.AbsMul using (abs-lip)
open import Real.Interval.Bounded using (bound)
open import Real.Interval.Exp.Factorial using (invProd; invProd-nonNeg)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; abs-swap; sub≤self)
open import Real.Interval.Rational using (r≤|r|; mag)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.CosBase using (cosAbs-diff-abs)
open import Real.Interval.Trig.CosSeqCore
open import Real.Interval.Trig.FactDecay using (coef-invProd≤1)
open import Real.Interval.Trig.RepBound using (abs-centre≤two-mag)
open import Real.Interval.Trig.Term using (cosIdx; cosIdx-eq)
open import Real.IntervalEquiv using (centre)

------------------------------------------------------------------------
-- The cosine sequence does not depend on the representative
--
-- 余弦序列与所取代表无关

-- Two cosine terms at the same level each fall below the tolerance past
-- the modulus, so their difference does too.
--
-- 同一层上越过模数的两个余弦项各自低于容差，故其差亦然。
cosSeq-eq : (x : RealI) (xb : bound x ≤ embed 3)
            (y : RealI) (yb : bound y ≤ embed 3)
          → cosSeq-bound x xb ≈ cosSeq-bound y yb
cosSeq-eq x xb y yb k =
  cosMod k , λ n N≤n →
    ( ≤-<-trans (sub≤self (cosTerm x n) (cosTerm y n) (cosTerm-nonNeg y n))
        (cosTerm-lt x xb k n N≤n)
    , ≤-<-trans (sub≤self (cosTerm y n) (cosTerm x n) (cosTerm-nonNeg x n))
        (cosTerm-lt y yb k n N≤n) )

-- The crossing coefficient at level n.
--
-- 第 n 层的跨底数系数。
pairIdx : (n : ℕ) → ℕ
pairIdx n = suc (suc (suc n))

-- The coefficient uses the level index of the cosine term.
--
-- 系数取余弦项所在的层指数。
pairCoef : (n : ℕ) → ℕ
pairCoef n = (cosIdx (pairIdx n) +ℕ 2) *ℕ 2 ^ cosIdx (pairIdx n)

------------------------------------------------------------------------
-- The crossing coefficient meets the factorial reciprocal at most once
--
-- 跨底数系数与阶乘倒数之积至多为一

-- Eleven is below twelve.
--
-- 十一不超过十二。
eleven≤twelve : 11 ≤ℕ 12
eleven≤twelve = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))

-- Three below n makes six below the level index.
--
-- n 不小于三时层指数不小于六。
six≤pairIdx : (n : ℕ) → 3 ≤ℕ n → 6 ≤ℕ pairIdx n
six≤pairIdx n p = s≤s (s≤s (s≤s p))

-- The doubled level index keeps eleven below it.
--
-- 层指数的两倍不低于十一。
eleven≤cosIdx-pair : (n : ℕ) → 3 ≤ℕ n → 11 ≤ℕ cosIdx (pairIdx n)
eleven≤cosIdx-pair n p =
  NP.≤-trans eleven≤twelve
    (NP.≤-trans (NP.+-mono-≤ {6} {pairIdx n} {6} {pairIdx n}
                   (six≤pairIdx n p) (six≤pairIdx n p))
      (NP.≤-reflexive (sym (cosIdx-eq (pairIdx n)))))

-- Past level three the coefficient with the factorial reciprocal is at
-- most one.
--
-- 越过第三层后系数乘以阶乘倒数至多为一。
pairCoef≤one : (n : ℕ) → 3 ≤ℕ n
             → embed (pairCoef n) * invProd (cosIdx (pairIdx n)) ≤ 1ℚ
pairCoef≤one n p = coef-invProd≤1 (cosIdx (pairIdx n)) (eleven≤cosIdx-pair n p)

------------------------------------------------------------------------
-- Cosine terms at two representatives of the same window
--
-- 同一窗口内两个代表的余弦项

-- In the window the levelwise cosine terms differ by the coefficient
-- multiplied by the base gap.
--
-- 窗口内逐层余弦项之差被系数乘以底数间距控制。
cosTerm-pair≤ : (x : RealI) (x2 : mag (RealI.l x) (RealI.u x) ≤ 2ℚ)
                (y : RealI) (y2 : mag (RealI.l y) (RealI.u y) ≤ 2ℚ)
                (n : ℕ) (d : ℚ)
              → ∣ centre x n ∣ ≤ ∣ centre y n ∣
              → ∣ centre y n ∣ - ∣ centre x n ∣ ≤ d
              → ∣ cosTerm x n - cosTerm y n ∣
              ≤ embed (pairCoef n) * d * invProd (cosIdx (suc (suc (suc n))))
cosTerm-pair≤ x x2 y y2 n d q≤r rqd =
  ≤-trans (≤-reflexive (abs-swap (cosTerm x n) (cosTerm y n)))
    (cosAbs-diff-abs ∣ centre y n ∣ ∣ centre x n ∣ d
      (0≤∣p∣ (centre x n)) q≤r (abs-centre≤two-mag y n y2) rqd
      (suc (suc (suc n))))

------------------------------------------------------------------------
-- Cosine terms at two representatives of the same window, unsigned
--
-- 同一窗口内两个代表的余弦项，去序前提

-- The levelwise cosine term difference is bounded in either ordering of
-- the two centre magnitudes.
--
-- 按两中心绝对值次序分两种情形，逐层余弦项之差同受控制。
cosTerm-pair-case : (x : RealI) (x2 : mag (RealI.l x) (RealI.u x) ≤ 2ℚ)
                    (y : RealI) (y2 : mag (RealI.l y) (RealI.u y) ≤ 2ℚ)
                    (n : ℕ) (d : ℚ)
                  → ∣ centre x n - centre y n ∣ ≤ d
                  → ∣ centre x n ∣ ≤ ∣ centre y n ∣
                    ⊎ ∣ centre y n ∣ ≤ ∣ centre x n ∣
                  → ∣ cosTerm x n - cosTerm y n ∣
                  ≤ embed (pairCoef n) * d * invProd (cosIdx (pairIdx n))
cosTerm-pair-case x x2 y y2 n d h (inj₁ q≤r) =
  cosTerm-pair≤ x x2 y y2 n d q≤r
    (begin≤
      ∣ centre y n ∣ - ∣ centre x n ∣
        ≤⟨ r≤|r| (∣ centre y n ∣ - ∣ centre x n ∣) ⟩
      ∣ ∣ centre y n ∣ - ∣ centre x n ∣ ∣
        ≤⟨ ≤-reflexive (abs-swap ∣ centre y n ∣ ∣ centre x n ∣) ⟩
      ∣ ∣ centre x n ∣ - ∣ centre y n ∣ ∣
        ≤⟨ abs-lip (centre x n) (centre y n) ⟩
      ∣ centre x n - centre y n ∣
        ≤⟨ h ⟩
      d
      ≤∎)
cosTerm-pair-case x x2 y y2 n d h (inj₂ r≤q) =
  ≤-trans (≤-reflexive (abs-swap (cosTerm x n) (cosTerm y n)))
    (cosTerm-pair≤ y y2 x x2 n d r≤q
      (begin≤
        ∣ centre x n ∣ - ∣ centre y n ∣
          ≤⟨ r≤|r| (∣ centre x n ∣ - ∣ centre y n ∣) ⟩
        ∣ ∣ centre x n ∣ - ∣ centre y n ∣ ∣
          ≤⟨ ≤-reflexive (abs-swap ∣ centre x n ∣ ∣ centre y n ∣) ⟩
        ∣ ∣ centre y n ∣ - ∣ centre x n ∣ ∣
          ≤⟨ abs-lip (centre y n) (centre x n) ⟩
        ∣ centre y n - centre x n ∣
          ≤⟨ ≤-reflexive (abs-swap (centre y n) (centre x n)) ⟩
        ∣ centre x n - centre y n ∣
          ≤⟨ h ⟩
        d
        ≤∎))

-- The levelwise cosine term difference is bounded by the coefficient
-- multiplied by the distance of the two centres.
--
-- 逐层余弦项之差被系数乘以两中心间距控制。
cosTerm-pair-gap : (x : RealI) (x2 : mag (RealI.l x) (RealI.u x) ≤ 2ℚ)
                   (y : RealI) (y2 : mag (RealI.l y) (RealI.u y) ≤ 2ℚ)
                   (n : ℕ) (d : ℚ)
                 → ∣ centre x n - centre y n ∣ ≤ d
                 → ∣ cosTerm x n - cosTerm y n ∣
                 ≤ embed (pairCoef n) * d * invProd (cosIdx (pairIdx n))
cosTerm-pair-gap x x2 y y2 n d h =
  cosTerm-pair-case x x2 y y2 n d h
    (≤-total ∣ centre x n ∣ ∣ centre y n ∣)

------------------------------------------------------------------------
-- The levelwise cosine differences meet the tolerance on a tail
--
-- 逐层余弦项差在尾部落进容差

-- The two factors of the crossing coefficient may be transposed.
--
-- 跨底数系数的两个因子可以换位。
transpose-eq : (a d b : ℚ) → (a * d) * b ≡ (a * b) * d
transpose-eq a d b = begin
  (a * d) * b
    ≡⟨ *-assoc a d b ⟩
  a * (d * b)
    ≡⟨ cong (λ z → a * z) (*-comm d b) ⟩
  a * (b * d)
    ≡⟨ sym (*-assoc a b d) ⟩
  (a * b) * d
  ∎

-- With the factorial reciprocal the crossing coefficient stays non-negative.
--
-- 带上阶乘倒数后跨底数系数仍非负。
pairCoef-nonNeg : (n : ℕ)
                → 0ℚ ≤ embed (pairCoef n) * invProd (cosIdx (pairIdx n))
pairCoef-nonNeg n =
  ≤-trans (≤-reflexive (sym (*-zeroˡ (invProd (cosIdx (pairIdx n))))))
    (*-mono-≤-nonNeg {0ℚ} {embed (pairCoef n)}
      {invProd (cosIdx (pairIdx n))} {invProd (cosIdx (pairIdx n))}
      ≤-refl (0≤embed (pairCoef n)) (invProd-nonNeg (cosIdx (pairIdx n))) ≤-refl)

-- Past level three a centre distance within the k-th precision keeps the
-- cosine difference within the same precision.
--
-- 越过第三层后，中心间距落在第 k 层精度之内即保持余弦项差同在其内。
cosTerm-pair-eps : (x : RealI) (x2 : mag (RealI.l x) (RealI.u x) ≤ 2ℚ)
                   (y : RealI) (y2 : mag (RealI.l y) (RealI.u y) ≤ 2ℚ)
                   (n k : ℕ) (3≤n : 3 ≤ℕ n)
                 → ∣ centre x n - centre y n ∣ ≤ ε k
                 → ∣ cosTerm x n - cosTerm y n ∣ ≤ ε k
cosTerm-pair-eps x x2 y y2 n k 3≤n h =
  ≤-trans (cosTerm-pair-gap x x2 y y2 n (ε k) h)
    (begin≤
      (embed (pairCoef n) * ε k) * invProd (cosIdx (pairIdx n))
        ≤⟨ ≤-reflexive (transpose-eq (embed (pairCoef n)) (ε k)
             (invProd (cosIdx (pairIdx n)))) ⟩
      (embed (pairCoef n) * invProd (cosIdx (pairIdx n))) * ε k
        ≤⟨ *-mono-≤-nonNeg {embed (pairCoef n) * invProd (cosIdx (pairIdx n))}
             {1ℚ} {ε k} {ε k}
             (pairCoef-nonNeg n) (pairCoef≤one n 3≤n) (<⇒≤ (0<ε k)) ≤-refl ⟩
      1ℚ * ε k
        ≤⟨ ≤-reflexive (*-identityˡ (ε k)) ⟩
      ε k
      ≤∎)

-- Centre closeness at the k-th precision makes the levelwise cosine
-- differences meet the same precision past a single modulus.
--
-- 中心在第 k 层精度内接近时，逐层余弦项差越过单一模数后同在该精度内。
cosTerm-pair-tail : (x : RealI) (x2 : mag (RealI.l x) (RealI.u x) ≤ 2ℚ)
                    (y : RealI) (y2 : mag (RealI.l y) (RealI.u y) ≤ 2ℚ)
                    (k m : ℕ)
                  → (∀ n → m ≤ℕ n → ∣ centre x n - centre y n ∣ < ε k)
                  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
                      → ∣ cosTerm x n - cosTerm y n ∣ ≤ ε k)
cosTerm-pair-tail x x2 y y2 k m h =
  m +ℕ 3 , λ n N≤n →
    cosTerm-pair-eps x x2 y y2 n k
      (NP.≤-trans (NP.m≤n+m 3 m) N≤n)
      (≤-trans (<⇒≤ (h n (NP.≤-trans (NP.m≤m+n m 3) N≤n)))
        (≤-refl {ε k}))
