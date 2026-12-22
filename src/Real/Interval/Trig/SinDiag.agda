------------------------------------------------------------------------
-- The diagonal sine series: fixed-base tails and power gaps
--
-- 对角正弦级数：固定底数尾部与幂差
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinDiag where

open import Data.Nat using (ℕ; zero; suc; s≤s; _∸_)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_; _*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _*_; _-_; ∣_∣)
open import Data.Rational.Base using (_÷_; positive)
open import Data.Rational.Properties using
  (≤-trans; ≤-reflexive; ≤-refl; +-mono-≤; *-comm; *-assoc; *-identityʳ; <⇒≤
  ; 0≤∣p∣; *-cancelʳ-≤-pos)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)

open import Base.RationalRing using (0<1)
open import Real using (embed; 0<embed; 0≤embed; 2ℚ; ε)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using (altSum; idx)
open import Real.Interval.Exp.Core using
  (term; term-suc; term-nonNeg; div-suc-nonNeg; sucNonZero)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; recipPow2-bound)
open import Real.Interval.Rational using (÷-cancel)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.SumTools using
  (totSum; totSum-mono; totSum-scale; altSum-tail-abs≤totSum)
open import Real.Interval.Trig.CosDiagTail using (cosFixTail; ∸-anchor)
open import Real.Interval.Trig.CosTotal using
  (cosBoundN; cosGeo-const; 0≤cosGeo-const; centre≤cosBoundN)
open import Real.Interval.Trig.Term using
  (sinAbs; cosAbs; cosIdx; cosIdx-eq; sinAbs-nonNeg; cosAbs-nonNeg)
open import Real.IntervalEquiv using (centre; recipPow2; 1≤embed-suc; bound-w)

------------------------------------------------------------------------
-- The sine coefficient at the successor even index
--
-- 正弦系数取在后继偶下标上

-- The odd index is the successor of the even index.
--
-- 奇下标是偶下标的后继。
idx-suc-cosIdx : (n : ℕ) → idx n ≡ suc (cosIdx n)
idx-suc-cosIdx n = cong suc (sym (cosIdx-eq n))

-- The sine coefficient is the exponential term at that successor.
--
-- 正弦系数即该后继处的指数通项。
sinAbs-suc : (q : ℚ) (n : ℕ) → sinAbs q n ≡ term q (suc (cosIdx n))
sinAbs-suc q n = cong (λ z → term q z) (idx-suc-cosIdx n)

------------------------------------------------------------------------
-- Quotients by a positive successor are at most the numerator
--
-- 正后继之商不超过分子

-- A non-negative rational is at most itself scaled by a successor.
--
-- 非负有理数不高于自身按后继缩放。
q≤q-suc : (q : ℚ) (0≤q : 0ℚ ≤ q) (m : ℕ)
        → q ≤ q * embed (suc m)
q≤q-suc q 0≤q m =
  ≤-trans
    (≤-reflexive (sym (*-identityʳ q)))
    (*-mono-≤-nonNeg {a = q} {a' = q} {b = 1ℚ} {b' = embed (suc m)}
      0≤q (≤-refl {q}) (<⇒≤ 0<1) (1≤embed-suc m))

-- Dividing a non-negative rational by a successor keeps it below itself.
--
-- 非负有理数除以后继后不高于自身。
quot-suc≤ : (q : ℚ) (0≤q : 0ℚ ≤ q) (m : ℕ)
         → _÷_ q (embed (suc m)) {{sucNonZero m}} ≤ q
quot-suc≤ q 0≤q m =
  *-cancelʳ-≤-pos (embed (suc m)) {{positive (0<embed m)}}
    (≤-trans
      (≤-reflexive (÷-cancel q (embed (suc m))))
      (q≤q-suc q 0≤q m))

-- The cosine term multiplied by the quotient stays below the term
-- multiplied by the numerator.
--
-- 余弦通项乘该商后不高于乘分子。
sinTerm-quot≤ : (q : ℚ) (0≤q : 0ℚ ≤ q) (n : ℕ)
  → term q (cosIdx n) * _÷_ q (embed (suc (cosIdx n))) {{sucNonZero (cosIdx n)}}
    ≤ term q (cosIdx n) * q
sinTerm-quot≤ q 0≤q n =
  *-mono-≤-nonNeg
    (term-nonNeg q 0≤q (cosIdx n))
    (≤-refl {term q (cosIdx n)})
    (div-suc-nonNeg q 0≤q (cosIdx n))
    (quot-suc≤ q 0≤q (cosIdx n))

-- The cosine coefficient is the term at the even index.
--
-- 余弦系数即偶下标处的通项。
cosAbs-eq : (q : ℚ) (n : ℕ) → cosAbs q n ≡ term q (cosIdx n)
cosAbs-eq q n = refl

------------------------------------------------------------------------
-- A sine coefficient sits below the cosine coefficient scaled by a bound
--
-- 正弦系数落在按界缩放的余弦系数之下

-- Each sine coefficient is the cosine coefficient times a quotient that
-- the bound dominates.
--
-- 每个正弦系数是余弦系数乘一个由该界支配的商。
sinAbs≤cos-bound : (q : ℚ) (0≤q : 0ℚ ≤ q) (B : ℕ) (q≤B : q ≤ embed B) (n : ℕ)
                 → sinAbs q n ≤ cosAbs q n * embed B
sinAbs≤cos-bound q 0≤q B q≤B n =
  begin≤ sinAbs q n
    ≈⟨ sinAbs-suc q n ⟩
    term q (suc (cosIdx n))
    ≈⟨ term-suc q (cosIdx n) ⟩
    term q (cosIdx n) * _÷_ q (embed (suc (cosIdx n))) {{sucNonZero (cosIdx n)}}
    ≤⟨ sinTerm-quot≤ q 0≤q n ⟩
    term q (cosIdx n) * q
    ≈⟨ cong (λ z → z * q) (sym (cosAbs-eq q n)) ⟩
    cosAbs q n * q
    ≤⟨ *-mono-≤-nonNeg {a = cosAbs q n} {a' = cosAbs q n}
         {b = q} {b' = embed B}
         (cosAbs-nonNeg q 0≤q n) (≤-refl {cosAbs q n}) 0≤q q≤B ⟩
    cosAbs q n * embed B
  ≤∎

------------------------------------------------------------------------
-- Non-negative totals stay non-negative
--
-- 非负总额保持非负

-- A total of non-negative terms is non-negative.
--
-- 非负项的总和保持非负。
totSum-nonNeg : (f : ℕ → ℚ) (0≤f : ∀ j → 0ℚ ≤ f j) (d : ℕ)
              → 0ℚ ≤ totSum f d
totSum-nonNeg f 0≤f zero = ≤-refl {0ℚ}
totSum-nonNeg f 0≤f (suc d) =
  +-mono-≤ (totSum-nonNeg f 0≤f d) (0≤f d)

------------------------------------------------------------------------
-- The fixed-base sine tail
--
-- 固定底数正弦尾部

-- A fixed sine base keeps its tail below the scaled geometric remainder.
--
-- 固定正弦底数使尾部落在缩放的几何余项之下。
sinFixTail : (q : ℚ) (0≤q : 0ℚ ≤ q) (B : ℕ) (q≤B : q ≤ embed B)
             (r d : ℕ) → 3 +ℕ B ≤ℕ r
           → totSum (λ i → sinAbs q (r +ℕ i)) d
             ≤ (embed B * (cosGeo-const B * 2ℚ)) * recipPow2 (r ∸ (3 +ℕ B))
sinFixTail q 0≤q B q≤B r d h =
  begin≤ totSum (λ i → sinAbs q (r +ℕ i)) d
    ≤⟨ totSum-mono (λ i → sinAbs q (r +ℕ i))
         (λ i → embed B * cosAbs q (r +ℕ i))
         (λ i → ≤-trans (sinAbs≤cos-bound q 0≤q B q≤B (r +ℕ i))
           (≤-reflexive (*-comm (cosAbs q (r +ℕ i)) (embed B)))) d ⟩
    totSum (λ i → embed B * cosAbs q (r +ℕ i)) d
    ≈⟨ totSum-scale (embed B) (λ i → cosAbs q (r +ℕ i)) d ⟩
    embed B * totSum (λ i → cosAbs q (r +ℕ i)) d
    ≤⟨ *-mono-≤-nonNeg {a = embed B} {a' = embed B}
         {b = totSum (λ i → cosAbs q (r +ℕ i)) d}
         {b' = (cosGeo-const B * 2ℚ) * recipPow2 (r ∸ (3 +ℕ B))}
         (0≤embed B) (≤-refl {embed B})
         (totSum-nonNeg (λ i → cosAbs q (r +ℕ i))
           (λ i → cosAbs-nonNeg q 0≤q (r +ℕ i)) d)
         (cosFixTail q 0≤q B q≤B r d h) ⟩
    embed B * ((cosGeo-const B * 2ℚ) * recipPow2 (r ∸ (3 +ℕ B)))
    ≈⟨ sym (*-assoc (embed B) (cosGeo-const B * 2ℚ)
      (recipPow2 (r ∸ (3 +ℕ B)))) ⟩
    (embed B * (cosGeo-const B * 2ℚ)) * recipPow2 (r ∸ (3 +ℕ B))
  ≤∎

------------------------------------------------------------------------
-- The diagonal value at a level
--
-- 每层上的对角值

-- The truncated sine of the level's own centre, cut where the level
-- index meets the anchor.
--
-- 该层自身中心处的截断正弦，截断处取该层下标与锚点之和。
sinDiaTerm : (x : RealI) (n : ℕ) → ℚ
sinDiaTerm x n =
  altSum (sinAbs ∣ centre x n ∣) (3 +ℕ cosBoundN x +ℕ n)

-- Extending the diagonal truncation adds less than the scaled geometric
-- remainder.
--
-- 延长对角截断所增不足缩放的几何余项。
sinDiaTail : (x : RealI) (n d : ℕ)
  → ∣ altSum (sinAbs ∣ centre x n ∣) ((3 +ℕ cosBoundN x +ℕ n) +ℕ d)
      - altSum (sinAbs ∣ centre x n ∣) (3 +ℕ cosBoundN x +ℕ n) ∣
    ≤ (embed (cosBoundN x) * (cosGeo-const (cosBoundN x) * 2ℚ)) * recipPow2 n
sinDiaTail x n d =
  begin≤ ∣ altSum (sinAbs ∣ centre x n ∣) ((3 +ℕ cosBoundN x +ℕ n) +ℕ d)
      - altSum (sinAbs ∣ centre x n ∣) (3 +ℕ cosBoundN x +ℕ n) ∣
    ≤⟨ altSum-tail-abs≤totSum (λ i → sinAbs ∣ centre x n ∣ i)
         (λ i → sinAbs-nonNeg ∣ centre x n ∣ (0≤∣p∣ (centre x n)) i)
         (3 +ℕ cosBoundN x +ℕ n) d ⟩
    totSum (λ i → sinAbs ∣ centre x n ∣ ((3 +ℕ cosBoundN x +ℕ n) +ℕ i)) d
    ≤⟨ sinFixTail ∣ centre x n ∣ (0≤∣p∣ (centre x n)) (cosBoundN x)
         (centre≤cosBoundN x n) (3 +ℕ cosBoundN x +ℕ n) d
         (NP.m≤m+n (3 +ℕ cosBoundN x) n) ⟩
    (embed (cosBoundN x) * (cosGeo-const (cosBoundN x) * 2ℚ))
      * recipPow2 ((3 +ℕ cosBoundN x +ℕ n) ∸ (3 +ℕ cosBoundN x))
    ≤⟨ ≤-reflexive (cong
         (λ z → (embed (cosBoundN x) * (cosGeo-const (cosBoundN x) * 2ℚ))
           * recipPow2 z)
         (∸-anchor (cosBoundN x) n)) ⟩
    (embed (cosBoundN x) * (cosGeo-const (cosBoundN x) * 2ℚ)) * recipPow2 n
  ≤∎

------------------------------------------------------------------------
-- The combined diagonal sine constant
--
-- 对角正弦的合并常数

-- The scaled geometric constant of the diagonal sine tail.
--
-- 对角正弦尾部的缩放几何常数。
sinDiaTailConst : (x : RealI) → ℚ
sinDiaTailConst x =
  embed (cosBoundN x) * (cosGeo-const (cosBoundN x) * 2ℚ)

-- The tail constant is non-negative.
--
-- 尾常数非负。
0≤sinDiaTailConst : (x : RealI) → 0ℚ ≤ sinDiaTailConst x
0≤sinDiaTailConst x =
  *-mono-≤-nonNeg {a = 0ℚ} {a' = embed (cosBoundN x)}
    {b = 0ℚ} {b' = cosGeo-const (cosBoundN x) * 2ℚ}
    (≤-refl {0ℚ}) (0≤embed (cosBoundN x))
    (≤-refl {0ℚ})
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = cosGeo-const (cosBoundN x)}
      {b = 0ℚ} {b' = 2ℚ}
      (≤-refl {0ℚ}) (0≤cosGeo-const (cosBoundN x))
      (≤-refl {0ℚ}) (0≤embed 2))

-- The diagonal sine modulus.
--
-- 对角正弦的模数。
sinDiaMod : (x : RealI) (k : ℕ) → ℕ
sinDiaMod x k =
  proj₁ (recipPow2-bound (sinDiaTailConst x) (0≤sinDiaTailConst x) k)

-- From the modulus on, the tail constant falls below the precision.
--
-- 自模数起，尾常数落在精度之下。
sinDiaMod-bound : (x : RealI) (k : ℕ)
  → sinDiaTailConst x * recipPow2 (sinDiaMod x k) < ε k
sinDiaMod-bound x k =
  proj₂ (recipPow2-bound (sinDiaTailConst x) (0≤sinDiaTailConst x) k)
    (sinDiaMod x k) (NP.≤-refl)

-- The modulus expands to the arithmetic form of its witness.
--
-- 模数按其见证的算术形式展开。
sinDiaMod≡ : (x : RealI) (k : ℕ)
  → sinDiaMod x k
    ≡ suc (proj₁ (bound-w (sinDiaTailConst x) (0≤sinDiaTailConst x)) *ℕ suc k)
sinDiaMod≡ x k = refl

-- The diagonal sine modulus is monotone in the precision level.
--
-- 对角正弦模数对精度层单调。
sinDiaMod-mono : (x : RealI) (j k : ℕ) → j ≤ℕ k
  → sinDiaMod x j ≤ℕ sinDiaMod x k
sinDiaMod-mono x j k j≤k =
  NP.≤-trans (NP.≤-reflexive (sinDiaMod≡ x j))
    (NP.≤-trans
      (s≤s (NP.*-monoʳ-≤ (proj₁ (bound-w (sinDiaTailConst x) (0≤sinDiaTailConst x)))
        (s≤s j≤k)))
      (NP.≤-reflexive (sym (sinDiaMod≡ x k))))
