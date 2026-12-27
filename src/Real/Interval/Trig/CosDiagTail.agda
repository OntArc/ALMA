------------------------------------------------------------------------
-- Diagonal cosine tails and power gaps
--
-- 对角余弦尾部与幂差
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosDiagTail where

open import Data.Nat using (ℕ; zero; suc; _∸_)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_; _*_ to _*ℕ_; _^_ to _^ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _*_; _+_; _-_; ∣_∣)
open import Data.Rational.Properties using
  (≤-trans; ≤-reflexive; ≤-refl; +-mono-≤; +-identityˡ; +-inverseʳ; +-assoc
  ; +-comm; *-assoc; *-comm; *-zeroˡ; *-distribʳ-+; 0≤∣p∣; 0≤p⇒∣p∣≡p
  ; ∣p*q∣≡∣p∣*∣q∣; ∣p-q∣≤∣p∣+∣q∣)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (*ʳ-sub)
open import Real using
  (embed; 0≤embed; 2ℚ; embed-+-hom; embed-*-hom; embed-mono-≤)
open import Real.CauchyToInterval using (point; centre-point)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using (altSum; altSum-diff)
open import Real.Interval.Atan.PowBridge using (powQ-qpow)
open import Real.Interval.Bounded using (m≤m+nℚ)
open import Real.Interval.Exp.Core using (sub-nonNeg)
open import Real.Interval.Exp.Factorial using
  (invProd; term-factorial; invProd-nonNeg)
open import Real.Interval.Kit using
  (powQ-nonNeg; powQ-mono; *-mono-≤-nonNeg; 0≤recipPow2)
open import Real.Interval.Node using (mul-nonNeg)
open import Real.Interval.Rational using (powQ)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Reasoning.Nat using (beginℕ≤_; _≤ℕ⟨_⟩_; _≤ℕ∎)
open import Real.Interval.Series.Bounds using (two-mul-add)
open import Real.Interval.Series.SumTools using
  (totSum; totSum-mono; altSum-tail-abs≤totSum; rSum-step; rSum≤; sumTo
  ; sumTo-mono; sumTo-scale; sumTo-nonNeg; altSum-diff-abs)
open import Real.Interval.Trig.CosTotal using
  (0≤cosGeo-const; centre≤cosBoundN; cosBoundN; cosGeo-const; cosTerm-geo
  ; cosTermG; cosTermG-point; qpow-embed; sumBoundG)
open import Real.Interval.Trig.SinStep using (pow-diff-split)
open import Real.Interval.Trig.Term using (cosAbs; cosAbs-nonNeg; cosIdx)
open import Real.IntervalEquiv using (centre; recipPow2)

------------------------------------------------------------------------
-- Fixed-base tails
--
-- 固定底数尾部

-- Subtracting the anchor from the shifted index recovers the level.
--
-- 平移下标减去锚点即还原层数。
∸-anchor : (N n : ℕ) → (3 +ℕ N +ℕ n) ∸ (3 +ℕ N) ≡ n
∸-anchor N n =
  trans (cong (λ z → z ∸ (3 +ℕ N)) (NP.+-comm (3 +ℕ N) n))
    (NP.m+n∸n≡m n (3 +ℕ N))

-- The centres of an embedded point sit at the point itself.
--
-- 嵌入点的各层中心都落在该点之上。
point-centre-abs : (q : ℚ) (0≤q : 0ℚ ≤ q) (j : ℕ)
  → ∣ centre (point q) j ∣ ≤ q
point-centre-abs q 0≤q j =
  ≤-reflexive
    (trans (cong (λ z → ∣ z ∣) (centre-point q j)) (0≤p⇒∣p∣≡p {q} 0≤q))

-- A fixed base keeps its tail below the doubled geometric scale.
--
-- 固定底数的尾部保持在二倍几何量标之下。
cosFixTail : (q : ℚ) (0≤q : 0ℚ ≤ q) (N : ℕ) (q≤N : q ≤ embed N)
             (r d : ℕ) → 3 +ℕ N ≤ℕ r
           → totSum (λ i → cosAbs q (r +ℕ i)) d
             ≤ (cosGeo-const N * 2ℚ) * recipPow2 (r ∸ (3 +ℕ N))
cosFixTail q 0≤q N q≤N r d h =
  ≤-trans
    (totSum-mono (λ i → cosAbs q (r +ℕ i))
      (λ i → cosTermG (point q) (r +ℕ i))
      (λ i → ≤-reflexive (sym (cosTermG-point q 0≤q (r +ℕ i)))) d)
    (sumBoundG (point q) N
      (λ j → ≤-trans (point-centre-abs q 0≤q j) q≤N) r d h)

------------------------------------------------------------------------
-- The diagonal value at a level
--
-- 每层上的对角值

-- The truncated cosine of the level's own centre, cut where the level
-- index meets the anchor.
--
-- 该层自身中心处的截断余弦，截断处取该层下标与锚点之和。
cosDiaTerm : (x : RealI) (n : ℕ) → ℚ
cosDiaTerm x n =
  altSum (cosAbs ∣ centre x n ∣) (3 +ℕ cosBoundN x +ℕ n)

-- Extending the diagonal truncation adds less than the n-th geometric
-- remainder.
--
-- 延长对角截断所增不足第 n 层几何余项。
cosDiaTail : (x : RealI) (n d : ℕ)
  → ∣ altSum (cosAbs ∣ centre x n ∣) ((3 +ℕ cosBoundN x +ℕ n) +ℕ d)
      - altSum (cosAbs ∣ centre x n ∣) (3 +ℕ cosBoundN x +ℕ n) ∣
    ≤ (cosGeo-const (cosBoundN x) * 2ℚ) * recipPow2 n
cosDiaTail x n d =
  begin≤ ∣ altSum (cosAbs ∣ centre x n ∣) ((3 +ℕ cosBoundN x +ℕ n) +ℕ d)
      - altSum (cosAbs ∣ centre x n ∣) (3 +ℕ cosBoundN x +ℕ n) ∣
    ≤⟨ altSum-tail-abs≤totSum (λ i → cosAbs ∣ centre x n ∣ i)
         (λ i → cosAbs-nonNeg ∣ centre x n ∣ (0≤∣p∣ (centre x n)) i)
         (3 +ℕ cosBoundN x +ℕ n) d ⟩
    totSum (λ i → cosAbs ∣ centre x n ∣ ((3 +ℕ cosBoundN x +ℕ n) +ℕ i)) d
    ≤⟨ cosFixTail ∣ centre x n ∣ (0≤∣p∣ (centre x n)) (cosBoundN x)
         (centre≤cosBoundN x n) (3 +ℕ cosBoundN x +ℕ n) d
         (NP.m≤m+n (3 +ℕ cosBoundN x) n) ⟩
    (cosGeo-const (cosBoundN x) * 2ℚ)
      * recipPow2 ((3 +ℕ cosBoundN x +ℕ n) ∸ (3 +ℕ cosBoundN x))
    ≤⟨ ≤-reflexive (cong
         (λ z → (cosGeo-const (cosBoundN x) * 2ℚ) * recipPow2 z)
         (∸-anchor (cosBoundN x) n)) ⟩
    (cosGeo-const (cosBoundN x) * 2ℚ) * recipPow2 n
  ≤∎

------------------------------------------------------------------------
-- Power gaps on a bounded window
--
-- 有界窗口上的幂差

-- A bounded base keeps its powers below the embedded bound.
--
-- 有界底数的各次幂都在嵌入界之下。
powQ≤embed : (r : ℚ) (0≤r : 0ℚ ≤ r) (B k : ℕ) (r≤B : r ≤ embed B)
  → powQ r k ≤ embed (B ^ℕ k)
powQ≤embed r 0≤r B k r≤B =
  ≤-trans (powQ-mono r (embed B) 0≤r r≤B k)
    (≤-reflexive (trans (powQ-qpow (embed B) k) (qpow-embed B k)))

-- The level is carried into the next power of the bound.
--
-- 层数被并入界的下一幂。
dia-mul-shift : (k B : ℕ) → B *ℕ (k *ℕ B ^ℕ k) ≡ k *ℕ B ^ℕ suc k
dia-mul-shift k B = begin
  B *ℕ (k *ℕ B ^ℕ k)
    ≡⟨ sym (NP.*-assoc B k (B ^ℕ k)) ⟩
  (B *ℕ k) *ℕ B ^ℕ k
    ≡⟨ cong (λ z → z *ℕ B ^ℕ k) (NP.*-comm B k) ⟩
  (k *ℕ B) *ℕ B ^ℕ k
    ≡⟨ NP.*-assoc k B (B ^ℕ k) ⟩
  k *ℕ (B *ℕ B ^ℕ k)
  ∎

-- One bound factor already dominates the previous power.
--
-- 一个界因子即已支配前一幂。
pow-le-suc : (k B : ℕ) → 1 ≤ℕ B → B ^ℕ k ≤ℕ B ^ℕ suc k
pow-le-suc k B 1≤B =
  beginℕ≤ B ^ℕ k
    ≤ℕ⟨ NP.≤-reflexive (sym (NP.*-identityʳ (B ^ℕ k))) ⟩
    B ^ℕ k *ℕ 1
    ≤ℕ⟨ NP.*-mono-≤ (NP.≤-refl {B ^ℕ k}) 1≤B ⟩
    B ^ℕ k *ℕ B
    ≤ℕ⟨ NP.≤-reflexive (NP.*-comm (B ^ℕ k) B) ⟩
    B ^ℕ suc k
  ≤ℕ∎

-- The coefficient of one power step stays below the next power bound.
--
-- 一次幂步的系数落在下一幂界之下。
nat-gap-step : (k B : ℕ) → 1 ≤ℕ B
  → B ^ℕ k +ℕ B *ℕ (k *ℕ B ^ℕ k) ≤ℕ suc k *ℕ B ^ℕ suc k
nat-gap-step k B 1≤B =
  NP.≤-trans
    (NP.+-mono-≤ (pow-le-suc k B 1≤B) (NP.≤-reflexive (dia-mul-shift k B)))
    NP.≤-refl

-- The coefficient bound transfers to the rationals by the embedding.
--
-- 系数界经嵌入转移到有理数上。
embed-gap-step : (k B : ℕ) → 1 ≤ℕ B
  → embed (B ^ℕ k) + embed B * embed (k *ℕ B ^ℕ k)
    ≤ embed (suc k *ℕ B ^ℕ suc k)
embed-gap-step k B 1≤B =
  begin≤ embed (B ^ℕ k) + embed B * embed (k *ℕ B ^ℕ k)
    ≈⟨ cong₂ _+_ refl (sym (embed-*-hom B (k *ℕ B ^ℕ k))) ⟩
    embed (B ^ℕ k) + embed (B *ℕ (k *ℕ B ^ℕ k))
    ≈⟨ sym (embed-+-hom (B ^ℕ k) (B *ℕ (k *ℕ B ^ℕ k))) ⟩
    embed (B ^ℕ k +ℕ B *ℕ (k *ℕ B ^ℕ k))
    ≤⟨ embed-mono-≤ (nat-gap-step k B 1≤B) ⟩
    embed (suc k *ℕ B ^ℕ suc k)
  ≤∎

-- The powers of a bounded base differ by at most the level times the
-- bound power times the base gap.
--
-- 有界底数的两幂之差不大于层数乘幂界乘底数间距。
powGap : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
         (B : ℕ) (1≤B : 1 ≤ℕ B) (r≤B : r ≤ embed B) (k : ℕ)
       → powQ r k - powQ q k ≤ embed (k *ℕ (B ^ℕ k)) * (r - q)
powGap q r 0≤q q≤r B 1≤B r≤B zero =
  begin≤ powQ r 0 - powQ q 0
    ≈⟨ +-inverseʳ 1ℚ ⟩
    0ℚ
    ≈⟨ sym (*-zeroˡ (r - q)) ⟩
    0ℚ * (r - q)
  ≤∎
powGap q r 0≤q q≤r B 1≤B r≤B (suc k) =
  begin≤ powQ r (suc k) - powQ q (suc k)
    ≈⟨ sym (pow-diff-split r q k) ⟩
    powQ r k * (r - q) + q * (powQ r k - powQ q k)
    ≤⟨ +-mono-≤
         (*-mono-≤-nonNeg {a = powQ r k} {a' = embed (B ^ℕ k)}
           {b = r - q} {b' = r - q}
           (powQ-nonNeg r (≤-trans 0≤q q≤r) k)
           (powQ≤embed r (≤-trans 0≤q q≤r) B k r≤B)
           (sub-nonNeg q r q≤r) ≤-refl)
         (*-mono-≤-nonNeg {a = q} {a' = embed B}
           {b = powQ r k - powQ q k}
           {b' = embed (k *ℕ B ^ℕ k) * (r - q)}
           0≤q (≤-trans q≤r r≤B)
           (sub-nonNeg (powQ q k) (powQ r k)
             (powQ-mono q r 0≤q q≤r k))
           (powGap q r 0≤q q≤r B 1≤B r≤B k)) ⟩
    embed (B ^ℕ k) * (r - q)
      + embed B * (embed (k *ℕ B ^ℕ k) * (r - q))
    ≈⟨ cong (λ z → embed (B ^ℕ k) * (r - q) + z)
         (sym (*-assoc (embed B) (embed (k *ℕ B ^ℕ k)) (r - q))) ⟩
    embed (B ^ℕ k) * (r - q)
      + (embed B * embed (k *ℕ B ^ℕ k)) * (r - q)
    ≈⟨ sym (*-distribʳ-+ (r - q) (embed (B ^ℕ k))
         (embed B * embed (k *ℕ B ^ℕ k))) ⟩
    (embed (B ^ℕ k) + embed B * embed (k *ℕ B ^ℕ k)) * (r - q)
    ≤⟨ *-mono-≤-nonNeg
         (≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
           (+-mono-≤ {0ℚ} {embed (B ^ℕ k)} {0ℚ}
             {embed B * embed (k *ℕ B ^ℕ k)}
             (0≤embed (B ^ℕ k))
             (mul-nonNeg (0≤embed B) (0≤embed (k *ℕ B ^ℕ k)))))
         (embed-gap-step k B 1≤B) (sub-nonNeg q r q≤r) ≤-refl ⟩
    embed (suc k *ℕ B ^ℕ suc k) * (r - q)
  ≤∎

------------------------------------------------------------------------
-- Per-term gaps at any base
--
-- 任意底数的逐项差界


-- Two cosine terms of nearby bases differ proportionally to the gap, with
-- the factorial weight kept outside the coefficient.
--
-- 两近邻底数的余弦项之差与间距成比例，阶乘权重留在系数之外。
cosAbs-diff-gap : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
                  (B : ℕ) (1≤B : 1 ≤ℕ B) (r≤B : r ≤ embed B) (n : ℕ)
                → ∣ cosAbs r n - cosAbs q n ∣
                  ≤ embed (cosIdx n *ℕ B ^ℕ cosIdx n) * (r - q)
                    * invProd (cosIdx n)
cosAbs-diff-gap q r 0≤q q≤r B 1≤B r≤B n =
  begin≤ ∣ cosAbs r n - cosAbs q n ∣
    ≈⟨ cong₂ (λ a b → ∣ a - b ∣)
        (term-factorial r (cosIdx n)) (term-factorial q (cosIdx n)) ⟩
    ∣ powQ r (cosIdx n) * invProd (cosIdx n)
      - powQ q (cosIdx n) * invProd (cosIdx n) ∣
    ≈⟨ cong ∣_∣ (sym (*ʳ-sub (powQ r (cosIdx n)) (powQ q (cosIdx n))
        (invProd (cosIdx n)))) ⟩
    ∣ (powQ r (cosIdx n) - powQ q (cosIdx n)) * invProd (cosIdx n) ∣
    ≈⟨ ∣p*q∣≡∣p∣*∣q∣ (powQ r (cosIdx n) - powQ q (cosIdx n))
        (invProd (cosIdx n)) ⟩
    ∣ powQ r (cosIdx n) - powQ q (cosIdx n) ∣ * ∣ invProd (cosIdx n) ∣
    ≈⟨ cong (λ z → ∣ powQ r (cosIdx n) - powQ q (cosIdx n) ∣ * z)
        (0≤p⇒∣p∣≡p (invProd-nonNeg (cosIdx n))) ⟩
    ∣ powQ r (cosIdx n) - powQ q (cosIdx n) ∣ * invProd (cosIdx n)
    ≈⟨ cong (λ z → z * invProd (cosIdx n))
        (0≤p⇒∣p∣≡p (sub-nonNeg (powQ q (cosIdx n)) (powQ r (cosIdx n))
          (powQ-mono q r 0≤q q≤r (cosIdx n)))) ⟩
    (powQ r (cosIdx n) - powQ q (cosIdx n)) * invProd (cosIdx n)
    ≤⟨ *-mono-≤-nonNeg
        {a = powQ r (cosIdx n) - powQ q (cosIdx n)}
        {a' = embed (cosIdx n *ℕ B ^ℕ cosIdx n) * (r - q)}
        {b = invProd (cosIdx n)} {b' = invProd (cosIdx n)}
        (sub-nonNeg (powQ q (cosIdx n)) (powQ r (cosIdx n))
          (powQ-mono q r 0≤q q≤r (cosIdx n)))
        (powGap q r 0≤q q≤r B 1≤B r≤B (cosIdx n))
        (invProd-nonNeg (cosIdx n)) ≤-refl ⟩
    (embed (cosIdx n *ℕ B ^ℕ cosIdx n) * (r - q)) * invProd (cosIdx n)
  ≤∎

-- Ordering the factors puts the constant gap on the right of each term.
--
-- 重排因子把常数间距放到每项的右侧。
gap-term-comm : (C : ℚ) (d : ℚ) (n : ℕ)
  → (C * d) * invProd (cosIdx n) ≡ (C * invProd (cosIdx n)) * d
gap-term-comm C d n = begin
  (C * d) * invProd (cosIdx n)
    ≡⟨ *-assoc C d (invProd (cosIdx n)) ⟩
  C * (d * invProd (cosIdx n))
    ≡⟨ cong (C *_) (*-comm d (invProd (cosIdx n))) ⟩
  C * (invProd (cosIdx n) * d)
    ≡⟨ sym (*-assoc C (invProd (cosIdx n)) d) ⟩
  (C * invProd (cosIdx n)) * d
  ∎

-- The middle segment of two truncations is controlled by the gap times the
-- weighted coefficient sum.
--
-- 两截断的中段由间距乘以加权系数和所控制。
cosDiaMid : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
            (B : ℕ) (1≤B : 1 ≤ℕ B) (r≤B : r ≤ embed B)
            (T : ℕ) (1≤T : 1 ≤ℕ T)
          → ∣ altSum (cosAbs r) T - altSum (cosAbs q) T ∣
            ≤ (r - q) * sumTo (λ t → embed (cosIdx t *ℕ B ^ℕ cosIdx t)
                                 * invProd (cosIdx t)) (T ∸ 1)
cosDiaMid q r 0≤q q≤r B 1≤B r≤B T 1≤T =
  begin≤ ∣ altSum (cosAbs r) T - altSum (cosAbs q) T ∣
    ≈⟨ cong ∣_∣ (altSum-diff (cosAbs r) (cosAbs q) T) ⟩
    ∣ altSum (λ t → cosAbs r t - cosAbs q t) T ∣
    ≤⟨ altSum-diff-abs (cosAbs r) (cosAbs q) T 1≤T ⟩
    sumTo (λ t → ∣ cosAbs r t - cosAbs q t ∣) (T ∸ 1)
    ≤⟨ sumTo-mono (λ t → ∣ cosAbs r t - cosAbs q t ∣)
         (λ t → (embed (cosIdx t *ℕ B ^ℕ cosIdx t) * invProd (cosIdx t))
                  * (r - q))
         (λ t → ≤-trans
           (cosAbs-diff-gap q r 0≤q q≤r B 1≤B r≤B t)
           (≤-reflexive (gap-term-comm (embed (cosIdx t *ℕ B ^ℕ cosIdx t))
             (r - q) t)))
         (T ∸ 1) ⟩
    sumTo (λ t → (embed (cosIdx t *ℕ B ^ℕ cosIdx t) * invProd (cosIdx t))
              * (r - q)) (T ∸ 1)
    ≈⟨ sumTo-scale (λ t → embed (cosIdx t *ℕ B ^ℕ cosIdx t)
                      * invProd (cosIdx t)) (r - q) (T ∸ 1) ⟩
    sumTo (λ t → embed (cosIdx t *ℕ B ^ℕ cosIdx t)
             * invProd (cosIdx t)) (T ∸ 1) * (r - q)
    ≈⟨ *-comm (sumTo (λ t → embed (cosIdx t *ℕ B ^ℕ cosIdx t)
                        * invProd (cosIdx t)) (T ∸ 1)) (r - q) ⟩
    (r - q) * sumTo (λ t → embed (cosIdx t *ℕ B ^ℕ cosIdx t)
                       * invProd (cosIdx t)) (T ∸ 1)
  ≤∎

------------------------------------------------------------------------
-- Weighted geometric bound
--
-- 加权几何界

-- The weight `(d+1)*2^-d` summed over the first `T` terms.
--
-- 权重 `(d+1)*2^-d` 在前 `T` 项上的和。
diaW : ℕ → ℚ
diaW T = totSum (λ d → embed (suc d) * recipPow2 d) T

-- The constant the weighted sum telescopes against.
--
-- 加权和望远镜化所对的常数。
diaW-const : ℚ
diaW-const = 2ℚ * embed 2 * recipPow2 0

-- The natural-number index identity behind the doubling.
--
-- 加倍背后的自然数索引恒等式。
dia-idx-nat : (T : ℕ) → 2 *ℕ suc (suc T) ≡ suc (suc (suc T)) +ℕ suc T
dia-idx-nat T = begin
  2 *ℕ suc (suc T)
    ≡⟨ cong (suc (suc T) +ℕ_) (NP.+-identityʳ (suc (suc T))) ⟩
  suc (suc T) +ℕ suc (suc T)
    ≡⟨ cong (λ z → suc (suc z)) (NP.+-suc T (suc T)) ⟩
  suc (suc (suc T)) +ℕ suc T
  ∎

-- Twice a doubled index equals the two neighbouring indices.
--
-- 二倍的双后继下标等于两个相邻下标之和。
dia-idx : (T : ℕ)
  → 2ℚ * embed (suc (suc T)) ≡ embed (suc (suc (suc T))) + embed (suc T)
dia-idx T = begin
  2ℚ * embed (suc (suc T))
    ≡⟨ sym (embed-*-hom 2 (suc (suc T))) ⟩
  embed (2 *ℕ suc (suc T))
    ≡⟨ cong embed (dia-idx-nat T) ⟩
  embed (suc (suc (suc T)) +ℕ suc T)
    ≡⟨ embed-+-hom (suc (suc (suc T))) (suc T) ⟩
  embed (suc (suc (suc T))) + embed (suc T)
  ∎

-- The successor term carries the same weight one index down.
--
-- 后继项把同一权重降一个下标。
diaW-shift : (T : ℕ)
  → 2ℚ * embed (suc (suc (suc T))) * recipPow2 (suc T)
    ≡ embed (suc (suc (suc T))) * recipPow2 T
diaW-shift T = begin
  (2ℚ * embed (suc (suc (suc T)))) * recipPow2 (suc T)
    ≡⟨ *-assoc 2ℚ (embed (suc (suc (suc T)))) (recipPow2 (suc T)) ⟩
  2ℚ * (embed (suc (suc (suc T))) * recipPow2 (suc T))
    ≡⟨ cong (2ℚ *_) (*-comm (embed (suc (suc (suc T)))) (recipPow2 (suc T))) ⟩
  2ℚ * (recipPow2 (suc T) * embed (suc (suc (suc T))))
    ≡⟨ sym (*-assoc 2ℚ (recipPow2 (suc T)) (embed (suc (suc (suc T))))) ⟩
  (2ℚ * recipPow2 (suc T)) * embed (suc (suc (suc T)))
    ≡⟨ cong (λ z → z * embed (suc (suc (suc T)))) (rSum-step 0 T) ⟩
  recipPow2 T * embed (suc (suc (suc T)))
    ≡⟨ *-comm (recipPow2 T) (embed (suc (suc (suc T)))) ⟩
  embed (suc (suc (suc T))) * recipPow2 T
  ∎

-- The weighted sum telescopes to a constant.
--
-- 加权和望远镜化为常数。
diaW-tel : (T : ℕ)
  → diaW T + 2ℚ * embed (suc (suc T)) * recipPow2 T ≡ diaW-const
diaW-tel zero = +-identityˡ (2ℚ * embed 2 * recipPow2 0)
diaW-tel (suc T) = begin
  (diaW T + embed (suc T) * recipPow2 T)
    + 2ℚ * embed (suc (suc (suc T))) * recipPow2 (suc T)
    ≡⟨ cong (λ z → (diaW T + embed (suc T) * recipPow2 T) + z) (diaW-shift T) ⟩
  (diaW T + embed (suc T) * recipPow2 T)
    + embed (suc (suc (suc T))) * recipPow2 T
    ≡⟨ +-assoc (diaW T) (embed (suc T) * recipPow2 T)
         (embed (suc (suc (suc T))) * recipPow2 T) ⟩
  diaW T + (embed (suc T) * recipPow2 T
              + embed (suc (suc (suc T))) * recipPow2 T)
    ≡⟨ cong (diaW T +_) (+-comm (embed (suc T) * recipPow2 T)
         (embed (suc (suc (suc T))) * recipPow2 T)) ⟩
  diaW T + (embed (suc (suc (suc T))) * recipPow2 T
              + embed (suc T) * recipPow2 T)
    ≡⟨ cong (diaW T +_) (sym (*-distribʳ-+ (recipPow2 T)
         (embed (suc (suc (suc T)))) (embed (suc T)))) ⟩
  diaW T + (embed (suc (suc (suc T))) + embed (suc T)) * recipPow2 T
    ≡⟨ cong (λ z → diaW T + z * recipPow2 T) (sym (dia-idx T)) ⟩
  diaW T + 2ℚ * embed (suc (suc T)) * recipPow2 T
    ≡⟨ diaW-tel T ⟩
  diaW-const
  ∎

-- The remainder term is non-negative.
--
-- 余项非负。
diaW-rem-nonNeg : (T : ℕ) → 0ℚ ≤ 2ℚ * embed (suc (suc T)) * recipPow2 T
diaW-rem-nonNeg T =
  mul-nonNeg (mul-nonNeg (0≤embed 2) (0≤embed (suc (suc T)))) (0≤recipPow2 T)

-- The weighted sum stays under the constant.
--
-- 加权和不超过该常数。
diaWeight≤ : (T : ℕ) → diaW T ≤ diaW-const
diaWeight≤ T =
  ≤-trans (m≤m+nℚ (diaW T) (2ℚ * embed (suc (suc T)) * recipPow2 T)
    (diaW-rem-nonNeg T))
    (≤-reflexive (diaW-tel T))

------------------------------------------------------------------------
-- Tail of the middle bound
--
-- 中段界的尾部

-- The zero-based sum is the total sum one index further.
--
-- 零基和等于多一个下标的总和。
sumTo-suc-totSum : (f : ℕ → ℚ) (D : ℕ) → sumTo f D ≡ totSum f (suc D)
sumTo-suc-totSum f zero = sym (+-identityˡ (f 0))
sumTo-suc-totSum f (suc D) = cong (_+ f (suc D)) (sumTo-suc-totSum f D)

-- The partial sum of the reciprocal powers stays under the telescoped bound.
--
-- 二进倒数部分和不超过望远镜界。
sumTo-recipPow2≤ : (D : ℕ) → sumTo (λ d → recipPow2 d) D ≤ 2ℚ * recipPow2 0
sumTo-recipPow2≤ D =
  ≤-trans (≤-reflexive (sumTo-suc-totSum (λ d → recipPow2 d) D)) (rSum≤ 0 (suc D))

-- The doubled coefficient is non-negative.
--
-- 系数的二倍非负。
ge0-two-cosGeo : (B : ℕ) → 0ℚ ≤ 2ℚ * cosGeo-const B
ge0-two-cosGeo B = mul-nonNeg (0≤embed 2) (0≤cosGeo-const B)

-- A tail term is bounded by twice the geometric model.
--
-- 尾项被几何模型的两倍界住。
cosAbs-tail-gap : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
  (B : ℕ) (1≤B : 1 ≤ℕ B) (r≤B : r ≤ embed B) (d : ℕ)
  → ∣ cosAbs r (3 +ℕ (B +ℕ d)) - cosAbs q (3 +ℕ (B +ℕ d)) ∣
    ≤ 2ℚ * cosGeo-const B * recipPow2 d
cosAbs-tail-gap q r 0≤q q≤r B 1≤B r≤B d =
  begin≤ ∣ cosAbs r (3 +ℕ (B +ℕ d)) - cosAbs q (3 +ℕ (B +ℕ d)) ∣
    ≤⟨ ∣p-q∣≤∣p∣+∣q∣ (cosAbs r (3 +ℕ (B +ℕ d)))
         (cosAbs q (3 +ℕ (B +ℕ d))) ⟩
    ∣ cosAbs r (3 +ℕ (B +ℕ d)) ∣ + ∣ cosAbs q (3 +ℕ (B +ℕ d)) ∣
    ≈⟨ cong₂ _+_ (0≤p⇒∣p∣≡p (cosAbs-nonNeg r (≤-trans 0≤q q≤r) (3 +ℕ (B +ℕ d))))
         (0≤p⇒∣p∣≡p (cosAbs-nonNeg q 0≤q (3 +ℕ (B +ℕ d)))) ⟩
    cosAbs r (3 +ℕ (B +ℕ d)) + cosAbs q (3 +ℕ (B +ℕ d))
    ≤⟨ +-mono-≤ (cosTerm-geo r (≤-trans 0≤q q≤r) B r≤B d)
         (cosTerm-geo q 0≤q B (≤-trans q≤r r≤B) d) ⟩
    cosGeo-const B * recipPow2 d + cosGeo-const B * recipPow2 d
    ≈⟨ sym (*-distribʳ-+ (recipPow2 d) (cosGeo-const B) (cosGeo-const B)) ⟩
    (cosGeo-const B + cosGeo-const B) * recipPow2 d
    ≈⟨ cong (λ z → z * recipPow2 d) (sym (two-mul-add (cosGeo-const B))) ⟩
    (2ℚ * cosGeo-const B) * recipPow2 d
  ≤∎

-- The whole tail sum is bounded by a constant independent of the truncation.
--
-- 整段尾部被一个与截断无关的常数界住。
cosDiaTailBound : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
  (B : ℕ) (1≤B : 1 ≤ℕ B) (r≤B : r ≤ embed B) (D : ℕ)
  → sumTo (λ d → ∣ cosAbs r (3 +ℕ (B +ℕ d)) - cosAbs q (3 +ℕ (B +ℕ d)) ∣) D
    ≤ 2ℚ * cosGeo-const B * (2ℚ * recipPow2 0)
cosDiaTailBound q r 0≤q q≤r B 1≤B r≤B D =
  begin≤ sumTo (λ d → ∣ cosAbs r (3 +ℕ (B +ℕ d))
                          - cosAbs q (3 +ℕ (B +ℕ d)) ∣) D
    ≤⟨ sumTo-mono (λ d → ∣ cosAbs r (3 +ℕ (B +ℕ d))
                              - cosAbs q (3 +ℕ (B +ℕ d)) ∣)
         (λ d → 2ℚ * cosGeo-const B * recipPow2 d)
         (λ d → cosAbs-tail-gap q r 0≤q q≤r B 1≤B r≤B d) D ⟩
    sumTo (λ d → 2ℚ * cosGeo-const B * recipPow2 d) D
    ≤⟨ sumTo-mono (λ d → 2ℚ * cosGeo-const B * recipPow2 d)
         (λ d → recipPow2 d * (2ℚ * cosGeo-const B))
         (λ d → ≤-reflexive (*-comm (2ℚ * cosGeo-const B) (recipPow2 d))) D ⟩
    sumTo (λ d → recipPow2 d * (2ℚ * cosGeo-const B)) D
    ≈⟨ sumTo-scale (λ d → recipPow2 d) (2ℚ * cosGeo-const B) D ⟩
    sumTo (λ d → recipPow2 d) D * (2ℚ * cosGeo-const B)
    ≤⟨ *-mono-≤-nonNeg (sumTo-nonNeg (λ d → recipPow2 d) (λ d → 0≤recipPow2 d) D)
         (sumTo-recipPow2≤ D) (ge0-two-cosGeo B) (≤-refl) ⟩
    (2ℚ * recipPow2 0) * (2ℚ * cosGeo-const B)
    ≤⟨ ≤-reflexive (*-comm (2ℚ * recipPow2 0) (2ℚ * cosGeo-const B)) ⟩
    2ℚ * cosGeo-const B * (2ℚ * recipPow2 0)
  ≤∎
