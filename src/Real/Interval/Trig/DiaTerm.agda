------------------------------------------------------------------------
-- Anchors, alignment and modulus of the shifted cosine term
--
-- 平移余弦项的锚点、对齐与模数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaTerm where

open import Data.Nat using (ℕ; _+_; _∸_; _≤_; _⊔_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; ∣_∣; _*_; _-_; -_; _<_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using
  (≤-trans; ≤-refl; ≤-reflexive; ≤-total; 0≤∣p∣; +-mono-≤; *-assoc; *-zeroˡ
  ; ≤-<-trans; <⇒≤) renaming (+-comm to +-commℚ)
open import Data.Sum using ([_,_]′)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; cong₂; refl; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (embed; 2ℚ; embed-mono-≤; ε; module CauchySeq)
open import Real.CauchyToInterval using (point; centre-point)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (_+ℝ_)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Bounded using (m≤m+nℚ)
open import Real.Interval.Continuity using (centre-add-emb)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; 0≤recipPow2; abs-swap; recipPow2-bound; recipPow2-mono
  ; add-self; 0<embed2)
open import Real.Interval.Rational using (0≤sum)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.SumTools using (altSum-tail-abs≤totSum)
open import Real.Interval.Trig.CosDiagTail using (cosDiaTerm; cosFixTail)
open import Real.Interval.Trig.CosTotal using
  (cosBoundN; cosGeo-const; 0≤cosGeo-double; centre≤cosBoundN)
open import Real.Interval.Trig.Term using (cosAbs; cosAbs-nonNeg)
open import Real.IntervalEquiv using (centre; recipPow2)

------------------------------------------------------------------------
-- The level centre of the shifted carrier
--
-- 平移载元的层中心

-- The shifted carrier has, at every level, the same centre as the point
-- built from the shifted centre, which is the only bridge from the
-- layered formula to the point layer.
--
-- 平移载元在每一层上的中心，与由该平移中心作出的点的层中心相同，这正
-- 是层式公式通往点层的唯一桥。
centre-shift-point : (x : RealI) (h : ℚ) (n : ℕ)
  → centre (x +ℝ embedℚ h) n ≡ centre (point (centre x n +ℚ h)) n
centre-shift-point x h n =
  trans (centre-add-emb x h n) (sym (centre-point (centre x n +ℚ h) n))

------------------------------------------------------------------------
-- The coefficient sequence of the shifted carrier
--
-- 平移载元的系数序列

-- The coefficient sequence of the shifted carrier is read at the point
-- carrier's centre, while the truncation anchor stays the shifted one.
--
-- 平移载元的系数序列读在点载元的中心上，截断锚点仍取平移后的那个。
cosDiaTerm-shift : (x : RealI) (h : ℚ) (n : ℕ)
  → cosDiaTerm (x +ℝ embedℚ h) n
    ≡ altSum (cosAbs (∣ centre (point (centre x n +ℚ h)) n ∣))
        (3 + cosBoundN (x +ℝ embedℚ h) + n)
cosDiaTerm-shift x h n =
  cong (λ z → altSum (cosAbs (∣ z ∣)) (3 + cosBoundN (x +ℝ embedℚ h) + n))
    (centre-shift-point x h n)

------------------------------------------------------------------------
-- The coefficient term of the shifted carrier
--
-- 平移载元的系数通项

-- Each coefficient of the shifted carrier equals the coefficient of the
-- point carrier's centre at the same level.
--
-- 平移载元的每个系数，都等于点载元中心在同一层上的系数。
cosAbs-shift : (x : RealI) (h : ℚ) (n j : ℕ)
  → cosAbs (∣ centre (x +ℝ embedℚ h) n ∣) j
    ≡ cosAbs (∣ centre (point (centre x n +ℚ h)) n ∣) j
cosAbs-shift x h n j =
  cong (λ z → cosAbs (∣ z ∣) j) (centre-shift-point x h n)

------------------------------------------------------------------------
-- The tail difference at an arbitrary anchor
--
-- 任意锚点上的尾部差

-- Two truncations of the cosine coefficients, taken at a common level,
-- differ by at most the doubled geometric scale of any anchor dominating
-- the base.
--
-- 余弦系数在同一层上的两段截断之差，不超过任何一个压住底数的锚点的
-- 二倍几何量标。
cosAbs-tail-anchor : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (A : ℕ) (q≤A : q ≤ℚ embed A)
  (n d : ℕ) (h : 3 + A ≤ n)
  → ∣ altSum (cosAbs q) (n + d) - altSum (cosAbs q) n ∣
    ≤ℚ (cosGeo-const A * 2ℚ) * recipPow2 (n ∸ (3 + A))
cosAbs-tail-anchor q 0≤q A q≤A n d h =
  ≤-trans (altSum-tail-abs≤totSum (cosAbs q) (λ j → cosAbs-nonNeg q 0≤q j) n d)
    (cosFixTail q 0≤q A q≤A n d h)

------------------------------------------------------------------------
-- The two-sided truncation difference at an arbitrary anchor
--
-- 任意锚点上的双侧截断差

-- The shorter truncation leads: the whole difference is carried by the
-- tail of the longer truncation, which the doubled scale at the shorter
-- level dominates.
--
-- 较短者在前：整段差由较长者的尾部承担，并被较短层上的二倍量标压住。
cosAbs-anchor-lead : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (A : ℕ) (q≤A : q ≤ℚ embed A)
  (n m : ℕ) (hn : 3 + A ≤ n) (n≤m : n ≤ m)
  → ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣
    ≤ℚ (cosGeo-const A * 2ℚ) * (recipPow2 (n ∸ (3 + A)) +ℚ recipPow2 (m ∸ (3 + A)))
cosAbs-anchor-lead q 0≤q A q≤A n m hn n≤m =
  begin≤ ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣
    ≈⟨ cong (λ z → ∣ altSum (cosAbs q) n - altSum (cosAbs q) z ∣) reindex ⟩
  ∣ altSum (cosAbs q) n - altSum (cosAbs q) (n + d) ∣
    ≈⟨ abs-swap (altSum (cosAbs q) n) (altSum (cosAbs q) (n + d)) ⟩
  ∣ altSum (cosAbs q) (n + d) - altSum (cosAbs q) n ∣
    ≤⟨ cosAbs-tail-anchor q 0≤q A q≤A n d hn ⟩
  (cosGeo-const A * 2ℚ) * recipPow2 (n ∸ (3 + A))
    ≤⟨ *-mono-≤-nonNeg (0≤cosGeo-double A) ≤-refl
         (0≤recipPow2 (n ∸ (3 + A))) (m≤m+nℚ _ _ (0≤recipPow2 (m ∸ (3 + A)))) ⟩
  (cosGeo-const A * 2ℚ) * (recipPow2 (n ∸ (3 + A)) +ℚ recipPow2 (m ∸ (3 + A)))
  ≤∎
  where
  d : ℕ
  d = m ∸ n

  reindex : m ≡ n + d
  reindex = trans (sym (NP.m∸n+n≡m n≤m)) (NP.+-comm d n)

-- The longer truncation leads: the absolute difference swaps the tail to
-- the other side, and commuted summands put the shorter level back in
-- front.
--
-- 较长者在前：绝对差把尾部翻到另一侧，交换加项后仍把较短层放回前面。
cosAbs-anchor-trail : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (A : ℕ) (q≤A : q ≤ℚ embed A)
  (n m : ℕ) (hm : 3 + A ≤ m) (m≤n : m ≤ n)
  → ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣
    ≤ℚ (cosGeo-const A * 2ℚ) * (recipPow2 (n ∸ (3 + A)) +ℚ recipPow2 (m ∸ (3 + A)))
cosAbs-anchor-trail q 0≤q A q≤A n m hm m≤n =
  begin≤ ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣
    ≈⟨ abs-swap (altSum (cosAbs q) n) (altSum (cosAbs q) m) ⟩
  ∣ altSum (cosAbs q) m - altSum (cosAbs q) n ∣
    ≈⟨ cong (λ z → ∣ altSum (cosAbs q) m - altSum (cosAbs q) z ∣) reindex ⟩
  ∣ altSum (cosAbs q) m - altSum (cosAbs q) (m + d) ∣
    ≈⟨ abs-swap (altSum (cosAbs q) m) (altSum (cosAbs q) (m + d)) ⟩
  ∣ altSum (cosAbs q) (m + d) - altSum (cosAbs q) m ∣
    ≤⟨ cosAbs-tail-anchor q 0≤q A q≤A m d hm ⟩
  (cosGeo-const A * 2ℚ) * recipPow2 (m ∸ (3 + A))
    ≤⟨ *-mono-≤-nonNeg (0≤cosGeo-double A) ≤-refl
         (0≤recipPow2 (m ∸ (3 + A))) raise ⟩
  (cosGeo-const A * 2ℚ) * (recipPow2 (n ∸ (3 + A)) +ℚ recipPow2 (m ∸ (3 + A)))
  ≤∎
  where
  d : ℕ
  d = n ∸ m

  reindex : n ≡ m + d
  reindex = trans (sym (NP.m∸n+n≡m m≤n)) (NP.+-comm d m)

  raise : recipPow2 (m ∸ (3 + A)) ≤ℚ recipPow2 (n ∸ (3 + A)) +ℚ recipPow2 (m ∸ (3 + A))
  raise =
    ≤-trans (m≤m+nℚ (recipPow2 (m ∸ (3 + A))) (recipPow2 (n ∸ (3 + A)))
      (0≤recipPow2 (n ∸ (3 + A))))
      (≤-reflexive (+-commℚ (recipPow2 (m ∸ (3 + A))) (recipPow2 (n ∸ (3 + A)))))

-- Two truncations at a common level differ by at most the doubled scale
-- at either level, for any anchor dominating the base.
--
-- 同一层上的两段截断之差，对任何压住底数的锚点，都不超过两层的二倍量标之和。
cosAbs-anchor : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (A : ℕ) (q≤A : q ≤ℚ embed A)
  (n m : ℕ) (hn : 3 + A ≤ n) (hm : 3 + A ≤ m)
  → ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣
    ≤ℚ (cosGeo-const A * 2ℚ) * (recipPow2 (n ∸ (3 + A)) +ℚ recipPow2 (m ∸ (3 + A)))
cosAbs-anchor q 0≤q A q≤A n m hn hm =
  ([_,_]′ (λ n≤m → cosAbs-anchor-lead q 0≤q A q≤A n m hn n≤m)
          (λ m≤n → cosAbs-anchor-trail q 0≤q A q≤A n m hm m≤n))
    (NP.≤-total n m)

------------------------------------------------------------------------
-- A single anchor for two carriers
--
-- 两个载元共用一枚锚点

-- Joining the anchors does not relax the level requirement but raises it:
-- both levels must clear the joined anchor. What the lemma supplies is the
-- single dominance witness, read off either carrier.
--
-- 合并锚点并不放松层数要求，反而抬高它：两侧层数都须越过合并锚点。
-- 本引理提供的是那条唯一的压住见证，由任一载元读出。
cosAbs-anchor-common : (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (A₁ A₂ : ℕ)
  (q≤A₁ : q ≤ℚ embed A₁) (q≤A₂ : q ≤ℚ embed A₂)
  (n m : ℕ) (hn : 3 + (A₁ ⊔ A₂) ≤ n) (hm : 3 + (A₁ ⊔ A₂) ≤ m)
  → ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣
    ≤ℚ (cosGeo-const (A₁ ⊔ A₂) * 2ℚ)
      * (recipPow2 (n ∸ (3 + (A₁ ⊔ A₂))) +ℚ recipPow2 (m ∸ (3 + (A₁ ⊔ A₂))))
cosAbs-anchor-common q 0≤q A₁ A₂ q≤A₁ q≤A₂ n m hn hm =
  cosAbs-anchor q 0≤q (A₁ ⊔ A₂) joins n m hn hm
  where
  joins : q ≤ℚ embed (A₁ ⊔ A₂)
  joins = ≤-trans q≤A₁ (embed-mono-≤ (NP.m≤m⊔n A₁ A₂))

------------------------------------------------------------------------
-- Aligning the diagonal truncations of two carriers
--
-- 对齐两个载元的对角截断

-- The shifted carrier and the point carrier at the shifted centre share
-- their coefficient sequence at every level; the two truncation ranks only
-- differ by the two anchors, so the joined anchor dominates the gap.
--
-- 平移载元与其平移中心处的点载元，在每一层上共用同一条系数序列；两段
-- 截断只差在两个锚点上，故合并锚点压住这段落差。
cosDiaTerm-align : (x : RealI) (h : ℚ) (n : ℕ)
  (hn : 3 + (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h)))
        ≤ 3 + cosBoundN (x +ℝ embedℚ h) + n)
  (hm : 3 + (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h)))
        ≤ 3 + cosBoundN (point (centre x n +ℚ h)) + n)
  → ∣ cosDiaTerm (x +ℝ embedℚ h) n - cosDiaTerm (point (centre x n +ℚ h)) n ∣
    ≤ℚ (cosGeo-const (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h))) * 2ℚ)
      * (recipPow2 ((3 + cosBoundN (x +ℝ embedℚ h) + n)
            ∸ (3 + (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h)))))
        +ℚ recipPow2 ((3 + cosBoundN (point (centre x n +ℚ h)) + n)
            ∸ (3 + (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h))))))
cosDiaTerm-align x h n hn hm =
  ≤-trans (≤-reflexive eqL)
    (cosAbs-anchor-common q 0≤q a₁ a₂ q≤a₁ q≤a₂ (3 + a₁ + n) (3 + a₂ + n) hn hm)
  where
  a₁ : ℕ
  a₁ = cosBoundN (x +ℝ embedℚ h)

  a₂ : ℕ
  a₂ = cosBoundN (point (centre x n +ℚ h))

  q : ℚ
  q = ∣ centre (point (centre x n +ℚ h)) n ∣

  0≤q : 0ℚ ≤ℚ q
  0≤q = 0≤∣p∣ (centre (point (centre x n +ℚ h)) n)

  q≤a₁ : q ≤ℚ embed a₁
  q≤a₁ =
    ≤-trans
      (≤-reflexive (cong (λ z → ∣ z ∣) (sym (centre-shift-point x h n))))
      (centre≤cosBoundN (x +ℝ embedℚ h) n)

  q≤a₂ : q ≤ℚ embed a₂
  q≤a₂ = centre≤cosBoundN (point (centre x n +ℚ h)) n

  eqL : ∣ cosDiaTerm (x +ℝ embedℚ h) n - cosDiaTerm (point (centre x n +ℚ h)) n ∣
      ≡ ∣ altSum (cosAbs q) (3 + a₁ + n) - altSum (cosAbs q) (3 + a₂ + n) ∣
  eqL =
    cong₂ (λ p r → ∣ p - r ∣) (cosDiaTerm-shift x h n) refl

------------------------------------------------------------------------
-- The scale of the aligned truncations
--
-- 对齐截断的量标

-- The quadrupled geometric scale at the joined anchor is nonnegative,
-- which makes it usable as a decay budget.
--
-- 合并锚点处四倍的几何量标非负，因而可作衰减预算。
0≤cosDia-scale : (x : RealI) (h : ℚ) (n : ℕ)
  → 0ℚ ≤ℚ (cosGeo-const (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h))) * 2ℚ) * 2ℚ
0≤cosDia-scale x h n =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg ≤-refl
      (0≤cosGeo-double (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h))))
      ≤-refl (<⇒≤ 0<embed2))

-- The decay threshold of the aligned truncations, read off the quadrupled
-- scale at the joined anchor.
--
-- 对齐截断的衰减阈值，取合并锚点处四倍量标所对应的那个。
cosDiaModC : (x : RealI) (h : ℚ) (n k : ℕ) → ℕ
cosDiaModC x h n k =
  proj₁ (recipPow2-bound
    ((cosGeo-const (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h))) * 2ℚ) * 2ℚ)
    (0≤cosDia-scale x h n) k)

------------------------------------------------------------------------
-- The aligned truncations differ by less than any precision
--
-- 对齐的两段截断相差不足任一层精度

-- Past the decay threshold the aligned truncation difference falls below
-- the k-th precision, since both geometric tails share one anchor.
--
-- 越过衰减阈值后，对齐的截断差落到第 k 层精度之下，因为两段几何尾部共用
-- 同一个基准。
cosDiaTerm-align-ε : (x : RealI) (h : ℚ) (n : ℕ)
  (hn : 3 + (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h)))
        ≤ 3 + cosBoundN (x +ℝ embedℚ h) + n)
  (hm : 3 + (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h)))
        ≤ 3 + cosBoundN (point (centre x n +ℚ h)) + n)
  (k : ℕ)
  (hN₁ : cosDiaModC x h n k ≤ (3 + cosBoundN (x +ℝ embedℚ h) + n)
             ∸ (3 + (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h)))))
  (hN₂ : cosDiaModC x h n k ≤ (3 + cosBoundN (point (centre x n +ℚ h)) + n)
             ∸ (3 + (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h)))))
  → ∣ cosDiaTerm (x +ℝ embedℚ h) n - cosDiaTerm (point (centre x n +ℚ h)) n ∣ < ε k
cosDiaTerm-align-ε x h n hn hm k hN₁ hN₂ =
  ≤-<-trans
    (begin≤ ∣ cosDiaTerm (x +ℝ embedℚ h) n - cosDiaTerm (point (centre x n +ℚ h)) n ∣
      ≤⟨ cosDiaTerm-align x h n hn hm ⟩
    (cosGeo-const (a₁ ⊔ a₂) * 2ℚ)
      * (recipPow2 ((3 + a₁ + n) ∸ (3 + (a₁ ⊔ a₂)))
          +ℚ recipPow2 ((3 + a₂ + n) ∸ (3 + (a₁ ⊔ a₂))))
      ≤⟨ widen ⟩
    (cosGeo-const (a₁ ⊔ a₂) * 2ℚ) * (2ℚ * recipPow2 (cosDiaModC x h n k))
      ≤⟨ ≤-reflexive (sym (*-assoc (cosGeo-const (a₁ ⊔ a₂) * 2ℚ) 2ℚ (recipPow2 (cosDiaModC x h n k)))) ⟩
    ((cosGeo-const (a₁ ⊔ a₂) * 2ℚ) * 2ℚ) * recipPow2 (cosDiaModC x h n k)
      ≤∎)
    (proj₂ (recipPow2-bound ((cosGeo-const (a₁ ⊔ a₂) * 2ℚ) * 2ℚ) (0≤cosDia-scale x h n) k)
      (cosDiaModC x h n k) NP.≤-refl)
  where
  a₁ : ℕ
  a₁ = cosBoundN (x +ℝ embedℚ h)

  a₂ : ℕ
  a₂ = cosBoundN (point (centre x n +ℚ h))

  pair : recipPow2 ((3 + a₁ + n) ∸ (3 + (a₁ ⊔ a₂)))
           +ℚ recipPow2 ((3 + a₂ + n) ∸ (3 + (a₁ ⊔ a₂)))
         ≤ℚ 2ℚ * recipPow2 (cosDiaModC x h n k)
  pair =
    ≤-trans (+-mono-≤ (recipPow2-mono hN₁) (recipPow2-mono hN₂))
      (≤-reflexive (add-self (recipPow2 (cosDiaModC x h n k))))

  widen : (cosGeo-const (a₁ ⊔ a₂) * 2ℚ)
            * (recipPow2 ((3 + a₁ + n) ∸ (3 + (a₁ ⊔ a₂)))
                +ℚ recipPow2 ((3 + a₂ + n) ∸ (3 + (a₁ ⊔ a₂))))
          ≤ℚ (cosGeo-const (a₁ ⊔ a₂) * 2ℚ) * (2ℚ * recipPow2 (cosDiaModC x h n k))
  nonNeg-tail : 0ℚ ≤ℚ recipPow2 ((3 + a₁ + n) ∸ (3 + (a₁ ⊔ a₂)))
                      +ℚ recipPow2 ((3 + a₂ + n) ∸ (3 + (a₁ ⊔ a₂)))
  nonNeg-tail =
    0≤sum (recipPow2 ((3 + a₁ + n) ∸ (3 + (a₁ ⊔ a₂))))
      (recipPow2 ((3 + a₂ + n) ∸ (3 + (a₁ ⊔ a₂))))
      (0≤recipPow2 ((3 + a₁ + n) ∸ (3 + (a₁ ⊔ a₂))))
      (0≤recipPow2 ((3 + a₂ + n) ∸ (3 + (a₁ ⊔ a₂))))

  widen =
    *-mono-≤-nonNeg (0≤cosGeo-double (a₁ ⊔ a₂)) ≤-refl nonNeg-tail pair

------------------------------------------------------------------------
-- A single level bound discharges every premiss
--
-- 一条层数界卸掉全部前提

-- One level hypothesis — the level lies past the joined anchor plus the
-- decay threshold — discharges the four premisses of the epsilon
-- criterion, so downstream hands over only a single number.
--
-- 一条层数假设——层数越过合并锚点加衰减阈值——即卸掉 ε 判据的四枚前提，下游
-- 只需交一个数。
cosDiaTerm-align-dom : (x : RealI) (h : ℚ) (n k : ℕ)
  (hL : 3 + (cosBoundN (x +ℝ embedℚ h) ⊔ cosBoundN (point (centre x n +ℚ h)))
          + cosDiaModC x h n k ≤ n)
  → ∣ cosDiaTerm (x +ℝ embedℚ h) n - cosDiaTerm (point (centre x n +ℚ h)) n ∣ < ε k
cosDiaTerm-align-dom x h n k hL = cosDiaTerm-align-ε x h n hn hm k hN₁ hN₂
  where
  a₁ : ℕ
  a₁ = cosBoundN (x +ℝ embedℚ h)

  a₂ : ℕ
  a₂ = cosBoundN (point (centre x n +ℚ h))

  anchor : ℕ
  anchor = 3 + (a₁ ⊔ a₂)

  anchor≤n : anchor ≤ n
  anchor≤n = NP.≤-trans (NP.m≤m+n anchor (cosDiaModC x h n k)) hL

  hn : anchor ≤ 3 + a₁ + n
  hn = NP.≤-trans anchor≤n (NP.m≤n+m n (3 + a₁))

  hm : anchor ≤ 3 + a₂ + n
  hm = NP.≤-trans anchor≤n (NP.m≤n+m n (3 + a₂))

  absorb₁ : anchor + ((3 + a₁ + n) ∸ anchor) ≡ 3 + a₁ + n
  absorb₁ = NP.m+[n∸m]≡n {m = anchor} {n = 3 + a₁ + n} hn

  absorb₂ : anchor + ((3 + a₂ + n) ∸ anchor) ≡ 3 + a₂ + n
  absorb₂ = NP.m+[n∸m]≡n {m = anchor} {n = 3 + a₂ + n} hm

  hN₁ : cosDiaModC x h n k ≤ (3 + a₁ + n) ∸ anchor
  hN₁ =
    NP.+-cancelˡ-≤ anchor (cosDiaModC x h n k) ((3 + a₁ + n) ∸ anchor)
      (NP.≤-trans (NP.≤-trans hL (NP.m≤n+m n (3 + a₁)))
        (NP.≤-reflexive (sym absorb₁)))

  hN₂ : cosDiaModC x h n k ≤ (3 + a₂ + n) ∸ anchor
  hN₂ =
    NP.+-cancelˡ-≤ anchor (cosDiaModC x h n k) ((3 + a₂ + n) ∸ anchor)
      (NP.≤-trans (NP.≤-trans hL (NP.m≤n+m n (3 + a₂)))
        (NP.≤-reflexive (sym absorb₂)))

------------------------------------------------------------------------
-- A single anchor serves both carriers
--
-- 两个载元只需一枚锚点

-- One base bound serves both carriers: the point carrier's centre is the
-- shifted centre, so the very same dominance witness covers it. Only two
-- level requirements remain, and neither mentions a joined anchor.
--
-- 一条底数界同时服务两个载元：点载元的中心就是平移后的中心，故同一条压住
-- 见证即覆盖两者。只剩两条层数要求，且都不含合并锚点。
cosDiaTerm-align-fix : (x : RealI) (h : ℚ) (n : ℕ)
  (h3 : 3 + cosBoundN (x +ℝ embedℚ h) ≤ n)
  → ∣ cosDiaTerm (x +ℝ embedℚ h) n - cosDiaTerm (point (centre x n +ℚ h)) n ∣
    ≤ℚ (cosGeo-const (cosBoundN (x +ℝ embedℚ h)) * 2ℚ)
      * (recipPow2 ((3 + cosBoundN (x +ℝ embedℚ h) + n)
            ∸ (3 + cosBoundN (x +ℝ embedℚ h)))
        +ℚ recipPow2 ((3 + cosBoundN (point (centre x n +ℚ h)) + n)
            ∸ (3 + cosBoundN (x +ℝ embedℚ h))))
cosDiaTerm-align-fix x h n h3 =
  ≤-trans (≤-reflexive eqL)
    (cosAbs-anchor q 0≤q a₁ q≤a₁ (3 + a₁ + n) (3 + a₂ + n) h1 h2)
  where
  a₁ : ℕ
  a₁ = cosBoundN (x +ℝ embedℚ h)

  a₂ : ℕ
  a₂ = cosBoundN (point (centre x n +ℚ h))

  q : ℚ
  q = ∣ centre (point (centre x n +ℚ h)) n ∣

  0≤q : 0ℚ ≤ℚ q
  0≤q = 0≤∣p∣ (centre (point (centre x n +ℚ h)) n)

  q≤a₁ : q ≤ℚ embed a₁
  q≤a₁ =
    ≤-trans
      (≤-reflexive (cong (λ z → ∣ z ∣) (sym (centre-shift-point x h n))))
      (centre≤cosBoundN (x +ℝ embedℚ h) n)

  eqL : ∣ cosDiaTerm (x +ℝ embedℚ h) n - cosDiaTerm (point (centre x n +ℚ h)) n ∣
      ≡ ∣ altSum (cosAbs q) (3 + a₁ + n) - altSum (cosAbs q) (3 + a₂ + n) ∣
  eqL =
    cong₂ (λ p r → ∣ p - r ∣) (cosDiaTerm-shift x h n) refl

  h1 : 3 + a₁ ≤ 3 + a₁ + n
  h1 = NP.m≤m+n (3 + a₁) n

  h2 : 3 + a₁ ≤ 3 + a₂ + n
  h2 = NP.≤-trans h3 (NP.m≤n+m n (3 + a₂))

------------------------------------------------------------------------
-- A level-free decay threshold for the aligned truncations
--
-- 对齐截断的与层数无关的衰减阈值

-- The quadrupled scale of the shifted carrier alone is nonnegative, so it
-- can serve as a decay budget that no level enters.
--
-- 仅取平移载元的四倍量标即非负，故可作一个不含层数的衰减预算。
0≤cosFix-scale : (x : RealI) (h : ℚ)
  → 0ℚ ≤ℚ (cosGeo-const (cosBoundN (x +ℝ embedℚ h)) * 2ℚ) * 2ℚ
0≤cosFix-scale x h =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg ≤-refl
      (0≤cosGeo-double (cosBoundN (x +ℝ embedℚ h)))
      ≤-refl (<⇒≤ 0<embed2))

-- The decay threshold, read off the level-free quadrupled scale of the
-- shifted carrier alone.
--
-- 衰减阈值，仅取平移载元与层数无关的四倍量标。
cosFixModC : (x : RealI) (h : ℚ) (k : ℕ) → ℕ
cosFixModC x h k =
  proj₁ (recipPow2-bound
    ((cosGeo-const (cosBoundN (x +ℝ embedℚ h)) * 2ℚ) * 2ℚ)
    (0≤cosFix-scale x h) k)

------------------------------------------------------------------------
-- Past the level-free threshold the truncations agree within precision
--
-- 越过与层数无关的阈值后，两段截断在精度内一致

-- Once the level clears the shift anchor plus the level-free threshold,
-- both geometric tails fall below the k-th precision, because the second
-- exponent is dominated from the small side by the threshold.
--
-- 层数越过平移锚点加与层数无关的阈值后，两段几何尾部都落到第 k 层精度
-- 之下，因为第二条指数由阈值从小侧压住。
cosDiaTerm-align-fix-ε : (x : RealI) (h : ℚ) (n k : ℕ)
  (hL : 3 + cosBoundN (x +ℝ embedℚ h) + cosFixModC x h k ≤ n)
  → ∣ cosDiaTerm (x +ℝ embedℚ h) n - cosDiaTerm (point (centre x n +ℚ h)) n ∣ < ε k
cosDiaTerm-align-fix-ε x h n k hL =
  ≤-<-trans
    (begin≤ ∣ cosDiaTerm (x +ℝ embedℚ h) n - cosDiaTerm (point (centre x n +ℚ h)) n ∣
      ≤⟨ cosDiaTerm-align-fix x h n h3 ⟩
    (cosGeo-const a₁ * 2ℚ)
      * (recipPow2 ((3 + a₁ + n) ∸ (3 + a₁))
          +ℚ recipPow2 ((3 + a₂ + n) ∸ (3 + a₁)))
      ≤⟨ widen ⟩
    (cosGeo-const a₁ * 2ℚ) * (2ℚ * recipPow2 (cosFixModC x h k))
      ≤⟨ ≤-reflexive (sym (*-assoc (cosGeo-const a₁ * 2ℚ) 2ℚ (recipPow2 (cosFixModC x h k)))) ⟩
    ((cosGeo-const a₁ * 2ℚ) * 2ℚ) * recipPow2 (cosFixModC x h k)
      ≤∎)
    (proj₂ (recipPow2-bound ((cosGeo-const a₁ * 2ℚ) * 2ℚ) (0≤cosFix-scale x h) k)
      (cosFixModC x h k) NP.≤-refl)
  where
  a₁ : ℕ
  a₁ = cosBoundN (x +ℝ embedℚ h)

  a₂ : ℕ
  a₂ = cosBoundN (point (centre x n +ℚ h))

  h3 : 3 + a₁ ≤ n
  h3 = NP.≤-trans (NP.m≤m+n (3 + a₁) (cosFixModC x h k)) hL

  M≤n : cosFixModC x h k ≤ n
  M≤n = NP.≤-trans (NP.m≤n+m (cosFixModC x h k) (3 + a₁)) hL

  lower₂ : 3 + a₁ ≤ 3 + a₂ + n
  lower₂ = NP.≤-trans h3 (NP.m≤n+m n (3 + a₂))

  absorb₂ : (3 + a₁) + ((3 + a₂ + n) ∸ (3 + a₁)) ≡ 3 + a₂ + n
  absorb₂ = NP.m+[n∸m]≡n {m = 3 + a₁} {n = 3 + a₂ + n} lower₂

  up₂ : (3 + a₁) + cosFixModC x h k ≤ 3 + a₂ + n
  up₂ = NP.≤-trans hL (NP.m≤n+m n (3 + a₂))

  N₂ : cosFixModC x h k ≤ (3 + a₂ + n) ∸ (3 + a₁)
  N₂ =
    NP.+-cancelˡ-≤ (3 + a₁) (cosFixModC x h k) ((3 + a₂ + n) ∸ (3 + a₁))
      (NP.≤-trans up₂ (NP.≤-reflexive (sym absorb₂)))

  e₁ : recipPow2 ((3 + a₁ + n) ∸ (3 + a₁)) ≤ℚ recipPow2 (cosFixModC x h k)
  e₁ =
    recipPow2-mono
      (NP.≤-trans M≤n (NP.≤-reflexive (sym (NP.m+n∸m≡n (3 + a₁) n))))

  e₂ : recipPow2 ((3 + a₂ + n) ∸ (3 + a₁)) ≤ℚ recipPow2 (cosFixModC x h k)
  e₂ = recipPow2-mono N₂

  pair : recipPow2 ((3 + a₁ + n) ∸ (3 + a₁))
           +ℚ recipPow2 ((3 + a₂ + n) ∸ (3 + a₁))
         ≤ℚ 2ℚ * recipPow2 (cosFixModC x h k)
  pair =
    ≤-trans (+-mono-≤ e₁ e₂)
      (≤-reflexive (add-self (recipPow2 (cosFixModC x h k))))

  nonNeg-tail : 0ℚ ≤ℚ recipPow2 ((3 + a₁ + n) ∸ (3 + a₁))
                      +ℚ recipPow2 ((3 + a₂ + n) ∸ (3 + a₁))
  nonNeg-tail =
    0≤sum (recipPow2 ((3 + a₁ + n) ∸ (3 + a₁)))
      (recipPow2 ((3 + a₂ + n) ∸ (3 + a₁)))
      (0≤recipPow2 ((3 + a₁ + n) ∸ (3 + a₁)))
      (0≤recipPow2 ((3 + a₂ + n) ∸ (3 + a₁)))

  widen : (cosGeo-const a₁ * 2ℚ)
            * (recipPow2 ((3 + a₁ + n) ∸ (3 + a₁))
                +ℚ recipPow2 ((3 + a₂ + n) ∸ (3 + a₁)))
          ≤ℚ (cosGeo-const a₁ * 2ℚ) * (2ℚ * recipPow2 (cosFixModC x h k))
  widen =
    *-mono-≤-nonNeg (0≤cosGeo-double a₁) ≤-refl nonNeg-tail pair

------------------------------------------------------------------------
-- The aligned truncations agree past a computable level
--
-- 对齐的两段截断在一个可算的层数之后一致

-- A single computable level — the shift anchor plus the level-free
-- threshold — makes every deeper level agree to arbitrary precision.
--
-- 一个可算的层数——平移锚点加与层数无关的阈值——使所有更深的层在任意精度
-- 下一致。
cosDiaTerm-align-fix-mod : (x : RealI) (h : ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ cosDiaTerm (x +ℝ embedℚ h) n - cosDiaTerm (point (centre x n +ℚ h)) n ∣ < ε k)
cosDiaTerm-align-fix-mod x h k =
  ( 3 + cosBoundN (x +ℝ embedℚ h) + cosFixModC x h k
  , λ n hN → cosDiaTerm-align-fix-ε x h n k hN
  )
