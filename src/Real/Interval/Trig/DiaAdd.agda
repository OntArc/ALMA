------------------------------------------------------------------------
-- Shifting a diagonal carrier by an embedded rational
--
-- 把对角载元平移一个嵌入有理数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaAdd where

open import Data.Nat using (ℕ; suc; z≤n; _+_; _∸_; _≤_; _⊔_)
  renaming (_*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ∣_∣; _*_; _-_; _<_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Sum using ([_,_]′)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational.Properties using
  (≤-trans; ≤-refl; ≤-reflexive; 0≤∣p∣; +-mono-≤; *-assoc; *-zeroˡ; ≤-<-trans
  ; <⇒≤; 0≤p⇒∣p∣≡p; <-respˡ-≡; *-comm; +-assoc) renaming (+-comm to +-commℚ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; cong₂; refl)

open import Real using (embed; 2ℚ; embed-mono-≤; ε; 0<ε; CauchySeq)
open import Real.Archimedean using (ε-scale)
open import Real.CauchyToInterval using (M; point; centre-point)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Bounded using (0≤bound; bound; m≤m+nℚ)
open import Real.Interval.Continuity using (centre-add-emb)
open import Real.Interval.Embed using (centre-embedℚ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans)
open import Real.IntervalEquiv using
  (bound-w; centre; centre-l; l; realI→cauchy; recipPow2)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; 0≤recipPow2; abs-swap; recipPow2-bound; recipPow2-mono
  ; add-self; tri-diff; 0<embed2; ≈ℝ-of-eq; le-plus)
open import Real.Interval.Mul.Limit using
  (centre-product-gap-mag; eps-add-below; sum3-below)
open import Real.Interval.Node using (centre-sub)
open import Real.Interval.Order using (l-mono')
open import Real.Interval.Rational using (0≤sum)
open import Real.Interval.Reasoning using
  (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤⟨_⟩<[_]; _≤∎)
open import Real.Interval.Series.SumTools using (altSum-tail-abs≤totSum)
open import Real.Interval.Trig.CosBase using (abs-centre≤two)
open import Real.Interval.Trig.CosAddGap using (diff-diff-le)
open import Real.Interval.Trig.CosDiag using (cosDia; cosDiaSeq)
open import Real.Interval.Trig.CosDiagBound using
  (cosDiaSumConst; 0≤cosDiaSumConst)
open import Real.Interval.Trig.CosDiagCong using (cosDia-cong)
open import Real.Interval.Trig.CosDiagTail using (cosDiaTerm; cosFixTail)
open import Real.Interval.Trig.CosDiaClose using
  (cosDia-gap-centre; cosqW-centre-gap; cosqW-eq-centre; cosqWAt; cosqWAt-centre
  ; dia-lb; three-parts)
open import Real.Interval.Trig.CosTotal using
  (cosBoundN; cosGeo-const; 0≤cosGeo-double; centre≤cosBoundN)
open import Real.Interval.Trig.CosWideAddWide using (cosqW-add-wide; point-add)
open import Real.Interval.Trig.DiaAddPoint using
  (cosDia-add-point; sinDia-add-point)
open import Real.Interval.Trig.Limit using (ε-level; ε-quad)
open import Real.Interval.Trig.Order using (cosW-mod; cosqW)
open import Real.Interval.Trig.RepBound using (centre-abs≤bound)
open import Real.Interval.Trig.SinDiaClose using
  (sinDia-gap-centre; sinqWAt-centre)
open import Real.Interval.Trig.SinDiaCong using (sinDia-cong)
open import Real.Interval.Trig.SinDiaReal using (sinDia; sinDiaSeq)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.Interval.Trig.Term using (cosAbs; cosAbs-nonNeg)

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

------------------------------------------------------------------------
-- A non-negative lower endpoint makes every centre non-negative
--
-- 非负下端点使每个中心非负

-- Lower endpoints do not decrease along the nodes and a centre sits above
-- the lower endpoint of its own node, so a non-negative zeroth lower
-- endpoint keeps every centre non-negative.
--
-- 下端点沿节点不减，而中心位于本层下端点之上，故第零层下端点非负即令每个
-- 中心非负。
0≤centre-of-l : (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (n : ℕ) → 0ℚ ≤ℚ centre x n
0≤centre-of-l x xl n =
  begin≤ 0ℚ
  ≤⟨ xl ⟩
    l x 0
  ≤⟨ l-mono' x {0} {n} z≤n ⟩
    l x n
  ≤⟨ centre-l x n ⟩
    centre x n
  ≤∎

------------------------------------------------------------------------
-- The absolute value of a non-negatively shifted sample
--
-- 非负平移样本的绝对值

-- The shifted sample is read at the point carrier of the shifted centre,
-- and a non-negative sum is its own absolute value, so the shifted sample
-- drops its bars.
--
-- 平移样本读在平移中心处的点载元上，非负之和即其自身绝对值，故平移样本可脱去
-- 绝对值号。
shift-abs-of-l : (x : RealI) (h : ℚ) (xl : 0ℚ ≤ℚ l x 0)
  (0≤h : 0ℚ ≤ℚ h) (m : ℕ)
  → ∣ centre (x +ℝ embedℚ h) m ∣ ≡ centre x m +ℚ h
shift-abs-of-l x h xl 0≤h m =
  trans (cong ∣_∣ (centre-add-emb x h m))
    (0≤p⇒∣p∣≡p (+-mono-≤ (0≤centre-of-l x xl m) 0≤h))

------------------------------------------------------------------------
-- The shifted carrier reaches the wide cosine layer
--
-- 平移载元抵达宽域余弦层

-- The centres of the shifted carrier's diagonal cosine agree, past a
-- computable level, with the centres of the wide cosine read at the
-- carrier's own sample. Only the frozen bridge and the renaming of the
-- frozen prefix to the wide truncation take part.
--
-- 平移载元的对角余弦中心，在某个可算层数之后与宽域余弦在同一采样上的中心
-- 一致；此处只用到冻结桥与冻结前缀到宽域截断的改名。
cosDia-gap-shift : (x : RealI) (h : ℚ)
  (xb2 : bound (x +ℝ embedℚ h) ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosDia (x +ℝ embedℚ h)) n
          - centre (cosqW
              ∣ centre (x +ℝ embedℚ h) (M (cosDiaSeq (x +ℝ embedℚ h)) n) ∣
              (0≤∣p∣ (centre (x +ℝ embedℚ h) (M (cosDiaSeq (x +ℝ embedℚ h)) n)))
              (abs-centre≤two (x +ℝ embedℚ h)
                (M (cosDiaSeq (x +ℝ embedℚ h)) n) xb2)) n ∣
        < ε k)
cosDia-gap-shift x h xb2 k =
  proj₁ gap , λ n N≤n →
    <-respˡ-≡
      (cong (λ z → ∣ centre (cosDia (x +ℝ embedℚ h)) n - z ∣)
        (cosqWAt-centre (x +ℝ embedℚ h) xb2 n))
      (proj₂ gap n N≤n)
  where
  gap = cosDia-gap-centre (x +ℝ embedℚ h) xb2 k

------------------------------------------------------------------------
-- The shifted carrier reaches the wide sine layer
--
-- 平移载元抵达宽域正弦层

-- The sine side is the same bridge: the frozen prefix of the shifted
-- carrier is renamed to the wide sine truncation of the same sample.
--
-- 正弦一侧同构：把平移载元的冻结前缀改名为同一采样上的宽域正弦截断。
sinDia-gap-shift : (x : RealI) (h : ℚ)
  (xb2 : bound (x +ℝ embedℚ h) ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (sinDia (x +ℝ embedℚ h)) n
          - centre (sinqW
              ∣ centre (x +ℝ embedℚ h) (M (sinDiaSeq (x +ℝ embedℚ h)) n) ∣
              (0≤∣p∣ (centre (x +ℝ embedℚ h) (M (sinDiaSeq (x +ℝ embedℚ h)) n)))
              (abs-centre≤two (x +ℝ embedℚ h)
                (M (sinDiaSeq (x +ℝ embedℚ h)) n) xb2)) n ∣
        < ε k)
sinDia-gap-shift x h xb2 k =
  proj₁ gap , λ n N≤n →
    <-respˡ-≡
      (cong (λ z → ∣ centre (sinDia (x +ℝ embedℚ h)) n - z ∣)
        (sinqWAt-centre (x +ℝ embedℚ h) xb2 n))
      (proj₂ gap n N≤n)
  where
  gap = sinDia-gap-centre (x +ℝ embedℚ h) xb2 k

------------------------------------------------------------------------
-- The embedded rational is its own point carrier
--
-- 嵌入有理数就是它自己的点载元

-- Every centre of the embedded rational is that rational, and every
-- centre of the rational point is too, so the two carriers are
-- equivalent.
--
-- 嵌入有理数的每个中心都是该有理数，有理点的每个中心也是，故两个载元等价。
embedℚ≈point : (q : ℚ) → embedℚ q ≈ℝ point q
embedℚ≈point q =
  ≈ℝ-of-eq (embedℚ q) (point q)
    (λ n → trans (centre-embedℚ q n) (sym (centre-point q n)))

------------------------------------------------------------------------
-- The point layer of the shift: cosine
--
-- 平移的点层：余弦

-- On rational points of the width-two window the cosine of the point sum
-- is known; carrying that sum along the point addition turns it into the
-- cosine of one point.
--
-- 在宽度二窗口的有理点上，点之和处的余弦已知；把该和沿点加法搬运，即得单个
-- 点上的余弦。
cos-dia-point-add : (q h : ℚ)
  (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (0≤qh : 0ℚ ≤ℚ q +ℚ h) (qh≤2 : q +ℚ h ≤ℚ 2ℚ)
  → cosDia (point (q +ℚ h))
    ≈ℝ (cosDia (point q) *ℝ cosDia (point h))
      -ℝ (sinDia (point q) *ℝ sinDia (point h))
cos-dia-point-add q h 0≤q q≤2 0≤h h≤2 0≤qh qh≤2 =
  ≈ℝ-trans
    (≈ℝ-sym (cosDia-cong (point q +ℝ point h) (point (q +ℚ h)) (point-add q h)))
    (cosDia-add-point q h 0≤q q≤2 0≤h h≤2 0≤qh qh≤2)

------------------------------------------------------------------------
-- The point layer of the shift: sine
--
-- 平移的点层：正弦

-- The sine side of the same statement, on the unit window that the point
-- layer requires.
--
-- 同一命题的正弦一侧，取点层所要求的单位窗口。
sin-dia-point-add : (q h : ℚ)
  (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  (0≤qh : 0ℚ ≤ℚ q +ℚ h) (qh≤2 : q +ℚ h ≤ℚ 2ℚ)
  → sinDia (point (q +ℚ h))
    ≈ℝ sinDia (point q) *ℝ cosDia (point h)
      +ℝ cosDia (point q) *ℝ sinDia (point h)
sin-dia-point-add q h 0≤q q≤1 0≤h h≤1 0≤qh qh≤2 =
  ≈ℝ-trans
    (≈ℝ-sym (sinDia-cong (point q +ℝ point h) (point (q +ℚ h)) (point-add q h)))
    (sinDia-add-point q h 0≤q q≤1 0≤h h≤1 0≤qh qh≤2)

------------------------------------------------------------------------
-- The shifted sample
--
-- 平移样本

-- The shifted carrier reads its wide cosine at the sample of its shifted
-- centre, which the centre shift turns into the plain shifted rational.
--
-- 平移载元在其平移中心处的样本上读宽域余弦；中心的平移把该样本化成普通的
-- 有理平移。
shiftSample : (x : RealI) (h : ℚ) (n : ℕ) → ℚ
shiftSample x h n = centre x (M (cosDiaSeq (x +ℝ embedℚ h)) n) +ℚ h

------------------------------------------------------------------------
-- The shifted sample is non-negative
--
-- 平移样本非负

-- The zeroth lower endpoint carries its sign down to the sample, and the
-- shift is non-negative, so the sample is non-negative.
--
-- 第零层下端点把符号传到样本，平移量非负，故样本非负。
0≤shiftSample : (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ) (0≤h : 0ℚ ≤ℚ h)
  (n : ℕ) → 0ℚ ≤ℚ shiftSample x h n
0≤shiftSample x xl h 0≤h n =
  +-mono-≤ (0≤centre-of-l x xl (M (cosDiaSeq (x +ℝ embedℚ h)) n)) 0≤h

------------------------------------------------------------------------
-- The shifted sample stays inside the width-two window
--
-- 平移样本仍在宽度二窗口内

-- The sample of the shifted carrier is the plain shifted sample, whose
-- absolute value the window bound of the shifted carrier caps at two.
--
-- 平移载元的样本就是普通平移样本，其绝对值被平移载元的窗口界压到二以内。
shiftSample≤two : (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ) (0≤h : 0ℚ ≤ℚ h)
  (xb2 : bound (x +ℝ embedℚ h) ≤ℚ 2ℚ) (n : ℕ)
  → shiftSample x h n ≤ℚ 2ℚ
shiftSample≤two x xl h 0≤h xb2 n =
  ≤-trans
    (≤-reflexive
      (sym (shift-abs-of-l x h xl 0≤h (M (cosDiaSeq (x +ℝ embedℚ h)) n))))
    (abs-centre≤two (x +ℝ embedℚ h) (M (cosDiaSeq (x +ℝ embedℚ h)) n) xb2)

------------------------------------------------------------------------
-- The shifted carrier lands on the wide cosine of the shifted sample
--
-- 平移载元落到平移样本处的宽域余弦

-- The diagonal cosine of the shifted carrier agrees, past a computable
-- level, with the wide cosine read at the plain shifted sample: the frozen
-- cosine first drops its bars, then the two window proofs of the one
-- argument are absorbed by the centre gap.
--
-- 平移载元的对角余弦在某个可算层数之后与普通平移样本处的宽域余弦一致：冻结
-- 余弦先脱去绝对值，再把同一自变量的两种窗口证明交给中心差界吸收。
cosDia-gap-shift-add :
  (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ) (0≤h : 0ℚ ≤ℚ h)
  (xb2 : bound (x +ℝ embedℚ h) ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosDia (x +ℝ embedℚ h)) n
          - centre (cosqW (shiftSample x h n) (0≤shiftSample x xl h 0≤h n)
              (shiftSample≤two x xl h 0≤h xb2 n)) n ∣ < ε k)
cosDia-gap-shift-add x xl h 0≤h xb2 k = N , step
  where
  L : ℕ
  L = suc (2 *ℕ k)

  N₁ : ℕ
  N₁ = proj₁ (cosDia-gap-shift x h xb2 L)

  N₂ : ℕ
  N₂ = suc (cosW-mod (ε-level L))

  N : ℕ
  N = N₁ ⊔ N₂

  N₁≤ : N₁ ≤ N
  N₁≤ = NP.m≤m⊔n N₁ N₂

  N₂≤ : N₂ ≤ N
  N₂≤ = NP.m≤n⊔m N₁ N₂

  A : ℕ → ℚ
  A n = centre (cosDia (x +ℝ embedℚ h)) n

  X : ℕ → ℚ
  X n = centre (cosqW
          ∣ centre (x +ℝ embedℚ h) (M (cosDiaSeq (x +ℝ embedℚ h)) n) ∣
          (0≤∣p∣ (centre (x +ℝ embedℚ h) (M (cosDiaSeq (x +ℝ embedℚ h)) n)))
          (abs-centre≤two (x +ℝ embedℚ h)
            (M (cosDiaSeq (x +ℝ embedℚ h)) n) xb2)) n

  Y : ℕ → ℚ
  Y n = centre (cosqW (shiftSample x h n) (0≤shiftSample x xl h 0≤h n)
          (shiftSample≤two x xl h 0≤h xb2 n)) n

  g₁ : ∀ n → N ≤ n → ∣ A n - X n ∣ < ε L
  g₁ n N≤n = proj₂ (cosDia-gap-shift x h xb2 L) n (NP.≤-trans N₁≤ N≤n)

  g₂ : ∀ n → N ≤ n → ∣ X n - Y n ∣ < ε L
  g₂ n N≤n =
    proj₂
      (cosqW-eq-centre
        ∣ centre (x +ℝ embedℚ h) (M (cosDiaSeq (x +ℝ embedℚ h)) n) ∣
        (shiftSample x h n)
        (0≤∣p∣ (centre (x +ℝ embedℚ h) (M (cosDiaSeq (x +ℝ embedℚ h)) n)))
        (abs-centre≤two (x +ℝ embedℚ h)
          (M (cosDiaSeq (x +ℝ embedℚ h)) n) xb2)
        (0≤shiftSample x xl h 0≤h n)
        (shiftSample≤two x xl h 0≤h xb2 n)
        (shift-abs-of-l x h xl 0≤h (M (cosDiaSeq (x +ℝ embedℚ h)) n))
        L)
      n (NP.≤-trans N₂≤ N≤n)

  step : ∀ n → N ≤ n → ∣ A n - Y n ∣ < ε k
  step n N≤n =
    ≤-<-trans (tri-diff (A n) (X n) (Y n))
      (eps-add-below (∣ A n - X n ∣) (∣ X n - Y n ∣) k
        (g₁ n N≤n) (g₂ n N≤n))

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
-- The plain centre stays inside the width-two window
--
-- 普通中心仍在宽度二窗口内

-- The lower endpoint carries its sign to the sample, so the absolute
-- bound of the window turns into the plain one.
--
-- 下端点把符号传给样本，故窗口的绝对界化成普通界。
centre≤two : (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (xb : bound x ≤ℚ 2ℚ) (n : ℕ)
  → centre x n ≤ℚ 2ℚ
centre≤two x xl xb n =
  ≤-trans
    (≤-reflexive (sym (0≤p⇒∣p∣≡p (0≤centre-of-l x xl n))))
    (abs-centre≤two x n xb)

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
  (xb : bound x ≤ℚ 2ℚ) (k : ℕ)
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
          (abs-centre≤two x (M (cosDiaSeq x) n) xb)) n

  B : ℕ → ℚ
  B n = centre (cosDia x) n

  stepB : ε j * C ≤ℚ embed (suc b) * ε j
  stepB = begin≤ ε j * C
            ≈⟨ *-comm (ε j) C ⟩
          C * ε j
            ≤⟨ *-mono-≤-nonNeg 0≤C C≤sb (<⇒≤ (0<ε j)) (≤-refl {ε j}) ⟩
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
        (abs-centre≤two x (M (cosDiaSeq x) n) xb)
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
