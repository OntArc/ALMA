------------------------------------------------------------------------
-- Shifting a diagonal carrier by an embedded rational
--
-- 把对角载元平移一个嵌入有理数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaAdd where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s; _+_; _∸_; _≤_; _⊔_)
  renaming (_*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ∣_∣; _*_; _-_; _<_; _÷_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using
  (≤-trans; ≤-refl; ≤-reflexive; ≤-total; 0≤∣p∣; +-mono-≤; *-assoc
  ; *-zeroˡ; *-zeroʳ; ≤-<-trans; <⇒≤; 0≤p⇒∣p∣≡p; ∣p-q∣≤∣p∣+∣q∣
  ; ∣p+q∣≤∣p∣+∣q∣; <-respˡ-≡; *-comm; ∣p*q∣≡∣p∣*∣q∣; +-assoc
  ; +-identityʳ; *-identityˡ; *-identityʳ) renaming (+-comm to +-commℚ)
open import Data.Sum using ([_,_]′; inj₁; inj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; cong₂; refl)

open import Base.RationalRing using (0≤1; sub-shift-cancel; sub-zero; telescope)
open import Real using
  (embed; 2ℚ; half; 0<embed; embed-mono-≤; ε; 0<ε; module CauchySeq)
open import Real.Archimedean using (ε-archimedean; ε-scale; rat-shrink; ε-≤-1)
open import Real.CauchyToInterval using (M; point; centre-point)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.AbsMul using (abs-lip)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_)
open import Real.Interval.Atan.Core using
  (altSum; altSum-bounds; altSum-cong; idx; idx-suc)
open import Real.Interval.Bounded using (0≤bound; bound; m≤m+nℚ)
open import Real.Interval.Continuity using (centre-add-emb)
open import Real.Interval.Embed using (centre-embedℚ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.Core using (term)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; 0≤half; 0≤recipPow2; abs-swap; pick; powQ-nonNeg
  ; recipPow2-bound; recipPow2-mono; add-self; tri-diff; 0<embed2; ≈ℝ-of-eq
  ; le-plus; powQ-diff-split)
open import Real.Interval.LimitLaws using (ε-mono)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Core using (term1)
open import Real.Interval.Mul.Limit using
  (centre-product-gap-mag; div6-below; eps-add-below; prod-shift; sum3-below)
open import Real.Interval.Node using (0≤width-n; centre-sub)
open import Real.Interval.Order using (l-mono')
open import Real.Interval.Rational using (0≤sum; powQ; powQ-suc; mag)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≈⟨_⟩_; _≤⟨_⟩_; _≤⟨_⟩<[_]; _≤⟨_⟩≤⟨_⟩<[_]; _≤∎)
open import Real.Interval.Series.Bounds using (0≤2ℚ; recipPow2-0)
open import Real.Interval.Series.SumTools using
  (altSum-tail-abs≤totSum; rSum; rSum-nonNeg; rSum-tel; totSum; totSum-mono
  ; totSum-scale)
open import Real.Interval.Trig.CosAdd using (cos-up-below; sub-sub-comm)
open import Real.Interval.Trig.CosAddGap using (diff-diff-le)
open import Real.Interval.Trig.CosDiaClose using
  (cosDia-gap-centre; cosqW-centre-gap; cosqW-eq-centre; cosqWAt; cosqWAt-centre
  ; dia-lb; idx-dominates; three-parts)
open import Real.Interval.Trig.CosDiag using (cosDia; cosDiaSeq)
open import Real.Interval.Trig.CosDiagBound using
  (cosDiaSumConst; 0≤cosDiaSumConst)
open import Real.Interval.Trig.CosDiagCong using (cosDia-cong)
open import Real.Interval.Trig.CosDiagPoint using
  (centre-cosqW; cosDiaPoint≈cosqW; cosqW-idx; cosqW-idx-suc)
open import Real.Interval.Trig.CosDiagTail using (cosDiaTerm; cosFixTail)
open import Real.Interval.Trig.CosDoubleModulus using (1≤2ℚ)
open import Real.Interval.Trig.CosGap using (cos-gap-q2; cosAbs-one≤q2)
open import Real.Interval.Trig.CosTotal using
  (cosBoundN; cosGeo-const; 0≤cosGeo-double; centre≤cosBoundN)
open import Real.Interval.Trig.CosWideAddWide using
  (addGap; addGap-eq; cosqW-add-wide; point-add; right≤1)
open import Real.Interval.Trig.DiaAddPoint using
  (cosDia-add-point; sinDia-add-point)
open import Real.Interval.Trig.Limit using (ε-level; ε-quad)
open import Real.Interval.Trig.Order using
  (cosPairW; cosW-mod; cosqW; sinAbs-zero≡q; width-lim-0)
open import Real.Interval.Trig.RepBound using
  (centre-abs≤bound; abs-centre≤two-mag)
open import Real.Interval.Trig.Series using (altSeq)
open import Real.Interval.Trig.SinDiaClose using
  (sinDia-gap-centre; sinDia-lb; sinqW-centre-gap; sinqWAt; sinqWAt-centre)
open import Real.Interval.Trig.SinDiaCong using (sinDia-cong)
open import Real.Interval.Trig.SinDiaReal using (sinDia; sinDiaSeq)
open import Real.Interval.Trig.SinGap using
  (sinDiaSumConst; 0≤sinDiaSumConst)
open import Real.Interval.Trig.SinPoint using
  (centre-sinqW; sinDiaPoint≈sinqW; sinqW-idx; sinqW-idx-suc)
open import Real.Interval.Trig.SinUpWide using
  (sin-up-below-wide; sin-up-wide-le; sinAbs-dec-wide; two-cos-lt-eps)
open import Real.Interval.Trig.SinWide using
  (sinOdd; sinOdd≡sinAbs; sinPairW; sinqW)
open import Real.Interval.Trig.SumSquare using (up-term)
open import Real.Interval.Trig.Term using
  (cosAbs; cosAbs-nonNeg; cosAbs≤two-recipPow2; cosIdx; cosStep-term; cosStep-third
  ; cosStep-third-nonNeg; cosStep-third≤half; sinAbs; sinAbs-nonNeg)
open import Real.Interval.WeakArith using (half*recipPow2)
open import Real.IntervalEquiv using
  (bound-w; centre; centre-l; l; realI→cauchy; recipPow2; width; width-n)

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
  (xb2 : mag (RealI.l (x +ℝ embedℚ h)) (RealI.u (x +ℝ embedℚ h)) ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosDia (x +ℝ embedℚ h)) n
          - centre (cosqW
              ∣ centre (x +ℝ embedℚ h) (M (cosDiaSeq (x +ℝ embedℚ h)) n) ∣
              (0≤∣p∣ (centre (x +ℝ embedℚ h) (M (cosDiaSeq (x +ℝ embedℚ h)) n)))
              (abs-centre≤two-mag (x +ℝ embedℚ h)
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
  (xb2 : mag (RealI.l (x +ℝ embedℚ h)) (RealI.u (x +ℝ embedℚ h)) ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (sinDia (x +ℝ embedℚ h)) n
          - centre (sinqW
              ∣ centre (x +ℝ embedℚ h) (M (sinDiaSeq (x +ℝ embedℚ h)) n) ∣
              (0≤∣p∣ (centre (x +ℝ embedℚ h) (M (sinDiaSeq (x +ℝ embedℚ h)) n)))
              (abs-centre≤two-mag (x +ℝ embedℚ h)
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
  (xb2 : mag (RealI.l (x +ℝ embedℚ h)) (RealI.u (x +ℝ embedℚ h)) ≤ℚ 2ℚ) (n : ℕ)
  → shiftSample x h n ≤ℚ 2ℚ
shiftSample≤two x xl h 0≤h xb2 n =
  ≤-trans
    (≤-reflexive
      (sym (shift-abs-of-l x h xl 0≤h (M (cosDiaSeq (x +ℝ embedℚ h)) n))))
    (abs-centre≤two-mag (x +ℝ embedℚ h) (M (cosDiaSeq (x +ℝ embedℚ h)) n) xb2)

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
  (xb2 : mag (RealI.l (x +ℝ embedℚ h)) (RealI.u (x +ℝ embedℚ h)) ≤ℚ 2ℚ) (k : ℕ)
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
          (abs-centre≤two-mag (x +ℝ embedℚ h)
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
        (abs-centre≤two-mag (x +ℝ embedℚ h)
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
centre≤two : (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ) (n : ℕ)
  → centre x n ≤ℚ 2ℚ
centre≤two x xl xb n =
  ≤-trans
    (≤-reflexive (sym (0≤p⇒∣p∣≡p (0≤centre-of-l x xl n))))
    (abs-centre≤two-mag x n xb)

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
            ≤⟨ *-mono-≤-nonNeg 0≤C C≤sb (<⇒≤ (0<ε j)) (≤-refl {ε j}) ⟩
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

------------------------------------------------------------------------
-- An explicit modulus for the shifted product gap
--
-- 移位乘积间隙的显式模数

-- On the half-wide window the shifted product gap is exactly the difference
-- of two upper triangles, so one explicit index, read off the halved level
-- for the cosine triangle and off the doubled level for the doubled cosine
-- of the sum, carries it below any level.
--
-- 在半宽窗口上，移位乘积间隙恰为两条上三角之差，故一个显式下标即可把它压到任
-- 一层级之下：余弦上三角读在半层，和余弦两倍读在双层。
addGap-mod : ℕ → ℕ
addGap-mod k =
  proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) J)
    ⊔ proj₁ (recipPow2-bound 2ℚ 0≤2ℚ (suc (2 *ℕ J)))
  where
  J : ℕ
  J = suc (2 *ℕ k)

-- Past the explicit index the shifted product gap is below the level.
--
-- 过了显式下标，移位乘积间隙落在层级之下。
addGap-below :
  (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ)
  (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ)
  (0≤qr : 0ℚ ≤ℚ q +ℚ r) (qr≤2 : q +ℚ r ≤ℚ 2ℚ) (k m : ℕ)
  → addGap-mod k ≤ m
  → ∣ addGap q r (suc m) ∣ < ε k
addGap-below q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 k m N≤m =
  begin< (∣ addGap q r (suc m) ∣)
    ≤⟨ ≤-reflexive (cong ∣_∣ (addGap-eq q r (suc m))) ⟩≤⟨
      ∣p-q∣≤∣p∣+∣q∣ (up-term (cosAbs q) (cosAbs r) (suc (suc m)))
        (up-term (sinAbs q) (sinAbs r) (suc m)) ⟩<[
    eps-add-below
      ∣ up-term (cosAbs q) (cosAbs r) (suc (suc m)) ∣
      ∣ up-term (sinAbs q) (sinAbs r) (suc m) ∣ k
      (cos-up-below q r 0≤q 0≤r r≤1 0≤qr qr≤2 J (suc (suc m))
        (NP.≤-trans N₁≤ (NP.≤-trans N≤m m≤ssm)))
      (≤-<-trans (sin-up-wide-le q r 0≤q q≤2 0≤r r≤1 m)
        (two-cos-lt-eps q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 J m
          (NP.≤-trans N₂≤ N≤m))) ]
  where
  J : ℕ
  J = suc (2 *ℕ k)

  N₁ N₂ : ℕ
  N₁ = proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) J)
  N₂ = proj₁ (recipPow2-bound 2ℚ 0≤2ℚ (suc (2 *ℕ J)))

  N₁≤ : N₁ ≤ addGap-mod k
  N₁≤ = NP.m≤m⊔n N₁ N₂

  N₂≤ : N₂ ≤ addGap-mod k
  N₂≤ = NP.m≤n⊔m N₁ N₂

  m≤ssm : m ≤ suc (suc m)
  m≤ssm = NP.≤-trans (NP.n≤1+n m) (NP.n≤1+n (suc m))

------------------------------------------------------------------------
-- Window-constant centre bounds of the wide carriers
--
-- 宽域载元中心的窗口常数界

-- A fresh index at least one is the successor of its predecessor.
--
-- 不小于一的下标是其前驱的后继。
index-suc-decomp : (k : ℕ) → 1 ≤ k → Σ ℕ (λ m → k ≡ suc m)
index-suc-decomp zero k1 = ⊥-elim (NP.1+n≰n {zero} k1)
index-suc-decomp (suc m) _ = m , refl

-- One is below the expanded constant.
--
-- 一不超过展开形常数。
one≤cosq-const : 1ℚ ≤ℚ 2ℚ * 2ℚ
one≤cosq-const =
  ≤-trans (≤-reflexive (sym (*-identityˡ 1ℚ)))
    (*-mono-≤-nonNeg 0≤1 1≤2ℚ 0≤1 1≤2ℚ)

-- Two is below the expanded constant.
--
-- 二不超过展开形常数。
two≤cosq-const : 2ℚ ≤ℚ 2ℚ * 2ℚ
two≤cosq-const =
  ≤-trans (≤-reflexive (sym (*-identityʳ 2ℚ)))
    (*-mono-≤-nonNeg 0≤2ℚ (≤-refl {2ℚ}) 0≤1 1≤2ℚ)

-- The expanded constant is below its own doubling.
--
-- 展开形常数不超过自身的两倍。
cosq-const≤doubled : 2ℚ * 2ℚ ≤ℚ 2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ
cosq-const≤doubled =
  m≤m+nℚ (2ℚ * 2ℚ) (2ℚ * 2ℚ) (≤-trans 0≤1 one≤cosq-const)

-- The wide cosine centre stays below a constant on the whole width-two
-- window, whatever the base point and the level: the frozen prefix misses
-- one by at most its first tail coefficient, which the square of the base
-- point dominates, and the square itself is capped by the window bound.
--
-- 宽域余弦中心在整个宽度二窗口上被一个常数界住，与基点、层号均无关：冻结前缀与
-- 一之差不超过其首个尾部系数，后者被基点平方界住，而平方本身又被窗口界封顶。
cosqW-centre-abs-bounded :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (n : ℕ)
  → ∣ centre (cosqW q 0≤q q≤2) n ∣ ≤ℚ 2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ
cosqW-centre-abs-bounded q 0≤q q≤2 n =
  let
    k = cosqW-idx q 0≤q q≤2 n
    k1 = NP.≤-trans (s≤s z≤n) (cosqW-idx-suc q 0≤q q≤2 n)
    m , k=suc-m = index-suc-decomp k k1
  in
  begin≤ ∣ centre (cosqW q 0≤q q≤2) n ∣
    ≈⟨ cong ∣_∣ (centre-cosqW q 0≤q q≤2 n) ⟩
  ∣ altSum (cosAbs q) k ∣
    ≈⟨ cong (λ j → ∣ altSum (cosAbs q) j ∣) k=suc-m ⟩
  ∣ altSum (cosAbs q) (suc m) ∣
    ≈⟨ cong ∣_∣ (sym (trans (+-commℚ 1ℚ (altSum (cosAbs q) (suc m) - 1ℚ))
           (sub-shift-cancel (altSum (cosAbs q) (suc m)) 1ℚ))) ⟩
  ∣ 1ℚ +ℚ (altSum (cosAbs q) (suc m) - 1ℚ) ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ 1ℚ (altSum (cosAbs q) (suc m) - 1ℚ) ⟩
  ∣ 1ℚ ∣ +ℚ ∣ altSum (cosAbs q) (suc m) - 1ℚ ∣
    ≤⟨ +-mono-≤ (≤-reflexive (0≤p⇒∣p∣≡p 0≤1))
         (≤-trans (cos-gap-q2 q 0≤q q≤2 m) (cosAbs-one≤q2 q 0≤q q≤2)) ⟩
  1ℚ +ℚ q * q
    ≤⟨ +-mono-≤ one≤cosq-const (*-mono-≤-nonNeg 0≤q q≤2 0≤q q≤2) ⟩
  2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ
  ≤∎

-- The wide sine centre stays below the same constant, using only the head
-- of the prefix: the coefficients decrease from index zero and stay
-- non-negative on the window, so the prefix never exceeds the base point,
-- which the window bound caps.
--
-- 宽域正弦中心被同一常数界住，只用到前缀首项：系数自下标零起递减且在窗口上非负，
-- 故前缀不超过基点，后者由窗口界封顶。
sinqW-centre-abs-bounded :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (n : ℕ)
  → ∣ centre (sinqW q 0≤q q≤2) n ∣ ≤ℚ 2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ
sinqW-centre-abs-bounded q 0≤q q≤2 n =
  begin≤ ∣ centre (sinqW q 0≤q q≤2) n ∣
    ≈⟨ cong ∣_∣ (centre-sinqW q 0≤q q≤2 n) ⟩
  ∣ altSum (sinOdd q) (sinqW-idx q 0≤q q≤2 n) ∣
    ≈⟨ cong ∣_∣ (altSum-cong (sinOdd q) (sinAbs q) (sinOdd≡sinAbs q)
           (sinqW-idx q 0≤q q≤2 n)) ⟩
  ∣ altSum (sinAbs q) (sinqW-idx q 0≤q q≤2 n) ∣
    ≈⟨ 0≤p⇒∣p∣≡p
         (proj₁ (altSum-bounds (sinAbs q) (sinAbs-dec-wide q 0≤q q≤2)
           (sinAbs-nonNeg q 0≤q) (sinqW-idx q 0≤q q≤2 n))) ⟩
  altSum (sinAbs q) (sinqW-idx q 0≤q q≤2 n)
    ≤⟨ ≤-trans
         (proj₂ (altSum-bounds (sinAbs q) (sinAbs-dec-wide q 0≤q q≤2)
           (sinAbs-nonNeg q 0≤q) (sinqW-idx q 0≤q q≤2 n)))
         (≤-reflexive (sinAbs-zero≡q q)) ⟩
  q
    ≤⟨ q≤2 ⟩
  2ℚ
    ≤⟨ ≤-trans two≤cosq-const cosq-const≤doubled ⟩
  2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ
  ≤∎

-- The shifted product gap is symmetric in its two arguments.
--
-- 移位乘积间隙对两个自变量对称。
addGap-comm : (q r : ℚ) (n : ℕ) → addGap q r n ≡ addGap r q n
addGap-comm q r n =
  trans
    (cong (λ z → (altSum (cosAbs q) (suc (suc n)) * altSum (cosAbs r) (suc (suc n)) - z)
            - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n))
      (altSum-cong (cosAbs (q +ℚ r)) (cosAbs (r +ℚ q))
        (λ k → cong (λ z → term z (cosIdx k)) (+-commℚ q r)) (suc (suc n))))
    (cong₂ (λ a b → (a - altSum (cosAbs (r +ℚ q)) (suc (suc n))) - b)
      (*-comm (altSum (cosAbs q) (suc (suc n))) (altSum (cosAbs r) (suc (suc n))))
      (*-comm (altSum (sinAbs q) (suc n)) (altSum (sinAbs r) (suc n))))

-- On the whole width-two window the shifted product gap is below the level
-- past the same explicit index: whichever of the two arguments is at most
-- one, the gap is read as the other one first, and the half-wide bound
-- applies; the two halves meet at the split of the total order.
--
-- 在整个宽度二窗口上，移位乘积间隙过了同一个显式下标即落在层级之下：两个自变
-- 量中总有一个不超过一，把间隙按另一个在前来读，半宽界即适用；两半在总序的分
-- 叉处相接。
addGap-below-wide :
  (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ)
  (0≤r : 0ℚ ≤ℚ r) (r≤2 : r ≤ℚ 2ℚ)
  (0≤qr : 0ℚ ≤ℚ q +ℚ r) (qr≤2 : q +ℚ r ≤ℚ 2ℚ) (k m : ℕ)
  → addGap-mod k ≤ m
  → ∣ addGap q r (suc m) ∣ < ε k
addGap-below-wide q r 0≤q q≤2 0≤r r≤2 0≤qr qr≤2 k m N≤m =
  case ≤-total q 1ℚ of λ
    { (inj₁ q≤1) →
        <-respˡ-≡ (sym (cong ∣_∣ (addGap-comm q r (suc m))))
          (addGap-below r q 0≤r r≤2 0≤q q≤1 0≤rq rq≤2 k m N≤m)
    ; (inj₂ 1≤q) →
        addGap-below q r 0≤q q≤2 0≤r (right≤1 q r 1≤q qr≤2) 0≤qr qr≤2 k m N≤m
    }
  where
  0≤rq : 0ℚ ≤ℚ r +ℚ q
  0≤rq = ≤-trans 0≤qr (≤-reflexive (+-commℚ q r))

  rq≤2 : r +ℚ q ≤ℚ 2ℚ
  rq≤2 = ≤-trans (≤-reflexive (sym (+-commℚ q r))) qr≤2

-- The wide cosine centre reads the frozen prefix at the very level.
--
-- 宽域余弦中心就落在同层的冻结前缀上。
cosqW-centre-frozen :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosqW q 0≤q q≤2) n - altSum (cosAbs q) (suc (suc n)) ∣ < ε k)
cosqW-centre-frozen q 0≤q q≤2 k = cosW-mod k , step
  where
  step : ∀ n → cosW-mod k ≤ n
       → ∣ centre (cosqW q 0≤q q≤2) n - altSum (cosAbs q) (suc (suc n)) ∣ < ε k
  step n N≤n =
    ≤-<-trans
      (≤-reflexive
        (cong (λ z → ∣ z - altSum (cosAbs q) (suc (suc n)) ∣)
          (centre-cosqW q 0≤q q≤2 n)))
      (cosPairW q 0≤q q≤2 k (cosqW-idx q 0≤q q≤2 n) (suc (suc n))
        (idx-dominates q 0≤q q≤2 k n N≤n)
        (NP.≤-trans (s≤s N≤n) (NP.n≤1+n (suc n))))

-- The wide sine centre reads the frozen prefix at the very level.
--
-- 宽域正弦中心就落在同层的冻结前缀上。
sinqW-centre-frozen :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (sinqW q 0≤q q≤2) n - altSum (sinOdd q) (suc n) ∣ < ε k)
sinqW-centre-frozen q 0≤q q≤2 k = cosW-mod k , step
  where
  step : ∀ n → cosW-mod k ≤ n
       → ∣ centre (sinqW q 0≤q q≤2) n - altSum (sinOdd q) (suc n) ∣ < ε k
  step n N≤n =
    ≤-<-trans
      (≤-reflexive
        (cong (λ z → ∣ z - altSum (sinOdd q) (suc n) ∣)
          (centre-sinqW q 0≤q q≤2 n)))
      (sinPairW q 0≤q q≤2 k (sinqW-idx q 0≤q q≤2 n) (suc n)
        (NP.≤-trans (s≤s N≤n) (sinqW-idx-suc q 0≤q q≤2 n))
        (s≤s N≤n))

-- Twice two is non-negative, written once for both tail budgets.
--
-- 二乘二非负，两条尾部预算共用一次。
0≤twice-two : 0ℚ ≤ℚ 2ℚ * 2ℚ
0≤twice-two = ≤-trans (≤-reflexive (sym (*-zeroʳ 2ℚ)))
  (*-mono-≤-nonNeg {a = 2ℚ} {a' = 2ℚ} {b = 0ℚ} {b' = 2ℚ}
    0≤2ℚ ≤-refl (≤-refl {0ℚ}) 0≤2ℚ)

-- Twice the dyadic reciprocal is non-negative at every shifted index.
--
-- 平移下标处的二倍二进倒数非负。
0≤two-recip : ∀ n d → 0ℚ ≤ℚ 2ℚ * recipPow2 (n + d)
0≤two-recip n d = ≤-trans (≤-reflexive (sym (*-zeroʳ 2ℚ)))
  (*-mono-≤-nonNeg
    {a = 2ℚ} {a' = 2ℚ} {b = 0ℚ} {b' = recipPow2 (n + d)}
    0≤2ℚ ≤-refl (≤-refl {0ℚ}) (0≤recipPow2 (n + d)))

-- The geometric sum of dyadic reciprocals is at most twice the first one.
--
-- 二进倒数的几何和至多为首项的两倍。
rSum-dyadic : ∀ n d → rSum n d ≤ℚ 2ℚ * recipPow2 n
rSum-dyadic n d =
  ≤-trans (m≤m+nℚ (rSum n d) (2ℚ * recipPow2 (n + d)) (0≤two-recip n d))
    (≤-reflexive (rSum-tel n d))

-- The cosine prefix tail is bounded by an explicit dyadic budget.
--
-- 余弦前缀尾巴被显式的二进预算界住。
cosTot-tail-mod :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n d → N ≤ n
      → totSum (λ j → cosAbs q (suc (n + j))) d < ε k)
cosTot-tail-mod q 0≤q q≤2 k = N , step
  where
  w = recipPow2-bound (2ℚ * 2ℚ) 0≤twice-two k

  N : ℕ
  N = proj₁ w

  w' : ∀ n → N ≤ n → (2ℚ * 2ℚ) * recipPow2 n < ε k
  w' = proj₂ w

  key : ∀ n d
      → totSum (λ j → cosAbs q (suc (n + j))) d ≤ℚ (2ℚ * 2ℚ) * recipPow2 n
  key n d =
    begin≤ totSum (λ j → cosAbs q (suc (n + j))) d
      ≤⟨ totSum-mono (λ j → cosAbs q (suc (n + j)))
           (λ j → 2ℚ * recipPow2 (n + j))
           (λ j → cosAbs≤two-recipPow2 q 0≤q q≤2 (n + j)) d ⟩
      totSum (λ j → 2ℚ * recipPow2 (n + j)) d
      ≈⟨ totSum-scale 2ℚ (λ j → recipPow2 (n + j)) d ⟩
      2ℚ * rSum n d
      ≤⟨ *-mono-≤-nonNeg {a = 2ℚ} {a' = 2ℚ} {b = rSum n d}
           {b' = 2ℚ * recipPow2 n}
           0≤2ℚ ≤-refl (rSum-nonNeg n d) (rSum-dyadic n d) ⟩
      2ℚ * (2ℚ * recipPow2 n)
      ≈⟨ sym (*-assoc 2ℚ 2ℚ (recipPow2 n)) ⟩
      (2ℚ * 2ℚ) * recipPow2 n
    ≤∎

  step : ∀ n d → N ≤ n → totSum (λ j → cosAbs q (suc (n + j))) d < ε k
  step n d N≤n = ≤-<-trans (key n d) (w' n N≤n)

-- One sine step contracts by one third from the first step on.
--
-- 从首步起，正弦单步即按三分之一收缩。
sinStep-term :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (j : ℕ)
  → term q (idx (suc (suc j))) ≤ℚ term q (idx (suc j)) * cosStep-third
sinStep-term q 0≤q q≤2 j =
  begin≤ term q (idx (suc (suc j)))
    ≈⟨ cong (λ z → term q z) (idx-suc (suc j)) ⟩
    term q (suc (suc (idx (suc j))))
    ≈⟨ cong (λ z → term q (suc (suc z))) (idx-suc j) ⟩
    term q (suc (suc (suc (suc (idx j)))))
    ≤⟨ cosStep-term q 0≤q q≤2 (idx j) ⟩
    term q (suc (suc (idx j))) * cosStep-third
    ≈⟨ cong (λ z → term q z * cosStep-third) (sym (idx-suc j)) ⟩
    term q (idx (suc j)) * cosStep-third
  ≤∎

-- One sine step contracts by one half, since one third sits below one half.
--
-- 三分之一在一半之下，故正弦单步按二分之一收缩。
sinAbs-step :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (j : ℕ)
  → sinAbs q (suc (suc j)) ≤ℚ sinAbs q (suc j) * half
sinAbs-step q 0≤q q≤2 j =
  begin≤ sinAbs q (suc (suc j))
    ≤⟨ sinStep-term q 0≤q q≤2 j ⟩
    sinAbs q (suc j) * cosStep-third
    ≤⟨ *-mono-≤-nonNeg {a = sinAbs q (suc j)} {a' = sinAbs q (suc j)}
         {b = cosStep-third} {b' = half}
         (sinAbs-nonNeg q 0≤q (suc j)) (≤-refl)
         cosStep-third-nonNeg cosStep-third≤half ⟩
    sinAbs q (suc j) * half
  ≤∎

-- Iterating the contraction gives a geometric bound from the first index.
--
-- 迭代该收缩即得从一下标起的几何界。
sinAbs-geo :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (n : ℕ)
  → sinAbs q (suc n) ≤ℚ sinAbs q 1 * powQ half n
sinAbs-geo q 0≤q q≤2 zero =
  ≤-reflexive (sym (*-identityʳ (sinAbs q 1)))
sinAbs-geo q 0≤q q≤2 (suc n) =
  begin≤ sinAbs q (suc (suc n))
    ≤⟨ sinAbs-step q 0≤q q≤2 n ⟩
    sinAbs q (suc n) * half
    ≤⟨ *-mono-≤-nonNeg {a = sinAbs q (suc n)} {a' = sinAbs q 1 * powQ half n}
         {b = half} {b' = half}
         (sinAbs-nonNeg q 0≤q (suc n)) (sinAbs-geo q 0≤q q≤2 n)
         0≤half (≤-refl) ⟩
    (sinAbs q 1 * powQ half n) * half
    ≈⟨ trans (*-assoc (sinAbs q 1) (powQ half n) half)
         (cong (λ z → sinAbs q 1 * z)
           (trans (*-comm (powQ half n) half) (sym (powQ-suc half n)))) ⟩
    sinAbs q 1 * powQ half (suc n)
  ≤∎

-- The sine coefficients are bounded by twice the halved power, the sine
-- counterpart of the two-rate bound that the cosine side already has.
--
-- 正弦系数被减半幂的两倍界住，这是余弦侧已有的二倍速率界的正弦对偶。
sinAbs-two-rate :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (n : ℕ)
  → sinAbs q (suc n) ≤ℚ 2ℚ * powQ half n
sinAbs-two-rate q 0≤q q≤2 n =
  begin≤ sinAbs q (suc n)
    ≤⟨ sinAbs-geo q 0≤q q≤2 n ⟩
    sinAbs q 1 * powQ half n
    ≤⟨ *-mono-≤-nonNeg {a = sinAbs q 1} {a' = 2ℚ}
         {b = powQ half n} {b' = powQ half n}
         (sinAbs-nonNeg q 0≤q 1) (sinAbs-one≤two)
         (powQ-nonNeg half 0≤half n) (≤-refl) ⟩
    2ℚ * powQ half n
  ≤∎
  where
  sinAbs-one≤two : sinAbs q 1 ≤ℚ 2ℚ
  sinAbs-one≤two =
    begin≤ sinAbs q 1
      ≤⟨ sinAbs-dec-wide q 0≤q q≤2 0 ⟩
      sinAbs q 0
      ≈⟨ sinAbs-zero≡q q ⟩
      q
      ≤⟨ q≤2 ⟩
    2ℚ
    ≤∎

-- The halved power is the dyadic reciprocal of the same index.
--
-- 减半幂与同下标的二进倒数同值。
powQ-half-recip : (n : ℕ) → powQ half n ≡ recipPow2 n
powQ-half-recip zero = sym recipPow2-0
powQ-half-recip (suc n) =
  trans (cong (λ z → half * z) (powQ-half-recip n)) (half*recipPow2 n)

-- The sine two-rate bound written with the dyadic reciprocal on the right.
--
-- 正弦二倍速率界改用二进倒数作右端。
sinAbs-recip-rate :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (n : ℕ)
  → sinAbs q (suc n) ≤ℚ 2ℚ * recipPow2 n
sinAbs-recip-rate q 0≤q q≤2 n =
  ≤-trans (sinAbs-two-rate q 0≤q q≤2 n)
    (≤-reflexive (cong (λ z → 2ℚ * z) (powQ-half-recip n)))

-- The sine prefix tail is bounded by the same explicit dyadic budget.
--
-- 正弦前缀尾巴被同一条显式的二进预算界住。
sinTot-tail-mod :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n d → N ≤ n
      → totSum (λ j → sinAbs q (suc (n + j))) d < ε k)
sinTot-tail-mod q 0≤q q≤2 k = N , step
  where
  w = recipPow2-bound (2ℚ * 2ℚ) 0≤twice-two k

  N : ℕ
  N = proj₁ w

  w' : ∀ n → N ≤ n → (2ℚ * 2ℚ) * recipPow2 n < ε k
  w' = proj₂ w

  key : ∀ n d
      → totSum (λ j → sinAbs q (suc (n + j))) d ≤ℚ (2ℚ * 2ℚ) * recipPow2 n
  key n d =
    begin≤ totSum (λ j → sinAbs q (suc (n + j))) d
      ≤⟨ totSum-mono (λ j → sinAbs q (suc (n + j)))
           (λ j → 2ℚ * recipPow2 (n + j))
           (λ j → sinAbs-recip-rate q 0≤q q≤2 (n + j)) d ⟩
      totSum (λ j → 2ℚ * recipPow2 (n + j)) d
      ≈⟨ totSum-scale 2ℚ (λ j → recipPow2 (n + j)) d ⟩
      2ℚ * rSum n d
      ≤⟨ *-mono-≤-nonNeg {a = 2ℚ} {a' = 2ℚ} {b = rSum n d}
           {b' = 2ℚ * recipPow2 n}
           0≤2ℚ ≤-refl (rSum-nonNeg n d) (rSum-dyadic n d) ⟩
      2ℚ * (2ℚ * recipPow2 n)
      ≈⟨ sym (*-assoc 2ℚ 2ℚ (recipPow2 n)) ⟩
      (2ℚ * 2ℚ) * recipPow2 n
    ≤∎

  step : ∀ n d → N ≤ n → totSum (λ j → sinAbs q (suc (n + j))) d < ε k
  step n d N≤n = ≤-<-trans (key n d) (w' n N≤n)

-- An explicit width modulus: a bound on the level-zero width alone fixes a
-- level past which every dyadic width is under any given tolerance.
--
-- 显式的宽度模数：只由零层宽度的一个界，就给出一个层，使此后各层的二进宽度都
-- 低于任意给定的容差。
width-below-mag :
  (x : RealI) (W : ℚ) (W-nn : 0ℚ ≤ℚ W) (x0≤W : width x 0 ≤ℚ W)
  (b : ℚ) (0<b : 0ℚ < b)
  → Σ ℕ (λ N → ∀ n → N ≤ n → width x n < b)
width-below-mag x W W-nn x0≤W b 0<b = N , step
  where
  eW = ε-archimedean b 0<b

  k : ℕ
  k = proj₁ eW

  εk<b : ε k < b
  εk<b = proj₂ eW

  w = recipPow2-bound W W-nn k

  N : ℕ
  N = proj₁ w

  w' : ∀ n → N ≤ n → W * recipPow2 n < ε k
  w' = proj₂ w

  bound-n : ∀ n → width x n ≤ℚ W * recipPow2 n
  bound-n n =
    begin≤ width x n
      ≤⟨ width-n x n ⟩
      width x 0 * recipPow2 n
      ≤⟨ *-mono-≤-nonNeg {a = width x 0} {a' = W} {b = recipPow2 n}
           {b' = recipPow2 n}
           (0≤width-n x 0) x0≤W (0≤recipPow2 n) ≤-refl ⟩
      W * recipPow2 n
    ≤∎

  step : ∀ n → N ≤ n → width x n < b
  step n N≤n =
    _≤⟨_⟩≤⟨_⟩<[_] (width x n)
      (bound-n n)
      (<⇒≤ (w' n N≤n))
      εk<b

-- The product gap with an explicit modulus: bounds on the two level-zero
-- widths and on the two centre magnitudes alone fix a level past which the
-- gap is below any given tolerance, so the modulus never mentions the two
-- carriers themselves.
--
-- 显式模数的乘积间隙：只由两个零层宽度的界与两个中心幅值的界，就给出一个层，
-- 此后间隙低于任意给定的容差，故模数里不出现两个载体本身。
centre-product-gap-const :
  (x y : RealI) (Wx Wy Mx My : ℚ)
  → 0ℚ ≤ℚ Wx → 0ℚ ≤ℚ Wy → 0ℚ ≤ℚ Mx → 0ℚ ≤ℚ My
  → width x 0 ≤ℚ Wx → width y 0 ≤ℚ Wy
  → (∀ m → ∣ centre x m ∣ ≤ℚ Mx) → (∀ m → ∣ centre y m ∣ ≤ℚ My)
  → (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (x *ℝ y) n - centre x n * centre y n ∣ < ε k)
centre-product-gap-const x y Wx Wy Mx My Wx-nn Wy-nn Mx-nn My-nn
  x0≤Wx y0≤Wy hx-mag hy-mag k = N , step
  where
  mul-nonNeg : (a b : ℚ) → 0ℚ ≤ℚ a → 0ℚ ≤ℚ b → 0ℚ ≤ℚ a * b
  mul-nonNeg a b 0≤a 0≤b =
    ≤-trans (≤-reflexive (sym (*-zeroʳ a)))
      (*-mono-≤-nonNeg {a = a} {a' = a} {b = 0ℚ} {b' = b}
        0≤a (≤-refl {a}) (≤-refl {0ℚ}) 0≤b)

  Cw : ℚ
  Cw = Wx * Wy * half

  0≤ww : 0ℚ ≤ℚ width x 0 * width y 0
  0≤ww = mul-nonNeg (width x 0) (width y 0) (0≤width-n x 0) (0≤width-n y 0)

  0≤Cw : 0ℚ ≤ℚ Cw
  0≤Cw = mul-nonNeg (Wx * Wy) half (mul-nonNeg Wx Wy Wx-nn Wy-nn) 0≤half

  L : ℕ
  L = ε-level k

  w1 = recipPow2-bound Cw 0≤Cw L

  N1 : ℕ
  N1 = proj₁ w1

  h1-b : ∀ n → N1 ≤ n → Cw * recipPow2 n < ε L
  h1-b = proj₂ w1

  p1 = pick Mx Mx-nn L

  mm1 : ℕ
  mm1 = proj₁ p1

  hm1 : ε mm1 * (Mx +ℚ 1ℚ) ≤ℚ (ε L) ÷ embed 6
  hm1 = proj₂ p1

  p2 = pick My My-nn L

  mm2 : ℕ
  mm2 = proj₁ p2

  hm2 : ε mm2 * (My +ℚ 1ℚ) ≤ℚ (ε L) ÷ embed 6
  hm2 = proj₂ p2

  wyb = width-below-mag y Wy Wy-nn y0≤Wy (ε mm1) (0<ε mm1)

  Nwy : ℕ
  Nwy = proj₁ wyb

  hwy : ∀ n → Nwy ≤ n → width y n < ε mm1
  hwy = proj₂ wyb

  wxb = width-below-mag x Wx Wx-nn x0≤Wx (ε mm2) (0<ε mm2)

  Nwx : ℕ
  Nwx = proj₁ wxb

  hwx : ∀ n → Nwx ≤ n → width x n < ε mm2
  hwx = proj₂ wxb

  N : ℕ
  N = (N1 ⊔ Nwy) ⊔ Nwx

  N1≤N : N1 ≤ N
  N1≤N = NP.≤-trans (NP.m≤m⊔n N1 Nwy) (NP.m≤m⊔n (N1 ⊔ Nwy) Nwx)

  Nwy≤N : Nwy ≤ N
  Nwy≤N = NP.≤-trans (NP.m≤n⊔m N1 Nwy) (NP.m≤m⊔n (N1 ⊔ Nwy) Nwx)

  Nwx≤N : Nwx ≤ N
  Nwx≤N = NP.m≤n⊔m (N1 ⊔ Nwy) Nwx

  Mx≤Mxp : Mx ≤ℚ Mx +ℚ 1ℚ
  Mx≤Mxp = ≤-trans (≤-reflexive (sym (+-identityʳ Mx)))
    (+-mono-≤ (≤-refl {Mx}) 0≤1)

  My≤Myp : My ≤ℚ My +ℚ 1ℚ
  My≤Myp = ≤-trans (≤-reflexive (sym (+-identityʳ My)))
    (+-mono-≤ (≤-refl {My}) 0≤1)

  ww-mono : width x 0 * width y 0 ≤ℚ Wx * Wy
  ww-mono = *-mono-≤-nonNeg {a = width x 0} {a' = Wx} {b = width y 0}
    {b' = Wy} (0≤width-n x 0) x0≤Wx (0≤width-n y 0) y0≤Wy

  half-mono : width x 0 * width y 0 * half ≤ℚ Cw
  half-mono = *-mono-≤-nonNeg {a = width x 0 * width y 0} {a' = Wx * Wy}
    {b = half} {b' = half} 0≤ww ww-mono 0≤half ≤-refl

  term1-mono : ∀ n
    → (width x 0 * width y 0 * half) * recipPow2 n ≤ℚ Cw * recipPow2 n
  term1-mono n = *-mono-≤-nonNeg
    {a = width x 0 * width y 0 * half} {a' = Cw}
    {b = recipPow2 n} {b' = recipPow2 n}
    (mul-nonNeg (width x 0 * width y 0) half 0≤ww 0≤half)
    half-mono (0≤recipPow2 n) ≤-refl

  step : ∀ n → N ≤ n
    → ∣ centre (x *ℝ y) n - centre x n * centre y n ∣ < ε k
  step n N≤n =
    ≤-<-trans total (sum3-below ∣ d1 ∣ (Mx * wy) (My * wx) k c1 c2 c3)
    where
    nn : ℕ
    nn = 2 *ℕ n

    cxy Q1 Q d1 : ℚ
    cxy = centre (x *ℝ y) n
    Q1 = centre x nn * centre y nn
    Q = centre x n * centre y n
    d1 = cxy - Q1

    wy wx : ℚ
    wy = width y n
    wx = width x n

    wy-nn : 0ℚ ≤ℚ wy
    wy-nn = 0≤width-n y n

    wx-nn : 0ℚ ≤ℚ wx
    wx-nn = 0≤width-n x n

    wy≤t : wy ≤ℚ ε mm1
    wy≤t = <⇒≤ (hwy n (NP.≤-trans Nwy≤N N≤n))

    wx≤t : wx ≤ℚ ε mm2
    wx≤t = <⇒≤ (hwx n (NP.≤-trans Nwx≤N N≤n))

    c1 : ∣ d1 ∣ < ε L
    c1 = _≤⟨_⟩≤⟨_⟩<[_] ∣ d1 ∣
      (term1 x y n)
      (term1-mono n)
      (h1-b n (NP.≤-trans N1≤N N≤n))

    c2-gap : Mx * wy ≤ℚ ε mm1 * (Mx +ℚ 1ℚ)
    c2-gap =
      begin≤ Mx * wy
        ≤⟨ *-mono-≤-nonNeg Mx-nn Mx≤Mxp wy-nn wy≤t ⟩
        (Mx +ℚ 1ℚ) * ε mm1
        ≈⟨ *-comm (Mx +ℚ 1ℚ) (ε mm1) ⟩
        ε mm1 * (Mx +ℚ 1ℚ)
      ≤∎

    small1 : ε mm1 * (Mx +ℚ 1ℚ) < ε L
    small1 = ≤-<-trans hm1 (div6-below (ε L) (0<ε L))

    c2 : Mx * wy < ε L
    c2 = _≤⟨_⟩<[_] (Mx * wy) c2-gap small1

    c3-gap : My * wx ≤ℚ ε mm2 * (My +ℚ 1ℚ)
    c3-gap =
      begin≤ My * wx
        ≤⟨ *-mono-≤-nonNeg My-nn My≤Myp wx-nn wx≤t ⟩
        (My +ℚ 1ℚ) * ε mm2
        ≈⟨ *-comm (My +ℚ 1ℚ) (ε mm2) ⟩
        ε mm2 * (My +ℚ 1ℚ)
      ≤∎

    small2 : ε mm2 * (My +ℚ 1ℚ) < ε L
    small2 = ≤-<-trans hm2 (div6-below (ε L) (0<ε L))

    c3 : My * wx < ε L
    c3 = _≤⟨_⟩<[_] (My * wx) c3-gap small2

    D≡ : cxy - Q ≡ d1 +ℚ (Q1 - Q)
    D≡ = sym (telescope cxy Q1 Q)

    absQ1Q : ∣ Q1 - Q ∣ ≤ℚ Mx * wy +ℚ My * wx
    absQ1Q = prod-shift x y n Mx My hx-mag hy-mag

    total : ∣ cxy - Q ∣ ≤ℚ ∣ d1 ∣ +ℚ (Mx * wy +ℚ My * wx)
    total =
      begin≤ ∣ cxy - Q ∣
        ≈⟨ cong ∣_∣ D≡ ⟩
        ∣ d1 +ℚ (Q1 - Q) ∣
        ≤⟨ ∣p+q∣≤∣p∣+∣q∣ d1 (Q1 - Q) ⟩
        ∣ d1 ∣ +ℚ ∣ Q1 - Q ∣
        ≤⟨ +-mono-≤ (≤-refl {∣ d1 ∣}) absQ1Q ⟩
        ∣ d1 ∣ +ℚ (Mx * wy +ℚ My * wx)
      ≤∎

-- The wide cosine has level-zero width one, whatever the base point.
--
-- 宽域余弦的零层宽度为一，与基点无关。
cosqW-width0 :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ)
  → width (cosqW q 0≤q q≤2) 0 ≤ℚ 1ℚ
cosqW-width0 q 0≤q q≤2 =
  ≤-reflexive (width-lim-0 (altSeq (cosAbs q) (λ k → suc (cosW-mod k))
    (cosPairW q 0≤q q≤2)))

-- The wide sine has level-zero width one as well.
--
-- 宽域正弦的零层宽度同样为一。
sinqW-width0 :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ)
  → width (sinqW q 0≤q q≤2) 0 ≤ℚ 1ℚ
sinqW-width0 q 0≤q q≤2 =
  ≤-reflexive (width-lim-0 (altSeq (sinOdd q) (λ k → suc (cosW-mod k))
    (sinPairW q 0≤q q≤2)))

-- The cosine gap of a wide product carries a modulus that depends on the
-- tolerance alone: both factor widths at level zero are one and both
-- factor magnitudes are the constant eight.
--
-- 宽域乘积的余弦间隙携带只依赖容差的模数：两个因子的零层宽度都是一，两个
-- 因子的幅值都是常数八。
cosqW-gap-const :
  (p : ℚ) (0≤p : 0ℚ ≤ℚ p) (p≤2 : p ≤ℚ 2ℚ)
  (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosqW p 0≤p p≤2 *ℝ cosqW h 0≤h h≤2) n
          - centre (cosqW p 0≤p p≤2) n * centre (cosqW h 0≤h h≤2) n ∣
        < ε k)
cosqW-gap-const p 0≤p p≤2 h 0≤h h≤2 k =
  centre-product-gap-const (cosqW p 0≤p p≤2) (cosqW h 0≤h h≤2)
    1ℚ 1ℚ C8 C8 0≤1 0≤1 0≤C8 0≤C8
    (cosqW-width0 p 0≤p p≤2) (cosqW-width0 h 0≤h h≤2)
    (cosqW-centre-abs-bounded p 0≤p p≤2)
    (cosqW-centre-abs-bounded h 0≤h h≤2) k
  where
  C8 : ℚ
  C8 = 2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ

  0≤C8 : 0ℚ ≤ℚ C8
  0≤C8 = ≤-trans 0≤twice-two
    (m≤m+nℚ (2ℚ * 2ℚ) (2ℚ * 2ℚ) 0≤twice-two)

-- The sine gap of a wide product carries the same tolerance-only modulus.
--
-- 宽域乘积的正弦间隙携带同样的只依赖容差的模数。
sinqW-gap-const :
  (p : ℚ) (0≤p : 0ℚ ≤ℚ p) (p≤2 : p ≤ℚ 2ℚ)
  (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (sinqW p 0≤p p≤2 *ℝ sinqW h 0≤h h≤2) n
          - centre (sinqW p 0≤p p≤2) n * centre (sinqW h 0≤h h≤2) n ∣
        < ε k)
sinqW-gap-const p 0≤p p≤2 h 0≤h h≤2 k =
  centre-product-gap-const (sinqW p 0≤p p≤2) (sinqW h 0≤h h≤2)
    1ℚ 1ℚ C8 C8 0≤1 0≤1 0≤C8 0≤C8
    (sinqW-width0 p 0≤p p≤2) (sinqW-width0 h 0≤h h≤2)
    (sinqW-centre-abs-bounded p 0≤p p≤2)
    (sinqW-centre-abs-bounded h 0≤h h≤2) k
  where
  C8 : ℚ
  C8 = 2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ

  0≤C8 : 0ℚ ≤ℚ C8
  0≤C8 = ≤-trans 0≤twice-two
    (m≤m+nℚ (2ℚ * 2ℚ) (2ℚ * 2ℚ) 0≤twice-two)

------------------------------------------------------------------------
-- The rational gap at an explicit modulus
--
-- 显式模数的有理间隙

-- The shifted product gap falls below any tolerance from a level that
-- depends on the tolerance alone: the two upper triangles are each held
-- by the level-only wide-window bounds, and the two pieces fold by the
-- exact two-half budget.
--
-- 移位乘积间隙自一个只依赖容差的层起落在任意容差之下：两个上三角各由宽窗口
-- 的只依赖层级的界压住，两份小量由精确的两半预算折层。
addGap-below-mod :
  (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ)
  (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ)
  (0≤qr : 0ℚ ≤ℚ q +ℚ r) (qr≤2 : q +ℚ r ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n → ∣ addGap q r (suc n) ∣ < ε k)
addGap-below-mod q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 k = N , step
  where
  Kb : ℕ
  Kb = suc (2 *ℕ k)

  Nc Ns : ℕ
  Nc = proj₁ (recipPow2-bound 2ℚ 0≤2ℚ Kb)
  Ns = proj₁ (recipPow2-bound 2ℚ 0≤2ℚ (suc (2 *ℕ Kb)))

  N : ℕ
  N = Nc ⊔ Ns

  Nc≤ : Nc ≤ N
  Nc≤ = NP.m≤m⊔n Nc Ns

  Ns≤ : Ns ≤ N
  Ns≤ = NP.m≤n⊔m Nc Ns

  n≤ssn : ∀ n → n ≤ suc (suc n)
  n≤ssn n = NP.m≤n⇒m≤1+n (NP.m≤n⇒m≤1+n (NP.≤-refl {n}))

  Upc Ups : ℕ → ℚ
  Upc n = up-term (cosAbs q) (cosAbs r) (suc (suc n))
  Ups n = up-term (sinAbs q) (sinAbs r) (suc n)

  h₁ : ∀ n → N ≤ n → ∣ Upc n ∣ < ε Kb
  h₁ n N≤n =
    cos-up-below q r 0≤q 0≤r r≤1 0≤qr qr≤2 Kb (suc (suc n))
      (NP.≤-trans (NP.≤-trans Nc≤ N≤n) (n≤ssn n))

  h₂ : ∀ n → N ≤ n → ∣ Ups n ∣ < ε Kb
  h₂ n N≤n =
    sin-up-below-wide q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 Kb n
      (NP.≤-trans Ns≤ N≤n)

  step : ∀ n → N ≤ n → ∣ addGap q r (suc n) ∣ < ε k
  step n N≤n =
    _≤⟨_⟩≤⟨_⟩<[_] (∣ addGap q r (suc n) ∣)
      (≤-reflexive (cong ∣_∣ (addGap-eq q r (suc n))))
      (∣p-q∣≤∣p∣+∣q∣ (Upc n) (Ups n))
      (eps-add-below (∣ Upc n ∣) (∣ Ups n ∣) k (h₁ n N≤n) (h₂ n N≤n))

------------------------------------------------------------------------
-- The window prefixes at the level of the centre bound
--
-- 中心界层级上的窗口前缀

-- The window prefix of the wide cosine stays one past the centre bound:
-- the prefix differs from the centre by less than the level, and the
-- centre already sits inside the constant.
--
-- 宽域余弦的窗口前缀落在中心界加一之内：前缀与中心相差不足该层，中心本身已在
-- 该常数之内。
cosqW-prefix-abs≤ :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (K n : ℕ)
  → ε K ≤ℚ 1ℚ
  → ∣ altSum (cosAbs q) (suc (suc n)) - centre (cosqW q 0≤q q≤2) n ∣ < ε K
  → ∣ altSum (cosAbs q) (suc (suc n)) ∣ ≤ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ) +ℚ 1ℚ
cosqW-prefix-abs≤ q 0≤q q≤2 K n εK≤1 gap =
  begin≤ ∣ altSum (cosAbs q) (suc (suc n)) ∣
    ≈⟨ sym (cong ∣_∣ (sub-zero (altSum (cosAbs q) (suc (suc n))))) ⟩
    ∣ altSum (cosAbs q) (suc (suc n)) - 0ℚ ∣
    ≤⟨ tri-diff (altSum (cosAbs q) (suc (suc n)))
         (centre (cosqW q 0≤q q≤2) n) 0ℚ ⟩
    ∣ altSum (cosAbs q) (suc (suc n)) - centre (cosqW q 0≤q q≤2) n ∣
      +ℚ ∣ centre (cosqW q 0≤q q≤2) n - 0ℚ ∣
    ≈⟨ cong (λ z → ∣ altSum (cosAbs q) (suc (suc n))
                    - centre (cosqW q 0≤q q≤2) n ∣ +ℚ ∣ z ∣)
         (sub-zero (centre (cosqW q 0≤q q≤2) n)) ⟩
    ∣ altSum (cosAbs q) (suc (suc n)) - centre (cosqW q 0≤q q≤2) n ∣
      +ℚ ∣ centre (cosqW q 0≤q q≤2) n ∣
    ≤⟨ +-mono-≤ (<⇒≤ gap) (cosqW-centre-abs-bounded q 0≤q q≤2 n) ⟩
    ε K +ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)
    ≤⟨ +-mono-≤ {x = ε K} {y = 1ℚ} {u = (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)} {v = (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)}
         εK≤1 (≤-refl {x = (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)}) ⟩
    1ℚ +ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)
    ≈⟨ +-commℚ 1ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ) ⟩
    (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ) +ℚ 1ℚ
    ≤∎

-- The window prefix of the wide sine obeys the same constant.
--
-- 宽域正弦的窗口前缀服从同一常数。
sinqW-prefix-abs≤ :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (K n : ℕ)
  → ε K ≤ℚ 1ℚ
  → ∣ altSum (sinAbs q) (suc n) - centre (sinqW q 0≤q q≤2) n ∣ < ε K
  → ∣ altSum (sinAbs q) (suc n) ∣ ≤ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ) +ℚ 1ℚ
sinqW-prefix-abs≤ q 0≤q q≤2 K n εK≤1 gap =
  begin≤ ∣ altSum (sinAbs q) (suc n) ∣
    ≈⟨ sym (cong ∣_∣ (sub-zero (altSum (sinAbs q) (suc n)))) ⟩
    ∣ altSum (sinAbs q) (suc n) - 0ℚ ∣
    ≤⟨ tri-diff (altSum (sinAbs q) (suc n))
         (centre (sinqW q 0≤q q≤2) n) 0ℚ ⟩
    ∣ altSum (sinAbs q) (suc n) - centre (sinqW q 0≤q q≤2) n ∣
      +ℚ ∣ centre (sinqW q 0≤q q≤2) n - 0ℚ ∣
    ≈⟨ cong (λ z → ∣ altSum (sinAbs q) (suc n)
                    - centre (sinqW q 0≤q q≤2) n ∣ +ℚ ∣ z ∣)
         (sub-zero (centre (sinqW q 0≤q q≤2) n)) ⟩
    ∣ altSum (sinAbs q) (suc n) - centre (sinqW q 0≤q q≤2) n ∣
      +ℚ ∣ centre (sinqW q 0≤q q≤2) n ∣
    ≤⟨ +-mono-≤ (<⇒≤ gap) (sinqW-centre-abs-bounded q 0≤q q≤2 n) ⟩
    ε K +ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)
    ≤⟨ +-mono-≤ {x = ε K} {y = 1ℚ} {u = (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)} {v = (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)}
         εK≤1 (≤-refl {x = (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)}) ⟩
    1ℚ +ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)
    ≈⟨ +-commℚ 1ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ) ⟩
    (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ) +ℚ 1ℚ
    ≤∎

------------------------------------------------------------------------
-- A product difference under two magnitude bounds
--
-- 两个量级界下的乘积差

-- A difference of products is bounded by the two factor differences
-- weighted by the two magnitudes, once each difference is measured at the
-- same tolerance: the split of the product difference into two adjacent
-- differences turns the estimate into two products of a difference and a
-- magnitude.
--
-- 乘积差由两个因子差按两个量级加权之和界住，只要两个差落在同一容差上：把乘积
-- 差拆成两个相邻的差，估计就化成「一个差乘一个量级」的两项。
prod-diff-const :
  (a a' b b' M N d : ℚ)
  → 0ℚ ≤ℚ M → 0ℚ ≤ℚ N → ∣ b ∣ ≤ℚ M → ∣ a' ∣ ≤ℚ N
  → ∣ a - a' ∣ ≤ℚ d → ∣ b - b' ∣ ≤ℚ d
  → ∣ a * b - a' * b' ∣ ≤ℚ N * d +ℚ M * d
prod-diff-const a a' b b' M N d 0≤M 0≤N b≤M a'≤N aa'≤d bb'≤d =
  begin≤ ∣ a * b - a' * b' ∣
    ≈⟨ cong ∣_∣ (sym (powQ-diff-split a a' b b')) ⟩
    ∣ (a - a') * b +ℚ a' * (b - b') ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ ((a - a') * b) (a' * (b - b')) ⟩
    ∣ (a - a') * b ∣ +ℚ ∣ a' * (b - b') ∣
    ≈⟨ cong₂ _+ℚ_ (∣p*q∣≡∣p∣*∣q∣ (a - a') b) (∣p*q∣≡∣p∣*∣q∣ a' (b - b')) ⟩
    ∣ a - a' ∣ * ∣ b ∣ +ℚ ∣ a' ∣ * ∣ b - b' ∣
    ≤⟨ +-mono-≤
         (*-mono-≤-nonNeg {a = ∣ a - a' ∣} {a' = d} {b = ∣ b ∣} {b' = M}
            (0≤∣p∣ (a - a')) aa'≤d (0≤∣p∣ b) b≤M)
         (*-mono-≤-nonNeg {a = ∣ a' ∣} {a' = N} {b = ∣ b - b' ∣} {b' = d}
            (0≤∣p∣ a') a'≤N (0≤∣p∣ (b - b')) bb'≤d) ⟩
    d * M +ℚ N * d
    ≈⟨ cong (λ z → z +ℚ N * d) (*-comm d M) ⟩
    M * d +ℚ N * d
    ≈⟨ +-commℚ (M * d) (N * d) ⟩
    N * d +ℚ M * d
    ≤∎

------------------------------------------------------------------------
-- The two magnitude constants of the window
--
-- 窗口的两个量级常数

-- A wide centre is bounded by eight, and a window prefix adds one to it;
-- both are named once so that the tolerance-only moduli below read as
-- constants rather than as expanded numerals.
--
-- 宽域中心被八界住，窗口前缀再加一；两者各名一次，使下面只依赖容差的模数读起
-- 来是常数而不是展开的数字。
mag8 : ℚ
mag8 = 2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ

mag9 : ℚ
mag9 = mag8 +ℚ 1ℚ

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
  (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ) (xb2 : mag (RealI.l (x +ℝ embedℚ h)) (RealI.u (x +ℝ embedℚ h)) ≤ℚ 2ℚ) (k : ℕ)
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
cosDia-shift-centre-prod x xl h 0≤h h≤2 xb xb2 k = N , step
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
  smp≤2 n = shiftSample≤two x xl h 0≤h xb2 n

  Nd : ℕ
  Nd = proj₁ (cosDia-gap-shift x h xb2 Lr)

  Ne : ℕ
  Ne = proj₁ (cosqW-eq-centre (∣ centre (x +ℝ embedℚ h) (nc 0) ∣) (smp 0)
         (0≤∣p∣ (centre (x +ℝ embedℚ h) (nc 0))) (abs-centre≤two-mag (x +ℝ embedℚ h) (nc 0) xb2)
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
           (abs-centre≤two-mag (x +ℝ embedℚ h) (nc (suc n)) xb2)) (suc n)

  Bw : ℕ → ℚ
  Bw n = centre (cosqW (smp (suc n)) (0≤smp (suc n)) (smp≤2 (suc n))) (suc n)

  Pw : ℕ → ℚ
  Pw n = centre (cosqW (c (suc n)) (0≤c (suc n)) (c≤2 (suc n))) (suc n)
           * centre (cosqW h 0≤h h≤2) (suc n)
         - centre (sinqW (c (suc n)) (0≤c (suc n)) (c≤2 (suc n))) (suc n)
           * centre (sinqW h 0≤h h≤2) (suc n)

  l1 : ∀ n → N ≤ n → ∣ A n - Bc n ∣ < ε Lr
  l1 n N≤n = proj₂ (cosDia-gap-shift x h xb2 Lr) (suc n) (Nd≤ n N≤n)

  l2 : ∀ n → N ≤ n → ∣ Bc n - Bw n ∣ < ε Lr
  l2 n N≤n =
    proj₂ (cosqW-eq-centre (∣ centre (x +ℝ embedℚ h) (nc (suc n)) ∣) (smp (suc n))
      (0≤∣p∣ (centre (x +ℝ embedℚ h) (nc (suc n)))) (abs-centre≤two-mag (x +ℝ embedℚ h) (nc (suc n)) xb2)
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
            ≤⟨ *-mono-≤-nonNeg 0≤C C≤sb (<⇒≤ (0<ε j)) (≤-refl {ε j}) ⟩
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

------------------------------------------------------------------------
-- The four-factor assembly of the shift identity
--
-- 平移恒等式的四因子装配

-- The shifted diagonal cosine obeys the product rule of the diagonal pair:
-- each of the four wide-domain factors of 612-1 is read back through the
-- diagonal pair, the two lobes on the shared sample by 591-3 and 613-1, the
-- two rational factors by 594-1 and 594-2. Every product difference is
-- bounded by one tolerance weighted by the two magnitudes, the four pieces
-- fold in two nested additions, and the outer join with the wide product
-- pays one exact addition.
--
-- 平移后的对角余弦满足对角对的乘积律：612-1 的四个宽域因子逐个换回对角对，
-- 两个瓣在同一样本上由 591-3 与 613-1 读出，两个有理因子由 594-1 与 594-2
-- 读出。每个乘积差由两份量级加权的一份容差界住，四份小量按两级相加折层，
-- 与宽域乘积的外层合并只付一次精确加法。

cos-dia-shift-nn :
  (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (h : ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (xb : mag (RealI.l x) (RealI.u x) ≤ℚ 2ℚ) (xb2 : mag (RealI.l (x +ℝ embedℚ h)) (RealI.u (x +ℝ embedℚ h)) ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosDia (x +ℝ embedℚ h)) (suc n)
          - (centre (cosDia x) (suc n) * centre (cosDia (embedℚ h)) (suc n)
             - centre (sinDia x) (suc n) * centre (sinDia (embedℚ h)) (suc n)) ∣ < ε k)
cos-dia-shift-nn x xl h 0≤h h≤2 xb xb2 k = N , step
  where
  k1 : ℕ
  k1 = suc (2 *ℕ k)

  k2 : ℕ
  k2 = suc (2 *ℕ k1)

  k3 : ℕ
  k3 = suc (2 *ℕ k2)

  Mc : ℚ
  Mc = bound (cosDia x)

  0≤Mc : 0ℚ ≤ℚ Mc
  0≤Mc = 0≤bound (cosDia x)

  magc : ∀ m → ∣ centre (cosDia x) m ∣ ≤ℚ Mc
  magc m = centre-abs≤bound (cosDia x) m

  Ms : ℚ
  Ms = bound (sinDia x)

  0≤Ms : 0ℚ ≤ℚ Ms
  0≤Ms = 0≤bound (sinDia x)

  mags : ∀ m → ∣ centre (sinDia x) m ∣ ≤ℚ Ms
  mags m = centre-abs≤bound (sinDia x) m

  0≤McMs : 0ℚ ≤ℚ Mc +ℚ Ms
  0≤McMs = ≤-trans 0≤Mc (m≤m+nℚ Mc Ms 0≤Ms)

  Bnd : ℚ
  Bnd = (Mc +ℚ Ms) +ℚ mag8

  0≤Bnd : 0ℚ ≤ℚ Bnd
  0≤Bnd = ≤-trans 0≤McMs (m≤m+nℚ (Mc +ℚ Ms) mag8 0≤mag8)

  Mc≤Bnd : Mc ≤ℚ Bnd
  Mc≤Bnd = ≤-trans (m≤m+nℚ Mc Ms 0≤Ms) (m≤m+nℚ (Mc +ℚ Ms) mag8 0≤mag8)

  Ms≤Bnd : Ms ≤ℚ Bnd
  Ms≤Bnd =
    begin≤ Ms                 ≤⟨ m≤m+nℚ Ms Mc 0≤Mc ⟩
           Ms +ℚ Mc          ≈⟨ +-commℚ Ms Mc ⟩
           Mc +ℚ Ms          ≤⟨ m≤m+nℚ (Mc +ℚ Ms) mag8 0≤mag8 ⟩
           Bnd               ≤∎

  mag8≤Bnd : mag8 ≤ℚ Bnd
  mag8≤Bnd =
    ≤-trans (m≤m+nℚ mag8 (Mc +ℚ Ms) 0≤McMs)
      (≤-reflexive (+-commℚ mag8 (Mc +ℚ Ms)))

  bnd : ℕ
  bnd = proj₁ (bound-w Bnd 0≤Bnd)

  Bnd≤b : Bnd ≤ℚ embed bnd
  Bnd≤b = proj₂ (bound-w Bnd 0≤Bnd)

  Bnd≤sb : Bnd ≤ℚ embed (suc bnd)
  Bnd≤sb = ≤-trans Bnd≤b (embed-mono-≤ (NP.m≤n⇒m≤1+n NP.≤-refl))

  Mc≤sb : Mc ≤ℚ embed (suc bnd)
  Mc≤sb = ≤-trans Mc≤Bnd Bnd≤sb

  Ms≤sb : Ms ≤ℚ embed (suc bnd)
  Ms≤sb = ≤-trans Ms≤Bnd Bnd≤sb

  mag8≤sb : mag8 ≤ℚ embed (suc bnd)
  mag8≤sb = ≤-trans mag8≤Bnd Bnd≤sb

  j : ℕ
  j = proj₁ (ε-scale bnd k3)

  bεj : embed (suc bnd) * ε j < ε k3
  bεj = proj₂ (ε-scale bnd k3)

  pMc : Mc * ε j < ε k3
  pMc = ≤-<-trans (*-mono-≤-nonNeg 0≤Mc Mc≤sb (<⇒≤ (0<ε j)) (≤-refl {ε j})) bεj

  pMs : Ms * ε j < ε k3
  pMs = ≤-<-trans (*-mono-≤-nonNeg 0≤Ms Ms≤sb (<⇒≤ (0<ε j)) (≤-refl {ε j})) bεj

  pMg : mag8 * ε j < ε k3
  pMg = ≤-<-trans (*-mono-≤-nonNeg 0≤mag8 mag8≤sb (<⇒≤ (0<ε j)) (≤-refl {ε j})) bεj

  nc : ℕ → ℕ
  nc n = M (cosDiaSeq (x +ℝ embedℚ h)) n

  c : ℕ → ℚ
  c n = centre x (nc n)

  0≤c : ∀ n → 0ℚ ≤ℚ c n
  0≤c n = 0≤centre-of-l x xl (nc n)

  c≤2 : ∀ n → c n ≤ℚ 2ℚ
  c≤2 n = centre≤two x xl xb (nc n)

  Np : ℕ
  Np = proj₁ (cosDia-shift-centre-prod x xl h 0≤h h≤2 xb xb2 k1)

  Na : ℕ
  Na = proj₁ (cosqW-cosDia-shift-close x xl h xb j)

  Nb : ℕ
  Nb = proj₁ (sinqW-centre-close x xl h 0≤h h≤2 xb j)

  Nc : ℕ
  Nc = proj₁ (cosqW-embed-close h 0≤h h≤2 j)

  Nd : ℕ
  Nd = proj₁ (sinqW-embed-close h 0≤h h≤2 j)

  Ng1 : ℕ
  Ng1 = Na ⊔ Nb

  Ng2 : ℕ
  Ng2 = Ng1 ⊔ Nc

  Ng : ℕ
  Ng = Ng2 ⊔ Nd

  N : ℕ
  N = Np ⊔ Ng

  Np≤ : ∀ n → N ≤ n → Np ≤ n
  Np≤ n N≤n = NP.≤-trans (NP.m≤m⊔n Np Ng) N≤n

  Ng≤ : ∀ n → N ≤ n → Ng ≤ n
  Ng≤ n N≤n = NP.≤-trans (NP.m≤n⊔m Np Ng) N≤n

  Na≤ : ∀ n → N ≤ n → Na ≤ n
  Na≤ n N≤n =
    NP.≤-trans (NP.m≤m⊔n Na Nb)
      (NP.≤-trans (NP.m≤m⊔n Ng1 Nc)
        (NP.≤-trans (NP.m≤m⊔n Ng2 Nd) (Ng≤ n N≤n)))

  Nb≤ : ∀ n → N ≤ n → Nb ≤ n
  Nb≤ n N≤n =
    NP.≤-trans (NP.m≤n⊔m Na Nb)
      (NP.≤-trans (NP.m≤m⊔n Ng1 Nc)
        (NP.≤-trans (NP.m≤m⊔n Ng2 Nd) (Ng≤ n N≤n)))

  Nc≤ : ∀ n → N ≤ n → Nc ≤ n
  Nc≤ n N≤n =
    NP.≤-trans (NP.m≤n⊔m Ng1 Nc)
      (NP.≤-trans (NP.m≤m⊔n Ng2 Nd) (Ng≤ n N≤n))

  Nd≤ : ∀ n → N ≤ n → Nd ≤ n
  Nd≤ n N≤n = NP.≤-trans (NP.m≤n⊔m Ng2 Nd) (Ng≤ n N≤n)

  Nas : ∀ n → N ≤ n → Na ≤ suc n
  Nas n N≤n = NP.≤-trans (Na≤ n N≤n) (NP.n≤1+n n)

  Nbs : ∀ n → N ≤ n → Nb ≤ suc n
  Nbs n N≤n = NP.≤-trans (Nb≤ n N≤n) (NP.n≤1+n n)

  Ncs : ∀ n → N ≤ n → Nc ≤ suc n
  Ncs n N≤n = NP.≤-trans (Nc≤ n N≤n) (NP.n≤1+n n)

  Nds : ∀ n → N ≤ n → Nd ≤ suc n
  Nds n N≤n = NP.≤-trans (Nd≤ n N≤n) (NP.n≤1+n n)

  A : ℕ → ℚ
  A n = centre (cosDia (x +ℝ embedℚ h)) (suc n)

  c1 : ℕ → ℚ
  c1 n = centre (cosqW (c (suc n)) (0≤c (suc n)) (c≤2 (suc n))) (suc n)

  s1 : ℕ → ℚ
  s1 n = centre (sinqW (c (suc n)) (0≤c (suc n)) (c≤2 (suc n))) (suc n)

  ch : ℕ → ℚ
  ch n = centre (cosqW h 0≤h h≤2) (suc n)

  sh : ℕ → ℚ
  sh n = centre (sinqW h 0≤h h≤2) (suc n)

  C1 : ℕ → ℚ
  C1 n = centre (cosDia x) (suc n)

  S1 : ℕ → ℚ
  S1 n = centre (sinDia x) (suc n)

  CH : ℕ → ℚ
  CH n = centre (cosDia (embedℚ h)) (suc n)

  SH : ℕ → ℚ
  SH n = centre (sinDia (embedℚ h)) (suc n)

  Pw : ℕ → ℚ
  Pw n = c1 n * ch n - s1 n * sh n

  Qn : ℕ → ℚ
  Qn n = C1 n * CH n - S1 n * SH n

  Xn : ℕ → ℚ
  Xn n = c1 n * ch n - C1 n * CH n

  Yn : ℕ → ℚ
  Yn n = s1 n * sh n - S1 n * SH n

  a1 : ∀ n → N ≤ n → ∣ c1 n - C1 n ∣ < ε j
  a1 n N≤n =
    proj₂ (cosqW-cosDia-shift-close x xl h xb j) (suc n) (Nas n N≤n)

  a2 : ∀ n → N ≤ n → ∣ s1 n - S1 n ∣ < ε j
  a2 n N≤n =
    proj₂ (sinqW-centre-close x xl h 0≤h h≤2 xb j) (suc n) (Nbs n N≤n)

  a3 : ∀ n → N ≤ n → ∣ ch n - CH n ∣ < ε j
  a3 n N≤n =
    proj₂ (cosqW-embed-close h 0≤h h≤2 j) (suc n) (Ncs n N≤n)

  a4 : ∀ n → N ≤ n → ∣ sh n - SH n ∣ < ε j
  a4 n N≤n =
    proj₂ (sinqW-embed-close h 0≤h h≤2 j) (suc n) (Nds n N≤n)

  Xb : ∀ n → N ≤ n → ∣ Xn n ∣ < ε k2
  Xb n N≤n =
    ≤-<-trans
      (prod-diff-const (c1 n) (C1 n) (ch n) (CH n) mag8 Mc (ε j)
        (0≤mag8) 0≤Mc
        (cosqW-centre-abs-bounded h 0≤h h≤2 (suc n)) (magc (suc n))
        (<⇒≤ (a1 n N≤n)) (<⇒≤ (a3 n N≤n)))
      (eps-add-below (Mc * ε j) (mag8 * ε j) k2 pMc pMg)

  Yb : ∀ n → N ≤ n → ∣ Yn n ∣ < ε k2
  Yb n N≤n =
    ≤-<-trans
      (prod-diff-const (s1 n) (S1 n) (sh n) (SH n) mag8 Ms (ε j)
        (0≤mag8) 0≤Ms
        (sinqW-centre-abs-bounded h 0≤h h≤2 (suc n)) (mags (suc n))
        (<⇒≤ (a2 n N≤n)) (<⇒≤ (a4 n N≤n)))
      (eps-add-below (Ms * ε j) (mag8 * ε j) k2 pMs pMg)

  PQ : ∀ n → N ≤ n → ∣ Pw n - Qn n ∣ < ε k1
  PQ n N≤n =
    ≤-<-trans
      (diff-diff-le (c1 n * ch n) (s1 n * sh n) (C1 n * CH n) (S1 n * SH n))
      (eps-add-below (∣ Xn n ∣) (∣ Yn n ∣) k1 (Xb n N≤n) (Yb n N≤n))

  AP : ∀ n → N ≤ n → ∣ A n - Pw n ∣ < ε k1
  AP n N≤n =
    proj₂ (cosDia-shift-centre-prod x xl h 0≤h h≤2 xb xb2 k1) n (Np≤ n N≤n)

  step : ∀ n → N ≤ n → ∣ A n - Qn n ∣ < ε k
  step n N≤n =
    ≤-<-trans
      (tri-diff (A n) (Pw n) (Qn n))
      (eps-add-below (∣ A n - Pw n ∣) (∣ Pw n - Qn n ∣) k (AP n N≤n) (PQ n N≤n))
