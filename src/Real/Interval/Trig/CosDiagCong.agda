------------------------------------------------------------------------
-- The diagonal cosine respects real equality
--
-- 对角余弦尊重实数相等
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosDiagCong where

open import Data.Nat using (ℕ; suc; _∸_; _⊔_)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_; _*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _<_; _*_; _+_; _-_; -_; ∣_∣)
open import Data.Rational.Properties using
  (≤-trans; ≤-reflexive; ≤-refl; ≤-<-trans; +-mono-≤; +-assoc; +-comm
  ; *-distribʳ-+; 0≤∣p∣; 0≤p⇒∣p∣≡p; +-mono-<; <-≤-trans; <⇒≤)
open import Relation.Binary.Morphism.Bundles using (SetoidHomomorphism)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (embed-mono-≤; ε; 0<ε; ε-half; _≈_; _s≈_)
open import Real.Archimedean using (rat-shrink)
open import Real.CauchyToInterval using
  (point; centre-point; M; centre-cauchy→realI)
open import Real.Interval using (RealI)
open import Real.Interval.AbsMul using (abs-lip)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.Equiv using (_≈ℝ_; RealSetoid)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; abs-swap; tri-diff; recipPow2-bound)
open import Real.Interval.Rational using (0≤sum; r≤|r|; -r≤|r|; negsub)
open import Real.Interval.RetractCauchy using (cauchy→realI-cong)
open import Real.Interval.Trig.CosDiag
open import Real.Interval.Trig.CosDiagBound
open import Real.Interval.Trig.CosDiagTail
open import Real.Interval.Trig.CosTotal using (cosBoundN; centre≤cosBoundN)
open import Real.Interval.Trig.Term using (cosAbs)
open import Real.IntervalEquiv using (centre; recipPow2)

------------------------------------------------------------------------
-- Correspondence at embedded points
--
-- 嵌入点上的对应

-- At an embedded point the frozen coefficient is the coefficient of that
-- rational.
--
-- 嵌入点上被冻结的系数就是该有理数的系数。
cosAbs-point : (q : ℚ) (0≤q : 0ℚ ≤ q) (j i : ℕ)
  → cosAbs ∣ centre (point q) j ∣ i ≡ cosAbs q i
cosAbs-point q 0≤q j i =
  cong (λ z → cosAbs z i)
    (trans (cong (λ z → ∣ z ∣) (centre-point q j))
      (0≤p⇒∣p∣≡p {q} 0≤q))

-- The centre of the diagonal cosine at an embedded point is the cosine
-- series of that rational, truncated past the level by the sampled index.
--
-- 嵌入点上对角余弦的中心就是该有理数的余弦级数，截断处由采样下标取到
-- 层级之后。
cosDiaPointCentre : (q : ℚ) (0≤q : 0ℚ ≤ q) (n : ℕ)
  → centre (cosDia (point q)) n
    ≡ altSum (cosAbs q)
        ((3 +ℕ cosBoundN (point q)) +ℕ M (cosDiaSeq (point q)) n)
cosDiaPointCentre q 0≤q n =
  trans (centre-cauchy→realI (cosDiaSeq (point q)) n)
    (altSum-cong
      (cosAbs ∣ centre (point q) (M (cosDiaSeq (point q)) n) ∣) (cosAbs q)
      (cosAbs-point q 0≤q (M (cosDiaSeq (point q)) n))
      ((3 +ℕ cosBoundN (point q)) +ℕ M (cosDiaSeq (point q)) n))

------------------------------------------------------------------------
-- The diagonal cosine respects the real equality
--
-- 对角余弦尊重实数相等

-- The common bound of two representatives.
--
-- 两个代表元的公共界。
cosDiaBase : (x y : RealI) → ℕ
cosDiaBase x y = cosBoundN x ⊔ cosBoundN y

-- Extending a truncation to a larger base is exact.
--
-- 把截断延长到更大的底数是精确的。
cosDiaTruncEq : (Bz B n : ℕ) → Bz ≤ℕ B
  → (3 +ℕ Bz +ℕ n) +ℕ ((3 +ℕ B +ℕ n) ∸ (3 +ℕ Bz +ℕ n))
    ≡ 3 +ℕ B +ℕ n
cosDiaTruncEq Bz B n Bz≤B =
  NP.m+[n∸m]≡n {m = 3 +ℕ Bz +ℕ n} {n = 3 +ℕ B +ℕ n}
    (NP.+-mono-≤ {3} {3} {Bz +ℕ n} {B +ℕ n} NP.≤-refl
      (NP.+-mono-≤ {Bz} {B} {n} {n} Bz≤B NP.≤-refl))

-- The cosine partial sum at a given base, value and truncation.
--
-- 给定底数、取值与截断的余弦部分和。
cosDiaShared : (B : ℕ) (z : RealI) (n : ℕ) → ℚ
cosDiaShared B z n = altSum (cosAbs ∣ centre z n ∣) (3 +ℕ B +ℕ n)

-- Extending one side to the common truncation costs one tail.
--
-- 把一侧延长到公共截断的代价是一段尾巴。
cosDiaExtendEq : (x y z : RealI) (Bz≤ : cosBoundN z ≤ℕ cosDiaBase x y) (n : ℕ)
  → ∣ altSum (cosAbs ∣ centre z n ∣) (3 +ℕ cosBoundN z +ℕ n)
      - cosDiaShared (cosDiaBase x y) z n ∣
    ≡ ∣ altSum (cosAbs ∣ centre z n ∣)
        ((3 +ℕ cosBoundN z +ℕ n)
         +ℕ ((3 +ℕ cosDiaBase x y +ℕ n) ∸ (3 +ℕ cosBoundN z +ℕ n)))
      - altSum (cosAbs ∣ centre z n ∣) (3 +ℕ cosBoundN z +ℕ n) ∣
cosDiaExtendEq x y z Bz≤ n =
  begin
    ∣ aw - cosDiaShared (cosDiaBase x y) z n ∣
      ≡⟨ sym (cong (λ (r : ℚ) → ∣ aw - r ∣) (cong (altSum base) trunc)) ⟩
    ∣ aw - ext ∣
      ≡⟨ abs-swap aw ext ⟩
    ∣ ext - aw ∣
    ∎
  where
  base = cosAbs ∣ centre z n ∣
  aw = altSum base (3 +ℕ cosBoundN z +ℕ n)
  ext = altSum base ((3 +ℕ cosBoundN z +ℕ n)
    +ℕ ((3 +ℕ cosDiaBase x y +ℕ n) ∸ (3 +ℕ cosBoundN z +ℕ n)))
  trunc = cosDiaTruncEq (cosBoundN z) (cosDiaBase x y) n Bz≤

-- Extending one side to the common truncation is bounded by a tail.
--
-- 把一侧延长到公共截断由一段尾界控制。
cosDiaExtend : (x y z : RealI) (Bz≤ : cosBoundN z ≤ℕ cosDiaBase x y) (n : ℕ)
  → ∣ altSum (cosAbs ∣ centre z n ∣) (3 +ℕ cosBoundN z +ℕ n)
      - cosDiaShared (cosDiaBase x y) z n ∣
    ≤ cosDiaTailConst z * recipPow2 n
cosDiaExtend x y z Bz≤ n =
  ≤-trans (≤-reflexive (cosDiaExtendEq x y z Bz≤ n))
    (cosDiaTail z n ((3 +ℕ cosDiaBase x y +ℕ n) ∸ (3 +ℕ cosBoundN z +ℕ n)))

-- The cosine sum constant of the common base.
--
-- 公共底数的余弦和常数。
cosDiaSumPair : (x y : RealI) → ℚ
cosDiaSumPair x y = cosDiaSumConst (cosDiaBase x y)

-- The cosine sum constant of the common base is non-negative.
--
-- 公共底数的余弦和常数非负。
0≤cosDiaSumPair : (x y : RealI) → 0ℚ ≤ cosDiaSumPair x y
0≤cosDiaSumPair x y = 0≤cosDiaSumConst (cosDiaBase x y)

-- One is at most the diagonal truncation without an extra shift.
--
-- 一不超过不额外平移的对角截断。
1≤cosDiaTB : (B n : ℕ) → 1 ≤ℕ 3 +ℕ B +ℕ n
1≤cosDiaTB B n =
  NP.≤-trans (NP.m≤m+n 1 2)
    (NP.≤-trans (NP.m≤m+n 3 B) (NP.m≤m+n (3 +ℕ B) n))

-- The shared truncation comparison is controlled by the centre gap.
--
-- 公共截断的比较由中心间距控制。
cosDiaMidB : (x y : RealI) (n j : ℕ)
  → ∣ ∣ centre x n ∣ - ∣ centre y n ∣ ∣ < ε j
  → ∣ cosDiaShared (cosDiaBase x y) x n - cosDiaShared (cosDiaBase x y) y n ∣
    ≤ ε j * cosDiaSumPair x y
cosDiaMidB x y n j h =
  ≤-trans
    (cosDiaMidSym q r (0≤∣p∣ (centre x n)) (0≤∣p∣ (centre y n)) B q≤B r≤B T
      (1≤cosDiaTB B n))
    (*-mono-≤-nonNeg {a = ∣ q - r ∣} {a' = ε j} {b = S} {b' = S}
      (0≤∣p∣ (q - r)) (<⇒≤ h) (0≤cosDiaSumConst B) ≤-refl)
  where
  B = cosDiaBase x y
  q = ∣ centre x n ∣
  r = ∣ centre y n ∣
  T = 3 +ℕ B +ℕ n
  S = cosDiaSumConst B
  q≤B = ≤-trans (centre≤cosBoundN x n)
    (embed-mono-≤ (NP.m≤m⊔n (cosBoundN x) (cosBoundN y)))
  r≤B = ≤-trans (centre≤cosBoundN y n)
    (embed-mono-≤ (NP.m≤n⊔m (cosBoundN x) (cosBoundN y)))

-- The combined tail constant.
--
-- 合并的尾常数。
cosDiaTailSum : (x y : RealI) → ℚ
cosDiaTailSum x y = cosDiaTailConst x + cosDiaTailConst y

-- The combined tail constant is non-negative.
--
-- 合并的尾常数非负。
0≤cosDiaTailSum : (x y : RealI) → 0ℚ ≤ cosDiaTailSum x y
0≤cosDiaTailSum x y =
  0≤sum (cosDiaTailConst x) (cosDiaTailConst y)
    (0≤cosDiaTailConst x) (0≤cosDiaTailConst y)

-- The two tail constants and the mixed term reorder.
--
-- 两段尾常数与混合项可重新排序。
cosDiaShuffle : (cx cy ρ e : ℚ) → (cx + cy) * ρ + e ≡ cx * ρ + (e + cy * ρ)
cosDiaShuffle cx cy ρ e = begin
  (cx + cy) * ρ + e
    ≡⟨ cong (λ z → z + e) (*-distribʳ-+ ρ cx cy) ⟩
  (cx * ρ + cy * ρ) + e
    ≡⟨ +-assoc (cx * ρ) (cy * ρ) e ⟩
  cx * ρ + (cy * ρ + e)
    ≡⟨ cong (λ z → cx * ρ + z) (+-comm (cy * ρ) e) ⟩
  cx * ρ + (e + cy * ρ)
  ∎

-- The right side is measured from the shared middle at its own centre.
--
-- 右侧以自身中心的公共中段为基准度量。
cosDiaTailY : (x y : RealI) (n : ℕ)
  → ∣ cosDiaShared (cosDiaBase x y) y n - cosDiaTerm y n ∣
    ≤ cosDiaTailConst y * recipPow2 n
cosDiaTailY x y n =
  ≤-trans
    (≤-reflexive (sym (abs-swap (cosDiaTerm y n) (cosDiaShared (cosDiaBase x y) y n))))
    (cosDiaExtend x y y (NP.m≤n⊔m (cosBoundN x) (cosBoundN y)) n)

-- The mixed term splits into the middle gap and the right tail.
--
-- 混合项拆成中段差与右尾。
cosDiaMidPart : (x y : RealI) (n j : ℕ)
  → ∣ centre x n - centre y n ∣ < ε j
  → ∣ cosDiaShared (cosDiaBase x y) x n - cosDiaTerm y n ∣
    ≤ ε j * cosDiaSumPair x y + cosDiaTailConst y * recipPow2 n
cosDiaMidPart x y n j h =
  ≤-trans
    (tri-diff (cosDiaShared (cosDiaBase x y) x n)
      (cosDiaShared (cosDiaBase x y) y n) (cosDiaTerm y n))
    (+-mono-≤
      (cosDiaMidB x y n j (≤-<-trans (abs-lip (centre x n) (centre y n)) h))
      (cosDiaTailY x y n))

-- The diagonal gap splits into the two halves around the shared middle.
--
-- 对角差拆成围绕公共中段的两半。
cosDiaCongGapA : (x y : RealI) (n : ℕ)
  → ∣ cosDiaTerm x n - cosDiaTerm y n ∣
    ≤ ∣ cosDiaTerm x n - cosDiaShared (cosDiaBase x y) x n ∣
      + ∣ cosDiaShared (cosDiaBase x y) x n - cosDiaTerm y n ∣
cosDiaCongGapA x y n =
  tri-diff (cosDiaTerm x n) (cosDiaShared (cosDiaBase x y) x n) (cosDiaTerm y n)

-- The split gap is bounded by the two tail constants and the middle gap.
--
-- 拆分后的差由两段尾常数与中段差界住。
cosDiaCongGapB : (x y : RealI) (n j : ℕ)
  → ∣ centre x n - centre y n ∣ < ε j
  → ∣ cosDiaTerm x n - cosDiaShared (cosDiaBase x y) x n ∣
      + ∣ cosDiaShared (cosDiaBase x y) x n - cosDiaTerm y n ∣
    ≤ cosDiaTailSum x y * recipPow2 n + ε j * cosDiaSumPair x y
cosDiaCongGapB x y n j h =
  ≤-trans
    (+-mono-≤
      (cosDiaExtend x y x (NP.m≤m⊔n (cosBoundN x) (cosBoundN y)) n)
      (cosDiaMidPart x y n j h))
    (≤-reflexive (sym (cosDiaShuffle (cosDiaTailConst x) (cosDiaTailConst y)
      (recipPow2 n) (ε j * cosDiaSumPair x y))))

-- The diagonal gap is bounded by the combined tail and the middle gap.
--
-- 对角差由合并尾界与中段差界住。
cosDiaCongGap : (x y : RealI) (n j : ℕ)
  → ∣ centre x n - centre y n ∣ < ε j
  → ∣ cosDiaTerm x n - cosDiaTerm y n ∣
    ≤ cosDiaTailSum x y * recipPow2 n + ε j * cosDiaSumPair x y
cosDiaCongGap x y n j h =
  ≤-trans (cosDiaCongGapA x y n) (cosDiaCongGapB x y n j h)

-- The precision modulus of the combined tail bound.
--
-- 合并尾界的精度模数。
cosDiaCongRhoΣ : (x y : RealI) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n → cosDiaTailSum x y * recipPow2 n < ε k)
cosDiaCongRhoΣ x y k = recipPow2-bound (cosDiaTailSum x y) (0≤cosDiaTailSum x y) k

-- The modulus itself.
--
-- 模数本体。
cosDiaCongRhoN : (x y : RealI) (k : ℕ) → ℕ
cosDiaCongRhoN x y k = proj₁ (cosDiaCongRhoΣ x y k)

-- From the modulus on, the combined tail bound falls below the precision.
--
-- 自模数起，合并尾界落在精度之下。
cosDiaCongRho : (x y : RealI) (n k : ℕ) → cosDiaCongRhoN x y k ≤ℕ n
  → cosDiaTailSum x y * recipPow2 n < ε k
cosDiaCongRho x y n k = proj₂ (cosDiaCongRhoΣ x y k) n

-- The level at which the two representatives are compared, chosen so
-- that the scaled sum bound falls below half the precision.
--
-- 代表比较所取层，使缩放和界落在一半精度之下。
abstract
  cosDiaCongShrink : (x y : RealI) (k : ℕ)
    → Σ ℕ (λ j → ε j * cosDiaSumPair x y < ε (suc (2 *ℕ k)))
  cosDiaCongShrink x y k =
    rat-shrink (cosDiaSumPair x y) (0≤cosDiaSumPair x y)
      (ε (suc (2 *ℕ k))) (0<ε (suc (2 *ℕ k)))

-- The comparison level.
--
-- 比较层数。
cosDiaCongJ : (x y : RealI) (k : ℕ) → ℕ
cosDiaCongJ x y k = proj₁ (cosDiaCongShrink x y k)

-- The middle gap falls below one half of the precision at that level.
--
-- 中段差在该层落在一半精度之下。
cosDiaCongEps : (x y : RealI) (k : ℕ)
  → ε (cosDiaCongJ x y k) * cosDiaSumPair x y < ε (suc (2 *ℕ k))
cosDiaCongEps x y k = proj₂ (cosDiaCongShrink x y k)

-- The reversed difference is bounded by the absolute gap.
--
-- 反序差由绝对值差界住。
diff-neg≤abs : (p q : ℚ) → q + (- p) ≤ ∣ p - q ∣
diff-neg≤abs p q =
  ≤-trans (≤-reflexive (sym (negsub p q))) (-r≤|r| (p - q))

-- An absolute gap under the precision makes the two rationals symmetrically
-- close.
--
-- 绝对值差落在精度之下即得两点对称接近。
s≈-from-abs : (p q : ℚ) (k : ℕ) → ∣ p - q ∣ < ε k → _s≈_ p q k
s≈-from-abs p q k h = ≤-<-trans (r≤|r| (p - q)) h , ≤-<-trans (diff-neg≤abs p q) h

-- The gap sits strictly under the doubled half precision.
--
-- 该差严格落在双份半精度之下。
cosDiaCongHalf : (x y : RealI) (n k : ℕ)
  → ∣ centre x n - centre y n ∣ < ε (cosDiaCongJ x y k)
  → cosDiaCongRhoN x y (suc (2 *ℕ k)) ≤ℕ n
  → ∣ cosDiaTerm x n - cosDiaTerm y n ∣
    < ε (suc (2 *ℕ k)) + ε (suc (2 *ℕ k))
cosDiaCongHalf x y n k h N≤n =
  ≤-<-trans
    (cosDiaCongGap x y n (cosDiaCongJ x y k) h)
    (+-mono-< (cosDiaCongRho x y n (suc (2 *ℕ k)) N≤n) (cosDiaCongEps x y k))

-- The diagonal gap falls below the requested precision at the chosen level.
--
-- 对角差在所选层落在所需精度之下。
cosDiaCongBound : (x y : RealI) (n k : ℕ)
  → ∣ centre x n - centre y n ∣ < ε (cosDiaCongJ x y k)
  → cosDiaCongRhoN x y (suc (2 *ℕ k)) ≤ℕ n
  → ∣ cosDiaTerm x n - cosDiaTerm y n ∣ < ε k
cosDiaCongBound x y n k h N≤n =
  <-≤-trans (cosDiaCongHalf x y n k h N≤n) (≤-reflexive (ε-half k))

-- The diagonal cosine sequences respect the real equality.
--
-- 对角余弦序列尊重实数相等。
cosDiaSeq-cong : (x y : RealI) → x ≈ℝ y → cosDiaSeq x ≈ cosDiaSeq y
cosDiaSeq-cong x y x≈y k =
  N , λ n N≤n →
    s≈-from-abs (cosDiaTerm x n) (cosDiaTerm y n) k
      (cosDiaCongBound x y n k
        (proj₂ (x≈y j) n (NP.≤-trans (NP.m≤n⊔m Nb Na) N≤n))
        (NP.≤-trans (NP.m≤m⊔n Nb Na) N≤n))
  where
  j = cosDiaCongJ x y k
  Nb = cosDiaCongRhoN x y (suc (2 *ℕ k))
  Na = proj₁ (x≈y j)
  N = Nb ⊔ Na

-- The diagonal cosine respects the real equality.
--
-- 对角余弦尊重实数相等。
cosDia-cong : (x y : RealI) → x ≈ℝ y → cosDia x ≈ℝ cosDia y
cosDia-cong x y x≈y = cauchy→realI-cong (cosDiaSeq-cong x y x≈y)

------------------------------------------------------------------------
-- The diagonal cosine as a setoid endomorphism
--
-- 对角余弦作为 setoid 自同态

-- The diagonal cosine, packaged with its compatibility proof as a
-- standard setoid homomorphism. The bare function is not a morphism of
-- the real setoid.
--
-- 对角余弦连同其相容性证明打包为标准 setoid 同态。
-- 裸函数不是实数 setoid 的态射。
cosOp : SetoidHomomorphism RealSetoid RealSetoid
cosOp = record
  { ⟦_⟧ = cosDia
  ; isRelHomomorphism = record { cong = λ {x} {y} → cosDia-cong x y }
  }
