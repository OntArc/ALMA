------------------------------------------------------------------------
-- Point values of the diagonal cosine modulus
--
-- 对角余弦模数的点值
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosDiagPoint where

open import Data.Nat using (_∸_; _⊔_; suc; s≤s; z≤n; ℕ)
  renaming (_*_ to _*ℕ_; _+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Rational using (0ℚ; 1ℚ; _-_; _<_; _≤_; ℚ; ∣_∣)
open import Data.Rational.Properties using
  (+-mono-<; 0≤p⇒∣p∣≡p; <-respˡ-≡; <-≤-trans; ≤-<-trans; ≤-reflexive; ≤-trans)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; refl; sym; trans)
open import Relation.Nullary using (¬_)

open import Real using (2ℚ; embed; embed-mono-<; ε; ε-half; 0≤embed)
open import Real.CauchyToInterval using (K; K-dom; M; point; μ≤M)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.ContinuityRecipBasic using (≤-from-embed-<)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Kit using (abs-swap; tri-diff)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.Trig.ConvTail using (altSeq-M-lower; cosq-idx)
open import Real.Interval.Trig.CosDiag using
  (0≤cosDiaConst; 2≤cosDiaConst; cosDia; cosDiaConst; cosDiaMod; cosDiaSeq)
open import Real.Interval.Trig.CosDiagCong using (cosAbs-point; cosDiaPointCentre)
open import Real.Interval.Trig.CosDiagTail using (cosDiaTerm)
open import Real.Interval.Trig.CosRead using (cosAbs-partial-lt)
open import Real.Interval.Trig.CosSeqCore using (cosMod)
open import Real.Interval.Trig.CosTotal using
  (cosBoundN; cosRep; cosRep-point≈cosqW)
open import Real.Interval.Trig.Limit using (centre-altLimit)
open import Real.Interval.Trig.Order using
  (cosPairW; cosW-mod; cosq; cosq-nonzero; cosq-pos; cosqW)
open import Real.Interval.Trig.Series using (altSeq; cosPair)
open import Real.Interval.Trig.Term using (cosAbs)
open import Real.IntervalEquiv using (bound-w; centre)

------------------------------------------------------------------------
-- Bounds on the two moduli
--
-- 两个模数的界

-- The common constant stays below the bound of its base factor
--
-- 公共常数不超过其底因子的界。
2≤embedConstBase : (x : RealI)
  → 2ℚ ≤ embed (proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x)))
2≤embedConstBase x =
  ≤-trans (2≤cosDiaConst x)
    (proj₂ (bound-w (cosDiaConst x) (0≤cosDiaConst x)))

-- The base factor of the diagonal modulus is at least two
--
-- 对角模数的底因子至少为二。
2≤cosDiaConstBase : (x : RealI)
  → 2 ≤ℕ proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x))
2≤cosDiaConstBase x =
  ≤-from-embed-< 2 (proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x)))
    (≤-<-trans (2≤embedConstBase x)
      (embed-mono-< (NP.n<1+n (proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x))))))

-- The shifted modulus is exactly its closed form
--
-- 平移模数恰为其闭式。
cosW-mod≡ : (k : ℕ) → cosW-mod k ≡ suc (2 *ℕ suc k)
cosW-mod≡ k = refl

-- The shifted modulus is dominated by the diagonal modulus.
--
-- 平移模数被对角模数压住。
cosW-mod≤cosDiaMod : (x : RealI) (k : ℕ) → cosW-mod k ≤ℕ cosDiaMod x k
cosW-mod≤cosDiaMod x k =
  NP.≤-trans (NP.≤-reflexive (cosW-mod≡ k))
    (s≤s (NP.*-mono-≤
      {2} {proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x))}
      {suc k} {suc k} (2≤cosDiaConstBase x) (NP.≤-refl)))

-- The diagonal modulus at a level is at least the level itself.
--
-- 对角模数在每层都不小于层号。
cosDiaMod-suc : (x : RealI) (k : ℕ) → suc k ≤ℕ cosDiaMod x k
cosDiaMod-suc x k =
  s≤s (NP.≤-trans (NP.≤-reflexive (sym (NP.*-identityˡ k)))
    (NP.*-mono-≤
      {1} {proj₁ (bound-w (cosDiaConst x) (0≤cosDiaConst x))}
      {k} {suc k}
      (NP.≤-trans (s≤s z≤n) (2≤cosDiaConstBase x))
      (NP.<⇒≤ (NP.n<1+n k))))

------------------------------------------------------------------------
-- Reading the two centres at a point
--
-- 在点上读取两个中心

-- The diagonal term at an embedded point is the frozen cosine prefix.
--
-- 嵌入点上的对角项就是冻结的余弦前缀。
cosDiaTerm-point : (r : ℚ) (0≤r : 0ℚ ≤ r) (n : ℕ)
  → cosDiaTerm (point r) n
    ≡ altSum (cosAbs r) ((3 +ℕ cosBoundN (point r)) +ℕ n)
cosDiaTerm-point r 0≤r n =
  altSum-cong (cosAbs ∣ centre (point r) n ∣) (cosAbs r)
    (cosAbs-point r 0≤r n) ((3 +ℕ cosBoundN (point r)) +ℕ n)

-- The centre of the point cosine is its sampled index.
--
-- 点余弦的中心就是其采样下标。
centre-cosq : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
  → centre (cosq r 0≤r r≤1) n ≡ altSum (cosAbs r) (cosq-idx r 0≤r r≤1 n)
centre-cosq r 0≤r r≤1 n =
  centre-altLimit (cosAbs r) (λ k → suc (suc k)) (cosPair r 0≤r r≤1) n

------------------------------------------------------------------------
-- Alignment of the two centres
--
-- 两个中心的对齐

-- The diagonal sampling index is at least the successor of the level.
--
-- 对角采样下标不小于层号的后继。
M-dia-lb : (r : ℚ) (n : ℕ) → suc n ≤ℕ M (cosDiaSeq (point r)) n
M-dia-lb r n =
  NP.≤-trans (s≤s (K-dom n))
    (NP.≤-trans (cosDiaMod-suc (point r) (K n)) (μ≤M (cosDiaSeq (point r)) n))

-- The cosine sampling index is at least the successor of the level.
--
-- 余弦采样下标不小于层号的后继。
cosq-idx-suc : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
  → suc n ≤ℕ cosq-idx r 0≤r r≤1 n
cosq-idx-suc r 0≤r r≤1 n =
  altSeq-M-lower (cosAbs r) (λ k → suc (suc k)) (cosPair r 0≤r r≤1)
    (λ k → NP.<⇒≤ (NP.n<1+n (suc k))) n

-- The shifted base lies below the diagonal index.
--
-- 平移后的基点位于对角下标之下。
X-lb : (B Mx n' : ℕ) → n' ≤ℕ B +ℕ Mx → 3 +ℕ n' ≤ℕ (3 +ℕ B) +ℕ Mx
X-lb B Mx n' n'≤BM =
  NP.≤-trans
    (NP.+-mono-≤ {3} {3} {n'} {B +ℕ Mx} (NP.≤-refl) n'≤BM)
    (NP.≤-reflexive (NP.+-assoc 3 B Mx))

-- Difference of the frozen cosine prefixes at a point is small.
--
-- 点处冻结余弦前缀之差很小。
cosDiaPointTail : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k n : ℕ)
  → suc (suc (cosMod (suc (2 *ℕ k)))) ≤ℕ n
  → ∣ altSum (cosAbs ∣ r ∣) ((3 +ℕ cosBoundN (point r)) +ℕ M (cosDiaSeq (point r)) n)
      - altSum (cosAbs ∣ r ∣) (cosq-idx r 0≤r r≤1 n) ∣ < ε k
cosDiaPointTail r 0≤r r≤1 k n h =
  let k' = suc (2 *ℕ k)
      n' = cosMod k'
      X = (3 +ℕ cosBoundN (point r)) +ℕ M (cosDiaSeq (point r)) n
      Y = cosq-idx r 0≤r r≤1 n
      Z = 3 +ℕ n'
      a = cosAbs ∣ r ∣
      n'≤n = NP.≤-trans (NP.m≤n⇒m≤1+n {n'} {suc n'}
          (NP.m≤n⇒m≤1+n {n'} {n'} (NP.≤-refl {n'}))) h
      n≤M = NP.≤-trans (NP.m≤n⇒m≤1+n (NP.≤-refl {n})) (M-dia-lb r n)
      n'≤Mn = NP.≤-trans n'≤n n≤M
      n'≤BM = NP.≤-trans (NP.≤-reflexive (sym (NP.+-identityˡ n')))
                (NP.+-mono-≤ {0} {cosBoundN (point r)} {n'} {M (cosDiaSeq (point r)) n}
                  z≤n n'≤Mn)
      Z≤X = X-lb (cosBoundN (point r)) (M (cosDiaSeq (point r)) n) n' n'≤BM
      Z≤Y = NP.≤-trans (s≤s h) (cosq-idx-suc r 0≤r r≤1 n)
      hX = cosAbs-partial-lt r 0≤r r≤1 k' n' (X ∸ Z) (NP.≤-refl {cosMod k'})
      hY0 = cosAbs-partial-lt r 0≤r r≤1 k' n' (Y ∸ Z) (NP.≤-refl {cosMod k'})
      hX' = <-respˡ-≡
              (cong (λ z → ∣ z - altSum a Z ∣)
                (cong (altSum a) (NP.m+[n∸m]≡n {Z} {X} Z≤X))) hX
      hY = <-respˡ-≡
             (cong (λ z → ∣ z - altSum a Z ∣)
               (cong (altSum a) (NP.m+[n∸m]≡n {Z} {Y} Z≤Y))) hY0
      hY' = ≤-<-trans
              (≤-reflexive (abs-swap (altSum a Z) (altSum a Y))) hY
      tri = tri-diff (altSum a X) (altSum a Z) (altSum a Y)
      sum< = +-mono-< hX' hY'
      fin = ≤-<-trans tri sum<
  in <-≤-trans fin (≤-reflexive (ε-half k))

------------------------------------------------------------------------
-- The point value of the diagonal cosine
--
-- 对角余弦的点值

-- Cosine coefficients agree with their absolute value at a point.
--
-- 点处余弦系数与其绝对值一致。
cosAbs-abs : (r : ℚ) (0≤r : 0ℚ ≤ r) (j : ℕ) → cosAbs r j ≡ cosAbs ∣ r ∣ j
cosAbs-abs r 0≤r j = cong (λ z → cosAbs z j) (sym (0≤p⇒∣p∣≡p {r} 0≤r))

-- The frozen cosine prefixes agree as well.
--
-- 冻结余弦前缀也一致。
altSum-abs : (r : ℚ) (0≤r : 0ℚ ≤ r) (n : ℕ)
  → altSum (cosAbs r) n ≡ altSum (cosAbs ∣ r ∣) n
altSum-abs r 0≤r n = altSum-cong (cosAbs r) (cosAbs ∣ r ∣) (cosAbs-abs r 0≤r) n

-- The diagonal cosine at an embedded point equals the point cosine.
--
-- 嵌入点上的对角余弦等于点余弦。
cosDiaPoint≈cosq : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → cosDia (point r) ≈ℝ cosq r 0≤r r≤1
cosDiaPoint≈cosq r 0≤r r≤1 k =
  suc (suc (cosMod (suc (2 *ℕ k)))) ,
  (λ n N≤n →
    let X = (3 +ℕ cosBoundN (point r)) +ℕ M (cosDiaSeq (point r)) n
        Y = cosq-idx r 0≤r r≤1 n
        same-left = altSum-abs r 0≤r X
        same-right = altSum-abs r 0≤r Y
    in
    <-respˡ-≡
      (cong (λ z → ∣ z ∣)
        (trans (sym (cong₂ _-_ same-left same-right))
               (sym (cong₂ _-_ (cosDiaPointCentre r 0≤r n)
                               (centre-cosq r 0≤r r≤1 n)))))
      (cosDiaPointTail r 0≤r r≤1 k n N≤n))

------------------------------------------------------------------------
-- Sign of the diagonal cosine at a point
--
-- 对角余弦在点上的符号

-- The diagonal cosine does not vanish at an embedded point.
--
-- 对角余弦在嵌入点上不为零。
cosDiaPoint-nonzero : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → ¬ (cosDia (point q) ≈ℝ 0ℝ)
cosDiaPoint-nonzero q 0≤q q≤1 c≈0 =
  cosq-nonzero q 0≤q q≤1
    (≈ℝ-trans (≈ℝ-sym (cosDiaPoint≈cosq q 0≤q q≤1)) c≈0)

-- The diagonal cosine is positive at an embedded point.
--
-- 对角余弦在嵌入点上为正。
cosDiaPoint-pos : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  → 0ℝ <ℝ cosDia (point q)
cosDiaPoint-pos q 0≤q q≤1 =
  ≈-<-respʳ (≈ℝ-sym (cosDiaPoint≈cosq q 0≤q q≤1)) (cosq-pos q 0≤q q≤1)

------------------------------------------------------------------------
-- The wide cosine sampling index
--
-- 宽域余弦采样下标

-- Twice a successor dominates the natural number.
--
-- 后继的两倍压住自然数。
k≤2suc : (k : ℕ) → k ≤ℕ 2 *ℕ suc k
k≤2suc k =
  NP.≤-trans (NP.≤-reflexive (sym (NP.*-identityˡ k)))
    (NP.*-mono-≤ {1} {2} {k} {suc k} (s≤s z≤n) (NP.m≤n⇒m≤1+n {k} (NP.≤-refl)))

-- The wide modulus dominates the natural number.
--
-- 宽域模数压住自然数。
k≤cosW-mod : (k : ℕ) → k ≤ℕ cosW-mod k
k≤cosW-mod k =
  NP.≤-trans (k≤2suc k)
    (NP.≤-trans (NP.m≤n⇒m≤1+n {2 *ℕ suc k} (NP.≤-refl))
      (NP.≤-reflexive (sym (cosW-mod≡ k))))

-- The sampling index of the wide cosine limit at a given depth.
--
-- 给定深度上宽域余弦极限的采样下标。
cosqW-idx : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ) → ℕ
cosqW-idx q 0≤q q≤2 n =
  M (altSeq (cosAbs q) (λ k → suc (cosW-mod k)) (cosPairW q 0≤q q≤2)) n

-- The sampling index reaches past the successor of the depth.
--
-- 采样下标越过深度的后继。
cosqW-idx-suc : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  → suc n ≤ℕ cosqW-idx q 0≤q q≤2 n
cosqW-idx-suc q 0≤q q≤2 n =
  altSeq-M-lower (cosAbs q) (λ k → suc (cosW-mod k)) (cosPairW q 0≤q q≤2)
    (λ k → s≤s (k≤cosW-mod k)) n

------------------------------------------------------------------------
-- The sampling index is independent of the argument
--
-- 采样下标与自变量无关

-- The depth-only sampling index of the wide cosine.
--
-- 宽域余弦只依赖深度的采样下标。
cosqWIdx : ℕ → ℕ
cosqWIdx n = cosqW-idx 0ℚ (≤-reflexive refl) (0≤embed 2) n

-- The sampling index at an admissible argument is the depth index.
--
-- 任何合法自变量处的采样下标都等于深度下标。
cosqW-idx-depth : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  → cosqW-idx q 0≤q q≤2 n ≡ cosqWIdx n
cosqW-idx-depth q 0≤q q≤2 0 = refl
cosqW-idx-depth q 0≤q q≤2 (suc n) =
  cong₂ _⊔_ (cosqW-idx-depth q 0≤q q≤2 n) refl

------------------------------------------------------------------------
-- Alignment of the wide centre
--
-- 宽域中心的对齐

-- The wide cosine centre is the shifted prefix at the sampling index.
--
-- 宽域余弦中心是该采样下标处的平移前缀。
centre-cosqW : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  → centre (cosqW q 0≤q q≤2) n ≡ altSum (cosAbs q) (cosqW-idx q 0≤q q≤2 n)
centre-cosqW q 0≤q q≤2 n =
  centre-altLimit (cosAbs q) (λ k → suc (cosW-mod k)) (cosPairW q 0≤q q≤2) n

------------------------------------------------------------------------
-- Wide tail estimate for the diagonal cosine at a point
--
-- 点处对角余弦的宽域尾部估计

-- Difference of the frozen cosine prefixes at a wide point is small.
--
-- 宽域点处冻结余弦前缀之差很小。
cosDiaPointTail-wide : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ) (k n : ℕ)
  → suc (suc (cosW-mod k)) ≤ℕ n
  → ∣ altSum (cosAbs ∣ r ∣) ((3 +ℕ cosBoundN (point r)) +ℕ M (cosDiaSeq (point r)) n)
      - altSum (cosAbs ∣ r ∣) (cosqW-idx r 0≤r r≤2 n) ∣ < ε k
cosDiaPointTail-wide r 0≤r r≤2 k n h =
  let N = cosW-mod k
      X = (3 +ℕ cosBoundN (point r)) +ℕ M (cosDiaSeq (point r)) n
      Y = cosqW-idx r 0≤r r≤2 n
      N≤n = NP.≤-trans (NP.m≤n⇒m≤1+n {suc N} (NP.≤-refl)) h
      sN≤M = NP.≤-trans (NP.m≤n⇒m≤1+n {suc N} NP.≤-refl)
               (NP.≤-trans h
                 (NP.≤-trans (NP.m≤n⇒m≤1+n {n} NP.≤-refl) (M-dia-lb r n)))
      sN≤BM = NP.≤-trans (NP.≤-reflexive (sym (NP.+-identityˡ (suc N))))
                (NP.+-mono-≤ {0} {cosBoundN (point r)} {suc N} {M (cosDiaSeq (point r)) n}
                  z≤n sN≤M)
      sN≤X = NP.≤-trans (NP.m≤n+m (suc N) 3)
               (X-lb (cosBoundN (point r)) (M (cosDiaSeq (point r)) n) (suc N) sN≤BM)
      N≤X = sN≤X
      N≤Y = NP.≤-trans N≤n
               (NP.≤-trans (NP.m≤n⇒m≤1+n {n} NP.≤-refl)
                 (cosqW-idx-suc r 0≤r r≤2 n))
      sameX = altSum-cong (cosAbs r) (cosAbs ∣ r ∣) (λ j → cosAbs-abs r 0≤r j) X
      sameY = altSum-cong (cosAbs r) (cosAbs ∣ r ∣) (λ j → cosAbs-abs r 0≤r j) Y
      pre = cosPairW r 0≤r r≤2 k X Y N≤X N≤Y
  in <-respˡ-≡
       (cong₂ (λ z w → ∣ z - w ∣) sameX sameY)
       pre

------------------------------------------------------------------------
-- The wide point bridge
--
-- 宽域点值桥

-- The diagonal cosine agrees with the wide cosine at an embedded point
--
-- 对角余弦在嵌入点上与宽域余弦一致。
cosDiaPoint≈cosqW : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ)
  → cosDia (point r) ≈ℝ cosqW r 0≤r r≤2
cosDiaPoint≈cosqW r 0≤r r≤2 k =
  suc (suc (cosW-mod k)) ,
  (λ n N≤n →
    let X = (3 +ℕ cosBoundN (point r)) +ℕ M (cosDiaSeq (point r)) n
        Y = cosqW-idx r 0≤r r≤2 n
        same-left = altSum-abs r 0≤r X
        same-right = altSum-abs r 0≤r Y
    in
    <-respˡ-≡
      (cong (λ z → ∣ z ∣)
        (trans (sym (cong₂ _-_ same-left same-right))
               (sym (cong₂ _-_ (cosDiaPointCentre r 0≤r n)
                               (centre-cosqW r 0≤r r≤2 n)))))
      (cosDiaPointTail-wide r 0≤r r≤2 k n N≤n))

------------------------------------------------------------------------
-- Agreement with the representative cosine at embedded points
--
-- 嵌入点上与代表元余弦的一致

-- The congruent diagonal cosine and the representative cosine agree at an
-- embedded rational below two. This is the transfer bridge for the point
-- theorems of the representative cosine, which stays as the witness of
-- CosRepGap.cosRep-rep-dependent.
--
-- 同余的对角余弦与代表元余弦在二以下的嵌入有理点上一致。这是代表元余弦
-- 各点值定理的搬运桥；后者保留为 CosRepGap.cosRep-rep-dependent 的见证。
cosDia-point≈cosRep : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  → cosDia (point q) ≈ℝ cosRep (point q)
cosDia-point≈cosRep q 0≤q q≤2 =
  ≈ℝ-trans (cosDiaPoint≈cosqW q 0≤q q≤2)
            (≈ℝ-sym (cosRep-point≈cosqW q 0≤q q≤2))
