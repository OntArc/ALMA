------------------------------------------------------------------------
-- Cosine addition on the whole width-two window
--
-- 整个宽度二窗口上的余弦加法
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosWideAddWide where

open import Data.Nat using (suc; zero; ℕ) renaming (_*_ to _*ℕ_; _≤_ to _≤ℕ_)
open import Data.Nat.Properties as NP using (n≤1+n)
  renaming (≤-trans to ≤ℕ-trans)
open import Data.Product using (_,_; map; proj₁; proj₂; Σ)
open import Data.Rational using (-_; 0ℚ; 1ℚ; _*_; _+_; _-_; _<_; _≤_; ℚ)
open import Data.Rational.Base using (∣_∣)
open import Data.Rational.Properties using
  (+-comm; +-mono-≤; <-respʳ-≡; <-respˡ-≡; neg-antimono-<; ∣-p∣≡∣p∣
  ; ≤-refl; ≤-reflexive; ≤-total; ≤-trans)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as PE
open ≡-Reasoning

open import Base.RationalRing using
  (neg-involutive; sub-cancel-common; sub-sum-swap)
open import Real using (2ℚ; 2ℚ≡1+1; ε)
open import Real.Archimedean using (ε-archimedean)
open import Real.CauchyToInterval using (centre-point; point)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using (+ℝ-comm; +ℝ-identityˡ; x-ℝx)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.CloseEquiv using (abs-lt-right)
open import Real.Interval.Continuity using (embedℚ-mono)
open import Real.Interval.Embed using (embedℚ-neg)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Kit using (recipPow2-bound; ≈ℝ-of-eq)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-comm)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.Node using (centre-add; centre-sub)
open import Real.Interval.Order using (<-trans; _<ℝ_)
open import Real.Interval.OrderLaws using (≈-<-resp)
open import Real.Interval.Reasoning.Equiv using (_∎ℝ; _≈ℝ⟨_⟩_; beginℝ_)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.SubLaws using (sub-distrib-sum; sub-zero-eq)
open import Real.Interval.Tendsto using
  (Tendsto; Tendsto-seq; Tendsto-≈; sub-cong)
open import Real.Interval.TendstoLaws using
  (Tendsto-mul; Tendsto-sub; Tendsto-unique)
open import Real.Interval.TendstoReg using (Tendsto-of-RegTendsto)
open import Real.Interval.Trig.AltLimitMul using (point-approx-reg)
open import Real.Interval.Trig.ConvTail using (convS-neg-row; sin-prod-diag)
open import Real.Interval.Trig.CosAdd using (cos-up-below)
open import Real.Interval.Trig.CosAddPoint using (cosqW-add-comm)
open import Real.Interval.Trig.CosProdLimit
open import Real.Interval.Trig.Order using (cosPairW; cosW-mod; cosqW)
open import Real.Interval.Trig.Series using (altSeq)
open import Real.Interval.Trig.SinStepBound using (convS)
open import Real.Interval.Trig.SinUpWide using (sin-up-below-wide)
open import Real.Interval.Trig.SinWide using
  (sinOdd; sinOdd≡sinAbs; sinPairW; sinqW)
open import Real.Interval.Trig.SumSquare using (convRow; up-term)
open import Real.Interval.Trig.TanWide using (cosqW-irr; sinqW-irr)
open import Real.Interval.Trig.Term using (cosAbs; sinAbs)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.IntervalEquiv using (centre)
open import Real.PointMul using (point-mul; point≈dyadic)

-- Advancing the index by one preserves the limit.
--
-- 指标推进一步保持极限不变。
Tendsto-suc : {f : ℕ → RealI} {L : RealI}
            → Tendsto f L → Tendsto (λ n → f (suc n)) L
Tendsto-suc {f} {L} tf e 0<e =
  map (λ N → N)
    (λ h n n≥N → h (suc n) (≤ℕ-trans n≥N (n≤1+n n)))
    (tf e 0<e)

-- A fixed shift preserves the limit.
-- Iterated successor.
--
-- 固定平移保持极限不变。
-- 迭代后继。
suc^ : ℕ → ℕ → ℕ
suc^ zero n = n
suc^ (suc k) n = suc (suc^ k n)

-- A fixed shift preserves the limit.
--
-- 固定平移保持极限不变。
Tendsto-shift : (k : ℕ) {f : ℕ → RealI} {L : RealI}
              → Tendsto f L → Tendsto (λ n → f (suc^ k n)) L
Tendsto-shift zero tf = tf
Tendsto-shift (suc k) tf = Tendsto-shift k (Tendsto-suc tf)

------------------------------------------------------------------------
-- The shifted product gap
--
-- 移位乘积间隙

-- The product of the cosine sums minus the cosine of the sum minus the
-- sine product, all read at shifted lengths.
--
-- 余弦和之积减去和余弦再减去正弦积，均读在移位长度上。
addGap : (q r : ℚ) (n : ℕ) → ℚ
addGap q r n =
  altSum (cosAbs q) (suc (suc n)) * altSum (cosAbs r) (suc (suc n))
    - altSum (cosAbs (q + r)) (suc (suc n))
    - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)

-- Subtraction of a negated argument is addition of that argument.
--
-- 减去相反数等于加上该数。
sub-neg-eq : (x y : ℚ) → x - (- y) ≡ x + y
sub-neg-eq x y = cong (λ z → x + z) (neg-involutive y)

-- The sine product at the shifted length is the sine upper triangle plus
-- the sine row.
--
-- 移位长度上的正弦积等于正弦上三角加正弦行。
sinProdRow : (q r : ℚ) (n : ℕ)
           → altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)
             ≡ up-term (sinAbs q) (sinAbs r) n
               + altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
sinProdRow q r n =
  begin
    altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)
      ≡⟨ sin-prod-diag q r n ⟩
    up-term (sinAbs q) (sinAbs r) n
      - altSum (convS q r) (suc (suc n))
      ≡⟨ cong (λ z → up-term (sinAbs q) (sinAbs r) n - z)
             (convS-neg-row q r n) ⟩
    up-term (sinAbs q) (sinAbs r) n
      - (- (altSum (convRow (sinAbs q) (sinAbs r)) (suc n)))
      ≡⟨ sub-neg-eq (up-term (sinAbs q) (sinAbs r) n)
             (altSum (convRow (sinAbs q) (sinAbs r)) (suc n)) ⟩
    up-term (sinAbs q) (sinAbs r) n
      + altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
    ∎

-- The shifted product gap is exactly the difference of the two upper
-- triangles.
--
-- 移位乘积间隙恰为两个上三角之差。
addGap-eq : (q r : ℚ) (n : ℕ)
          → addGap q r n
            ≡ up-term (cosAbs q) (cosAbs r) (suc n)
              - up-term (sinAbs q) (sinAbs r) n
addGap-eq q r n =
  begin
    addGap q r n
      ≡⟨ cong (λ z → z - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n))
             (cosProd-even-split q r n) ⟩
    (up-term (cosAbs q) (cosAbs r) (suc n)
      + altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
      - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n)
      ≡⟨ cong (λ z → (up-term (cosAbs q) (cosAbs r) (suc n)
                       + altSum (convRow (sinAbs q) (sinAbs r)) (suc n)) - z)
             (sinProdRow q r n) ⟩
    (up-term (cosAbs q) (cosAbs r) (suc n)
      + altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
      - (up-term (sinAbs q) (sinAbs r) n
          + altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
      ≡⟨ cong₂ _-_
           (+-comm (up-term (cosAbs q) (cosAbs r) (suc n))
             (altSum (convRow (sinAbs q) (sinAbs r)) (suc n)))
           (+-comm (up-term (sinAbs q) (sinAbs r) n)
             (altSum (convRow (sinAbs q) (sinAbs r)) (suc n))) ⟩
    (altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
      + up-term (cosAbs q) (cosAbs r) (suc n))
      - (altSum (convRow (sinAbs q) (sinAbs r)) (suc n)
          + up-term (sinAbs q) (sinAbs r) n)
      ≡⟨ sub-cancel-common
           (altSum (convRow (sinAbs q) (sinAbs r)) (suc n))
           (up-term (cosAbs q) (cosAbs r) (suc n))
           (up-term (sinAbs q) (sinAbs r) n) ⟩
    up-term (cosAbs q) (cosAbs r) (suc n)
      - up-term (sinAbs q) (sinAbs r) n
    ∎

------------------------------------------------------------------------
-- Addition and subtraction of points
--
-- 点的加法与减法

-- The point of a sum is the sum of the points.
--
-- 和的有理点等于两个有理点之和。
point-add : (p q : ℚ) → point p +ℝ point q ≈ℝ point (p + q)
point-add p q =
  ≈ℝ-of-eq (point p +ℝ point q) (point (p + q)) λ n →
    begin
      centre (point p +ℝ point q) n
        ≡⟨ centre-add (point p) (point q) n ⟩
      centre (point p) n + centre (point q) n
        ≡⟨ cong₂ _+_ (centre-point p n) (centre-point q n) ⟩
      p + q
        ≡⟨ sym (centre-point (p + q) n) ⟩
      centre (point (p + q)) n
      ∎

-- The point of a difference is the difference of the points.
--
-- 差的有理点等于两个有理点之差。
point-sub : (p q : ℚ) → point p -ℝ point q ≈ℝ point (p - q)
point-sub p q =
  ≈ℝ-of-eq (point p -ℝ point q) (point (p - q)) λ n →
    begin
      centre (point p -ℝ point q) n
        ≡⟨ centre-sub (point p) (point q) n ⟩
      centre (point p) n - centre (point q) n
        ≡⟨ cong₂ _-_ (centre-point p n) (centre-point q n) ⟩
      p - q
        ≡⟨ sym (centre-point (p - q) n) ⟩
      centre (point (p - q)) n
      ∎

-- A rational sequence bounded by each precision has its points
-- converging to zero.
--
-- 对每个精度都有有理界的序列，其点收敛到零。
point-zero : (b : ℕ → ℚ)
           (N : ∀ k → Σ ℕ (λ N → ∀ n → N ≤ℕ n → ∣ b n ∣ < ε k))
           → Tendsto (λ n → point (b n)) 0ℝ
point-zero b N e 0<e =
  let
    w = ε-archimedean e 0<e
    k = proj₁ w
    εk<e = proj₂ w
    M = proj₁ (N k)
    bound = proj₂ (N k)

    upper : (n : ℕ) (M≤n : M ≤ℕ n) → point (b n) <ℝ 0ℝ +ℝ embedℚ e
    upper n M≤n =
      ≈-<-respʳ
        (≈ℝ-sym (+ℝ-identityˡ (embedℚ e)))
        (≈-<-resp
          (≈ℝ-sym (point≈dyadic (b n)))
          (<-trans
            (embedℚ-mono (b n) (ε k) (abs-lt-right (b n) (ε k) (bound n M≤n)))
            (embedℚ-mono (ε k) e εk<e)))

    lower : (n : ℕ) (M≤n : M ≤ℕ n) → 0ℝ -ℝ embedℚ e <ℝ point (b n)
    lower n M≤n =
      let
        hneg : - b n < ε k
        hneg = abs-lt-right (- b n) (ε k)
          (<-respˡ-≡ (sym (∣-p∣≡∣p∣ (b n))) (bound n M≤n))

        hlow : - ε k < b n
        hlow = <-respʳ-≡ (neg-involutive (b n))
          (neg-antimono-< hneg)

        hlow' : embedℚ (- ε k) <ℝ embedℚ (b n)
        hlow' = embedℚ-mono (- ε k) (b n) hlow

        houter : embedℚ (- e) <ℝ embedℚ (b n)
        houter = <-trans
          (embedℚ-mono (- e) (- ε k) (neg-antimono-< εk<e)) hlow'

        bridge : 0ℝ -ℝ embedℚ e ≈ℝ embedℚ (- e)
        bridge = ≈ℝ-trans
          (+ℝ-identityˡ (negℝ (embedℚ e)))
          (≈ℝ-sym (embedℚ-neg e))
      in
        ≈-<-resp (≈ℝ-sym bridge)
          (≈-<-respʳ (≈ℝ-sym (point≈dyadic (b n))) houter)
  in
    M , (λ n M≤n → (lower n M≤n , upper n M≤n))

-- A rational sequence bounded by each precision has its points
-- converging to zero.
--
-- 对每个精度都有有理界的序列，其点收敛到零。

-- Cosine points at the shifted length form a convergent sequence.
--
-- 移位长度上的余弦点构成收敛序列。
cosPointSeqW : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
        → Tendsto (λ n → point (altSum (cosAbs q) n)) (cosqW q 0≤q q≤2)
cosPointSeqW q 0≤q q≤2 =
  Tendsto-of-RegTendsto
    (point-approx-reg
      (altSeq (cosAbs q) (λ k → suc (cosW-mod k)) (cosPairW q 0≤q q≤2)))

-- Sine points at the renamed coefficients form a convergent sequence.
--
-- 改名系数上的正弦点构成收敛序列。
sinSeqOdd : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
          → Tendsto (λ n → point (altSum (sinOdd q) n)) (sinqW q 0≤q q≤2)
sinSeqOdd q 0≤q q≤2 =
  Tendsto-of-RegTendsto
    (point-approx-reg
      (altSeq (sinOdd q) (λ k → suc (cosW-mod k)) (sinPairW q 0≤q q≤2)))

-- The sine points at absolute coefficients obey the same limit.
--
-- 绝对系数上的正弦点服从同一极限。
sinSeqAbs : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
          → Tendsto (λ n → point (altSum (sinAbs q) n)) (sinqW q 0≤q q≤2)
sinSeqAbs q 0≤q q≤2 =
  Tendsto-seq
    (λ n → ≈ℝ-of-eq (point (altSum (sinOdd q) n))
             (point (altSum (sinAbs q) n))
             (λ k → begin
                centre (point (altSum (sinOdd q) n)) k
                  ≡⟨ centre-point (altSum (sinOdd q) n) k ⟩
                altSum (sinOdd q) n
                  ≡⟨ altSum-cong (sinOdd q) (sinAbs q) (sinOdd≡sinAbs q) n ⟩
                altSum (sinAbs q) n
                  ≡⟨ sym (centre-point (altSum (sinAbs q) n) k) ⟩
                centre (point (altSum (sinAbs q) n)) k ∎))
    (sinSeqOdd q 0≤q q≤2)

-- The shifted product gap sequence.
--
-- 移位乘积间隙序列。
gapSeq : (q r : ℚ) (n : ℕ) → RealI
gapSeq q r n =
  (point (altSum (cosAbs q) (suc (suc n)))
    *ℝ point (altSum (cosAbs r) (suc (suc n)))
    -ℝ point (altSum (cosAbs (q + r)) (suc (suc n))))
  -ℝ point (altSum (sinAbs q) (suc n))
    *ℝ point (altSum (sinAbs r) (suc n))

-- The gap limit.
--
-- 间隙极限。
gapLimit : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
           (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
           (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ) → RealI
gapLimit q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 =
  (cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r (unit≤2 r r≤1)
    -ℝ cosqW (q + r) 0≤qr qr≤2)
  -ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r (unit≤2 r r≤1)

-- The gap sequence converges to its algebraic limit.
--
-- 间隙序列收敛到其代数极限。
gapT : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
       (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
       (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
     → Tendsto (gapSeq q r)
         (gapLimit q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2)
gapT q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 =
  let
    cq = Tendsto-shift 2 (cosPointSeqW q 0≤q q≤2)
    cr = Tendsto-shift 2 (cosPointSeqW r 0≤r (unit≤2 r r≤1))
    cqr = Tendsto-shift 2 (cosPointSeqW (q + r) 0≤qr qr≤2)
    sq = Tendsto-shift 1 (sinSeqAbs q 0≤q q≤2)
    sr = Tendsto-shift 1 (sinSeqAbs r 0≤r (unit≤2 r r≤1))
  in
    Tendsto-sub
      (Tendsto-sub
        (Tendsto-mul (λ n → point (altSum (cosAbs q) (suc (suc n))))
          (λ n → point (altSum (cosAbs r) (suc (suc n))))
          (cosqW q 0≤q q≤2) (cosqW r 0≤r (unit≤2 r r≤1)) cq cr)
        cqr)
      (Tendsto-mul (λ n → point (altSum (sinAbs q) (suc n)))
        (λ n → point (altSum (sinAbs r) (suc n)))
        (sinqW q 0≤q q≤2) (sinqW r 0≤r (unit≤2 r r≤1)) sq sr)

-- The cosine upper triangle points converge to zero.
--
-- 余弦上三角的点收敛到零。
cosUpZero : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
            (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
          → Tendsto (λ n → point (up-term (cosAbs q) (cosAbs r) (suc n))) 0ℝ
cosUpZero q r 0≤q 0≤r r≤1 0≤qr qr≤2 =
  point-zero (λ n → up-term (cosAbs q) (cosAbs r) (suc n))
    (λ k → proj₁ (recipPow2-bound 2ℚ 0≤2ℚ k)
      , λ n M≤n → cos-up-below q r 0≤q 0≤r r≤1 0≤qr qr≤2 k (suc n)
          (NP.≤-trans M≤n (NP.n≤1+n n)))

-- The sine upper triangle points converge to zero.
--
-- 正弦上三角的点收敛到零。
sinUpZero : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
            (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
            (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
          → Tendsto (λ n → point (up-term (sinAbs q) (sinAbs r) (suc n))) 0ℝ
sinUpZero q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 =
  point-zero (λ n → up-term (sinAbs q) (sinAbs r) (suc n))
    (λ k → proj₁ (recipPow2-bound 2ℚ 0≤2ℚ (suc (2 *ℕ k)))
      , λ n M≤n → sin-up-below-wide q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 k n M≤n)

-- The point of the rational gap is the gap sequence.
--
-- 有理间隙的点即间隙序列。
pointAddGap : (q r : ℚ) (n : ℕ) → point (addGap q r n) ≈ℝ gapSeq q r n
pointAddGap q r n =
  beginℝ
    point (addGap q r n)
      ≈ℝ⟨ ≈ℝ-sym (point-sub (altSum (cosAbs q) (suc (suc n))
                    * altSum (cosAbs r) (suc (suc n))
                    - altSum (cosAbs (q + r)) (suc (suc n)))
             (altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n))) ⟩
    point (altSum (cosAbs q) (suc (suc n))
            * altSum (cosAbs r) (suc (suc n))
            - altSum (cosAbs (q + r)) (suc (suc n)))
      -ℝ point (altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n))
      ≈ℝ⟨ sub-cong
             (point (altSum (cosAbs q) (suc (suc n))
                      * altSum (cosAbs r) (suc (suc n))
                      - altSum (cosAbs (q + r)) (suc (suc n))))
             (point (altSum (cosAbs q) (suc (suc n))
                      * altSum (cosAbs r) (suc (suc n)))
                -ℝ point (altSum (cosAbs (q + r)) (suc (suc n))))
             (point (altSum (sinAbs q) (suc n)
                      * altSum (sinAbs r) (suc n)))
             (point (altSum (sinAbs q) (suc n))
                *ℝ point (altSum (sinAbs r) (suc n)))
             (≈ℝ-sym (point-sub (altSum (cosAbs q) (suc (suc n))
                          * altSum (cosAbs r) (suc (suc n)))
                        (altSum (cosAbs (q + r)) (suc (suc n)))))
             (≈ℝ-sym (point-mul (altSum (sinAbs q) (suc n))
                        (altSum (sinAbs r) (suc n)))) ⟩
    (point (altSum (cosAbs q) (suc (suc n))
             * altSum (cosAbs r) (suc (suc n)))
       -ℝ point (altSum (cosAbs (q + r)) (suc (suc n))))
      -ℝ point (altSum (sinAbs q) (suc n))
         *ℝ point (altSum (sinAbs r) (suc n))
      ≈ℝ⟨ sub-cong
             (point (altSum (cosAbs q) (suc (suc n))
                      * altSum (cosAbs r) (suc (suc n)))
                -ℝ point (altSum (cosAbs (q + r)) (suc (suc n))))
             (point (altSum (cosAbs q) (suc (suc n)))
                *ℝ point (altSum (cosAbs r) (suc (suc n)))
                -ℝ point (altSum (cosAbs (q + r)) (suc (suc n))))
             (point (altSum (sinAbs q) (suc n))
                *ℝ point (altSum (sinAbs r) (suc n)))
             (point (altSum (sinAbs q) (suc n))
                *ℝ point (altSum (sinAbs r) (suc n)))
             (sub-cong
                (point (altSum (cosAbs q) (suc (suc n))
                         * altSum (cosAbs r) (suc (suc n))))
                (point (altSum (cosAbs q) (suc (suc n)))
                   *ℝ point (altSum (cosAbs r) (suc (suc n))))
                (point (altSum (cosAbs (q + r)) (suc (suc n))))
                (point (altSum (cosAbs (q + r)) (suc (suc n))))
                (≈ℝ-sym (point-mul (altSum (cosAbs q) (suc (suc n)))
                           (altSum (cosAbs r) (suc (suc n)))))
                ≈ℝ-refl)
             ≈ℝ-refl ⟩
    (point (altSum (cosAbs q) (suc (suc n)))
       *ℝ point (altSum (cosAbs r) (suc (suc n)))
       -ℝ point (altSum (cosAbs (q + r)) (suc (suc n))))
      -ℝ point (altSum (sinAbs q) (suc n))
         *ℝ point (altSum (sinAbs r) (suc n))
    ∎ℝ

-- The gap sequence converges to zero.
--
-- 间隙序列收敛到零。
gapZero : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
          (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
          (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
        → Tendsto (λ n → gapSeq q r (suc n)) 0ℝ
gapZero q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 =
  let
    tcos = cosUpZero q r 0≤q 0≤r r≤1 0≤qr qr≤2
    tcos' = Tendsto-shift 1 tcos
    tsin = sinUpZero q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2
    tdiff = Tendsto-≈ (x-ℝx 0ℝ) (Tendsto-sub tcos' tsin)
    tdiffPoint =
      Tendsto-seq
        (λ n → point-sub (up-term (cosAbs q) (cosAbs r) (suc (suc n)))
                 (up-term (sinAbs q) (sinAbs r) (suc n)))
        tdiff
    taddGap =
      Tendsto-seq
        (λ n → ≈ℝ-of-eq
                 (point (up-term (cosAbs q) (cosAbs r) (suc (suc n))
                        - up-term (sinAbs q) (sinAbs r) (suc n)))
                 (point (addGap q r (suc n)))
                 (λ j → trans
                   (centre-point (up-term (cosAbs q) (cosAbs r) (suc (suc n))
                                  - up-term (sinAbs q) (sinAbs r) (suc n)) j)
                   (trans (sym (addGap-eq q r (suc n)))
                     (sym (centre-point (addGap q r (suc n)) j)))) )
        tdiffPoint
  in
    Tendsto-seq (λ n → pointAddGap q r (suc n)) taddGap

-- Cosine addition on the half-wide window.
--
-- 半宽窗口上的余弦加法。
cosqW-add-wide-right :
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
  → cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r (unit≤2 r r≤1)
    -ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r (unit≤2 r r≤1)
    ≈ℝ cosqW (q + r) 0≤qr qr≤2
cosqW-add-wide-right q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 =
  sub-zero-eq
    (cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r (unit≤2 r r≤1)
      -ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r (unit≤2 r r≤1))
    (cosqW (q + r) 0≤qr qr≤2)
    (beginℝ
      (cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r (unit≤2 r r≤1)
        -ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r (unit≤2 r r≤1))
        -ℝ cosqW (q + r) 0≤qr qr≤2
    ≈ℝ⟨ ≈ℝ-sym (sub-distrib-sum
          (cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r (unit≤2 r r≤1))
          (sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r (unit≤2 r r≤1))
          (cosqW (q + r) 0≤qr qr≤2)) ⟩
      cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r (unit≤2 r r≤1)
        -ℝ (sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r (unit≤2 r r≤1)
             +ℝ cosqW (q + r) 0≤qr qr≤2)
    ≈ℝ⟨ sub-cong
          (cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r (unit≤2 r r≤1))
          (cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r (unit≤2 r r≤1))
          (sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r (unit≤2 r r≤1)
             +ℝ cosqW (q + r) 0≤qr qr≤2)
          (cosqW (q + r) 0≤qr qr≤2
             +ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r (unit≤2 r r≤1))
          ≈ℝ-refl
          (+ℝ-comm (sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r (unit≤2 r r≤1))
             (cosqW (q + r) 0≤qr qr≤2)) ⟩
      cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r (unit≤2 r r≤1)
        -ℝ (cosqW (q + r) 0≤qr qr≤2
             +ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r (unit≤2 r r≤1))
    ≈ℝ⟨ sub-distrib-sum
          (cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r (unit≤2 r r≤1))
          (cosqW (q + r) 0≤qr qr≤2)
          (sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r (unit≤2 r r≤1)) ⟩
      (cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r (unit≤2 r r≤1)
        -ℝ cosqW (q + r) 0≤qr qr≤2)
        -ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r (unit≤2 r r≤1)
    ≈ℝ⟨ Tendsto-unique
          (Tendsto-shift 1 (gapT q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2))
          (gapZero q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2) ⟩
      0ℝ
    ∎ℝ)

-- Addition commutes the non-negativity bound.
--
-- 加法交换非负界。
sum-comm-nonNeg : (q r : ℚ) (0≤qr : 0ℚ ≤ q + r) → 0ℚ ≤ r + q
sum-comm-nonNeg q r 0≤qr =
  ≤-trans 0≤qr (≤-reflexive (+-comm q r))

-- Addition commutes the width-two bound.
--
-- 加法交换宽度二的界。
sum-comm-le : (q r : ℚ) (qr≤2 : q + r ≤ 2ℚ) → r + q ≤ 2ℚ
sum-comm-le q r qr≤2 =
  ≤-trans (≤-reflexive (+-comm r q)) qr≤2

-- The right window bound follows from the total order.
--
-- 右窗口的界由全序给出。
right≤1 : (q r : ℚ) (1≤q : 1ℚ ≤ q) (qr≤2 : q + r ≤ 2ℚ) → r ≤ 1ℚ
right≤1 q r 1≤q qr≤2 =
  ≤-trans
    (≤-reflexive (sym (sub-sum-swap 1ℚ r)))
    (≤-trans
      (+-mono-≤
        (≤-trans (+-mono-≤ 1≤q (≤-refl {r})) qr≤2)
        (≤-refl { - 1ℚ }))
      (≤-reflexive
        (trans (cong (λ z → z + - 1ℚ) 2ℚ≡1+1) (sub-sum-swap 1ℚ 1ℚ))))

-- Auxiliary split for the whole width-two window.
--
-- 整个宽度二窗口的分片辅助。
cosqW-add-wide-helper :
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ)
  (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
  → q ≤ 1ℚ ⊎ 1ℚ ≤ q
  → cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r r≤2
    -ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2
    ≈ℝ cosqW (q + r) 0≤qr qr≤2
cosqW-add-wide-helper q r 0≤q q≤2 0≤r r≤2 0≤qr qr≤2 (inj₁ q≤1) =
  beginℝ
    cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r r≤2
      -ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2
      ≈ℝ⟨ sub-cong
             (cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r r≤2)
             (cosqW q 0≤q (unit≤2 q q≤1) *ℝ cosqW r 0≤r r≤2)
             (sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2)
             (sinqW q 0≤q (unit≤2 q q≤1) *ℝ sinqW r 0≤r r≤2)
             (*ℝ-cong
               (cosqW-irr q 0≤q 0≤q q≤2 (unit≤2 q q≤1))
               (≈ℝ-refl))
             (*ℝ-cong
               (sinqW-irr q 0≤q 0≤q q≤2 (unit≤2 q q≤1))
               (≈ℝ-refl)) ⟩
    cosqW q 0≤q (unit≤2 q q≤1) *ℝ cosqW r 0≤r r≤2
      -ℝ sinqW q 0≤q (unit≤2 q q≤1) *ℝ sinqW r 0≤r r≤2
      ≈ℝ⟨ sub-cong
             (cosqW q 0≤q (unit≤2 q q≤1) *ℝ cosqW r 0≤r r≤2)
             (cosqW r 0≤r r≤2 *ℝ cosqW q 0≤q (unit≤2 q q≤1))
             (sinqW q 0≤q (unit≤2 q q≤1) *ℝ sinqW r 0≤r r≤2)
             (sinqW r 0≤r r≤2 *ℝ sinqW q 0≤q (unit≤2 q q≤1))
             (≈ℝ-sym (*ℝ-comm (cosqW r 0≤r r≤2) (cosqW q 0≤q (unit≤2 q q≤1))))
             (≈ℝ-sym (*ℝ-comm (sinqW r 0≤r r≤2) (sinqW q 0≤q (unit≤2 q q≤1)))) ⟩
    cosqW r 0≤r r≤2 *ℝ cosqW q 0≤q (unit≤2 q q≤1)
      -ℝ sinqW r 0≤r r≤2 *ℝ sinqW q 0≤q (unit≤2 q q≤1)
      ≈ℝ⟨ cosqW-add-wide-right r q 0≤r r≤2 0≤q q≤1
             (sum-comm-nonNeg q r 0≤qr) (sum-comm-le q r qr≤2) ⟩
    cosqW (r + q) (sum-comm-nonNeg q r 0≤qr) (sum-comm-le q r qr≤2)
      ≈ℝ⟨ ≈ℝ-sym (cosqW-add-comm q r 0≤qr qr≤2
             (sum-comm-nonNeg q r 0≤qr) (sum-comm-le q r qr≤2)) ⟩
    cosqW (q + r) 0≤qr qr≤2
  ∎ℝ
cosqW-add-wide-helper q r 0≤q q≤2 0≤r r≤2 0≤qr qr≤2 (inj₂ 1≤q) =
  let
    r≤1 = right≤1 q r 1≤q qr≤2
    r≤2' = unit≤2 r r≤1
  in
  beginℝ
    cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r r≤2
      -ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2
      ≈ℝ⟨ sub-cong
             (cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r r≤2)
             (cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r r≤2')
             (sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2)
             (sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2')
             (*ℝ-cong ≈ℝ-refl (cosqW-irr r 0≤r 0≤r r≤2 r≤2'))
             (*ℝ-cong ≈ℝ-refl (sinqW-irr r 0≤r 0≤r r≤2 r≤2')) ⟩
    cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r r≤2'
      -ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2'
      ≈ℝ⟨ cosqW-add-wide-right q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 ⟩
    cosqW (q + r) 0≤qr qr≤2
  ∎ℝ

-- Cosine addition on the whole width-two window.
--
-- 整个宽度二窗口上的余弦加法。
cosqW-add-wide :
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
  (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ)
  (0≤qr : 0ℚ ≤ q + r) (qr≤2 : q + r ≤ 2ℚ)
  → cosqW q 0≤q q≤2 *ℝ cosqW r 0≤r r≤2
    -ℝ sinqW q 0≤q q≤2 *ℝ sinqW r 0≤r r≤2
    ≈ℝ cosqW (q + r) 0≤qr qr≤2
cosqW-add-wide q r 0≤q q≤2 0≤r r≤2 0≤qr qr≤2 =
  let
    q-or-one = ≤-total q 1ℚ
  in
    cosqW-add-wide-helper q r 0≤q q≤2 0≤r r≤2 0≤qr qr≤2 q-or-one
