------------------------------------------------------------------------
-- pi as four times atan 1, with the strict lower bound 3 < pi
--
-- π 定义为 4 atan 1，并给出严格下界 3 < π
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Pi.Core where

open import Data.Integer using (+_)
open import Data.Integer.Base using (+<+)
open import Data.Nat using (ℕ; suc; _∸_; z≤n; s≤s)
  renaming (_≤_ to _≤ℕ_; _+_ to _+ℕ_)
open import Data.Nat.Properties using
  (≤-trans; m+[n∸m]≡n; +-suc; m≤m+n; +-identityˡ)
open import Data.Product using (proj₁; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _-_; _*_; _/_)
open import Data.Rational.Base using (*≡*; *<*)
open import Data.Rational.Properties using
  (≤-refl; <-≤-trans; +-assoc; +-comm; *-identityˡ; <ᵇ⇒<; ≃⇒≡)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; subst)

open import Base.RationalRing using (0≤1; 0<1; lt-shift)
open import Real using (CauchySeq; embed)
open import Real.CauchyToInterval using (M; μ≤M; K; node-go)
open import Real.IntervalEquiv using (l; u)
open import Real.Interval using (RealI; embedℚ; δ)
open import Real.Interval.Arith using (0ℝ; 1ℝ)
open import Real.Interval.Atan.Pos using (atanq-pos)
open import Real.Interval.Atan.Core using
  (atanTerm; atanTerm-dec; atanTerm-nonNeg; sign; altSum; shift; altSum-bounds
  ; atanSeq; atanq)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-refl; ≈ℝ-trans)
open import Real.Interval.Embed using (embedℚ-*; embedℚ-cong)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-assoc; *ℝ-identityˡ)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using (<-*mono; ≈-<-respʳ; pos*pos)
open import Real.Interval.Kit using (0<embed2)
open import Real.Interval.Node using (u-dyadic-k)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLaws using (≈-<-resp)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Series.Bounds using (le-self-add)

------------------------------------------------------------------------
-- The sequence and its partial sums
--
-- 序列与部分和

-- The partial sum of the arctangent series at one.
--
-- 反正切级数在一处的部分和。
atanPartial : ℕ → ℚ
atanPartial d = altSum (atanTerm 1ℚ) d

-- The arctangent series term at one.
--
-- 反正切级数在一处的通项。
term1 : ℕ → ℚ
term1 n = atanTerm 1ℚ n

-- One is below one, the truncation witness at one.
--
-- 一不超过一，即取一处的截断见证。
one-le-one : 1ℚ ≤ 1ℚ
one-le-one = ≤-refl

-- The arctangent of one as an interval, the base of the quarter turn.
--
-- 一处反正切的区间表示，四分之一转的基础。
atan1 : RealI
atan1 = atanq 1ℚ 0≤1 one-le-one

-- The Cauchy sequence underlying the arctangent of one.
--
-- 一处反正切所依据的 Cauchy 序列。
sample : CauchySeq
sample = atanSeq 1ℚ 0≤1 one-le-one

------------------------------------------------------------------------
-- From the even index 8 on, the partial sums never decrease
--
-- 从偶数下标 8 起，部分和不会下降

-- At the even index 8 the alternating sign is +1, so the remaining tail is
-- a non-negative alternating sum and no parity induction over all d ≥ 8 is
-- needed.
--
-- 偶数下标 8 处交错符号为 +1，故余下尾项是非负交错和，不必对一切 d ≥ 8
-- 做奇偶归纳。
sign-8 : sign 8 ≡ 1ℚ
sign-8 = refl

-- From the eighth term on the series terms decrease.
--
-- 从第八项起，级数各项递减。
tail-dec : (j : ℕ) → term1 (8 +ℕ suc j) ≤ term1 (8 +ℕ j)
tail-dec j =
  subst (λ z → term1 z ≤ term1 (8 +ℕ j)) (sym (+-suc 8 j))
    (atanTerm-dec 1ℚ 0≤1 one-le-one (8 +ℕ j))

-- The alternating sum of the tail from the eighth term is non negative.
--
-- 第八项之后尾部的交错和非负。
tail-nonNeg : (d : ℕ) → 0ℚ ≤ altSum (λ j → term1 (8 +ℕ j)) d
tail-nonNeg d =
  proj₁ (altSum-bounds (λ j → term1 (8 +ℕ j)) tail-dec
          (λ j → atanTerm-nonNeg 1ℚ 0≤1 (8 +ℕ j)) d)

-- The partial sum past eight splits into the first eight terms and the tail.
--
-- 越过八的部分和拆为前八项与尾部。
shift-8 : (d : ℕ) →
  atanPartial (8 +ℕ d) ≡ atanPartial 8 + altSum (λ j → term1 (8 +ℕ j)) d
shift-8 d =
  trans (shift (atanTerm 1ℚ) 8 d)
    (cong (_+_ (atanPartial 8))
      (trans (cong (_* altSum (λ j → term1 (8 +ℕ j)) d) sign-8)
             (*-identityˡ (altSum (λ j → term1 (8 +ℕ j)) d))))

-- The partial sum at eight is below every later partial sum.
--
-- 八处的部分和低于其后每个部分和。
partial-mono-from-8 : (d : ℕ) → atanPartial 8 ≤ atanPartial (8 +ℕ d)
partial-mono-from-8 d =
  subst (λ z → atanPartial 8 ≤ z) (sym (shift-8 d))
    (le-self-add {p = atanPartial 8}
                  {q = altSum (λ j → term1 (8 +ℕ j)) d} (tail-nonNeg d))

-- The partial sums are monotone from eight on.
--
-- 部分和从八起单调。
partial-mono : (D' : ℕ) → 8 ≤ℕ D' → atanPartial 8 ≤ atanPartial D'
partial-mono D' 8≤D' =
  subst (λ z → atanPartial 8 ≤ atanPartial z)
    (m+[n∸m]≡n {8} {D'} 8≤D') (partial-mono-from-8 (D' ∸ 8))

------------------------------------------------------------------------
-- The closed bound 3/4 + 2 (δ 9) < atanPartial 8
--
-- 闭值界 3/4 + 2 (δ 9) < atanPartial 8

-- The closed lower bound of the partial sum at eight.
--
-- 八处部分和的闭式下界。
closed-bound : ℚ
closed-bound = (+ 3 / 4) + (δ 9 + δ 9)

closed-bound<8 : closed-bound < atanPartial 8
closed-bound<8 = <ᵇ⇒< tt

------------------------------------------------------------------------
-- The sample index is at least 8
--
-- 采样下标至少为 8

K-9 : K 9 ≡ 2048
K-9 = refl

2049≤sample : 2049 ≤ℕ M sample 9
2049≤sample =
  subst (λ z → suc z ≤ℕ M sample 9) (sym K-9) (μ≤M sample 9)

8≤sample : 8 ≤ℕ M sample 9
8≤sample = ≤-trans (m≤m+n 8 2041) 2049≤sample

------------------------------------------------------------------------
-- The rational statement
--
-- 有理层面的陈述

-- The closed bound regrouped around a single precision.
--
-- 闭界围绕单个精度重结合。
reassoc : closed-bound ≡ δ 9 + (δ 9 + (+ 3 / 4))
reassoc =
  trans (+-comm (+ 3 / 4) (δ 9 + δ 9))
    (sym (+-assoc (δ 9) (δ 9) (+ 3 / 4)))

-- The last step cancels one summand with lt-shift from Base.RationalRing
-- after commuting it into the position that lemma expects; it is not
-- re-proved here.
--
-- 最后一步先把加项换到 Base.RationalRing 的 lt-shift 所要求的位置，再用该
-- 引理消去一个加项；不在此处重证。
rational-bound : δ 9 + (+ 3 / 4) < atanPartial (M sample 9) - δ 9
rational-bound =
  let
    h : closed-bound < atanPartial (M sample 9)
    h = <-≤-trans closed-bound<8 (partial-mono (M sample 9) 8≤sample)
    h' : δ 9 + (δ 9 + (+ 3 / 4)) < atanPartial (M sample 9)
    h' = subst (λ z → z < atanPartial (M sample 9)) reassoc h
    h'' : (δ 9 + (+ 3 / 4)) + δ 9 < atanPartial (M sample 9)
    h'' = subst (λ z → z < atanPartial (M sample 9))
           (+-comm (δ 9) (δ 9 + (+ 3 / 4))) h'
  in lt-shift (δ 9 + (+ 3 / 4)) (atanPartial (M sample 9)) (δ 9) h''

------------------------------------------------------------------------
-- Endpoints of the two intervals
--
-- 两个区间的端点

-- The lower end of the arctangent interval at one is the partial sum at the modulus minus the precision.
--
-- 一处反正切区间的下端为模数处部分和减精度。
l-atan : (n : ℕ) → l atan1 n ≡ atanPartial (M sample n) - δ n
l-atan n = trans (cong RealI.l (node-go sample n)) refl

-- No type signature on purpose: the inferred type names the index in exactly
-- the same syntactic form as rational-bound, and restating it would make Agda
-- compare two spellings of the sum. Two different spellings at M sample 9
-- unfold altSum at 2049 and ran over eleven minutes before failing on memory,
-- while the present form checks in about eight seconds.
--
-- 故意不写类型签名：推断出的类型与 rational-bound 中的下标语法形式完全一致，
-- 重写类型会迫使 Agda 比较该和的两种写法。两种写法在 M sample 9 处会展开
-- 2049 项 altSum，实测跑十一分钟以上后内存失败，而当前写法约八秒通过。
l-atan-9 = l-atan 9

-- Upper endpoint of an embedded rational, reused from Node, where the same
-- fact is already exported as u-dyadic-k.
--
-- 嵌入有理数的上端点，直接复用 Node 中已导出的 u-dyadic-k。
u-embed : u (embedℚ (+ 3 / 4)) 9 ≡ δ 9 + (+ 3 / 4)
u-embed =
  trans (u-dyadic-k (+ 3 / 4) 0 9)
    (cong (λ z → z + (+ 3 / 4)) (cong δ (+-identityˡ 9)))

three-quarters<atan1 : embedℚ (+ 3 / 4) <ℝ atan1
three-quarters<atan1 =
  let
    h : u (embedℚ (+ 3 / 4)) 9 < l atan1 9
    h = subst (λ z → z < l atan1 9) u-embed
          (subst (λ z → δ 9 + (+ 3 / 4) < z) (sym l-atan-9)
            rational-bound)
  in 9 , h

------------------------------------------------------------------------
-- pi and the lower bound 3 < pi
--
-- π 与下界 3 < π

-- pi = embedℚ 4 *ℝ atanq 1ℚ. The bound is read off level 9 of the interval
-- sequence cauchy→realI (atanSeq 1ℚ), whose left endpoint
-- altSum (atanTerm 1ℚ) (M X 9) - δ 9 already exceeds 3/4; multiplying the
-- strict bound 3/4 < atanq 1ℚ by the positive embedℚ 4 then gives 3 < pi.
--
-- π 定义为 4 atan 1。下界取自区间序列 cauchy→realI (atanSeq 1ℚ) 的第 9 层：
-- 其左端点 altSum (atanTerm 1ℚ) (M X 9) − δ 9 已超过 3/4；再把严格界
-- 3/4 < atanq 1ℚ 乘以正的 embedℚ 4，即得 3 < π。
pi : RealI
pi = embedℚ (+ 4 / 1) *ℝ atan1

-- Four is a positive rational, the scale used to turn the quarter bound into three.
--
-- 四为正有理数，用于把四分之一界放大为三。
four-positive : 0ℝ <ℝ embedℚ (+ 4 / 1)
four-positive = 0<embedℚ (+ 4 / 1) (<ᵇ⇒< tt)

-- Multiplying the strict bound by a positive constant preserves it.
--
-- 严格界乘以正常数后仍成立。
scaled : embedℚ (+ 3 / 4) *ℝ embedℚ (+ 4 / 1)
       <ℝ atan1 *ℝ embedℚ (+ 4 / 1)
scaled = <-*mono (embedℚ (+ 3 / 4)) atan1 (embedℚ (+ 4 / 1))
           three-quarters<atan1 four-positive

-- Three quarters times four is three.
--
-- 四分之三乘以四等于三。
three-quarters-times-four : (+ 3 / 4) * (+ 4 / 1) ≡ (+ 3 / 1)
three-quarters-times-four = refl

-- The embedding of the rational product rewrites the left end of the scaled bound.
--
-- 有理乘积的嵌入改写放大后的界的左端。
left-endpoint : embedℚ ((+ 3 / 4) * (+ 4 / 1)) <ℝ atan1 *ℝ embedℚ (+ 4 / 1)
left-endpoint =
  ≈-<-resp (≈ℝ-sym (embedℚ-* (+ 3 / 4) (+ 4 / 1))) scaled

three-quarters<pi : embedℚ (+ 3 / 1) <ℝ atan1 *ℝ embedℚ (+ 4 / 1)
three-quarters<pi =
  subst (λ q → embedℚ q <ℝ atan1 *ℝ embedℚ (+ 4 / 1))
    three-quarters-times-four left-endpoint

3ℝ : RealI
3ℝ = embedℚ (+ 3 / 1)

-- The bound below is 3 < pi, read off an explicit level-9 estimate: the
-- closed rational value 3/4 + 2 (δ 9) lies below the eighth partial sum,
-- monotonicity of the partial sums carries it to the sampled level, and
-- one lt-shift cancels the outer δ 9.
--
-- 下界 3 < π 由第 9 层的显式估计读出：闭有理值 3/4 + 2 (δ 9) 落在第八个
-- 部分和之下，部分和的单调性把它带到采样层，再用一次 lt-shift 消去外层
-- 的 δ 9。
three<pi : 3ℝ <ℝ pi
three<pi = ≈-<-respʳ (*ℝ-comm atan1 (embedℚ (+ 4 / 1))) three-quarters<pi

------------------------------------------------------------------------
-- Half of pi
--
-- π 的一半

-- Two of the four quarters of pi, so that pi is twice the value below.
--
-- π 的四个四分之一中的两个，于是 π 是下面这个值的两倍。
half-pi : RealI
half-pi = embedℚ (+ 2 / 1) *ℝ atan1

-- 2 * 2 is 4 as rationals, by cross multiplication.
--
-- 有理数上 2 * 2 即 4，由交叉相乘判定。
two-two≡four : (+ 2 / 1) * (+ 2 / 1) ≡ (+ 4 / 1)
two-two≡four = ≃⇒≡ (*≡* refl)

-- Four copies of atan 1 are two copies of two copies.
--
-- 四份 atan 1 是两份的两份。
four≈two-two : embedℚ (+ 4 / 1) ≈ℝ embedℚ (+ 2 / 1) *ℝ embedℚ (+ 2 / 1)
four≈two-two =
  ≈ℝ-trans (≈ℝ-sym (embedℚ-cong two-two≡four))
    (embedℚ-* (+ 2 / 1) (+ 2 / 1))

-- pi is twice pi/2, by associativity of the product.
--
-- 由乘法的结合律，π 是 π/2 的两倍。
pi≈two-half-pi : pi ≈ℝ embedℚ (+ 2 / 1) *ℝ half-pi
pi≈two-half-pi =
  beginℝ
    pi
  ≈ℝ⟨ ≈ℝ-refl ⟩
    embedℚ (+ 4 / 1) *ℝ atan1
  ≈ℝ⟨ *ℝ-cong four≈two-two ≈ℝ-refl ⟩
    (embedℚ (+ 2 / 1) *ℝ embedℚ (+ 2 / 1)) *ℝ atan1
  ≈ℝ⟨ *ℝ-assoc (embedℚ (+ 2 / 1)) (embedℚ (+ 2 / 1)) atan1 ⟩
    embedℚ (+ 2 / 1) *ℝ (embedℚ (+ 2 / 1) *ℝ atan1)
  ∎ℝ

------------------------------------------------------------------------
-- Positivity of pi/2
--
-- π/2 的正性

-- The product of two positive interval reals is positive, and both
-- factors of pi/2 are positive: two as an embedding and atan 1.
--
-- 两个正区间实数之积为正；π/2 的两个因子都为正：嵌入的二与 atan 1。
half-pi-pos : 0ℝ <ℝ half-pi
half-pi-pos =
  pos*pos (embedℚ (+ 2 / 1)) atan1
    (0<embedℚ (+ 2 / 1) 0<embed2)
    (atanq-pos 1ℚ 0<1 one-le-one)

-- One is below two as rationals, by cross multiplication.
--
-- 由交叉相乘，有理数一小于二。
one<two : 1ℚ < (+ 2 / 1)
one<two = *<* (+<+ (s≤s (s≤s z≤n)))

-- One is below the embedding of two, and atan 1 is positive, so
-- multiplying the inequality by atan 1 puts atan 1 strictly below
-- pi/2.
--
-- 一小于二的嵌入，且 atan 1 为正，故以 atan 1 乘该不等式得 atan 1 严格
-- 小于 π/2。
atan1<half-pi : atan1 <ℝ half-pi
atan1<half-pi =
  ≈-<-resp (*ℝ-identityˡ atan1)
    (<-*mono 1ℝ (embedℚ (+ 2 / 1)) atan1
      (embedℚ-mono 1ℚ (+ 2 / 1) one<two)
      (atanq-pos 1ℚ 0<1 one-le-one))
