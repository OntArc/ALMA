------------------------------------------------------------------------
-- Rational sign brackets for the wide cosine around half pi
--
-- 宽域余弦在半派附近的带有理端点的符号区间
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.ZeroBound where

open import Data.Integer using (+_)
open import Data.Nat using (ℕ; zero; suc; _∸_)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ½; _+_; _*_; _≤_; _<_; _-_; _/_)
open import Data.Rational.Properties as RP
  using (≤-refl; ≤-reflexive; ≤-trans; *-identityˡ; +-identityʳ; +-mono-≤)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; subst)

open import Real using (2ℚ; CauchySeq)
open import Real.CauchyToInterval using (M; a; cauchy→realI; M-mono)
open import Real.Interval using (RealI; dyadic; embedℚ)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Atan.Core using (altSum; altSum-bounds; shift; sign)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (<-≤ℝ-trans; ≤ℝ-<trans)
open import Real.Interval.Trig.Term using (cosAbs; cosAbs-nonNeg; cosAbs-tail-dec)
open import Real.Interval.Trig.Order using (cosqW; cosW-mod; cosPairW)
open import Real.Interval.Trig.WideLower using (bound≤limit)
open import Real.Interval.Trig.WideMono using (cosqW-antitone)
open import Real.Interval.Trig.Upper using (limit≤bound)

------------------------------------------------------------------------
-- Partial-sum bounds from an arbitrary truncation index
--
-- 从任意截断下标起的部分和界

-- Cosine coefficients decrease from index one on, so every index at
-- least one has a successor no larger than itself.
--
-- 余弦系数自下标一起逐项递减，故每个不小于一的下标其后继不大于自身。
cosAbs-dec-suc : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (m : ℕ)
  → 1 ≤ℕ m → cosAbs q (suc m) ≤ cosAbs q m
cosAbs-dec-suc q 0≤q q≤2 zero ()
cosAbs-dec-suc q 0≤q q≤2 (suc j) _ = cosAbs-tail-dec q 0≤q q≤2 j

-- A shifted tail beyond the truncation index starts with its largest
-- term, since that index is at least one.
--
-- 截断下标之后的平移尾部以其最大项开头，因为该下标不小于一。
cosTail-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  (n1 : 1 ≤ℕ n) (j : ℕ)
  → cosAbs q (n +ℕ suc j) ≤ cosAbs q (n +ℕ j)
cosTail-dec q 0≤q q≤2 n n1 j =
  subst (λ z → cosAbs q z ≤ cosAbs q (n +ℕ j))
    (sym (NP.+-suc n j))
    (cosAbs-dec-suc q 0≤q q≤2 (n +ℕ j)
      (NP.≤-trans n1 (NP.m≤m+n n j)))

-- Cosine coefficients stay non-negative on the shifted indices.
--
-- 余弦系数在平移后的下标上保持非负。
cosTail-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (n : ℕ) (j : ℕ)
  → 0ℚ ≤ cosAbs q (n +ℕ j)
cosTail-nonNeg q 0≤q n j = cosAbs-nonNeg q 0≤q (n +ℕ j)

-- A decreasing non-negative alternating tail has non-negative partial
-- sums, which is the pair of bounds at zero.
--
-- 递减非负交错尾部的部分和非负，即零点处的成对界。
cos-tail-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  (n1 : 1 ≤ℕ n) (d : ℕ)
  → 0ℚ ≤ altSum (λ j → cosAbs q (n +ℕ j)) d
cos-tail-nonNeg q 0≤q q≤2 n n1 d =
  proj₁ (altSum-bounds (λ j → cosAbs q (n +ℕ j))
           (cosTail-dec q 0≤q q≤2 n n1) (cosTail-nonNeg q 0≤q n) d)

-- The same tail never exceeds its first term, which caps the partial
-- sums from above.
--
-- 同一条尾部不超过其首项，这从上方界住部分和。
cos-tail-upper : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  (n1 : 1 ≤ℕ n) (d : ℕ)
  → altSum (λ j → cosAbs q (n +ℕ j)) d ≤ cosAbs q n
cos-tail-upper q 0≤q q≤2 n n1 d =
  subst (λ z → altSum (λ j → cosAbs q (n +ℕ j)) d ≤ cosAbs q z)
    (NP.+-identityʳ n)
    (proj₂ (altSum-bounds (λ j → cosAbs q (n +ℕ j))
             (cosTail-dec q 0≤q q≤2 n n1) (cosTail-nonNeg q 0≤q n) d))

-- Multiplication by a sign that is one leaves a rational unchanged.
--
-- 用等于一的符号相乘不改变有理数。
sign-cancel : (n : ℕ) (hn : sign n ≡ 1ℚ) (t : ℚ) → sign n * t ≡ t
sign-cancel n hn t =
  trans (cong (λ s → s * t) hn) (*-identityˡ t)

-- Shifting by the truncation index reads as adding the shifted tail.
--
-- 按截断下标平移即读成加上平移后的尾部。
cos-shift-eq : (q : ℚ) (n : ℕ) (hn : sign n ≡ 1ℚ) (d : ℕ)
  → altSum (cosAbs q) (n +ℕ d)
    ≡ altSum (cosAbs q) n + altSum (λ j → cosAbs q (n +ℕ j)) d
cos-shift-eq q n hn d =
  trans (shift (cosAbs q) n d)
    (cong (λ z → altSum (cosAbs q) n + z)
      (sign-cancel n hn (altSum (λ j → cosAbs q (n +ℕ j)) d)))

-- The truncated partial sum sits below every later partial sum, since
-- the intervening tail contributes a non-negative amount.
--
-- 截断部分和低于其后每个部分和，因为中间的尾部贡献非负量。
cos-floor-sum : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  (hn : sign n ≡ 1ℚ) (n1 : 1 ≤ℕ n) (d : ℕ)
  → altSum (cosAbs q) n ≤ altSum (cosAbs q) (n +ℕ d)
cos-floor-sum q 0≤q q≤2 n hn n1 d =
  subst (λ z → altSum (cosAbs q) n ≤ z) (sym (cos-shift-eq q n hn d))
    (subst (λ z → z ≤ altSum (cosAbs q) n
                       + altSum (λ j → cosAbs q (n +ℕ j)) d)
      (+-identityʳ (altSum (cosAbs q) n))
      (+-mono-≤ {x = altSum (cosAbs q) n} {y = altSum (cosAbs q) n}
        {u = 0ℚ} {v = altSum (λ j → cosAbs q (n +ℕ j)) d}
        (≤-refl {altSum (cosAbs q) n}) (cos-tail-nonNeg q 0≤q q≤2 n n1 d)))

-- Every later partial sum stays below the truncated sum plus its first
-- tail term, since that term caps the whole tail.
--
-- 每个更晚的部分和都不超过截断和加上尾部首项，因为该首项界住整条尾部。
cos-ceil-upper : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  (hn : sign n ≡ 1ℚ) (n1 : 1 ≤ℕ n) (d : ℕ)
  → altSum (cosAbs q) (n +ℕ d) ≤ altSum (cosAbs q) n + cosAbs q n
cos-ceil-upper q 0≤q q≤2 n hn n1 d =
  subst (λ z → z ≤ altSum (cosAbs q) n + cosAbs q n)
    (sym (cos-shift-eq q n hn d))
    (+-mono-≤ {x = altSum (cosAbs q) n} {y = altSum (cosAbs q) n}
      {u = altSum (λ j → cosAbs q (n +ℕ j)) d} {v = cosAbs q n}
      (≤-refl {altSum (cosAbs q) n}) (cos-tail-upper q 0≤q q≤2 n n1 d))

-- Reading the shift backwards turns the lower bound into one at an
-- arbitrary index beyond the truncation index.
--
-- 反向读取平移，把下界改写成截断下标之后的任意下标处的界。
cos-floor≤any : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  (hn : sign n ≡ 1ℚ) (n1 : 1 ≤ℕ n) (m : ℕ)
  → n ≤ℕ m → altSum (cosAbs q) n ≤ altSum (cosAbs q) m
cos-floor≤any q 0≤q q≤2 n hn n1 m h =
  subst (λ z → altSum (cosAbs q) n ≤ altSum (cosAbs q) z)
    (NP.m+[n∸m]≡n {n} {m} h)
    (cos-floor-sum q 0≤q q≤2 n hn n1 (m ∸ n))

-- The upper bound reads at an arbitrary index beyond the truncation
-- index in the same way.
--
-- 上界以同样的方式读到截断下标之后的任意下标。
cos-ceil≤any : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
  (hn : sign n ≡ 1ℚ) (n1 : 1 ≤ℕ n) (m : ℕ)
  → n ≤ℕ m → altSum (cosAbs q) m ≤ altSum (cosAbs q) n + cosAbs q n
cos-ceil≤any q 0≤q q≤2 n hn n1 m h =
  subst (λ z → altSum (cosAbs q) z ≤ altSum (cosAbs q) n + cosAbs q n)
    (NP.m+[n∸m]≡n {n} {m} h)
    (cos-ceil-upper q 0≤q q≤2 n hn n1 (m ∸ n))

------------------------------------------------------------------------
-- The sampling index never falls below four
--
-- 采样下标从不低于四

-- The prefix maximum grows along any shift of the level.
--
-- 前缀最大值沿层级的任意平移增长。
M-shift : (x : CauchySeq) (n d : ℕ)
  → M x n ≤ℕ M x (n +ℕ d)
M-shift x n zero =
  subst (λ z → M x n ≤ℕ z)
    (sym (cong (M x) (NP.+-identityʳ n))) NP.≤-refl
M-shift x n (suc d) =
  subst (λ z → M x n ≤ℕ z) (sym (cong (M x) (NP.+-suc n d)))
    (NP.≤-trans (M-shift x n d) (M-mono x (n +ℕ d)))

-- The zeroth level is the least among all sampling indices.
--
-- 第零层在所有采样下标中最小。
M-zero-le : (x : CauchySeq) (m : ℕ) → M x 0 ≤ℕ M x m
M-zero-le x m =
  subst (λ z → M x 0 ≤ℕ z) (sym (cong (M x) (NP.+-identityˡ m)))
    (M-shift x 0 m)

-- Any lower bound at the zeroth level lifts to every level.
--
-- 第零层的任一下界提升到每一层。
level≤M-of : (x : CauchySeq) (c : ℕ) (h0 : c ≤ℕ M x 0) (n : ℕ)
  → c ≤ℕ M x n
level≤M-of x c h0 n = NP.≤-trans h0 (M-zero-le x n)

-- A lower bound of four at the zeroth level lifts to every level.
--
-- 第零层的下界四提升到每一层。
four≤M-of : (x : CauchySeq) (h0 : 4 ≤ℕ M x 0) (n : ℕ)
  → 4 ≤ℕ M x n
four≤M-of x h0 n = level≤M-of x 4 h0 n

------------------------------------------------------------------------
-- The sampled cosine at three halves
--
-- 三方之二处的采样余弦

-- Three halves as one plus a half, with the two order certificates the
-- wide cosine needs.
--
-- 三方之二写成一加二分之一，并给出宽域余弦所需的两条序证书。
three-halves : ℚ
three-halves = 1ℚ + ½

-- Non-negativity is decided on the rational literals.
--
-- 非负性在有理字面量上判定。
0≤three-halves : 0ℚ ≤ three-halves
0≤three-halves = from-yes (RP._≤?_ 0ℚ three-halves)

-- The upper bound is decided on the rational literals as well.
--
-- 上界同样在有理字面量上判定。
three-halves≤2 : three-halves ≤ 2ℚ
three-halves≤2 = from-yes (RP._≤?_ three-halves 2ℚ)

-- The sign at four is one and four is at least one; both are literal
-- computations.
--
-- 下标四处的符号为一且四不小于一，两者都是字面量计算。
four-sign : sign 4 ≡ 1ℚ
four-sign = refl

-- Four is at least one, decided on the numerals.
--
-- 四不小于一，在数字上判定。
four-one : 1 ≤ℕ 4
four-one = from-yes (NP._≤?_ 1 4)

-- The completed cosine sequence at three halves, with the modulus the
-- wide cosine uses.
--
-- 三方之二处的完备余弦序列，取宽域余弦所用的模数。
cosSeqTH : CauchySeq
cosSeqTH = record
  { f      = λ n → altSum (cosAbs three-halves) n
  ; μ      = λ k → suc (cosW-mod k)
  ; cauchy = cosPairW three-halves 0≤three-halves three-halves≤2
  }

-- The four-term partial sum is the rational lower bound used below.
--
-- 四项部分和即下文所用的有理下界。
cosTH-floor : ℚ
cosTH-floor = altSum (cosAbs three-halves) 4

-- The four-term sum is positive, decided on rational literals.
--
-- 四项和为正，在有理字面量上判定。
cosTH-floor-pos : 0ℚ < cosTH-floor
cosTH-floor-pos = from-yes (RP._<?_ 0ℚ cosTH-floor)

-- The zeroth sample of the three halves sequence already sits above four.
--
-- 三方之二序列的第零个样本已在四之上。
four≤M0TH : 4 ≤ℕ M cosSeqTH 0
four≤M0TH = from-yes (NP._≤?_ 4 (M cosSeqTH 0))

-- Combining the two bounds keeps four under every sample.
--
-- 合并两条界使四落在每个样本之下。
four≤MTH : (n : ℕ) → 4 ≤ℕ M cosSeqTH n
four≤MTH n = four≤M-of cosSeqTH four≤M0TH n

-- Each sample of the completed sequence stays above the four-term sum,
-- so the rational lower bound lifts to the interval limit.
--
-- 完备序列的每个样本都高于四项和，故有理下界提升到区间极限。
floor≤sample : (n : ℕ) → cosTH-floor ≤ a cosSeqTH n
floor≤sample n = cos-floor≤any three-halves 0≤three-halves three-halves≤2
  4 four-sign four-one (M cosSeqTH n) (four≤MTH n)

-- The strict rational bound and the interval bound compose.
--
-- 严格有理界与区间界复合。
cosW-three-halves-pos :
  0ℝ <ℝ cosqW three-halves 0≤three-halves three-halves≤2
cosW-three-halves-pos =
  <-≤ℝ-trans (0<embedℚ cosTH-floor cosTH-floor-pos)
    (bound≤limit cosSeqTH cosTH-floor floor≤sample)

------------------------------------------------------------------------
-- A bracket close to half pi
--
-- 半派附近的区间

-- The two rational endpoints, chosen around half pi.
--
-- 两个有理端点，围绕半派选取。
q-lo : ℚ
q-lo = (+ 39 / 25)

-- The upper endpoint is the larger of the pair.
--
-- 上端点是这一对中的较大者。
q-hi : ℚ
q-hi = (+ 79 / 50)

-- Non-negativity of the lower endpoint is decided on the literals.
--
-- 下端点的非负性在字面量上判定。
0≤q-lo : 0ℚ ≤ q-lo
0≤q-lo = from-yes (RP._≤?_ 0ℚ q-lo)

-- The lower endpoint stays inside the wide domain.
--
-- 下端点仍落在宽域之内。
q-lo≤2 : q-lo ≤ 2ℚ
q-lo≤2 = from-yes (RP._≤?_ q-lo 2ℚ)

-- Non-negativity of the upper endpoint is decided on the literals.
--
-- 上端点的非负性在字面量上判定。
0≤q-hi : 0ℚ ≤ q-hi
0≤q-hi = from-yes (RP._≤?_ 0ℚ q-hi)

-- The upper endpoint stays inside the wide domain.
--
-- 上端点仍落在宽域之内。
q-hi≤2 : q-hi ≤ 2ℚ
q-hi≤2 = from-yes (RP._≤?_ q-hi 2ℚ)

-- The completed cosine sequence at the lower endpoint.
--
-- 下端点处的完备余弦序列。
cosSeqLO : CauchySeq
cosSeqLO = record
  { f      = λ n → altSum (cosAbs q-lo) n
  ; μ      = λ k → suc (cosW-mod k)
  ; cauchy = cosPairW q-lo 0≤q-lo q-lo≤2
  }

-- The completed cosine sequence at the upper endpoint.
--
-- 上端点处的完备余弦序列。
cosSeqHI : CauchySeq
cosSeqHI = record
  { f      = λ n → altSum (cosAbs q-hi) n
  ; μ      = λ k → suc (cosW-mod k)
  ; cauchy = cosPairW q-hi 0≤q-hi q-hi≤2
  }

-- The lower endpoint is positive at its four-term sum.
--
-- 下端点在其四项和处为正。
lo-floor : ℚ
lo-floor = altSum (cosAbs q-lo) 4

-- The four-term sum at the lower endpoint is strictly positive.
--
-- 下端点处的四项和严格为正。
lo-floor-pos : 0ℚ < lo-floor
lo-floor-pos = from-yes (RP._<?_ 0ℚ lo-floor)

-- The upper endpoint is negative at its four-term sum plus its first
-- tail term.
--
-- 上端点在其四项和加尾部首项处为负。
hi-ceil : ℚ
hi-ceil = altSum (cosAbs q-hi) 4 + cosAbs q-hi 4

-- The ceiling at the upper endpoint is strictly negative.
--
-- 上端点处的上界严格为负。
hi-ceil-neg : hi-ceil < 0ℚ
hi-ceil-neg = from-yes (RP._<?_ hi-ceil 0ℚ)

-- The zeroth sample of the lower sequence sits above four.
--
-- 下序列的第零个样本在四之上。
four≤M0LO : 4 ≤ℕ M cosSeqLO 0
four≤M0LO = from-yes (NP._≤?_ 4 (M cosSeqLO 0))

-- The zeroth sample of the upper sequence sits above four.
--
-- 上序列的第零个样本在四之上。
four≤M0HI : 4 ≤ℕ M cosSeqHI 0
four≤M0HI = from-yes (NP._≤?_ 4 (M cosSeqHI 0))

-- Every sample of the lower sequence stays above the four-term sum.
--
-- 下序列的每个样本都高于四项和。
four≤MLO : (n : ℕ) → 4 ≤ℕ M cosSeqLO n
four≤MLO n = four≤M-of cosSeqLO four≤M0LO n

-- Every sample of the lower sequence keeps the rational floor.
--
-- 下序列的每个样本都保持该有理下界。
lo-sample : (n : ℕ) → lo-floor ≤ a cosSeqLO n
lo-sample n = cos-floor≤any q-lo 0≤q-lo q-lo≤2
  4 four-sign four-one (M cosSeqLO n) (four≤MLO n)

-- Every sample of the upper sequence stays below the ceiling.
--
-- 上序列的每个样本都低于该上界。
four≤MHI : (n : ℕ) → 4 ≤ℕ M cosSeqHI n
four≤MHI n = four≤M-of cosSeqHI four≤M0HI n

-- Every sample of the upper sequence keeps the rational ceiling.
--
-- 上序列的每个样本都保持该有理上界。
hi-sample : (n : ℕ) → a cosSeqHI n ≤ hi-ceil
hi-sample n = cos-ceil≤any q-hi 0≤q-hi q-hi≤2
  4 four-sign four-one (M cosSeqHI n) (four≤MHI n)

-- The wide cosine is positive at the lower endpoint.
--
-- 宽域余弦在下端点处为正。
cosqW-lo-pos : 0ℝ <ℝ cosqW q-lo 0≤q-lo q-lo≤2
cosqW-lo-pos =
  <-≤ℝ-trans (0<embedℚ lo-floor lo-floor-pos)
    (bound≤limit cosSeqLO lo-floor lo-sample)

-- The wide cosine is negative at the upper endpoint.
--
-- 宽域余弦在上端点处为负。
cosqW-hi-neg : cosqW q-hi 0≤q-hi q-hi≤2 <ℝ 0ℝ
cosqW-hi-neg =
  ≤ℝ-<trans (limit≤bound cosSeqHI hi-ceil hi-sample)
    (embedℚ-mono hi-ceil 0ℚ hi-ceil-neg)

------------------------------------------------------------------------
-- The two endpoint signs together
--
-- 两个端点符号的合取

-- The strict bounds at the two endpoints confine the sign change.
--
-- 两个端点处的严格界把变号限制在区间之内。
cosW-bracket-tight :
  (0ℝ <ℝ cosqW q-lo 0≤q-lo q-lo≤2)
    × (cosqW q-hi 0≤q-hi q-hi≤2 <ℝ 0ℝ)
cosW-bracket-tight = cosqW-lo-pos , cosqW-hi-neg

------------------------------------------------------------------------
-- A finer bracket at twelve terms
--
-- 十二项处的更细区间

-- The lower endpoint lies within one part in ten million of half pi.
--
-- 下端点落在半派的千万分之一之内。
q-lo2 : ℚ
q-lo2 = (+ 15707963 / 10000000)

-- The upper endpoint is the next point of the same decimal grid.
--
-- 上端点是同一十进位网格上的下一点。
q-hi2 : ℚ
q-hi2 = (+ 15707964 / 10000000)

-- Non-negativity of the lower endpoint is decided on the literals.
--
-- 下端点的非负性在字面量上判定。
0≤q-lo2 : 0ℚ ≤ q-lo2
0≤q-lo2 = from-yes (RP._≤?_ 0ℚ q-lo2)

-- The lower endpoint stays inside the wide domain.
--
-- 下端点仍落在宽域之内。
q-lo2≤2 : q-lo2 ≤ 2ℚ
q-lo2≤2 = from-yes (RP._≤?_ q-lo2 2ℚ)

-- Non-negativity of the upper endpoint is decided on the literals.
--
-- 上端点的非负性在字面量上判定。
0≤q-hi2 : 0ℚ ≤ q-hi2
0≤q-hi2 = from-yes (RP._≤?_ 0ℚ q-hi2)

-- The upper endpoint stays inside the wide domain.
--
-- 上端点仍落在宽域之内。
q-hi2≤2 : q-hi2 ≤ 2ℚ
q-hi2≤2 = from-yes (RP._≤?_ q-hi2 2ℚ)

-- The completed cosine sequence at the finer lower endpoint.
--
-- 更细下端点处的完备余弦序列。
cosSeqL2 : CauchySeq
cosSeqL2 = record
  { f      = λ n → altSum (cosAbs q-lo2) n
  ; μ      = λ k → suc (cosW-mod k)
  ; cauchy = cosPairW q-lo2 0≤q-lo2 q-lo2≤2
  }

-- The completed cosine sequence at the finer upper endpoint.
--
-- 更细上端点处的完备余弦序列。
cosSeqH2 : CauchySeq
cosSeqH2 = record
  { f      = λ n → altSum (cosAbs q-hi2) n
  ; μ      = λ k → suc (cosW-mod k)
  ; cauchy = cosPairW q-hi2 0≤q-hi2 q-hi2≤2
  }

-- The sign at twelve is one and twelve is at least one; both are
-- literal computations.
--
-- 下标十二处的符号为一且十二不小于一，两者都是字面量计算。
twelve-sign : sign 12 ≡ 1ℚ
twelve-sign = refl

-- Twelve is at least one, decided on the numerals.
--
-- 十二不小于一，在数字上判定。
twelve-one : 1 ≤ℕ 12
twelve-one = from-yes (NP._≤?_ 1 12)

-- The twelve-term sum at the lower endpoint is the rational floor.
--
-- 下端点处的十二项和即有理下界。
lo2-floor : ℚ
lo2-floor = altSum (cosAbs q-lo2) 12

-- The twelve-term sum at the lower endpoint is strictly positive.
--
-- 下端点处的十二项和严格为正。
lo2-floor-pos : 0ℚ < lo2-floor
lo2-floor-pos = from-yes (RP._<?_ 0ℚ lo2-floor)

-- The ceiling at the upper endpoint is the twelve-term sum plus its
-- first tail term.
--
-- 上端点处的上界是十二项和加上尾部首项。
hi2-ceil : ℚ
hi2-ceil = altSum (cosAbs q-hi2) 12 + cosAbs q-hi2 12

-- The ceiling at the upper endpoint is strictly negative.
--
-- 上端点处的上界严格为负。
hi2-ceil-neg : hi2-ceil < 0ℚ
hi2-ceil-neg = from-yes (RP._<?_ hi2-ceil 0ℚ)

-- The zeroth sample of the fine lower sequence sits above twelve.
--
-- 细下序列的第零个样本在十二之上。
twelve≤M0L2 : 12 ≤ℕ M cosSeqL2 0
twelve≤M0L2 = from-yes (NP._≤?_ 12 (M cosSeqL2 0))

-- The zeroth sample of the fine upper sequence sits above twelve.
--
-- 细上序列的第零个样本在十二之上。
twelve≤M0H2 : 12 ≤ℕ M cosSeqH2 0
twelve≤M0H2 = from-yes (NP._≤?_ 12 (M cosSeqH2 0))

-- Every sample of the fine lower sequence stays above twelve.
--
-- 细下序列的每个样本都在十二之上。
twelve≤ML2 : (n : ℕ) → 12 ≤ℕ M cosSeqL2 n
twelve≤ML2 n = level≤M-of cosSeqL2 12 twelve≤M0L2 n

-- Every sample of the fine upper sequence stays above twelve.
--
-- 细上序列的每个样本都在十二之上。
twelve≤MH2 : (n : ℕ) → 12 ≤ℕ M cosSeqH2 n
twelve≤MH2 n = level≤M-of cosSeqH2 12 twelve≤M0H2 n

-- Every sample of the fine lower sequence keeps the twelve-term floor.
--
-- 细下序列的每个样本都保持该十二项下界。
lo2-sample : (n : ℕ) → lo2-floor ≤ a cosSeqL2 n
lo2-sample n = cos-floor≤any q-lo2 0≤q-lo2 q-lo2≤2 12 twelve-sign twelve-one
  (M cosSeqL2 n) (twelve≤ML2 n)

-- Every sample of the fine upper sequence keeps the twelve-term
-- ceiling.
--
-- 细上序列的每个样本都保持该十二项上界。
hi2-sample : (n : ℕ) → a cosSeqH2 n ≤ hi2-ceil
hi2-sample n = cos-ceil≤any q-hi2 0≤q-hi2 q-hi2≤2 12 twelve-sign twelve-one
  (M cosSeqH2 n) (twelve≤MH2 n)

-- The wide cosine is positive at the finer lower endpoint.
--
-- 宽域余弦在更细的下端点处为正。
cosqW-lo2-pos : 0ℝ <ℝ cosqW q-lo2 0≤q-lo2 q-lo2≤2
cosqW-lo2-pos =
  <-≤ℝ-trans (0<embedℚ lo2-floor lo2-floor-pos)
    (bound≤limit cosSeqL2 lo2-floor lo2-sample)

-- The wide cosine is negative at the finer upper endpoint.
--
-- 宽域余弦在更细的上端点处为负。
cosqW-hi2-neg : cosqW q-hi2 0≤q-hi2 q-hi2≤2 <ℝ 0ℝ
cosqW-hi2-neg =
  ≤ℝ-<trans (limit≤bound cosSeqH2 hi2-ceil hi2-sample)
    (embedℚ-mono hi2-ceil 0ℚ hi2-ceil-neg)

------------------------------------------------------------------------
-- The finer bracket
--
-- 更细的区间

-- Half pi lies inside the interval whose endpoints are decided above.
--
-- 半派落在上面判定过端点的区间之内。
cosW-bracket-fine :
  (0ℝ <ℝ cosqW q-lo2 0≤q-lo2 q-lo2≤2)
    × (cosqW q-hi2 0≤q-hi2 q-hi2≤2 <ℝ 0ℝ)
cosW-bracket-fine = cosqW-lo2-pos , cosqW-hi2-neg

------------------------------------------------------------------------
-- Quantitative bounds at the fine endpoints
--
-- 细端点处的定量界

-- The twelve-term sum plus the first tail term caps the cosine at the
-- lower endpoint from above.
--
-- 十二项和加尾部首项从上方界住下端点的余弦。
lo2-top : ℚ
lo2-top = lo2-floor + cosAbs q-lo2 12

-- Every sample of the fine lower sequence stays below that cap.
--
-- 细下序列的每个样本都低于该上界。
lo2-sample-upper : (n : ℕ) → a cosSeqL2 n ≤ lo2-top
lo2-sample-upper n = cos-ceil≤any q-lo2 0≤q-lo2 q-lo2≤2 12 twelve-sign twelve-one
  (M cosSeqL2 n) (twelve≤ML2 n)

-- The cosine at the lower endpoint is positive and no larger than that
-- cap, so its magnitude is at most one part in thirty-seven million.
--
-- 下端点处的余弦为正且不超过该上界，故其量级至多约三千七百万分之一。
cosqW-lo2-bound :
  (0ℝ <ℝ cosqW q-lo2 0≤q-lo2 q-lo2≤2)
    × (cosqW q-lo2 0≤q-lo2 q-lo2≤2 ≤ℝ embedℚ lo2-top)
cosqW-lo2-bound = cosqW-lo2-pos , limit≤bound cosSeqL2 lo2-top lo2-sample-upper

-- The twelve-term sum at the upper endpoint is the rational floor there.
--
-- 上端点处的十二项和即该处的有理下界。
hi2-floor : ℚ
hi2-floor = altSum (cosAbs q-hi2) 12

-- That floor is strictly negative, decided on rational literals.
--
-- 该下界严格为负，在有理字面量上判定。
hi2-floor-neg : hi2-floor < 0ℚ
hi2-floor-neg = from-yes (RP._<?_ hi2-floor 0ℚ)

-- Every sample of the fine upper sequence stays above that floor.
--
-- 细上序列的每个样本都高于该下界。
hi2-sample-lower : (n : ℕ) → hi2-floor ≤ a cosSeqH2 n
hi2-sample-lower n = cos-floor≤any q-hi2 0≤q-hi2 q-hi2≤2 12 twelve-sign twelve-one
  (M cosSeqH2 n) (twelve≤MH2 n)

-- The cosine at the upper endpoint is negative and no smaller than that
-- floor.
--
-- 上端点处的余弦为负且不小于该下界。
cosqW-hi2-bound :
  (embedℚ hi2-floor ≤ℝ cosqW q-hi2 0≤q-hi2 q-hi2≤2)
    × (cosqW q-hi2 0≤q-hi2 q-hi2≤2 <ℝ 0ℝ)
cosqW-hi2-bound = bound≤limit cosSeqH2 hi2-floor hi2-sample-lower , cosqW-hi2-neg

-- The cap at the lower endpoint lies strictly above the ceiling at the
-- upper endpoint.
--
-- 下端点的上界严格高于上端点的上界。
hi2-ceil<lo2-floor : hi2-ceil < lo2-floor
hi2-ceil<lo2-floor = from-yes (RP._<?_ hi2-ceil lo2-floor)

-- The upper endpoint value lies below the rational floor at the lower
-- endpoint.
--
-- 上端点处的值低于下端点处的有理下界。
cosqW-hi2<lo2-floor :
  cosqW q-hi2 0≤q-hi2 q-hi2≤2 <ℝ embedℚ lo2-floor
cosqW-hi2<lo2-floor =
  ≤ℝ-<trans (limit≤bound cosSeqH2 hi2-ceil hi2-sample)
    (embedℚ-mono hi2-ceil lo2-floor hi2-ceil<lo2-floor)

-- The two endpoint values are strictly separated.
--
-- 两个端点处的值严格分离。
cosqW-hi2<lo2 : cosqW q-hi2 0≤q-hi2 q-hi2≤2 <ℝ cosqW q-lo2 0≤q-lo2 q-lo2≤2
cosqW-hi2<lo2 =
  <-≤ℝ-trans cosqW-hi2<lo2-floor
    (bound≤limit cosSeqL2 lo2-floor lo2-sample)

-- Cosine is positive strictly below the lower endpoint of the fine bracket.
--
-- 余弦在细带下端点之下为正。
cosW-pos-below : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤lo2 : q ≤ q-lo2)
               → 0ℝ <ℝ cosqW q 0≤q (≤-trans q≤lo2 q-lo2≤2)
cosW-pos-below q 0≤q q≤lo2 =
  <-≤ℝ-trans (cosqW-lo2-pos)
    (cosqW-antitone q q-lo2 0≤q 0≤q-lo2 q≤lo2 q-lo2≤2)
