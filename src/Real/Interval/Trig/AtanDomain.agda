------------------------------------------------------------------------
-- Bounds on the sampled arctangent partial sums
--
-- 采样反正切部分和的界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.AtanDomain where

open import Data.Nat using (ℕ; s<s; z<s)
open import Data.Product using (proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; ∣_∣; _≤_; _<_)
  renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; +-identityˡ; 0≤p⇒∣p∣≡p
  ; ∣p∣≡p∨∣p∣≡-p; neg-antimono-≤; ∣p+q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣; ⊔-lub
  ; ≤-<-trans; <-≤-trans; <-irrefl; <⇒≤; neg-antimono-<; +-monoˡ-<; *-identityˡ
  ; +-comm; module ≤-Reasoning)
open ≤-Reasoning
open import Data.Sum.Base using ([_,_])
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂)

open import Base.RationalRing using (0≤1; sub-shift-cancel)
open import Real using (half; embed; 0<embed; embed-mono-<; 2ℚ; 2ℚ≡1+1)
open import Real.CauchyToInterval using (centre-cauchy→realI; M)
open import Real.Interval using (module RealI)
open import Real.Interval.Arith using (_+ℝ_)
open import Real.Interval.Atan.Core using
  (atanTerm; atanTerm-zero; atanTerm-dec; atanTerm-nonNeg; altSum-bounds
  ; atanInv; atanTerm-bound; altSum-tail)
open import Real.Interval.Bounded using (m≤m+nℚ; bound)
open import Real.Interval.ContinuityClose using (neg≤-of-abs)
open import Real.Interval.Kit using
  (0≤half; strict-recip; 1-half≡half; half+half≡1; half≤1; add-le-two)
open import Real.Interval.Node using (u-hom; centre-add)
open import Real.Interval.Pi.Core using (atanPartial; atan1; sample)
open import Real.Interval.Rational using (mag; mag-≤; r≤|r|)
open import Real.Interval.Trig.PiBound using (atan1-l-zero; atan1-u-zero)
open import Real.IntervalEquiv using (l; u; centre)

------------------------------------------------------------------------
-- Pointwise bounds on the fifth partial sum
--
-- 第五部分和的逐点界

-- The alternating partial sum of the arctangent series at one stays
-- below its first term.
-- Every partial sum of the series stays below its first term.
--
-- 反正切级数在一处的交错部分和落在其首项之下。
-- 该级数的每个部分和都落在其首项之下。
atanPartial-bound : (d : ℕ) → atanPartial d ≤ 1ℚ
atanPartial-bound d =
  ≤-trans
    (proj₂ (altSum-bounds (atanTerm 1ℚ)
      (atanTerm-dec 1ℚ 0≤1 (≤-refl {1ℚ}))
      (atanTerm-nonNeg 1ℚ 0≤1) d))
    (≤-reflexive (atanTerm-zero 1ℚ))

-- Every partial sum of the series is non-negative.
--
-- 该级数的每个部分和非负。
atanPartial-nonNeg : (d : ℕ) → 0ℚ ≤ atanPartial d
atanPartial-nonNeg d =
  proj₁ (altSum-bounds (atanTerm 1ℚ)
    (atanTerm-dec 1ℚ 0≤1 (≤-refl {1ℚ}))
    (atanTerm-nonNeg 1ℚ 0≤1) d)

-- The fifth partial sum, read off the general bound.
--
-- 第五部分和，由通用界读出。
atanPartial-five≤one : atanPartial 5 ≤ 1ℚ
atanPartial-five≤one = atanPartial-bound 5

-- The same partial sum is non-negative.
--
-- 同一部分和非负。
atanPartial-five-nonNeg : 0ℚ ≤ atanPartial 5
atanPartial-five-nonNeg = atanPartial-nonNeg 5

-- Three halves written as one plus a half.
--
-- 二分之三写成一加二分之一。
three-halves-form : embed 3 * half ≡ 1ℚ + half
three-halves-form = refl

-- The partial sum stays below three halves.
--
-- 部分和落在二分之三之下。
atanPartial-five≤three-halves : atanPartial 5 ≤ embed 3 * half
atanPartial-five≤three-halves = begin
  atanPartial 5
    ≤⟨ atanPartial-five≤one ⟩
  1ℚ
    ≤⟨ m≤m+nℚ 1ℚ half 0≤half ⟩
  1ℚ + half
    ≤⟨ ≤-reflexive (sym three-halves-form) ⟩
  embed 3 * half
  ∎

------------------------------------------------------------------------
-- Endpoint bounds of atan one
--
-- atan 1 的端点界

-- Three halves minus a half is one.
--
-- 二分之三减二分之一得一。
three-halves-sub : embed 3 * half - half ≡ 1ℚ
three-halves-sub = refl

-- The lower endpoint of atan one stays below one, which is the first
-- consumer of the partial-sum bound.
--
-- atan 1 的下端点落在一之下，这是部分和界的首个消费点。
atan1-l≤one : l atan1 0 ≤ 1ℚ
atan1-l≤one = begin
  l atan1 0
    ≤⟨ ≤-reflexive (atan1-l-zero) ⟩
  atanPartial 5 + neg half
    ≤⟨ +-mono-≤ atanPartial-five≤three-halves (≤-refl { neg half }) ⟩
  embed 3 * half + neg half
    ≤⟨ ≤-reflexive (sym three-halves-sub) ⟩
  1ℚ
  ∎

-- The upper endpoint of atan one stays below three halves, since the
-- partial sum stays below one.
--
-- atan 1 的上端点落在二分之三之下，因为部分和落在一之下。
atan1-u≤three-halves : u atan1 0 ≤ embed 3 * half
atan1-u≤three-halves = begin
  u atan1 0
    ≤⟨ ≤-reflexive atan1-u-zero ⟩
  atanPartial 5 + half
    ≤⟨ +-mono-≤ atanPartial-five≤one (≤-refl { half }) ⟩
  1ℚ + half
    ≤⟨ ≤-reflexive (sym three-halves-form) ⟩
  embed 3 * half
  ∎

------------------------------------------------------------------------
-- The magnitude of atan one at the zeroth level
--
-- 一处的反正切在第零层的量级

-- Equality on the rationals implies the order, by elimination on the
-- equality itself. The library order is defined through the underlying
-- representation, so it cannot absorb an arbitrary equality proof.
--
-- 有理数上的相等蕴含序关系，按相等本身作消去。库内序经底层表示定义，无法直接吸收
-- 任意相等证明。
≡⇒≤ : ∀ {p q : ℚ} → p ≡ q → p ≤ q
≡⇒≤ refl = ≤-refl

-- A non-negative rational is bounded by its own absolute value's target:
-- non-negativity strips the bars.
--
-- 非负有理数被其绝对值本身界住：非负性脱去绝对值号。
abs-of-nonNeg : (p : ℚ) → 0ℚ ≤ p → ∣ p ∣ ≤ p
abs-of-nonNeg p 0≤p = ≡⇒≤ (0≤p⇒∣p∣≡p 0≤p)

-- The absolute value of the lower endpoint, read on the partial sum and the
-- halved negation that make it up.
--
-- 下端点的绝对值，读在组成它的部分和与半个相反数上。
abs-l-atan1 : ∣ l atan1 0 ∣ ≡ ∣ atanPartial 5 + neg half ∣
abs-l-atan1 = cong ∣_∣ atan1-l-zero

-- The same reading for the upper endpoint.
--
-- 上端点作同样的读取。
abs-u-atan1 : ∣ u atan1 0 ∣ ≡ ∣ atanPartial 5 + half ∣
abs-u-atan1 = cong ∣_∣ atan1-u-zero

-- The partial sum plus a halved negation is bounded by three halves: the
-- triangle inequality splits the sum, both pieces drop their bars by
-- non-negativity, and the two bounds add up to three halves.
--
-- 部分和加上半个相反数被二分之三界住：三角不等式拆开该和，两块由非负性脱去绝对值
-- 号，两条界相加即二分之三。
sum-l-abs≤three-halves : ∣ atanPartial 5 + neg half ∣ ≤ embed 3 * half
sum-l-abs≤three-halves = begin
  ∣ atanPartial 5 + neg half ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (atanPartial 5) (neg half) ⟩
  ∣ atanPartial 5 ∣ + ∣ neg half ∣
    ≤⟨ +-mono-≤ (abs-of-nonNeg (atanPartial 5) atanPartial-five-nonNeg)
                (≤-trans (≡⇒≤ (∣-p∣≡∣p∣ half))
                         (abs-of-nonNeg half 0≤half)) ⟩
  atanPartial 5 + half
    ≤⟨ +-mono-≤ atanPartial-five≤one (≤-refl {half}) ⟩
  1ℚ + half
    ≤⟨ ≡⇒≤ (sym three-halves-form) ⟩
  embed 3 * half
  ∎

-- The partial sum plus a half takes the same bound.
--
-- 部分和加上二分之一取同一条界。
sum-u-abs≤three-halves : ∣ atanPartial 5 + half ∣ ≤ embed 3 * half
sum-u-abs≤three-halves = begin
  ∣ atanPartial 5 + half ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (atanPartial 5) half ⟩
  ∣ atanPartial 5 ∣ + ∣ half ∣
    ≤⟨ +-mono-≤ (abs-of-nonNeg (atanPartial 5) atanPartial-five-nonNeg)
                (abs-of-nonNeg half 0≤half) ⟩
  atanPartial 5 + half
    ≤⟨ +-mono-≤ atanPartial-five≤one (≤-refl {half}) ⟩
  1ℚ + half
    ≤⟨ ≡⇒≤ (sym three-halves-form) ⟩
  embed 3 * half
  ∎

-- The absolute value of the lower endpoint is bounded by three halves.
--
-- 下端点的绝对值被二分之三界住。
atan1-l-abs≤three-halves : ∣ l atan1 0 ∣ ≤ embed 3 * half
atan1-l-abs≤three-halves =
  ≤-trans (≡⇒≤ abs-l-atan1) sum-l-abs≤three-halves

-- The absolute value of the upper endpoint is bounded by three halves.
--
-- 上端点的绝对值被二分之三界住。
atan1-u-abs≤three-halves : ∣ u atan1 0 ∣ ≤ embed 3 * half
atan1-u-abs≤three-halves =
  ≤-trans (≡⇒≤ abs-u-atan1) sum-u-abs≤three-halves

-- The magnitude of atan one at the zeroth level stays below three halves:
-- both endpoint magnitudes are below it, and the magnitude is their join.
--
-- 一处反正切在第零层的量级落在二分之三之下：两个端点的绝对值都在其下，而量级是
-- 两者的上确界。
atan1-mag≤three-halves : mag (l atan1 0) (u atan1 0) ≤ embed 3 * half
atan1-mag≤three-halves =
  ⊔-lub atan1-l-abs≤three-halves atan1-u-abs≤three-halves

-- Three halves is below two: one plus a half stays below one plus one.
--
-- 二分之三在二之下：一加二分之一落在两个一之下。
three-halves≤two : embed 3 * half ≤ 2ℚ
three-halves≤two = begin
  embed 3 * half
    ≤⟨ ≤-reflexive three-halves-form ⟩
  1ℚ + half
    ≤⟨ +-mono-≤ (≤-refl {1ℚ}) half≤1 ⟩
  1ℚ + 1ℚ
    ≤⟨ ≤-reflexive (sym 2ℚ≡1+1) ⟩
  2ℚ
  ∎

-- The magnitude of atan one at the zeroth level stays below two, which is
-- the window every doubled-argument estimate asks for.
--
-- 一处反正切在第零层的量级落在二之下，这正是每个倍角估计所要求的窗口。
atan1-mag≤two : mag (l atan1 0) (u atan1 0) ≤ 2ℚ
atan1-mag≤two = ≤-trans atan1-mag≤three-halves three-halves≤two

------------------------------------------------------------------------
-- The distance to a half on the unit interval
--
-- 单位区间内到二分之一的距离

-- Doubling the negation of a half returns the half.
--
-- 对二分之一取两次相反数还原为二分之一。
neg-neg-half : neg (neg half) ≡ half
neg-neg-half = refl

-- Subtracting a half keeps the lower bound by a half.
--
-- 减去二分之一保持二分之一的下界。
half≤p-neg-half : (p : ℚ) (0≤p : 0ℚ ≤ p) → neg half ≤ p + neg half
half≤p-neg-half p 0≤p =
  ≤-trans (≤-reflexive (sym (+-identityˡ (neg half))))
    (+-mono-≤ 0≤p (≤-refl { neg half }))

-- The distance from a point of the unit interval to a half stays within
-- a half.
--
-- 单位区间内的点到二分之一的距离不超过二分之一。
diff≤half : (p : ℚ) (0≤p : 0ℚ ≤ p) (p≤1 : p ≤ 1ℚ) → ∣ p + neg half ∣ ≤ half
diff≤half p 0≤p p≤1 =
  [_,_] {C = λ _ → ∣ p + neg half ∣ ≤ half}
    (λ |x|≡x → begin
      ∣ p + neg half ∣
        ≤⟨ ≤-reflexive |x|≡x ⟩
      p + neg half
        ≤⟨ +-mono-≤ p≤1 (≤-refl { neg half }) ⟩
      1ℚ + neg half
        ≤⟨ ≤-refl ⟩
      half
      ∎)
    (λ |x|≡-x → begin
      ∣ p + neg half ∣
        ≤⟨ ≤-reflexive |x|≡-x ⟩
      neg (p + neg half)
        ≤⟨ neg-antimono-≤ (half≤p-neg-half p 0≤p) ⟩
      neg (neg half)
        ≤⟨ ≤-reflexive neg-neg-half ⟩
      half
      ∎)
    (∣p∣≡p∨∣p∣≡-p (p + neg half))

------------------------------------------------------------------------
-- The bound of atan one
--
-- atan 1 的界

-- The upper translated point stays below three halves.
--
-- 上移后的点落在二分之三之下。
abs-u≤three-halves : (p : ℚ) (0≤p : 0ℚ ≤ p) (p≤1 : p ≤ 1ℚ)
                   → ∣ p + half ∣ ≤ embed 3 * half
abs-u≤three-halves p 0≤p p≤1 = begin
  ∣ p + half ∣
    ≤⟨ ≤-reflexive (0≤p⇒∣p∣≡p (≤-trans 0≤p (m≤m+nℚ p half 0≤half))) ⟩
  p + half
    ≤⟨ +-mono-≤ p≤1 (≤-refl { half }) ⟩
  1ℚ + half
    ≤⟨ ≤-reflexive (sym three-halves-form) ⟩
  embed 3 * half
  ∎

-- A half plus three halves plus one is three.
--
-- 二分之一加二分之三再加一得三。
half-three-one-form : half + embed 3 * half + 1ℚ ≡ embed 3
half-three-one-form = refl

-- The bound reads off the two nested endpoints.
--
-- 界由两个嵌套端点读出。
endpoints-form : bound atan1 ≡ ∣ l atan1 0 ∣ + ∣ u atan1 0 ∣ + 1ℚ
endpoints-form = refl

-- The bound of atan one stays below three, which opens the cosine
-- series domain at the arctangent of one.
--
-- atan 1 的界落在三之下，于是余弦级数在一的反正切处开启定义域。
atan1-bound : bound atan1 ≤ embed 3
atan1-bound = begin
  bound atan1
    ≤⟨ ≤-reflexive (sym endpoints-form) ⟩
  ∣ l atan1 0 ∣ + ∣ u atan1 0 ∣ + 1ℚ
    ≤⟨ +-mono-≤
        (+-mono-≤ (diff≤half (atanPartial 5) atanPartial-five-nonNeg atanPartial-five≤one)
          (abs-u≤three-halves (atanPartial 5) atanPartial-five-nonNeg atanPartial-five≤one))
        (≤-refl { 1ℚ }) ⟩
  half + embed 3 * half + 1ℚ
    ≤⟨ ≤-reflexive half-three-one-form ⟩
  embed 3
  ∎

-- The reciprocal of three, which is the first reciprocal index, is
-- strictly below one half.
--
-- 三分之一的倒数，即首个倒数下标，严格小于二分之一。
atanInv-one-lt-half : atanInv 1 < half
atanInv-one-lt-half =
  strict-recip (embed 2) (embed 3) (0<embed 1) (embed-mono-< (s<s (s<s z<s)))

-- The first series term at base one is strictly below one half.
--
-- 底数为一时的首项严格小于二分之一。
atanTerm-one-lt-half : atanTerm 1ℚ 1 < half
atanTerm-one-lt-half =
  ≤-<-trans (atanTerm-bound 1ℚ 0≤1 (≤-refl { 1ℚ }) 1) atanInv-one-lt-half

-- The tail of the arctangent series at one, from index one to five, is
-- bounded by its leading term.
--
-- 一处反正切级数自下标一到五的尾段被其首项界定。
atan-tail-bound : ∣ atanPartial 5 - atanPartial 1 ∣ ≤ atanTerm 1ℚ 1
atan-tail-bound =
  altSum-tail (atanTerm 1ℚ) (atanTerm-dec 1ℚ 0≤1 (≤-refl { 1ℚ }))
              (atanTerm-nonNeg 1ℚ 0≤1) 1 4

-- The first term is a lower bound for the negated tail difference, since the
-- absolute bound already gives the matching lower side.
--
-- 首项是尾段差取负后的下界：绝对值界本身已给出对应的下侧。
atan-tail-lower : neg (atanTerm 1ℚ 1) ≤ atanPartial 5 - atanPartial 1
atan-tail-lower = neg≤-of-abs (atanPartial 5 - atanPartial 1) (atanTerm 1ℚ 1) atan-tail-bound

-- The negated one half is a strict lower bound for the tail difference,
-- because the first term is below one half.
--
-- 负二分之一是尾段差的严格下界：首项小于二分之一。
atan-tail-lower-strict : neg half < atanPartial 5 - atanPartial 1
atan-tail-lower-strict =
  <-≤-trans (neg-antimono-< atanTerm-one-lt-half) atan-tail-lower

-- Adding the subtrahend back on the left turns a strict lower bound into a
-- strict bound below the minuend; both ends stay variables so that no
-- concrete rational is ever compared by conversion.
--
-- 在左侧加回减数，把严格下界变成对减数之前的严格界；两端保持变量，避免以判等
-- 去比较具体的有利数。
add-back-lt : (a b c : ℚ) → c < a - b → c + b < a
add-back-lt a b c c<a-b =
  <-≤-trans (+-monoˡ-< b c<a-b) (≤-reflexive (sub-shift-cancel a b))

-- The subtrahend moved back on the left gives a strict bound below the last
-- partial sum.
--
-- 把减数加回左侧，得到末项部分和之下的严格界。
atan-tail-shift : neg half + atanPartial 1 < atanPartial 5
atan-tail-shift =
  add-back-lt (atanPartial 5) (atanPartial 1) (neg half) atan-tail-lower-strict

-- The first partial sum is one: the alternating sum starts at its own first
-- term and the first arctangent term is one.
--
-- 首个部分和为一：交错和从其首项开始，而反正切首项为一。
atanPartial-one-step : atanPartial 1 ≡ atanTerm 1ℚ 0
atanPartial-one-step =
  trans (+-identityˡ (1ℚ * atanTerm 1ℚ 0)) (*-identityˡ (atanTerm 1ℚ 0))

-- Composing with the first term being one closes the value of that sum.
--
-- 与首项为一复合，收口该部分和的取值。
atanPartial-one≡one : atanPartial 1 ≡ 1ℚ
atanPartial-one≡one = trans atanPartial-one-step (atanTerm-zero 1ℚ)

-- Consequently one is below that partial sum.
--
-- 因此一落在该部分和之下。
one-≤-atanPartial-one : 1ℚ ≤ atanPartial 1
one-≤-atanPartial-one = ≤-reflexive (sym atanPartial-one≡one)

-- The negated one half plus one is one half, and one half lies below the fifth
-- partial sum, so the bound passes to one half.
--
-- 负二分之一加一等于二分之一，而二分之一落在第五部分和之下，故界落到二分之一。
half-≤-neg-half-plus-one : half ≤ neg half + 1ℚ
half-≤-neg-half-plus-one =
  ≤-reflexive (trans (+-comm (neg half) 1ℚ) 1-half≡half)

-- Replacing the dominant first partial sum by one still leaves a strict bound.
--
-- 以一代换占优的首个部分和，严格界仍成立。
shift-mono-lt : neg half + 1ℚ < atanPartial 5
shift-mono-lt =
  ≤-<-trans (+-mono-≤ (≤-refl {neg half}) one-≤-atanPartial-one) atan-tail-shift

-- Hence one half lies strictly below the fifth partial sum.
--
-- 因此二分之一严格落在第五部分和之下。
half-lt-atanPartial-five : half < atanPartial 5
half-lt-atanPartial-five = ≤-<-trans half-≤-neg-half-plus-one shift-mono-lt

-- The upper endpoint is dominated by the magnitude, and the magnitude bound
-- would therefore bound the upper endpoint by one.
--
-- 上端点被量级控制，故量级界会把上端点限制在一之内。
u-atan1≤mag : u atan1 0 ≤ mag (l atan1 0) (u atan1 0)
u-atan1≤mag =
  ≤-trans (r≤|r| (u atan1 0))
    (mag-≤ {l = l atan1 0} {u = u atan1 0} {x = u atan1 0}
          (<⇒≤ (RealI.lo atan1)) (≤-refl {u atan1 0}))

-- One half below that sum makes the sum plus one half exceed one.
--
-- 该和之上的二分之一使该和加二分之一超过一。
one-lt-shift : 1ℚ < atanPartial 5 + half
one-lt-shift =
  ≤-<-trans (≤-reflexive (sym half+half≡1)) (+-monoˡ-< half half-lt-atanPartial-five)

-- The interval's own order field carries that bound over to its upper
-- endpoint.
--
-- 区间自带的序字段把该界搬到其上端点。
one-lt-u-atan1 : 1ℚ < u atan1 0
one-lt-u-atan1 = <-≤-trans one-lt-shift (≤-reflexive (sym atan1-u-zero))

-- A magnitude bound by one would bound the upper endpoint by one.
--
-- 以一界住量级即会以一界住上端点。
u-atan1≤one : mag (l atan1 0) (u atan1 0) ≤ 1ℚ → u atan1 0 ≤ 1ℚ
u-atan1≤one h = ≤-trans u-atan1≤mag h

-- Therefore the magnitude of the arctangent interval at one cannot be bounded
-- by one: this is the negated hypothesis that the doubling step needs there.
--
-- 因此一处反正切区间的量级不可能被一界住：这正是倍角步骤在该点所需的否定前提。
atan1-mag≤one-impossible : ¬ (mag (l atan1 0) (u atan1 0) ≤ 1ℚ)
atan1-mag≤one-impossible h =
  <-irrefl refl (≤-<-trans (u-atan1≤one h) one-lt-u-atan1)

-- The upper endpoint of the doubled argument is dominated by the magnitude of
-- that doubled interval.
--
-- 二倍自变量的上端点被该二倍区间的量级控制。
u-double≤mag : u (atan1 +ℝ atan1) 0 ≤ mag (l (atan1 +ℝ atan1) 0) (u (atan1 +ℝ atan1) 0)
u-double≤mag =
  ≤-trans (r≤|r| (u (atan1 +ℝ atan1) 0))
    (mag-≤ {l = l (atan1 +ℝ atan1) 0} {u = u (atan1 +ℝ atan1) 0}
           {x = u (atan1 +ℝ atan1) 0}
          (<⇒≤ (RealI.lo (atan1 +ℝ atan1))) (≤-refl {u (atan1 +ℝ atan1) 0}))

-- Two is strictly below twice the upper endpoint, since the endpoint exceeds
-- one.
--
-- 二严格小于上端点的两倍：上端点本身超过一。
two-lt-sum-u : 1ℚ + 1ℚ < u atan1 0 + u atan1 0
two-lt-sum-u =
  <-≤-trans (+-monoˡ-< 1ℚ one-lt-u-atan1)
            (+-mono-≤ (≤-refl {u atan1 0}) (<⇒≤ one-lt-u-atan1))

-- The endpoints of a sum add, so the same bound transfers to the doubled
-- argument.
--
-- 和的端点相加，故同一界搬到二倍自变量上。
two-lt-sum-double : 1ℚ + 1ℚ < u (atan1 +ℝ atan1) 0
two-lt-sum-double =
  <-≤-trans two-lt-sum-u (≤-reflexive (sym (u-hom atan1 atan1 0)))

-- Two, written as one plus one, is strictly below that endpoint.
--
-- 写成一加一的二，严格落在该端点之下。
two-lt-double-u : 2ℚ < u (atan1 +ℝ atan1) 0
two-lt-double-u = ≤-<-trans (≤-reflexive (sym 2ℚ≡1+1)) two-lt-sum-double

-- A width-two window at the doubled argument would bound its upper endpoint by
-- two.
--
-- 二倍自变量上的宽度二窗口会把其上端点限制在二之内。
u-double≤two : mag (l (atan1 +ℝ atan1) 0) (u (atan1 +ℝ atan1) 0) ≤ 2ℚ
             → u (atan1 +ℝ atan1) 0 ≤ 2ℚ
u-double≤two h = ≤-trans u-double≤mag h

-- Therefore the doubled argument carries no width-two window either: with the
-- single-point guard this closes the constant two on both ends of the doubling
-- step, so the calibration cannot simply be kept.
--
-- 因此二倍自变量上同样没有宽度二窗口：与单点护栏合起来，倍角步骤两端的常数二
-- 都被封死，校准不能原样保留。
atan1-double-mag≤two-impossible : ¬ (mag (l (atan1 +ℝ atan1) 0) (u (atan1 +ℝ atan1) 0) ≤ 2ℚ)
atan1-double-mag≤two-impossible h =
  <-irrefl refl (≤-<-trans (u-double≤two h) two-lt-double-u)

-- The centre of the arctangent interval at one, at the base level, is the
-- fifth partial sum: the centre of a Cauchy interval is its sequence value,
-- and the base level map already reads five.
--
-- 一处反正切区间在基层上的中心即第五部分和：Cauchy 区间的中心是其序列取值，而基层
-- 的层映射读到的正是五。
centre-atan1-zero : centre atan1 0 ≡ atanPartial 5
centre-atan1-zero = centre-cauchy→realI sample 0

-- Twice the fifth partial sum, read off the general sum bound.
--
-- 第五部分和的两倍，由通用和界读出。
two-s5≤two : atanPartial 5 + atanPartial 5 ≤ 2ℚ
two-s5≤two =
  add-le-two (atanPartial 5) (atanPartial 5) atanPartial-five≤one atanPartial-five≤one

-- Hence the centre of the doubled argument at the base level is bounded by
-- two: centres add, and each summand is the fifth partial sum.
--
-- 因此二倍自变量在基层上的中心被二界住：中心相加，而两个加数都是第五部分和。
centre-double-zero≤two : centre (atan1 +ℝ atan1) 0 ≤ 2ℚ
centre-double-zero≤two =
  ≤-trans (≤-reflexive (trans (centre-add atan1 atan1 0)
                              (cong₂ (λ p q → p + q) centre-atan1-zero centre-atan1-zero)))
          two-s5≤two

-- The centre of the arctangent interval at any level is at most one: the
-- centre is read off the sequence, so the partial-sum bound applies.
--
-- 反正切区间在任意层上的中心至多为一：中心读自序列，故部分和的界适用。
centre-atan1≤one : (n : ℕ) → centre atan1 n ≤ 1ℚ
centre-atan1≤one n =
  ≤-trans (≤-reflexive (centre-cauchy→realI sample n)) (atanPartial-bound (M sample n))

-- And that centre is non-negative at every level.
--
-- 该中心在每一层上都非负。
centre-atan1-nonNeg : (n : ℕ) → 0ℚ ≤ centre atan1 n
centre-atan1-nonNeg n =
  ≤-trans (atanPartial-nonNeg (M sample n))
          (≤-reflexive (sym (centre-cauchy→realI sample n)))

-- Hence the centre of the doubled argument is at most two at every level:
-- centres add, and each summand is at most one.
--
-- 因此二倍自变量在每一层上的中心至多为二：中心相加，而两个加数各自至多一。
centre-double≤two : (n : ℕ) → centre (atan1 +ℝ atan1) n ≤ 2ℚ
centre-double≤two n =
  ≤-trans (≤-reflexive (centre-add atan1 atan1 n))
          (add-le-two (centre atan1 n) (centre atan1 n)
                        (centre-atan1≤one n) (centre-atan1≤one n))

-- That same centre is non-negative at every level.
--
-- 同一中心在每一层上都非负。
centre-double-nonNeg : (n : ℕ) → 0ℚ ≤ centre (atan1 +ℝ atan1) n
centre-double-nonNeg n =
  ≤-trans (+-mono-≤ (centre-atan1-nonNeg n) (centre-atan1-nonNeg n))
          (≤-reflexive (sym (centre-add atan1 atan1 n)))

-- Absolute value: a non-negative centre bounded by two.
--
-- 绝对值：非负的中心被二界住。
abs-centre-double≤two : (n : ℕ) → ∣ centre (atan1 +ℝ atan1) n ∣ ≤ 2ℚ
abs-centre-double≤two n =
  ≤-trans (≤-reflexive (0≤p⇒∣p∣≡p (centre-double-nonNeg n)))
          (centre-double≤two n)
