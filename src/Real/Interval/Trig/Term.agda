------------------------------------------------------------------------
-- Trigonometric terms: absolute sine and cosine coefficients
--
-- 三角通项：正弦与余弦的绝对值系数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Term where

open import Data.Nat using (ℕ; zero; suc; s≤s; z≤n; _∸_)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_; _*_ to _*ℕ_; _^_ to _^ℕ_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _*_)
open import Data.Rational.Base using (1/_; _÷_; positive)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; *-comm; *-identityʳ; *-identityˡ; <⇒≤
  ; *-assoc; *-zeroˡ; *-zeroʳ; *-inverseˡ; positive⁻¹; 1/pos⇒pos)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; subst; trans; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0<1)
open import Real using
  (embed; 0<embed; embed-mono-≤; 2ℚ; half; ε; embed-*-hom; 0≤embed; embed1≡1)
open import Real.IntervalEquiv using (1≤embed-suc; recip≤1; recipPow2)
open import Real.Interval.Atan.Core using
  (idx; idx-suc; atanInv; qpow; qpow-nonNeg; qpow-le-one)
open import Real.Interval.Atan.PowBridge using (powQ-qpow)
open import Real.Interval.Exp.Core using
  (term; term-suc; term-nonNeg; div-suc-nonNeg; sucNonZero)
open import Real.Interval.Exp.Factorial using
  (prod; prod-suc; prod-pos; invProd; invProd-nonNeg; term-factorial)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; recip-antitone; recipPow2-bound; embed-suc∸1; 0≤recipPow2
  ; half≤1; 0≤half; powQ-nonNeg)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎; _≤⟨_⟩≤⟨_⟩<[_]; _≤⟨_⟩<[_])
open import Real.Interval.Rational using (powQ; powQ-suc; ÷-cancel)
open import Real.Interval.Trig.FactDecay using (prod-nonNeg)
open import Real.Interval.WeakArith using (half*recipPow2)

------------------------------------------------------------------------
-- The reciprocal of a positive increment is non-negative
--
-- 正增量的倒数非负

-- Dividing one by an embedded successor keeps a positive value; the
-- positivity evidence is the same term that the quotient itself carries,
-- so no instance is rebuilt.
--
-- 用嵌入的后继除一保持正值；此处正性证据与商自身携带的是同一段文本，
-- 因此不重建实例。
recip-suc-nonNeg : (k : ℕ) → 0ℚ ≤ 1/_ (embed (suc k)) {{sucNonZero k}}
recip-suc-nonNeg k =
  <⇒≤ (positive⁻¹ (1/_ (embed (suc k)) {{sucNonZero k}})
        {{1/pos⇒pos (embed (suc k)) {{positive (0<embed k)}}}})

------------------------------------------------------------------------
-- Quotients by a positive increment are at most one
--
-- 除以正增量之商不大于一

-- The increment quotient q/(k+1) is a product of q with a reciprocal
-- that is itself at most one; monotonicity of multiplication then bounds
-- the quotient by one.
--
-- 增量商 q/(k+1) 是 q 与一个不大的倒数之积；乘法的单调性随即把该商
-- 压在一以内。
quot≤one : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (k : ℕ)
         → _÷_ q (embed (suc k)) {{sucNonZero k}} ≤ 1ℚ
quot≤one q 0≤q q≤1 k =
  subst (λ z → q * (1/_ (embed (suc k)) {{sucNonZero k}}) ≤ z)
        (*-identityˡ 1ℚ)
    (*-mono-≤-nonNeg {a = q} {a' = 1ℚ}
                      {b = 1/_ (embed (suc k)) {{sucNonZero k}}} {b' = 1ℚ}
      0≤q
      q≤1
      (recip-suc-nonNeg k)
      (recip≤1 (embed (suc k)) (1≤embed-suc k) (sucNonZero k)))

------------------------------------------------------------------------
-- Exponential terms decrease on the unit interval
--
-- 指数通项在单位区间上递减

-- The exponent series terms decrease for q in the unit interval, because
-- each step multiplies by an increment quotient that is at most one.
--
-- 对单位区间内的 q，指数级数通项递减，因为每一步只乘一个不大于一的
-- 增量商。
term-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (k : ℕ)
         → term q (suc k) ≤ term q k
term-dec q 0≤q q≤1 k =
  subst (λ z → z ≤ term q k) (sym (term-suc q k))
    (subst (λ z → term q k * (_÷_ q (embed (suc k)) {{sucNonZero k}}) ≤ z)
           (*-identityʳ (term q k))
      (*-mono-≤-nonNeg {a = term q k} {a' = term q k}
                        {b = _÷_ q (embed (suc k)) {{sucNonZero k}}} {b' = 1ℚ}
        (term-nonNeg q 0≤q k)
        (≤-refl {term q k})
        (div-suc-nonNeg q 0≤q k)
        (quot≤one q 0≤q q≤1 k)))

-- Two consecutive decrease steps compose, which is the shape both the
-- sine and the cosine coefficients need.
--
-- 两次相邻递减复合，正是正弦与余弦系数所需的形状。
term-dec-two : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (k : ℕ)
             → term q (suc (suc k)) ≤ term q k
term-dec-two q 0≤q q≤1 k =
  ≤-trans (term-dec q 0≤q q≤1 (suc k)) (term-dec q 0≤q q≤1 k)

------------------------------------------------------------------------
-- Absolute coefficients of sine and cosine
--
-- 正弦与余弦的绝对值系数

-- The sine coefficients are the exponential terms at odd indices, and
-- the cosine coefficients at even ones; alternating partial sums of
-- these sequences are the sine and cosine series.
--
-- 正弦系数取指数通项的奇下标，余弦系数取偶下标；这两列序列的交错部分和
-- 即正弦与余弦级数。
sinAbs : ℚ → ℕ → ℚ
sinAbs q n = term q (idx n)

-- The even index is defined by its own recursion so that a successor
-- step is visible definitionally, which the cosine coefficients need for
-- their decrease proof.
--
-- 偶下标按其自身的递归定义，使后继步在定义意义上可见；余弦系数的递减
-- 证明正需要这一点。
cosIdx : ℕ → ℕ
cosIdx zero = zero
cosIdx (suc n) = suc (suc (cosIdx n))

-- The cosine coefficients take the same term at the even indices.
--
-- 余弦系数在偶下标处取同一个通项。
cosAbs : ℚ → ℕ → ℚ
cosAbs q n = term q (cosIdx n)

-- Sine coefficients decrease in the index, two odd steps at a time.
--
-- 正弦系数随下标递减，每步跨两个奇下标。
sinAbs-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
           → sinAbs q (suc n) ≤ sinAbs q n
sinAbs-dec q 0≤q q≤1 n =
  subst (λ z → term q z ≤ term q (idx n)) (sym (idx-suc n))
    (term-dec-two q 0≤q q≤1 (idx n))

-- Cosine coefficients decrease for the same reason, read at the even
-- indices.
--
-- 余弦系数出于同一理由递减，只是读在偶下标上。
cosAbs-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
           → cosAbs q (suc n) ≤ cosAbs q n
cosAbs-dec q 0≤q q≤1 n = term-dec-two q 0≤q q≤1 (cosIdx n)

------------------------------------------------------------------------
-- Cosine coefficients decrease from the first index on
--
-- 余弦系数从一下标起递减

-- A quotient by an increment is at most one as soon as the numerator
-- stays below that increment; the unit interval case is the special case
-- with increment at least one.
--
-- 只要分子不高于增量，除以该增量之商即不大于一；单位区间情形是增量
-- 至少为一的特例。
quot-le-suc : (q : ℚ) (0≤q : 0ℚ ≤ q) (k : ℕ) (q≤k : q ≤ embed (suc k))
            → _÷_ q (embed (suc k)) {{sucNonZero k}} ≤ 1ℚ
quot-le-suc q 0≤q k q≤k =
  ≤-trans
    (*-mono-≤-nonNeg {a = q} {a' = embed (suc k)}
      {b = 1/_ (embed (suc k)) {{sucNonZero k}}}
      {b' = 1/_ (embed (suc k)) {{sucNonZero k}}}
      0≤q q≤k (recip-suc-nonNeg k) (≤-refl))
    (≤-reflexive (trans (*-comm (embed (suc k)) (1/_ (embed (suc k)) {{sucNonZero k}}))
                        (*-inverseˡ (embed (suc k)) {{sucNonZero k}})))

-- A single step of the exponential terms decreases once the base stays
-- below the increment of that step, which weakens the unit interval
-- premise of the standard decrease.
--
-- 只要底数不高于该步的增量，指数通项的单步即递减；这放宽了标准递减
-- 的单位区间前提。
term-dec-of : (q : ℚ) (0≤q : 0ℚ ≤ q) (k : ℕ) (q≤k : q ≤ embed (suc k))
            → term q (suc k) ≤ term q k
term-dec-of q 0≤q k q≤k =
  subst (λ z → z ≤ term q k) (sym (term-suc q k))
    (subst (λ z → term q k * (_÷_ q (embed (suc k)) {{sucNonZero k}}) ≤ z)
           (*-identityʳ (term q k))
      (*-mono-≤-nonNeg {a = term q k} {a' = term q k}
                        {b = _÷_ q (embed (suc k)) {{sucNonZero k}}} {b' = 1ℚ}
        (term-nonNeg q 0≤q k)
        (≤-refl {term q k})
        (div-suc-nonNeg q 0≤q k)
        (quot-le-suc q 0≤q k q≤k)))

-- A base at most two lies below the third denominator of the cosine
-- step, and below the fourth.
--
-- 不超过二的底数落在余弦步的第三个分母之下，也落在第四个之下。
tail-bound-three : (q : ℚ) (q≤2 : q ≤ 2ℚ) (j : ℕ)
                 → q ≤ embed (suc (suc (suc (cosIdx j))))
tail-bound-three q q≤2 j =
  ≤-trans q≤2
    (embed-mono-≤ {m = 2} {n = suc (suc (suc (cosIdx j)))}
      (s≤s (s≤s (z≤n {suc (cosIdx j)}))))

-- A base at most two also lies below the fourth denominator, one step
-- beyond the third.
--
-- 不超过二的底数也落在第四个分母之下，比第三个分母再远一步。
tail-bound-four : (q : ℚ) (q≤2 : q ≤ 2ℚ) (j : ℕ)
                → q ≤ embed (suc (suc (suc (suc (cosIdx j)))))
tail-bound-four q q≤2 j =
  ≤-trans q≤2
    (embed-mono-≤ {m = 2} {n = suc (suc (suc (suc (cosIdx j))))}
      (s≤s (s≤s (z≤n {suc (suc (cosIdx j))}))))

-- Cosine coefficients decrease between consecutive even indices once the
-- first step is skipped; the head is exempt because the ratio there is
-- q squared over two, which exceeds one beyond the square root of two.
--
-- 跳过首步之后，余弦系数在相邻偶下标之间递减；首步不受此限，因为该处
-- 的比值为二的平方分之底数平方，底数超过根号二即大于一。
cosAbs-tail-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j : ℕ)
                → cosAbs q (suc (suc j)) ≤ cosAbs q (suc j)
cosAbs-tail-dec q 0≤q q≤2 j =
  ≤-trans
    (term-dec-of q 0≤q (suc (suc (suc (cosIdx j))))
      (tail-bound-four q q≤2 j))
    (term-dec-of q 0≤q (suc (suc (cosIdx j)))
      (tail-bound-three q q≤2 j))

-- Sine coefficients are non-negative, being terms of a non-negative base.
--
-- 正弦系数非负，因为它是非负底数的通项。
sinAbs-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (n : ℕ) → 0ℚ ≤ sinAbs q n
sinAbs-nonNeg q 0≤q n = term-nonNeg q 0≤q (idx n)

-- Cosine coefficients are non-negative at the even indices.
--
-- 余弦系数在偶下标上非负。
cosAbs-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (n : ℕ) → 0ℚ ≤ cosAbs q n
cosAbs-nonNeg q 0≤q n = term-nonNeg q 0≤q (cosIdx n)

------------------------------------------------------------------------
-- Geometric contraction of the cosine coefficients
--
-- 余弦系数的几何收缩

-- A reciprocal of an embedded successor is written through this shorthand
-- so that the constant factors below stay readable.
--
-- 嵌入后继的倒数用此简写表示，使下面的常数因子保持可读。
incRecip : ℕ → ℚ
incRecip k = 1/_ (embed (suc k)) {{sucNonZero k}}

-- The two contraction constants are the reciprocals of three and of four;
-- their product against a factor two is exactly one third.
--
-- 两个收缩常数是三与四的倒数；它们与因子二的乘积恰为三分之一。
cosStep-third : ℚ
cosStep-third = incRecip 2

-- The fourth reciprocal, one step beyond the third, enters the second
-- increment of every cosine step.
--
-- 第四个倒数比第三个再远一步，进入每个余弦步的第二个增量。
cosStep-fourth : ℚ
cosStep-fourth = incRecip 3

-- Both contraction constants are non-negative, as reciprocals of positive
-- increments.
--
-- 两个收缩常数非负，因为它们是正增量的倒数。
cosStep-third-nonNeg : 0ℚ ≤ cosStep-third
cosStep-third-nonNeg = recip-suc-nonNeg 2

-- The fourth reciprocal is non-negative for the same reason.
--
-- 第四个倒数出于同一理由非负。
cosStep-fourth-nonNeg : 0ℚ ≤ cosStep-fourth
cosStep-fourth-nonNeg = recip-suc-nonNeg 3

-- Twice the third reciprocal is non-negative, which the first factor of a
-- cosine step carries as its bound.
--
-- 第三个倒数的两倍非负，余弦步的第一个因子以此为界。
cosStep-two-third-nonNeg : 0ℚ ≤ 2ℚ * cosStep-third
cosStep-two-third-nonNeg =
  *-mono-≤-nonNeg {a = 0ℚ} {a' = 2ℚ} {b = cosStep-third} {b' = cosStep-third}
    (≤-reflexive (sym (*-zeroˡ 0ℚ))) (<⇒≤ (0<embed 1)) cosStep-third-nonNeg (≤-refl)

-- An index two steps beyond a cosine index stays above three, and three
-- steps beyond stays above four; these are the denominators of the two
-- increment quotients.
--
-- 余弦下标再远两步仍在三以上，再远三步仍在四以上；这两个数正是两个增量商
-- 的分母。
cosStep-den-three : (c : ℕ) → embed 3 ≤ embed (suc (suc (suc c)))
cosStep-den-three c =
  embed-mono-≤ {m = 3} {n = suc (suc (suc c))}
    (s≤s (s≤s (s≤s (z≤n {c}))))

-- The fourth denominator bound is the same successor count, one step longer than the third.
--
-- 第四个分母界是同样的后继计数，只比第三个多一步。
cosStep-den-four : (c : ℕ) → embed 4 ≤ embed (suc (suc (suc (suc c))))
cosStep-den-four c =
  embed-mono-≤ {m = 4} {n = suc (suc (suc (suc c)))}
    (s≤s (s≤s (s≤s (s≤s (z≤n {c})))))

-- Their reciprocals therefore fall below the two contraction constants.
--
-- 二者的倒数于是落在两个收缩常数之下。
cosStep-recip-three : (c : ℕ) → incRecip (suc (suc c)) ≤ cosStep-third
cosStep-recip-three c =
  recip-antitone {a = embed (suc 2)} {b = embed (suc (suc (suc c)))}
    (0<embed 2) (cosStep-den-three c)

-- Its reciprocal falls below the fourth contraction constant for the same antitony.
--
-- 其倒数出于同一反单调性落在第四个收缩常数之下。
cosStep-recip-four : (c : ℕ) → incRecip (suc (suc (suc c))) ≤ cosStep-fourth
cosStep-recip-four c =
  recip-antitone {a = embed (suc 3)} {b = embed (suc (suc (suc (suc c))))}
    (0<embed 3) (cosStep-den-four c)

-- A base at most two turns the two increment quotients into twice the
-- reciprocals, and monotonicity of multiplication bounds each quotient by
-- two thirds and by one half respectively.
--
-- 底数不超过二时，两个增量商化为两个倒数的两倍；乘法的单调性随即把二者
-- 分别界在三分之二与二分之一以内。
cosStep-ratio-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (c : ℕ)
  → _÷_ q (embed (suc (suc (suc c)))) {{sucNonZero (suc (suc c))}} ≤ 2ℚ * cosStep-third
cosStep-ratio-three q 0≤q q≤2 c =
  *-mono-≤-nonNeg {a = q} {a' = 2ℚ} {b = incRecip (suc (suc c))} {b' = cosStep-third}
    0≤q q≤2 (recip-suc-nonNeg (suc (suc c))) (cosStep-recip-three c)

-- The second quotient obeys the same two-sided product bound, with the fourth constant.
--
-- 第二个商服从同样的双边乘积界，只是换用第四个常数。
cosStep-ratio-four : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (c : ℕ)
  → _÷_ q (embed (suc (suc (suc (suc c))))) {{sucNonZero (suc (suc (suc c)))}} ≤ 2ℚ * cosStep-fourth
cosStep-ratio-four q 0≤q q≤2 c =
  *-mono-≤-nonNeg {a = q} {a' = 2ℚ} {b = incRecip (suc (suc (suc c)))} {b' = cosStep-fourth}
    0≤q q≤2 (recip-suc-nonNeg (suc (suc (suc c)))) (cosStep-recip-four c)

-- The first factor of the cosine pair grows by at most the bound of its
-- quotient, the remaining factor of the term being non-negative.
--
-- 余弦对的第一因子至多按其余商的界增长，通项的另一因子非负。
cosStep-first : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (c : ℕ)
  → term q (suc (suc c)) * _÷_ q (embed (suc (suc (suc c)))) {{sucNonZero (suc (suc c))}}
    ≤ term q (suc (suc c)) * (2ℚ * cosStep-third)
cosStep-first q 0≤q q≤2 c =
  *-mono-≤-nonNeg {a = term q (suc (suc c))} {a' = term q (suc (suc c))}
    {b = _÷_ q (embed (suc (suc (suc c))))} {b' = 2ℚ * cosStep-third}
    (term-nonNeg q 0≤q (suc (suc c))) (≤-refl)
    (div-suc-nonNeg q 0≤q (suc (suc c))) (cosStep-ratio-three q 0≤q q≤2 c)

-- Twice the third reciprocal, multiplied by the term itself, stays
-- non-negative; this is the factor that the second quotient multiplies.
--
-- 第三个倒数的两倍与通项之积仍非负；这正是第二个商所乘的因子。
cosStep-half-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (c : ℕ)
  → 0ℚ ≤ term q (suc (suc c)) * (2ℚ * cosStep-third)
cosStep-half-nonNeg q 0≤q c =
  ≤-trans (≤-reflexive (sym (*-zeroʳ 0ℚ)))
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = term q (suc (suc c))}
      {b = 0ℚ} {b' = 2ℚ * cosStep-third}
      (≤-refl {0ℚ}) (term-nonNeg q 0≤q (suc (suc c))) (≤-refl {0ℚ})
      cosStep-two-third-nonNeg)

-- The second factor likewise grows by at most the bound of its quotient.
--
-- 第二个因子同样至多按其商的界增长。
cosStep-second : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (c : ℕ)
  → (term q (suc (suc c)) * (2ℚ * cosStep-third))
      * _÷_ q (embed (suc (suc (suc (suc c))))) {{sucNonZero (suc (suc (suc c)))}}
    ≤ (term q (suc (suc c)) * (2ℚ * cosStep-third)) * (2ℚ * cosStep-fourth)
cosStep-second q 0≤q q≤2 c =
  *-mono-≤-nonNeg {a = term q (suc (suc c)) * (2ℚ * cosStep-third)}
    {a' = term q (suc (suc c)) * (2ℚ * cosStep-third)}
    {b = _÷_ q (embed (suc (suc (suc (suc c)))))} {b' = 2ℚ * cosStep-fourth}
    (cosStep-half-nonNeg q 0≤q c) (≤-refl)
    (div-suc-nonNeg q 0≤q (suc (suc (suc c)))) (cosStep-ratio-four q 0≤q q≤2 c)

-- The product of the two contraction constants is one third, so the two
-- factor bounds compose into a single factor of one third.
--
-- 两个收缩常数之积为三分之一，故两个因子界复合成单一的三分之一因子。
cosStep-num : (2ℚ * cosStep-third) * (2ℚ * cosStep-fourth) ≡ cosStep-third
cosStep-num = refl

-- Folding the association of the two bounds keeps the term as the outer factor.
--
-- 折叠两个界的结合顺序，使通项保持为最外层因子。
cosStep-fold : (q : ℚ) (c : ℕ)
  → (term q (suc (suc c)) * (2ℚ * cosStep-third)) * (2ℚ * cosStep-fourth)
    ≡ term q (suc (suc c)) * cosStep-third
cosStep-fold q c =
  trans (*-assoc (term q (suc (suc c))) (2ℚ * cosStep-third) (2ℚ * cosStep-fourth))
        (cong (λ z → term q (suc (suc c)) * z) cosStep-num)

-- The product of the term with its first increment quotient is non-negative, as both factors are.
--
-- 通项与其第一个增量商之积非负，因为两个因子都非负。
cosStep-outer-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (c : ℕ)
  → 0ℚ ≤ term q (suc (suc c)) * _÷_ q (embed (suc (suc (suc c)))) {{sucNonZero (suc (suc c))}}
cosStep-outer-nonNeg q 0≤q c =
  ≤-trans (≤-reflexive (sym (*-zeroʳ 0ℚ)))
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = term q (suc (suc c))} {b = 0ℚ}
      {b' = _÷_ q (embed (suc (suc (suc c)))) {{sucNonZero (suc (suc c))}}}
      (≤-refl {0ℚ}) (term-nonNeg q 0≤q (suc (suc c))) (≤-refl {0ℚ})
      (div-suc-nonNeg q 0≤q (suc (suc c))))

-- One cosine step contracts by one third once the first step is skipped;
-- the two quotient bounds carry the step and the constant fold closes it.
--
-- 跳过错首步之后，余弦的单步按三分之一收缩；两个商界承担该步，常数折叠
-- 收口。
cosStep-term : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤c : q ≤ 2ℚ) (c : ℕ)
  → term q (suc (suc (suc (suc c)))) ≤ term q (suc (suc c)) * cosStep-third
cosStep-term q 0≤q q≤2 c =
  begin≤ (term q (suc (suc (suc (suc c)))))
    ≤⟨ *-mono-≤-nonNeg
         {a = term q (suc (suc c)) * _÷_ q (embed (suc (suc (suc c)))) {{sucNonZero (suc (suc c))}}}
         {a' = term q (suc (suc c)) * (2ℚ * cosStep-third)}
         {b = _÷_ q (embed (suc (suc (suc (suc c))))) {{sucNonZero (suc (suc (suc c)))}}}
         {b' = _÷_ q (embed (suc (suc (suc (suc c))))) {{sucNonZero (suc (suc (suc c)))}}}
         (cosStep-outer-nonNeg q 0≤q c)
         (cosStep-first q 0≤q q≤2 c)
         (div-suc-nonNeg q 0≤q (suc (suc (suc c))))
         (≤-refl) ⟩
         (term q (suc (suc c)) * (2ℚ * cosStep-third))
           * _÷_ q (embed (suc (suc (suc (suc c))))) {{sucNonZero (suc (suc (suc c)))}}
    ≤⟨ cosStep-second q 0≤q q≤2 c ⟩
         (term q (suc (suc c)) * (2ℚ * cosStep-third)) * (2ℚ * cosStep-fourth)
    ≈⟨ cosStep-fold q c ⟩
         term q (suc (suc c)) * cosStep-third
    ≤∎

-- Read through the cosine coefficients, this is the contraction of the
-- wide-domain cosine: one pair shrinks by one third per step beyond zero.
--
-- 经由余弦系数读取，这就是宽域余弦的收缩：每跨一步，一对系数按三分之一
-- 缩小。
cosAbs-step : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j : ℕ)
  → cosAbs q (suc (suc j)) ≤ cosAbs q (suc j) * cosStep-third
cosAbs-step q 0≤q q≤2 j = cosStep-term q 0≤q q≤2 (cosIdx j)

-- A power absorbs one more factor on the right after commuting it, which states the exponent shift.
--
-- 一个幂在右侧吸收多一个因子（先交换位置），这就是指数的平移。
cosGeo-shift : (j : ℕ) → powQ cosStep-third j * cosStep-third ≡ powQ cosStep-third (suc j)
cosGeo-shift j = trans (*-comm (powQ cosStep-third j) cosStep-third) (sym (powQ-suc cosStep-third j))

-- A fold of an association step and a step identity, stated once.
--
-- 把结合步与步进等式折叠一次的通用形式。
fold-step : (C s : ℚ) (X : ℕ → ℚ)
  → ((d : ℕ) → X d * s ≡ X (suc d))
  → (d : ℕ) → (C * X d) * s ≡ C * X (suc d)
fold-step C s X step d =
  trans (*-assoc C (X d) s) (cong (C *_) (step d))

-- The fold is the association step followed by the exponent shift; both
-- halves are two-step equalities, so the composite stays short.
--
-- 折叠即先作结合步、再使指数平移；两半各为两步等式，复合后仍保持简短。
cosGeo-fold : (q : ℚ) (j : ℕ)
  → (cosAbs q 1 * powQ cosStep-third j) * cosStep-third
    ≡ cosAbs q 1 * powQ cosStep-third (suc j)
cosGeo-fold q j =
  fold-step (cosAbs q 1) cosStep-third (powQ cosStep-third) cosGeo-shift j

-- Iterating the contraction gives a geometric bound: from the first pair
-- on, the cosine coefficients sit below the first pair times one third to
-- the pair index.
--
-- 迭代收缩给出几何界：自首对起，余弦系数落在首对乘以三分之一的对次幂之下。
cosAbs-geo : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j : ℕ)
           → cosAbs q (suc j) ≤ cosAbs q 1 * powQ cosStep-third j
cosAbs-geo q 0≤q q≤2 zero =
  ≤-reflexive (sym (*-identityʳ (cosAbs q 1)))
cosAbs-geo q 0≤q q≤2 (suc j) =
  begin≤ (cosAbs q (suc (suc j)))
    ≤⟨ cosAbs-step q 0≤q q≤2 j ⟩
         cosAbs q (suc j) * cosStep-third
    ≤⟨ *-mono-≤-nonNeg {a = cosAbs q (suc j)}
         {a' = cosAbs q 1 * powQ cosStep-third j}
         {b = cosStep-third} {b' = cosStep-third}
         (cosAbs-nonNeg q 0≤q (suc j))
         (cosAbs-geo q 0≤q q≤2 j)
         cosStep-third-nonNeg (≤-refl) ⟩
         (cosAbs q 1 * powQ cosStep-third j) * cosStep-third
    ≈⟨ cosGeo-fold q j ⟩
         cosAbs q 1 * powQ cosStep-third (suc j)
    ≤∎

------------------------------------------------------------------------
-- Cosine coefficients contract by half up to the bound three
--
-- 余弦系数在三的界内按二分之一收缩

-- A quotient by the third increment sits below the reciprocal of five once
-- the cosine index has reached two, so the base bound three still lands on
-- the same contraction constant.
--
-- 余弦下标达到二之后，除以第三个增量之商落在五的倒数之下，故底数界三
-- 仍落在同一个收缩常数上。
cosHalf-recip-three : (c : ℕ) → 2 ≤ℕ c → incRecip (suc (suc c)) ≤ incRecip 4
cosHalf-recip-three c c≥2 =
  recip-antitone {a = embed 5} {b = embed (suc (suc (suc c)))}
    (0<embed 4) (embed-mono-≤ {m = 5} {n = suc (suc (suc c))}
      (s≤s (s≤s (s≤s c≥2))))

-- The fourth increment obeys the same antitony against the reciprocal of
-- six, one denominator step beyond the third.
--
-- 第四个增量对六的倒数服从同样的反单调性，只比第三个多一步分母。
cosHalf-recip-four : (c : ℕ) → 2 ≤ℕ c → incRecip (suc (suc (suc c))) ≤ incRecip 5
cosHalf-recip-four c c≥2 =
  recip-antitone {a = embed 6} {b = embed (suc (suc (suc (suc c))))}
    (0<embed 5) (embed-mono-≤ {m = 6} {n = suc (suc (suc (suc c)))}
      (s≤s (s≤s (s≤s (s≤s c≥2)))))

-- The first quotient of a cosine pair is a base below three multiplied by
-- that reciprocal, hence at most three fifths.
--
-- 余弦对的首商是三以下的底数与该倒数之积，故不超过五分之三。
cosHalf-ratio-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (c : ℕ) → 2 ≤ℕ c
  → _÷_ q (embed (suc (suc (suc c)))) {{sucNonZero (suc (suc c))}}
    ≤ embed 3 * incRecip 4
cosHalf-ratio-three q 0≤q q≤3 c c≥2 =
  *-mono-≤-nonNeg {a = q} {a' = embed 3} {b = incRecip (suc (suc c))} {b' = incRecip 4}
    0≤q q≤3 (recip-suc-nonNeg (suc (suc c))) (cosHalf-recip-three c c≥2)

-- The second quotient carries the same base bound against the reciprocal
-- of six, which is looser than the fifth reciprocal it multiplies.
--
-- 第二商以同一底数界对六的倒数，这一界宽于它所乘的五的倒数。
cosHalf-ratio-four : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (c : ℕ) → 2 ≤ℕ c
  → _÷_ q (embed (suc (suc (suc (suc c))))) {{sucNonZero (suc (suc (suc c)))}}
    ≤ embed 5 * incRecip 5
cosHalf-ratio-four q 0≤q q≤3 c c≥2 =
  *-mono-≤-nonNeg {a = q} {a' = embed 5} {b = incRecip (suc (suc (suc c)))} {b' = incRecip 5}
    0≤q
    (≤-trans q≤3 (embed-mono-≤ {m = 3} {n = 5} (s≤s (s≤s (s≤s (z≤n {suc (suc zero)}))))))
    (recip-suc-nonNeg (suc (suc (suc c))))
    (cosHalf-recip-four c c≥2)

-- Three fifths against five sixths is one half, so the two quotient bounds
-- compose into a single factor of one half.
--
-- 五分之三乘以六分之五为二分之一，故两个商界复合成单一的二分之一因子。
cosHalf-num : (embed 3 * incRecip 4) * (embed 5 * incRecip 5) ≡ half
cosHalf-num = refl

-- Folding the association of the two bounds keeps the term as the outer
-- factor.
--
-- 折叠两个界的结合顺序，使通项保持为最外层因子。
cosHalf-fold : (q : ℚ) (c : ℕ)
  → (term q (suc (suc c)) * (embed 3 * incRecip 4)) * (embed 5 * incRecip 5)
    ≡ term q (suc (suc c)) * half
cosHalf-fold q c =
  trans (*-assoc (term q (suc (suc c))) (embed 3 * incRecip 4) (embed 5 * incRecip 5))
        (cong (λ z → term q (suc (suc c)) * z) cosHalf-num)

-- Three fifths is non-negative, as the product of a positive embedding and
-- a positive reciprocal.
--
-- 五分之三非负，因为它是正嵌入与正倒数之积。
cosHalf-const-nonNeg : 0ℚ ≤ embed 3 * incRecip 4
cosHalf-const-nonNeg =
  *-mono-≤-nonNeg {a = 0ℚ} {a' = embed 3} {b = 0ℚ} {b' = incRecip 4}
    (≤-reflexive (sym (*-zeroˡ 0ℚ))) (<⇒≤ (0<embed 2)) (≤-refl {0ℚ}) (recip-suc-nonNeg 4)

-- The term scaled by three fifths stays non-negative, which the second
-- quotient multiplies as its bound.
--
-- 以五分之三缩放的通项仍非负，第二商即以它为界而乘之。
cosHalf-outer-const-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (c : ℕ)
  → 0ℚ ≤ term q (suc (suc c)) * (embed 3 * incRecip 4)
cosHalf-outer-const-nonNeg q 0≤q c =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = term q (suc (suc c))} {b = 0ℚ}
      {b' = embed 3 * incRecip 4}
      (≤-refl {0ℚ}) (term-nonNeg q 0≤q (suc (suc c))) (≤-refl {0ℚ})
      cosHalf-const-nonNeg)

-- The first factor of the cosine pair grows at most by its quotient
-- bound, the term factor being non-negative.
--
-- 余弦对的第一因子至多按其商界增长，通项因子非负。
cosHalf-first : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (c : ℕ) → 2 ≤ℕ c
  → term q (suc (suc c)) * _÷_ q (embed (suc (suc (suc c)))) {{sucNonZero (suc (suc c))}}
    ≤ term q (suc (suc c)) * (embed 3 * incRecip 4)
cosHalf-first q 0≤q q≤3 c c≥2 =
  *-mono-≤-nonNeg {a = term q (suc (suc c))} {a' = term q (suc (suc c))}
    {b = _÷_ q (embed (suc (suc (suc c)))) {{sucNonZero (suc (suc c))}}}
    {b' = embed 3 * incRecip 4}
    (term-nonNeg q 0≤q (suc (suc c))) (≤-refl)
    (div-suc-nonNeg q 0≤q (suc (suc c))) (cosHalf-ratio-three q 0≤q q≤3 c c≥2)

-- The second quotient multiplies the scaled term without changing the
-- outer factor, so its own bound closes the step.
--
-- 第二商乘在缩放后的通项上而不改外层因子，其自身的界随即收口该步。
cosHalf-second : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (c : ℕ) → 2 ≤ℕ c
  → (term q (suc (suc c)) * (embed 3 * incRecip 4))
      * _÷_ q (embed (suc (suc (suc (suc c))))) {{sucNonZero (suc (suc (suc c)))}}
    ≤ (term q (suc (suc c)) * (embed 3 * incRecip 4)) * (embed 5 * incRecip 5)
cosHalf-second q 0≤q q≤3 c c≥2 =
  *-mono-≤-nonNeg {a = term q (suc (suc c)) * (embed 3 * incRecip 4)}
    {a' = term q (suc (suc c)) * (embed 3 * incRecip 4)}
    {b = _÷_ q (embed (suc (suc (suc (suc c))))) {{sucNonZero (suc (suc (suc c)))}}}
    {b' = embed 5 * incRecip 5}
    (cosHalf-outer-const-nonNeg q 0≤q c) (≤-refl)
    (div-suc-nonNeg q 0≤q (suc (suc (suc c)))) (cosHalf-ratio-four q 0≤q q≤3 c c≥2)

-- One cosine step contracts by one half from index two on; the two
-- quotient bounds carry the step and the constant fold closes it.
--
-- 自下标二起余弦单步按二分之一收缩；两个商界承担该步，常数折叠收口。
cosStep-term-half : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (c : ℕ) → 2 ≤ℕ c
  → term q (suc (suc (suc (suc c)))) ≤ term q (suc (suc c)) * half
cosStep-term-half q 0≤q q≤3 c c≥2 =
  begin≤ (term q (suc (suc (suc (suc c)))))
    ≤⟨ *-mono-≤-nonNeg
         {a = term q (suc (suc c)) * _÷_ q (embed (suc (suc (suc c)))) {{sucNonZero (suc (suc c))}}}
         {a' = term q (suc (suc c)) * (embed 3 * incRecip 4)}
         {b = _÷_ q (embed (suc (suc (suc (suc c))))) {{sucNonZero (suc (suc (suc c)))}}}
         {b' = _÷_ q (embed (suc (suc (suc (suc c))))) {{sucNonZero (suc (suc (suc c)))}}}
         (cosStep-outer-nonNeg q 0≤q c)
         (cosHalf-first q 0≤q q≤3 c c≥2)
         (div-suc-nonNeg q 0≤q (suc (suc (suc c))))
         (≤-refl) ⟩
         (term q (suc (suc c)) * (embed 3 * incRecip 4))
           * _÷_ q (embed (suc (suc (suc (suc c))))) {{sucNonZero (suc (suc (suc c)))}}
    ≤⟨ cosHalf-second q 0≤q q≤3 c c≥2 ⟩
         (term q (suc (suc c)) * (embed 3 * incRecip 4)) * (embed 5 * incRecip 5)
    ≈⟨ cosHalf-fold q c ⟩
         term q (suc (suc c)) * half
    ≤∎

-- Read through the cosine coefficients, the contraction of the wide cosine
-- holds up to the base bound three, stated one pair past the second.
--
-- 经由余弦系数读取，宽域余弦的收缩在三这一底数界内仍然成立，最高一对写在
-- 第二对之后。
cosAbs-half-step : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (j : ℕ)
  → cosAbs q (suc (suc (suc j))) ≤ cosAbs q (suc (suc j)) * half
cosAbs-half-step q 0≤q q≤3 j =
  cosStep-term-half q 0≤q q≤3 (cosIdx (suc j)) (s≤s (s≤s (z≤n {cosIdx j})))

-- A base at most three lies below the third denominator of the cosine step.
--
-- 不超过三的底数落在余弦步的第三个分母之下。
tail-bound-three-three : (q : ℚ) (q≤3 : q ≤ embed 3) (j : ℕ)
                       → q ≤ embed (suc (suc (suc (cosIdx j))))
tail-bound-three-three q q≤3 j =
  ≤-trans q≤3
    (embed-mono-≤ {m = 3} {n = suc (suc (suc (cosIdx j)))}
      (s≤s (s≤s (s≤s (z≤n {cosIdx j})))))

-- A base at most three also lies below the fourth denominator.
--
-- 不超过三的底数也落在第四个分母之下。
tail-bound-four-three : (q : ℚ) (q≤3 : q ≤ embed 3) (j : ℕ)
                      → q ≤ embed (suc (suc (suc (suc (cosIdx j)))))
tail-bound-four-three q q≤3 j =
  ≤-trans q≤3
    (embed-mono-≤ {m = 3} {n = suc (suc (suc (suc (cosIdx j))))}
      (s≤s (s≤s (s≤s (z≤n {suc (cosIdx j)})))))

-- Cosine coefficients decrease between consecutive even indices at the
-- wider base bound as well.
--
-- 在更宽的底数界之下，余弦系数同样在相邻偶下标之间递减。
cosAbs-tail-dec-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (j : ℕ)
                      → cosAbs q (suc (suc j)) ≤ cosAbs q (suc j)
cosAbs-tail-dec-three q 0≤q q≤3 j =
  ≤-trans
    (term-dec-of q 0≤q (suc (suc (suc (cosIdx j))))
      (tail-bound-four-three q q≤3 j))
    (term-dec-of q 0≤q (suc (suc (cosIdx j)))
      (tail-bound-three-three q q≤3 j))

------------------------------------------------------------------------
-- Wide cosine coefficients fall below the precision
--
-- 宽域余弦系数落在精度之下

-- The contraction constant sits below one half, so the geometric factor
-- one third is dominated by the dyadic factor of the width estimates.
--
-- 收缩常数低于一半，故几何因子三分之一被宽度估计里的二进因子压住。
cosStep-third≤half : cosStep-third ≤ half
cosStep-third≤half =
  recip-antitone {a = embed 2} {b = embed 3} (0<embed 1)
    (embed-mono-≤ (s≤s (s≤s (z≤n {1}))))

-- The one-third power is dominated term by term by the dyadic power.
--
-- 三分之一的幂逐项被二进幂压住。
powQ-le-recipPow2 : (j : ℕ) → powQ cosStep-third j ≤ recipPow2 j
powQ-le-recipPow2 zero = ≤-refl
powQ-le-recipPow2 (suc j) =
  begin≤ (powQ cosStep-third (suc j))
    ≈⟨ powQ-suc cosStep-third j ⟩
  cosStep-third * powQ cosStep-third j
    ≈⟨ *-comm cosStep-third (powQ cosStep-third j) ⟩
  powQ cosStep-third j * cosStep-third
    ≤⟨ *-mono-≤-nonNeg (powQ-nonNeg cosStep-third cosStep-third-nonNeg j)
                        (powQ-le-recipPow2 j)
                        cosStep-third-nonNeg cosStep-third≤half ⟩
  recipPow2 j * half
    ≈⟨ trans (*-comm (recipPow2 j) half) (half*recipPow2 j) ⟩
  recipPow2 (suc j)
  ≤∎

-- Dividing by one leaves a rational unchanged.
--
-- 除以一不改变有理数。
quot-one : (q : ℚ) → q ÷ embed 1 ≡ q
quot-one q = trans (sym (*-identityʳ (q ÷ embed 1))) (÷-cancel q (embed 1) {{sucNonZero 0}})

-- The first term is the base itself.
--
-- 首项就是底数本身。
term-one≡q : (q : ℚ) → term q 1 ≡ q
term-one≡q q = begin
    term q 1
  ≡⟨ term-suc q 0 ⟩
    1ℚ * (q ÷ embed 1)
  ≡⟨ *-identityˡ (q ÷ embed 1) ⟩
    q ÷ embed 1
  ≡⟨ quot-one q ⟩
    q
  ∎

-- The first cosine coefficient is at most two once the base is at most
-- two, which the tail estimate needs as its constant.
--
-- 底数不超过二时首个余弦系数不超过二，尾部估计正需它作常数。
cosAbs-one≤two : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) → cosAbs q 1 ≤ 2ℚ
cosAbs-one≤two q 0≤q q≤2 =
  begin≤ (cosAbs q 1)
    ≈⟨ sym (term-suc q 1) ⟩
  term q 1 * (q ÷ embed 2)
    ≤⟨ *-mono-≤-nonNeg (term-nonNeg q 0≤q 1) (≤-refl)
                        (div-suc-nonNeg q 0≤q 1) (quot-le-suc q 0≤q 1 q≤2) ⟩
  term q 1 * 1ℚ
    ≈⟨ *-identityʳ (term q 1) ⟩
  term q 1
    ≈⟨ term-one≡q q ⟩
  q
    ≤⟨ q≤2 ⟩
  2ℚ
  ≤∎

-- From the first pair on, the wide cosine coefficients fall below the
-- k-th precision once the pair index passes the dyadic modulus.
--
-- 自首对起，只要对下标超过二进模数，宽域余弦系数就落在第 k 层精度之下。
cosAbs-lt-ε : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k n : ℕ)
  → proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) ≤ℕ n
  → cosAbs q (suc n) < ε k
cosAbs-lt-ε q 0≤q q≤2 k n N≤n =
  begin< (cosAbs q (suc n))
    ≤⟨ cosAbs-geo q 0≤q q≤2 n ⟩≤⟨ *-mono-≤-nonNeg
        (cosAbs-nonNeg q 0≤q 1) (cosAbs-one≤two q 0≤q q≤2)
        (powQ-nonNeg cosStep-third cosStep-third-nonNeg n)
        (powQ-le-recipPow2 n) ⟩<[
    proj₂ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) n N≤n ]

------------------------------------------------------------------------
-- Cosine coefficients fall below the precision up to the bound three
--
-- 余弦系数在三这一界内落在精度之下

-- A quotient by two stays below its numerator, so the first coefficient
-- is at most the numerator squared.
--
-- 除以二之商不高于其分子，故首个系数至多为分子的平方。
quot-le-self : (q : ℚ) (0≤q : 0ℚ ≤ q) → _÷_ q (embed 2) {{sucNonZero 1}} ≤ q
quot-le-self q 0≤q =
  begin≤ (_÷_ q (embed 2) {{sucNonZero 1}})
    ≤⟨ *-mono-≤-nonNeg {a = q} {a' = q} {b = incRecip 1} {b' = 1ℚ}
        0≤q (≤-refl) (recip-suc-nonNeg 1) half≤1 ⟩
    q * 1ℚ
    ≈⟨ *-identityʳ q ⟩
    q
  ≤∎

-- The same first-coefficient estimate at an arbitrary non-negative bound:
-- a numerator below B keeps the first cosine coefficient below B squared.
--
-- 同一首系数估计在任意非负界上的形式：分子不超过 B 时，首个余弦系数落在
-- B 的平方之下。
cosAbs-one≤sq : (q : ℚ) (0≤q : 0ℚ ≤ q) (B : ℚ) (0≤B : 0ℚ ≤ B) (q≤B : q ≤ B)
              → cosAbs q 1 ≤ B * B
cosAbs-one≤sq q 0≤q B 0≤B q≤B =
  begin≤ (cosAbs q 1)
    ≈⟨ sym (term-suc q 1) ⟩
         term q 1 * _÷_ q (embed 2) {{sucNonZero 1}}
    ≤⟨ *-mono-≤-nonNeg (term-nonNeg q 0≤q 1)
         (≤-trans (≤-reflexive (term-one≡q q)) q≤B)
         (div-suc-nonNeg q 0≤q 1)
         (≤-trans (quot-le-self q 0≤q) q≤B) ⟩
         B * B
    ≤∎

-- The first cosine coefficient stays below the ninth embedding, which
-- serves as the constant of the modified tail estimate.
--
-- 首个余弦系数落在九这一嵌入之下，它充当改版尾部估计的常数。
cosAbs-one≤nine : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) → cosAbs q 1 ≤ embed 9
cosAbs-one≤nine q 0≤q q≤3 =
  ≤-trans (cosAbs-one≤sq q 0≤q (embed 3) (0≤embed 3) q≤3)
    (≤-reflexive (sym (embed-*-hom 3 3)))

-- The second cosine coefficient inherits the constant through the
-- decrease of the wide coefficients.
--
-- 第二个余弦系数经由宽域系数的递减继承该常数。
cosAbs-two≤nine : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) → cosAbs q 2 ≤ embed 9
cosAbs-two≤nine q 0≤q q≤3 =
  ≤-trans (cosAbs-tail-dec-three q 0≤q q≤3 0) (cosAbs-one≤nine q 0≤q q≤3)

-- The third cosine coefficient inherits it once more.
--
-- 第三个余弦系数再继承一次。
cosAbs-three≤nine : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) → cosAbs q 3 ≤ embed 9
cosAbs-three≤nine q 0≤q q≤3 =
  ≤-trans (cosAbs-tail-dec-three q 0≤q q≤3 1) (cosAbs-two≤nine q 0≤q q≤3)

-- Moving one factor of one half past the constant rewrites the dyadic
-- reciprocal at the next index.
--
-- 把一个二分之一因子移到常数之外，即在下一下标处重写二进倒数。
cosGeo-half-fold : (m : ℕ)
  → (embed 9 * recipPow2 m) * half ≡ embed 9 * recipPow2 (suc m)
cosGeo-half-fold m =
  trans (*-assoc (embed 9) (recipPow2 m) half)
        (cong (λ z → embed 9 * z)
          (trans (*-comm (recipPow2 m) half) (half*recipPow2 m)))

-- The constant scaled by a dyadic reciprocal is non-negative, which the
-- second factor of the contracting step multiplies.
--
-- 以二进倒数缩放的常数非负，收缩步的第二因子即乘在它上面。
cosGeo-const-nonNeg : (m : ℕ) → 0ℚ ≤ embed 9 * recipPow2 m
cosGeo-const-nonNeg m =
  ≤-trans (≤-reflexive (sym (*-zeroˡ 0ℚ)))
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = embed 9} {b = 0ℚ} {b' = recipPow2 m}
      (≤-refl {0ℚ}) (0≤embed 9) (≤-refl {0ℚ}) (0≤recipPow2 m))

-- Iterating the half contraction gives a geometric bound for the cosine
-- coefficients up to the bound three, anchored at the third coefficient.
--
-- 迭代二分之一收缩给出余弦系数在三这一界内的几何界，锚在第三个系数上。
cosAbs-geo-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (m : ℕ)
  → cosAbs q (suc (suc (suc m))) ≤ embed 9 * recipPow2 m
cosAbs-geo-three q 0≤q q≤3 zero =
  ≤-trans (cosAbs-three≤nine q 0≤q q≤3)
    (≤-reflexive (sym (*-identityʳ (embed 9))))
cosAbs-geo-three q 0≤q q≤3 (suc m) =
  begin≤ (cosAbs q (suc (suc (suc (suc m)))))
    ≤⟨ cosAbs-half-step q 0≤q q≤3 (suc m) ⟩
         cosAbs q (suc (suc (suc m))) * half
    ≤⟨ *-mono-≤-nonNeg (cosAbs-nonNeg q 0≤q (suc (suc (suc m))))
         (cosAbs-geo-three q 0≤q q≤3 m) 0≤half (≤-refl) ⟩
         (embed 9 * recipPow2 m) * half
    ≈⟨ cosGeo-half-fold m ⟩
         embed 9 * recipPow2 (suc m)
    ≤∎

-- The cosine coefficients fall below the k-th precision once the index
-- passes the dyadic modulus of the ninth embedding, throughout the bound
-- three.
--
-- 下标越过九这一嵌入的二进模数之后，余弦系数在三这一界内全程落在第 k 层
-- 精度之下。
cosAbs-lt-ε-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (k m : ℕ)
  → proj₁ (recipPow2-bound (embed 9) (0≤embed 9) k) ≤ℕ m
  → cosAbs q (suc (suc (suc m))) < ε k
cosAbs-lt-ε-three q 0≤q q≤3 k m N≤m =
  begin< (cosAbs q (suc (suc (suc m))))
    ≤⟨ cosAbs-geo-three q 0≤q q≤3 m ⟩<[
    proj₂ (recipPow2-bound (embed 9) (0≤embed 9) k) m N≤m ]

------------------------------------------------------------------------
-- Bounds of the trigonometric coefficients
--
-- The agreement of the two readings of a power now lives below the
-- trigonometric layer, so that consumers do not load this interface.
--
-- 三角系数的界
--
-- 两种幂写法的一致性已下沉到三角层之下，使用方不必装载本接口。

-- The even index is twice the natural index, and one step on it is one
-- step on the odd index.
--
-- 偶下标是自然下标的两倍，其前进一步即奇下标的前进一步。
cosIdx-eq : (n : ℕ) → cosIdx n ≡ n +ℕ n
cosIdx-eq zero = refl
cosIdx-eq (suc n) =
  trans (cong suc (cong suc (cosIdx-eq n)))
        (sym (cong suc (NP.+-suc n n)))

-- One cosine step is one odd step: both indices advance by two, and the
-- odd index already absorbs the two.
--
-- 余弦的一步即奇下标的一步：两者都前进二，而奇下标本已含二。
cosIdx-suc : (n : ℕ) → cosIdx (suc n) ≡ suc (idx n)
cosIdx-suc n = cong suc (cong suc (cosIdx-eq n))

-- An embedded positive number is bounded by its factorial: the factorial
-- carries that very factor, and one more factor at most.
--
-- 嵌入的正数被其阶乘界定：阶乘恰含该因子，至多多出一个因子。
prod-lower-suc : (j : ℕ) → embed (suc j) ≤ prod (suc j)
prod-lower-suc zero =
  subst (λ z → z ≤ prod (suc zero)) (sym embed1≡1) (≤-refl {1ℚ})
prod-lower-suc (suc i) =
  subst (λ z → embed (suc (suc i)) ≤ z) (sym (prod-suc (suc i)))
    (subst (λ z → z ≤ prod (suc i) * embed (suc (suc i)))
           (*-identityˡ (embed (suc (suc i))))
      (*-mono-≤-nonNeg {a = 1ℚ} {a' = prod (suc i)}
                        {b = embed (suc (suc i))} {b' = embed (suc (suc i))}
        (<⇒≤ 0<1) (≤-trans (1≤embed-suc i) (prod-lower-suc i))
        (<⇒≤ (0<embed (suc i))) (≤-refl)))

-- The factorial dominates the embedded index at every index, with the
-- successor case reducing to the previous lemma.
--
-- 阶乘在每个下标处支配其嵌入，后继情形归约到上一条。
prod-lower : (k : ℕ) → embed k ≤ prod k
prod-lower zero =
  subst (λ z → z ≤ prod zero) (sym embed-zero) (<⇒≤ 0<1)
  where
  embed-zero : embed zero ≡ 0ℚ
  embed-zero = refl
prod-lower (suc j) = prod-lower-suc j

-- The sine coefficients are bounded by the reciprocal of the odd index,
-- and the cosine coefficients, one step shifted, by the same quantity.
--
-- 正弦系数被奇下标之倒数界定；余弦系数平移一步后由同一量界定。
sinAbs-bound : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
             → sinAbs q n ≤ atanInv n
sinAbs-bound q 0≤q q≤1 n =
  begin≤ (term q (idx n))
    ≈⟨ term-factorial q (idx n) ⟩
         powQ q (idx n) * invProd (idx n)
    ≈⟨ cong (λ z → z * invProd (idx n)) (powQ-qpow q (idx n)) ⟩
         qpow q (idx n) * invProd (idx n)
    ≤⟨ *-mono-≤-nonNeg {a = qpow q (idx n)} {a' = 1ℚ}
                        {b = invProd (idx n)} {b' = invProd (idx n)}
         (qpow-nonNeg q 0≤q (idx n)) (qpow-le-one q 0≤q q≤1 (idx n))
         (invProd-nonNeg (idx n)) (≤-refl) ⟩
         1ℚ * invProd (idx n)
    ≤⟨ ≤-reflexive (*-identityˡ (invProd (idx n))) ⟩
         invProd (idx n)
    ≤⟨ invProd-idx≤atanInv n ⟩
         atanInv n
    ≤∎
  where
  invProd-idx≤atanInv : (n : ℕ) → invProd (idx n) ≤ atanInv n
  invProd-idx≤atanInv n =
    recip-antitone {a = embed (idx n)} {b = prod (idx n)}
      (0<embed (n +ℕ n)) (prod-lower (idx n))

-- Cosine coefficients are bounded by the reciprocal at the shifted
-- index, one step behind the sine bound.
-- The product lower bound leaves room for the next factor.
--
-- 余弦系数被错位下标处的倒数界住，比正弦的界落后一步。
-- 乘积下界留出下一个因子。
prod-step : (n : ℕ) → embed (idx n) ≤ prod (suc (idx n))
prod-step n =
  begin≤ (embed (idx n))
    ≤⟨ prod-lower (idx n) ⟩
         prod (idx n)
    ≤⟨ ≤-reflexive (sym (*-identityʳ (prod (idx n)))) ⟩
         prod (idx n) * 1ℚ
    ≤⟨ *-mono-≤-nonNeg {a = prod (idx n)} {a' = prod (idx n)}
                        {b = 1ℚ} {b' = embed (suc (idx n))}
         (prod-nonNeg (idx n)) (≤-refl)
         (<⇒≤ 0<1) (1≤embed-suc (idx n)) ⟩
         prod (idx n) * embed (suc (idx n))
    ≤⟨ ≤-reflexive (sym (prod-suc (idx n))) ⟩
         prod (suc (idx n))
    ≤∎

-- The shifted index keeps the product lower bound.
--
-- 错位下标保持乘积下界。
prod-bound : (n : ℕ) → embed (idx n) ≤ prod (cosIdx (suc n))
prod-bound n =
  subst (λ z → embed (idx n) ≤ prod z) (sym (cosIdx-suc n)) (prod-step n)

-- Cosine coefficients sit below the inverse factorial sum of the cosine
-- index.
--
-- 余弦系数落在余弦下标的逆阶乘和之下。
cosAbs-bound : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
             → cosAbs q (suc n) ≤ atanInv n
cosAbs-bound q 0≤q q≤1 n =
  begin≤ (term q (cosIdx (suc n)))
    ≈⟨ term-factorial q (cosIdx (suc n)) ⟩
         powQ q (cosIdx (suc n)) * invProd (cosIdx (suc n))
    ≈⟨ cong (λ z → z * invProd (cosIdx (suc n)))
            (powQ-qpow q (cosIdx (suc n))) ⟩
         qpow q (cosIdx (suc n)) * invProd (cosIdx (suc n))
    ≤⟨ *-mono-≤-nonNeg {a = qpow q (cosIdx (suc n))} {a' = 1ℚ}
                        {b = invProd (cosIdx (suc n))}
                        {b' = invProd (cosIdx (suc n))}
         (qpow-nonNeg q 0≤q (cosIdx (suc n)))
         (qpow-le-one q 0≤q q≤1 (cosIdx (suc n)))
         (invProd-nonNeg (cosIdx (suc n))) (≤-refl) ⟩
         1ℚ * invProd (cosIdx (suc n))
    ≤⟨ ≤-reflexive (*-identityˡ (invProd (cosIdx (suc n)))) ⟩
         invProd (cosIdx (suc n))
    ≤⟨ recip-antitone {a = embed (idx n)} {b = prod (cosIdx (suc n))}
         (0<embed (n +ℕ n)) (prod-bound n) ⟩
         atanInv n
    ≤∎

------------------------------------------------------------------------
-- A factorial dominates the dyadic denominator
--
-- 阶乘压过二进分母

-- A double step multiplies the factorial by two consecutive increments,
-- whose product already exceeds two.
--
-- 一次双步把阶乘乘以两个相邻增量，二者之积已超过二。
prod-step-two : (k : ℕ) → 2ℚ ≤ embed (suc k) * embed (suc (suc k))
prod-step-two k =
  begin≤ 2ℚ
    ≈⟨ sym (*-identityˡ 2ℚ) ⟩
      1ℚ * 2ℚ
    ≤⟨ *-mono-≤-nonNeg {a = 1ℚ} {a' = embed (suc k)}
                        {b = 2ℚ} {b' = embed (suc (suc k))}
         (<⇒≤ 0<1) (1≤embed-suc k)
         (0≤embed (suc (suc zero))) (embed-mono-≤ (s≤s (s≤s z≤n))) ⟩
      embed (suc k) * embed (suc (suc k))
    ≤∎

-- A double step at least doubles the factorial.
--
-- 一次双步至少把阶乘翻倍。
prod-step-double : (k : ℕ) → 2ℚ * prod k ≤ prod (suc (suc k))
prod-step-double k =
  begin≤ 2ℚ * prod k
    ≤⟨ *-mono-≤-nonNeg {a = 2ℚ} {a' = embed (suc k) * embed (suc (suc k))}
                        {b = prod k} {b' = prod k}
         (0≤embed (suc (suc zero))) (prod-step-two k)
         (<⇒≤ (positive⁻¹ (prod k) {{prod-pos k}})) (≤-refl) ⟩
      (embed (suc k) * embed (suc (suc k))) * prod k
    ≈⟨ *-comm (embed (suc k) * embed (suc (suc k))) (prod k) ⟩
      prod k * (embed (suc k) * embed (suc (suc k)))
    ≈⟨ sym (*-assoc (prod k) (embed (suc k)) (embed (suc (suc k)))) ⟩
      (prod k * embed (suc k)) * embed (suc (suc k))
    ≈⟨ refl ⟩
      prod (suc (suc k))
    ≤∎

-- The dyadic denominator at even indices stays below the factorial.
--
-- 偶下标处的二进分母不超过阶乘。
pow2≤prod : (n : ℕ) → embed (2 ^ℕ n) ≤ prod (cosIdx n)
pow2≤prod zero = ≤-refl
pow2≤prod (suc n) =
  begin≤ embed (2 ^ℕ suc n)
    ≈⟨ refl ⟩
      embed (2 *ℕ 2 ^ℕ n)
    ≈⟨ embed-*-hom 2 (2 ^ℕ n) ⟩
      2ℚ * embed (2 ^ℕ n)
    ≤⟨ *-mono-≤-nonNeg {a = 2ℚ} {a' = 2ℚ}
                        {b = embed (2 ^ℕ n)} {b' = prod (cosIdx n)}
         (0≤embed (suc (suc zero))) (≤-refl)
         (0≤embed (2 ^ℕ n)) (pow2≤prod n) ⟩
      2ℚ * prod (cosIdx n)
    ≤⟨ prod-step-double (cosIdx n) ⟩
      prod (suc (suc (cosIdx n)))
    ≈⟨ refl ⟩
      prod (cosIdx (suc n))
    ≤∎

-- The dyadic denominator at odd indices stays below the factorial.
--
-- 奇下标处的二进分母不超过阶乘。
pow2≤prod-idx : (n : ℕ) → embed (2 ^ℕ n) ≤ prod (idx n)
pow2≤prod-idx zero = ≤-refl
pow2≤prod-idx (suc n) =
  begin≤ embed (2 ^ℕ suc n)
    ≈⟨ refl ⟩
      embed (2 *ℕ 2 ^ℕ n)
    ≈⟨ embed-*-hom 2 (2 ^ℕ n) ⟩
      2ℚ * embed (2 ^ℕ n)
    ≤⟨ *-mono-≤-nonNeg {a = 2ℚ} {a' = 2ℚ}
                        {b = embed (2 ^ℕ n)} {b' = prod (idx n)}
         (0≤embed (suc (suc zero))) (≤-refl)
         (0≤embed (2 ^ℕ n)) (pow2≤prod-idx n) ⟩
      2ℚ * prod (idx n)
    ≤⟨ prod-step-double (idx n) ⟩
      prod (suc (suc (idx n)))
    ≈⟨ cong prod (sym (idx-suc n)) ⟩
      prod (idx (suc n))
    ≤∎

-- The reciprocal factorial at even indices stays below the dyadic
-- reciprocal.
--
-- 偶下标处的阶乘倒数不超过二进倒数。
invProd≤recipPow2 : (n : ℕ) → invProd (cosIdx n) ≤ recipPow2 n
invProd≤recipPow2 n =
  begin≤ invProd (cosIdx n)
    ≤⟨ recip-antitone {a = embed (suc (2 ^ℕ n ∸ 1))} {b = prod (cosIdx n)}
         (0<embed (2 ^ℕ n ∸ 1))
         (≤-trans (≤-reflexive (embed-suc∸1 n)) (pow2≤prod n)) ⟩
      recipPow2 n
    ≤∎

-- The reciprocal factorial at odd indices stays below the dyadic
-- reciprocal.
--
-- 奇下标处的阶乘倒数不超过二进倒数。
invProd≤recipPow2-idx : (n : ℕ) → invProd (idx n) ≤ recipPow2 n
invProd≤recipPow2-idx n =
  begin≤ invProd (idx n)
    ≤⟨ recip-antitone {a = embed (suc (2 ^ℕ n ∸ 1))} {b = prod (idx n)}
         (0<embed (2 ^ℕ n ∸ 1))
         (≤-trans (≤-reflexive (embed-suc∸1 n)) (pow2≤prod-idx n)) ⟩
      recipPow2 n
    ≤∎

-- The cosine coefficients are bounded by the dyadic reciprocal.
--
-- 余弦系数被二进倒数界住。
cosAbs≤recipPow2 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
                 → cosAbs q n ≤ recipPow2 n
cosAbs≤recipPow2 q 0≤q q≤1 n =
  begin≤ term q (cosIdx n)
    ≈⟨ term-factorial q (cosIdx n) ⟩
      powQ q (cosIdx n) * invProd (cosIdx n)
    ≈⟨ cong (λ z → z * invProd (cosIdx n)) (powQ-qpow q (cosIdx n)) ⟩
      qpow q (cosIdx n) * invProd (cosIdx n)
    ≤⟨ *-mono-≤-nonNeg {a = qpow q (cosIdx n)} {a' = 1ℚ}
                        {b = invProd (cosIdx n)} {b' = invProd (cosIdx n)}
         (qpow-nonNeg q 0≤q (cosIdx n))
         (qpow-le-one q 0≤q q≤1 (cosIdx n))
         (invProd-nonNeg (cosIdx n)) (≤-refl) ⟩
      1ℚ * invProd (cosIdx n)
    ≤⟨ ≤-reflexive (*-identityˡ (invProd (cosIdx n))) ⟩
      invProd (cosIdx n)
    ≤⟨ invProd≤recipPow2 n ⟩
      recipPow2 n
    ≤∎

-- The cosine coefficients stay below twice the dyadic reciprocal up to the
-- bound two, which is the window the addition identity needs.
--
-- 余弦系数在二这一界内不超过二进倒数的两倍，这正是加法恒等式所需的窗口。
cosAbs≤two-recipPow2 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (n : ℕ)
                     → cosAbs q (suc n) ≤ 2ℚ * recipPow2 n
cosAbs≤two-recipPow2 q 0≤q q≤2 n =
  begin≤ cosAbs q (suc n)
    ≤⟨ cosAbs-geo q 0≤q q≤2 n ⟩
    cosAbs q 1 * powQ cosStep-third n
    ≤⟨ *-mono-≤-nonNeg (cosAbs-nonNeg q 0≤q 1) (cosAbs-one≤two q 0≤q q≤2)
         (powQ-nonNeg cosStep-third cosStep-third-nonNeg n)
         (powQ-le-recipPow2 n) ⟩
    2ℚ * recipPow2 n
    ≤∎

-- The sine coefficients are bounded by the dyadic reciprocal.
--
-- 正弦系数被二进倒数界住。
sinAbs≤recipPow2 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
                 → sinAbs q n ≤ recipPow2 n
sinAbs≤recipPow2 q 0≤q q≤1 n =
  begin≤ term q (idx n)
    ≈⟨ term-factorial q (idx n) ⟩
      powQ q (idx n) * invProd (idx n)
    ≈⟨ cong (λ z → z * invProd (idx n)) (powQ-qpow q (idx n)) ⟩
      qpow q (idx n) * invProd (idx n)
    ≤⟨ *-mono-≤-nonNeg {a = qpow q (idx n)} {a' = 1ℚ}
                        {b = invProd (idx n)} {b' = invProd (idx n)}
         (qpow-nonNeg q 0≤q (idx n))
         (qpow-le-one q 0≤q q≤1 (idx n))
         (invProd-nonNeg (idx n)) (≤-refl) ⟩
      1ℚ * invProd (idx n)
    ≤⟨ ≤-reflexive (*-identityˡ (invProd (idx n))) ⟩
      invProd (idx n)
    ≤⟨ invProd≤recipPow2-idx n ⟩
      recipPow2 n
    ≤∎

------------------------------------------------------------------------
-- Sine coefficients decrease after the first step
--
-- 正弦系数在首步之后递减

-- A base at most two lies below the odd denominator one step beyond the
-- current odd index.
--
-- 不超过二的底数落在当前奇下标之后一步的奇分母之下。
sin-tail-bound-three : (q : ℚ) (q≤2 : q ≤ 2ℚ) (j : ℕ)
                     → q ≤ embed (suc (idx (suc j)))
sin-tail-bound-three q q≤2 j =
  ≤-trans q≤2
    (embed-mono-≤ {m = 2} {n = suc (idx (suc j))}
      (s≤s (s≤s (z≤n {suc j +ℕ suc j}))))

-- A base at most two also lies below the odd denominator two steps
-- beyond the current odd index.
--
-- 不超过二的底数也落在当前奇下标之后两步的奇分母之下。
sin-tail-bound-four : (q : ℚ) (q≤2 : q ≤ 2ℚ) (j : ℕ)
                    → q ≤ embed (suc (suc (idx (suc j))))
sin-tail-bound-four q q≤2 j =
  ≤-trans q≤2
    (embed-mono-≤ {m = 2} {n = suc (suc (idx (suc j)))}
      (s≤s (s≤s (z≤n {idx (suc j)}))))

-- Sine coefficients decrease between consecutive odd indices once the
-- first step is skipped; the head is exempt because the ratio there is
-- the square of the base over six.
--
-- 跳过首步之后，正弦系数在相邻奇下标之间递减；首步不受此限，因为该处的
-- 比值为底数平方除以六。
sinAbs-tail-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j : ℕ)
                → sinAbs q (suc (suc j)) ≤ sinAbs q (suc j)
sinAbs-tail-dec q 0≤q q≤2 j = begin≤
  sinAbs q (suc (suc j))
    ≈⟨ cong (term q) (idx-suc (suc j)) ⟩
  term q (suc (suc (idx (suc j))))
    ≤⟨ term-dec-of q 0≤q (suc (idx (suc j))) (sin-tail-bound-four q q≤2 j) ⟩
  term q (suc (idx (suc j)))
    ≤⟨ term-dec-of q 0≤q (idx (suc j)) (sin-tail-bound-three q q≤2 j) ⟩
  term q (idx (suc j))
  ≤∎
