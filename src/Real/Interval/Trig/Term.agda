------------------------------------------------------------------------
-- Trigonometric terms: absolute sine and cosine coefficients
--
-- 三角通项：正弦与余弦的绝对值系数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Term where

open import Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _*_)
open import Data.Rational.Base using (1/_; _÷_; NonZero; Positive; positive)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; *-comm; *-identityʳ; *-identityˡ; <⇒≤
  ; positive⁻¹; 1/pos⇒pos; pos⇒nonZero)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; subst; trans; cong)

open import Base.RationalRing using (0<1)
open import Real using (embed; 0<embed)
open import Real.IntervalEquiv using (1≤embed-suc; recip≤1)
open import Real.Interval.Atan.Core using
  (idx; idx-suc; atanInv; qpow; qpow-nonNeg; qpow-le-one)
open import Real.Interval.Exp.Core using
  (term; term-suc; term-nonNeg; div-suc-nonNeg; sucNonZero)
open import Real.Interval.Exp.Factorial using
  (prod; prod-suc; prod-pos; invProd; term-factorial)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; recip-antitone)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Rational using (powQ)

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
-- Bounds of the trigonometric coefficients
--
-- 三角系数的界

-- The left-recursive and the right-recursive readings of a power agree,
-- so the order laws proved on the right-recursive one apply to the
-- closed form of the exponential terms.
--
-- 幂的左递归与右递归读法一致，故为右递归那侧证明的序定律适用于指数
-- 通项的闭式。
powQ-qpow : (q : ℚ) (k : ℕ) → powQ q k ≡ qpow q k
powQ-qpow q zero = refl
powQ-qpow q (suc k) = trans (cong (q *_) (powQ-qpow q k)) (*-comm q (qpow q k))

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

-- The reciprocal factorial is non-negative, because its denominator is
-- positive.
--
-- 阶乘倒数非负，因为其分母为正。
invProd-nonNeg : (k : ℕ) → 0ℚ ≤ invProd k
invProd-nonNeg k =
  <⇒≤ (positive⁻¹ (invProd k) {{1/pos⇒pos (prod k) {{prod-pos k}}}})

-- The factorial is non-negative.
--
-- 阶乘非负。
prod-nonNeg : (k : ℕ) → 0ℚ ≤ prod k
prod-nonNeg k = <⇒≤ (positive⁻¹ (prod k) {{prod-pos k}})

-- An embedded positive number is bounded by its factorial: the factorial
-- carries that very factor, and one more factor at most.
--
-- 嵌入的正数被其阶乘界定：阶乘恰含该因子，至多多出一个因子。
prod-lower-suc : (j : ℕ) → embed (suc j) ≤ prod (suc j)
prod-lower-suc zero =
  subst (λ z → z ≤ prod (suc zero)) (sym embed-one) (≤-refl {1ℚ})
  where
  embed-one : embed (suc zero) ≡ 1ℚ
  embed-one = refl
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
--
-- 余弦系数被错位下标处的倒数界住，比正弦的界落后一步。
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
  where
  prod-bound : (n : ℕ) → embed (idx n) ≤ prod (cosIdx (suc n))
  prod-bound n =
    subst (λ z → embed (idx n) ≤ prod z) (sym (cosIdx-suc n)) (prod-step n)
    where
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
