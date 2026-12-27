------------------------------------------------------------------------
-- The two spellings of the power agree
--
-- 两种幂写法一致
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.PowBridge where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Rational using (ℚ; _*_)
open import Data.Rational.Properties using (*-comm)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)

open import Real.Interval.Atan.Core using (qpow)
open import Real.Interval.Rational using (powQ)

-- The left-recursive and the right-recursive readings of a power agree,
-- so the order laws proved on the right-recursive one apply to the
-- closed form of the exponential and arctangent terms. The bridge has to
-- sit below the trigonometric layer, because both `powQ` and `qpow` are
-- visible here, whereas `Trig.Term` drags the whole trigonometric
-- interface into every consumer.
--
-- 幂的左递归与右递归读法一致，故为右递归那侧证明的序定律适用于指数与反正切
-- 通项的闭式。这座桥必须落在三角层之下：此处 `powQ` 与 `qpow` 都可见，而
-- `Trig.Term` 会把整个三角接口拖给每一个使用方。
powQ-qpow : (q : ℚ) (k : ℕ) → powQ q k ≡ qpow q k
powQ-qpow q zero = refl
powQ-qpow q (suc k) = trans (cong (q *_) (powQ-qpow q k)) (*-comm q (qpow q k))
