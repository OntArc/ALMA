------------------------------------------------------------------------
-- Atan: the arctangent series at the rational level
--
-- Atan：反正切级数的有理层
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.Core where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _∸_; _⊔_) renaming (_+_ to _+ℕ_)
import Data.Nat.Base as NB
import Data.Nat.Properties as NP
open import Data.Product using (_×_; Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _*_; _-_; ∣_∣)
  renaming (-_ to neg)
open import Data.Rational.Base using (1/_; NonZero; positive)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; <⇒≤; *-assoc; *-identityˡ; *-identityʳ; *-zeroˡ
  ; *-zeroʳ; *-distribˡ-+; +-identityˡ; +-identityʳ; *-inverseʳ; +-assoc; +-comm
  ; +-mono-≤; +-monoʳ-≤; +-inverseˡ; 0≤p⇒∣p∣≡p; ∣-p∣≡∣p∣; ∣p*q∣≡∣p∣*∣q∣
  ; neg-distribˡ-*; neg-distribʳ-*; neg-distrib-+; neg-antimono-≤; neg-antimono-<
  ; <-asym; pos⇒nonZero; 1/pos⇒pos; positive⁻¹)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using
  (0≤1; 0<1; neg-involutive; neg-0; neg-neg-mul; neg-sub; sub-sum-swap
  ; sub-add-split; neg-diff-abs)
open import Real using (embed; 0<embed; embed-mono-≤; embed-mono-<; ε; CauchySeq)
open CauchySeq
open import Real.CauchyToInterval using (cauchy→realI; centre-cauchy→realI; M)
open import Real.IntervalEquiv using (centre)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (negℝ)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; recip-antitone; strict-recip; 0≤diff; ≈ℝ-of-eq)
open import Real.Interval.Mul.Near using (mul-sub-right)
open import Real.Interval.Node using (centre-neg)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≈⟨_⟩_; _≤⟨_⟩_; _≤⟨_⟩≤⟨_⟩<[_]; _≤∎)
open import Real.Interval.Series.Bounds using (le-self-add)

------------------------------------------------------------------------
-- Powers of a rational
--
-- 有理数的幂

-- The arctangent of a rational q in [0,1] is the alternating series
--     atan q = Σ_k (-1)^k q^(2k+1) / (2k+1)
-- and this module defines its terms together with the three properties
-- every later slice consumes: non-negativity, decrease, and the explicit
-- bound atanTerm q n ≤ 1/(2n+1).
-- Two conventions are deliberate. The sign is carried by `sign`, whose
-- step is definitional (sign (suc n) ≡ - sign n), so that a pairing
-- argument never has to unfold a power of -1. The powers are the local
-- `qpow`, because stdlib has no rational power at all (Data.Rational
-- exposes only +, -, *, reciprocal and division); `qpow` carries the
-- laws used below, and is meant to move to a rational-power module once
-- a second caller appears.
--     atan q = Σ_k (-1)^k q^(2k+1) / (2k+1)
-- Status. qpow / idx / atanTerm together with the three term laws
-- (non-negativity, decrease, the bound atanTerm q n ≤ atanInv n),
-- sign / sign-eq / sign-abs / sign-add, altSum with its two-sided bound
-- AltInfo, the shift identity
--     altSum a (n + d) ≡ altSum a n + sign n * altSum (a ∘ (n +_)) d,
-- the shifted tail estimate |altSum a (n + d) - altSum a n| ≤ a n,
-- and atanSeq : (q) (0≤q) (q≤1) → CauchySeq with modulus suc k (the
-- tail bound is below ε k because 1/(2k+3) < 1/(k+1)), and
-- atanq : (q) (0≤q) (q≤1) → RealI (one application of cauchy→realI)
-- are proved. The real-order facts atanq-zero, atanq-nonNeg and
-- atanq ≤ q belong to the real-order layer and are proved in
-- Real.Interval.Atan.Order; the strict form 0ℝ <ℝ atanq q for 0 < q is
-- proved in Real.Interval.Atan.Pos.
-- The only powers needed are odd ones of a base in [0,1], but the
-- definition is the general one: x^0 = 1, x^(n+1) = x^n * x. Its
-- recursive step is definitional, which keeps every later rewriting to a
-- single unfolding.
--
-- [0,1] 内有理数 q 的反正切是交错级数
-- 本模块定义其通项，并给出后续每个切片都要用的三条性质：非负、递减、
-- 以及显式上界 atanTerm q n ≤ 1/(2n+1)。
-- 两处约定是有意的。符号由 `sign` 携带，其步进是定义性等式
-- （sign (suc n) ≡ - sign n），于是配对论证从不需要展开 -1 的幂。
-- 幂用局部的 `qpow`，因为 stdlib 完全没有有理幂（Data.Rational 只提供
-- +、-、*、倒数与除法）；`qpow` 携带下文用到的律，等出现第二个
-- 调用者时再上提为有理幂模块。
-- 状态：qpow / idx / atanTerm 与通项三律（非负、递减、界
-- atanTerm q n ≤ atanInv n）、sign / sign-eq / sign-abs / sign-add、
-- altSum 及其双边界 AltInfo、平移恒等式
--     altSum a (n + d) ≡ altSum a n + sign n * altSum (a ∘ (n +_)) d、
-- 平移尾差估计 |altSum a (n + d) - altSum a n| ≤ a n、
-- atanSeq : (q) (0≤q) (q≤1) → CauchySeq（模数 suc k，因
-- 1/(2k+3) < 1/(k+1) 而尾界低于 ε k），以及
-- atanq : (q) (0≤q) (q≤1) → RealI（一次 cauchy→realI 调用）均已证。
-- 实数序性质 atanq-zero、atanq-nonNeg、atanq ≤ q 属于实数序层，
-- 已在 Real.Interval.Atan.Order 中证明；0 < q 时的严格形式
-- 0ℝ <ℝ atanq q 在 Real.Interval.Atan.Pos 中证明。
-- 需要的只是 [0,1] 内底数的奇次幂，但定义取一般形式：
-- x^0 = 1，x^(n+1) = x^n * x。其递推步是定义性的，这使后续每次改写
-- 都只需一次展开。
qpow : ℚ → ℕ → ℚ
qpow x zero    = 1ℚ
qpow x (suc n) = qpow x n * x

-- The zeroth power is one, by definition.
--
-- 零次幂为一，由定义直接给出。
qpow-zero : (x : ℚ) → qpow x 0 ≡ 1ℚ
qpow-zero x = refl

-- Each successor step multiplies by the base once, by definition.
--
-- 每一个后继步把底数乘上一次，由定义直接给出。
qpow-suc : (x : ℚ) (n : ℕ) → qpow x (suc n) ≡ qpow x n * x
qpow-suc x n = refl

-- Powers of a nonnegative base stay nonnegative.
--
-- 非负底数的幂保持非负。
qpow-nonNeg : (x : ℚ) → 0ℚ ≤ x → (n : ℕ) → 0ℚ ≤ qpow x n
qpow-nonNeg x 0≤x zero    = 0≤1
qpow-nonNeg x 0≤x (suc n) =
  subst (λ z → z ≤ qpow x n * x) (*-zeroˡ x)
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = qpow x n} {b = x} {b' = x}
      (≤-refl {0ℚ}) (qpow-nonNeg x 0≤x n) 0≤x (≤-refl {x}))

-- Powers of a base in the unit interval stay at most one.
--
-- 底数落在单位区间内时，其幂不超过一。
qpow-le-one : (x : ℚ) → 0ℚ ≤ x → x ≤ 1ℚ → (n : ℕ) → qpow x n ≤ 1ℚ
qpow-le-one x 0≤x x≤1 zero    = ≤-refl {1ℚ}
qpow-le-one x 0≤x x≤1 (suc n) =
  subst (λ z → qpow x n * x ≤ z) (*-identityˡ 1ℚ)
    (*-mono-≤-nonNeg {a = qpow x n} {a' = 1ℚ} {b = x} {b' = 1ℚ}
      (qpow-nonNeg x 0≤x n) (qpow-le-one x 0≤x x≤1 n) 0≤x x≤1)

-- Exponents add: the power of `m + n` is the power of `m` multiplied by the power of `n`, by induction on the second exponent.
--
-- 指数相加：`m + n` 的幂等于 `m` 的幂乘 `n` 的幂，对第二个指数归纳。
qpow-add : (x : ℚ) (m n : ℕ) → qpow x (m +ℕ n) ≡ qpow x m * qpow x n
qpow-add x m zero = begin
  qpow x (m +ℕ 0)          ≡⟨ cong (qpow x) (NP.+-identityʳ m) ⟩
  qpow x m                 ≡⟨ sym (*-identityʳ (qpow x m)) ⟩
  qpow x m * 1ℚ            ∎
qpow-add x m (suc n) = begin
  qpow x (m +ℕ suc n)            ≡⟨ cong (qpow x) (NP.+-suc m n) ⟩
  qpow x (suc (m +ℕ n))          ≡⟨ qpow-suc x (m +ℕ n) ⟩
  qpow x (m +ℕ n) * x            ≡⟨ cong (_* x) (qpow-add x m n) ⟩
  (qpow x m * qpow x n) * x      ≡⟨ *-assoc (qpow x m) (qpow x n) x ⟩
  qpow x m * (qpow x n * x)      ≡⟨ cong (qpow x m *_) (sym (qpow-suc x n)) ⟩
  qpow x m * qpow x (suc n)      ∎

-- The square of the base is the base multiplied by itself.
--
-- 底数的平方即底数自乘。
qpow-two : (x : ℚ) → qpow x 2 ≡ x * x
qpow-two x = cong (λ z → z * x) (*-identityˡ x)

-- Two successor steps amount to multiplying by the square, with the factors reassociated.
--
-- 两个后继步等于乘上平方，因子按结合律重排。
qpow-step2 : (x : ℚ) (n : ℕ) → qpow x (suc (suc n)) ≡ qpow x n * (x * x)
qpow-step2 x n = *-assoc (qpow x n) x x

-- The successor pair reads as one successor over the swapped sum; this is the
-- first of the two links that read the doubled index as an argument added to
-- itself.
--
-- 后继对读成一次后继叠加交换后的和；这是把双倍指标读成参数自加的两段中的
-- 第一段。
dbl-add-suc-a : (k : ℕ) → suc k +ℕ suc k ≡ suc (k +ℕ suc k)
dbl-add-suc-a k = trans (NP.+-suc (suc k) k) (cong suc (NP.+-comm (suc k) k))

-- The doubled index at a successor is the successor of the successor of the
-- argument added to itself.
--
-- 后继处的双倍指标等于参数自加后连取两次后继。
dbl-add-suc : (k : ℕ) → suc k +ℕ suc k ≡ suc (suc (k +ℕ k))
dbl-add-suc k = trans (dbl-add-suc-a k) (cong suc (NP.+-suc k k))

-- A power of the square is the power at the doubled exponent: the base is
-- conjugate to itself, so the exponent may be doubled instead.
--
-- 平方的幂等于加倍指数的幂：底数把自己配成对，故可改为把指数加倍。
qpow-sq-mul : (x : ℚ) (k : ℕ) → qpow (x * x) k ≡ qpow x (k +ℕ k)
qpow-sq-mul x zero = refl
qpow-sq-mul x (suc k) = begin
  qpow (x * x) (suc k)                ≡⟨ qpow-suc (x * x) k ⟩
  qpow (x * x) k * (x * x)            ≡⟨ cong (_* (x * x)) (qpow-sq-mul x k) ⟩
  qpow x (k +ℕ k) * (x * x)           ≡⟨ sym (qpow-step2 x (k +ℕ k)) ⟩
  qpow x (suc (suc (k +ℕ k)))         ≡⟨ cong (qpow x) (sym (dbl-add-suc k)) ⟩
  qpow x (suc k +ℕ suc k)             ∎

-- For a base in the unit interval the powers drop every two steps, since the square never exceeds one.
--
-- 底数落在单位区间内时，幂每两步下降一次，因为平方不超过一。
qpow-dec : (x : ℚ) → 0ℚ ≤ x → x ≤ 1ℚ → (n : ℕ)
         → qpow x (suc (suc n)) ≤ qpow x n
qpow-dec x 0≤x x≤1 n =
  subst (λ z → z ≤ qpow x n) (sym (qpow-step2 x n))
    (subst (λ z → qpow x n * (x * x) ≤ z) (*-identityʳ (qpow x n))
      (*-mono-≤-nonNeg {a = qpow x n} {a' = qpow x n}
                        {b = x * x} {b' = 1ℚ}
        (qpow-nonNeg x 0≤x n) (≤-refl {qpow x n})
        (subst (λ z → z ≤ x * x) (*-zeroˡ x)
          (*-mono-≤-nonNeg {a = 0ℚ} {a' = x} {b = x} {b' = x}
            (≤-refl {0ℚ}) 0≤x 0≤x (≤-refl {x})))
        (subst (λ z → x * x ≤ z) (*-identityˡ 1ℚ)
          (*-mono-≤-nonNeg {a = x} {a' = 1ℚ} {b = x} {b' = 1ℚ}
            0≤x x≤1 0≤x x≤1))))

------------------------------------------------------------------------
-- The odd index 2n+1
--
-- 奇下标 2n+1

-- idx n = 2n+1, and idx (suc n) equals suc (suc (idx n)) by one use of
-- the successor law of addition; that is what makes the decrease
-- argument one rewrite instead of an arithmetic detour.
--
-- idx n = 2n+1，且 idx (suc n) 经一次加法后继律即等于 suc (suc (idx n))；
-- 后者让递减论证只需一次改写，而不必绕道算术。
idx : ℕ → ℕ
idx n = suc (n +ℕ n)

-- One successor law of addition rewrites `idx (suc n)` into `suc (suc (idx n))`, so the decrease argument needs a single rewrite.
--
-- 一次加法后继律就把 `idx (suc n)` 改写成 `suc (suc (idx n))`，故递减论证只需一次改写。
idx-suc : (n : ℕ) → idx (suc n) ≡ suc (suc (idx n))
idx-suc n = cong (λ k → suc k) (NP.+-suc (suc n) n)

-- The odd index, once embedded, is nonzero, witnessed by its positivity.
--
-- 奇下标经嵌入后非零，见证取其正性。
idx-nz : (n : ℕ) → NonZero (embed (idx n))
idx-nz n = pos⇒nonZero (embed (idx n)) {{positive (0<embed (n +ℕ n))}}

-- The odd index grows with the argument, one successor step at a time.
--
-- 奇下标随自变量增长，每次一个后继步。
idx-inc : (n : ℕ) → idx n NB.≤ idx (suc n)
idx-inc n =
  subst (λ k → idx n NB.≤ k) (sym (idx-suc n))
    (NP.≤-trans (NP.n≤1+n (idx n)) (NP.n≤1+n (suc (idx n))))

------------------------------------------------------------------------
-- Terms of the arctangent series
--
-- 反正切级数的通项

-- atanTerm q n = q^(2n+1) * (1/(2n+1)). The reciprocal is written with an
-- explicit `NonZero` witness so that no instance is ever synthesised.
--
-- atanTerm q n = q^(2n+1) * (1/(2n+1))。倒数用显式的 `NonZero` 见证
-- 书写，因此任何时候都不会合成 instance。
atanInv : ℕ → ℚ
atanInv n = 1/_ (embed (idx n)) {{idx-nz n}}

-- The term of the arctangent series: the odd power of the base divided by the matching odd index.
--
-- 反正切级数的通项：底数的奇次幂除以对应的奇下标。
atanTerm : ℚ → ℕ → ℚ
atanTerm q n = qpow q (idx n) * atanInv n

-- The demonstrated index multiplied by its own reciprocal is one: the
-- only cancellation that clearing denominators needs.
--
-- 带见证的下标与其倒数之积为一：清分母所需的相消仅此一条。
idx·inv≡1 : (n : ℕ) → embed (idx n) * atanInv n ≡ 1ℚ
idx·inv≡1 n = *-inverseʳ (embed (idx n)) {{idx-nz n}}

-- The reciprocal of the odd index is nonnegative.
--
-- 奇下标的倒数非负。
atanInv-nonNeg : (n : ℕ) → 0ℚ ≤ atanInv n
atanInv-nonNeg n =
  <⇒≤ (positive⁻¹ (atanInv n)
    {{1/pos⇒pos (embed (idx n)) {{positive (0<embed (n +ℕ n))}}}})

-- The terms are nonnegative once the base is.
--
-- 底数非负时，各项亦非负。
atanTerm-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (n : ℕ) → 0ℚ ≤ atanTerm q n
atanTerm-nonNeg q 0≤q n =
  subst (λ z → z ≤ qpow q (idx n) * atanInv n) (*-zeroˡ (atanInv n))
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = qpow q (idx n)}
                      {b = atanInv n} {b' = atanInv n}
      (≤-refl {0ℚ}) (qpow-nonNeg q 0≤q (idx n))
      (atanInv-nonNeg n) (≤-refl {atanInv n}))

-- A base in the unit interval gives terms bounded by the reciprocal of the index alone.
--
-- 底数落在单位区间内时，各项被下标本身的倒数界定。
atanTerm-bound : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
               → atanTerm q n ≤ atanInv n
atanTerm-bound q 0≤q q≤1 n =
  subst (λ z → atanTerm q n ≤ z) (*-identityˡ (atanInv n))
    (*-mono-≤-nonNeg {a = qpow q (idx n)} {a' = 1ℚ}
                      {b = atanInv n} {b' = atanInv n}
      (qpow-nonNeg q 0≤q (idx n)) (qpow-le-one q 0≤q q≤1 (idx n))
      (atanInv-nonNeg n) (≤-refl {atanInv n}))

-- The terms decrease in the index: the power drops by two steps and the reciprocal is antitone.
--
-- 各项随下标递减：幂每两步下降，倒数又严格反单调。
atanTerm-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
             → atanTerm q (suc n) ≤ atanTerm q n
atanTerm-dec q 0≤q q≤1 n =
  *-mono-≤-nonNeg {a = qpow q (idx (suc n))} {a' = qpow q (idx n)}
                   {b = atanInv (suc n)} {b' = atanInv n}
    (qpow-nonNeg q 0≤q (idx (suc n)))
    (subst (λ k → qpow q k ≤ qpow q (idx n)) (sym (idx-suc n))
      (qpow-dec q 0≤q q≤1 (idx n)))
    (atanInv-nonNeg (suc n))
    (recip-antitone {a = embed (idx n)} {b = embed (idx (suc n))}
      (0<embed (n +ℕ n))
      (embed-mono-≤ {m = idx n} {n = idx (suc n)} (idx-inc n)))

------------------------------------------------------------------------
-- Alternating sums and their two-sided bound
--
-- 交错和及其双边界

-- The series' signs are produced by a local `sign`, whose only law we
-- need is that it is `1` or `-1` and that negating flips it. Both facts
-- are definitional consequences of the step `sign (suc n) = - sign n`,
-- so no parity function is introduced.
-- A partial sum is `altSum a d`, the sum of sign j * a j for j < d. Its
-- key property is that it stays inside [0, a 0] whenever `a` is non-
-- negative and decreasing; the proof needs the strengthened invariant
-- AltInfo, which records at the boundary which side of the bracket the
-- last term sits on. This is exactly the information the tail estimate
-- consumes later.
-- Two basic facts about `sign`.
--
-- 级数的符号由局部 `sign` 生成；只需两条律：取值 1 或 -1，取负即翻转。
-- 两者都是步进 sign (suc n) = - sign n 的定义性推论，因此不引入奇偶函数。
-- 部分和 altSum a d 是 sign j * a j 对 j < d 的求和。其关键性质是：只要
-- `a` 非负且递减，它就落在 [0, a 0] 内；证明需要强化不变式 AltInfo，
-- 逐层记录最后一项落在区间的哪一侧。这正是后续尾差估计要用的信息。
-- `sign` 的两条基本事实。
sign : ℕ → ℚ
sign zero    = 1ℚ
sign (suc n) = neg (sign n)

-- The sign is either one or minus one, a definitional consequence of the step rule.
--
-- 符号非一即负一，这是步进律的定义性推论。
sign-eq : (n : ℕ) → (sign n ≡ 1ℚ) ⊎ (sign n ≡ neg 1ℚ)
sign-eq zero    = inj₁ refl
sign-eq (suc n) with sign-eq n
... | inj₁ e = inj₂ (cong neg e)
... | inj₂ e = inj₁ (trans (cong neg e) (neg-involutive 1ℚ))

-- 1 and -1 are distinct, so a premise that asks sign n to be both is
-- discharged by contradiction.
--
-- 1 与 -1 不同，因此同时要求 sign n 取两者的前提一律用矛盾消去。
1≢neg1 : 1ℚ ≡ neg 1ℚ → ⊥
1≢neg1 e = <-asym (subst (λ z → 0ℚ < z) e 0<1) neg1<0
  where
  neg1<0 : neg 1ℚ < 0ℚ
  neg1<0 = subst (λ z → neg 1ℚ < z) (sym neg-0)
             (neg-antimono-< {0ℚ} {1ℚ} 0<1)

------------------------------------------------------------------------
-- Partial sums of an alternating series
--
-- 交错级数的部分和

-- The alternating sum accumulates signed terms up to the given depth.
--
-- 交错和按符号累加各项至给定深度。
altSum : (ℕ → ℚ) → ℕ → ℚ
altSum a zero    = 0ℚ
altSum a (suc d) = altSum a d + sign d * a d

-- Extending the partial sum by one term adds the signed next term, definitionally.
--
-- 部分和延展一项，即加上带符号的下一项，由定义直接给出。
altSum-suc : (a : ℕ → ℚ) (d : ℕ)
           → altSum a (suc d) ≡ altSum a d + sign d * a d
altSum-suc a d = refl

-- The first partial sum of an alternating series is its leading term.
--
-- 交错级数的第一个部分和就是它的首项。
altSum-one : (a : ℕ → ℚ) → altSum a 1 ≡ a 0
altSum-one a = begin
  altSum a 1            ≡⟨ altSum-suc a 0 ⟩
  altSum a 0 + 1ℚ * a 0 ≡⟨ +-identityˡ (1ℚ * a 0) ⟩
  1ℚ * a 0              ≡⟨ *-identityˡ (a 0) ⟩
  a 0                   ∎

-- Partial sums respect pointwise equality of the terms.
--
-- 部分和对被加项的逐点相等保持相等。
altSum-cong : (a b : ℕ → ℚ) (h : ∀ j → a j ≡ b j) (n : ℕ)
            → altSum a n ≡ altSum b n
altSum-cong a b h zero = refl
altSum-cong a b h (suc n) =
  cong₂ _+_ (altSum-cong a b h n) (cong (λ z → sign n * z) (h n))

------------------------------------------------------------------------
-- The strengthened invariant and its step
--
-- 强化不变式及其步进

-- AltInfo a d bundles four facts: the sum is non-negative, it is at most
-- a 0, and — depending on the parity of d — either the sum plus a d is
-- still below a 0, or a d alone already sits below the sum. The step
-- below splits on `sign d` through sign-eq; in each branch exactly one
-- of the two parity-dependent clauses has a false premise, discharged by
-- 1≢neg1.
--
-- AltInfo a d 捆绑四件事：和式非负、不超过 a 0，并且按 d 的奇偶，
-- 或者"和式 + a d"仍在 a 0 之下，或者 a d 本身已在和式之下。下面的步进
-- 用 sign-eq 对 `sign d` 分情况；每个分支里两条依赖奇偶的子句恰有一条
-- 前提为假，用 1≢neg1 消去。
AltInfo : (a : ℕ → ℚ) (d : ℕ) → Set
AltInfo a d =
  (0ℚ ≤ altSum a d) × (altSum a d ≤ a 0)
  × ((sign d ≡ 1ℚ) → altSum a d + a d ≤ a 0)
  × ((sign d ≡ neg 1ℚ) → a d ≤ altSum a d)

-- One step of the invariant: split on the parity of the index, and in each branch exactly one of the two parity-dependent clauses has a false premise.
--
-- 不变式的一步：按下标的奇偶分情况，每一支里两条依赖奇偶的子句恰有一条前提为假。
altSum-step : (a : ℕ → ℚ) (dec : ∀ n → a (suc n) ≤ a n)
              (0≤a : ∀ n → 0ℚ ≤ a n) (d : ℕ)
            → AltInfo a d → AltInfo a (suc d)
altSum-step a dec 0≤a d IH with sign-eq d
... | inj₁ e1 =
  let
    A  = proj₁ IH
    C  = proj₁ (proj₂ (proj₂ IH))
    bp = a d
    b  = a (suc d)
    step = trans (altSum-suc a d)
             (cong (λ z → altSum a d + z)
               (trans (cong (λ z → z * bp) e1) (*-identityˡ bp)))
    A' = subst (λ z → 0ℚ ≤ z) (sym step)
           (subst (λ z → z ≤ altSum a d + bp) (+-identityˡ 0ℚ)
             (+-mono-≤ {0ℚ} {altSum a d} {0ℚ} {bp} A (0≤a d)))
    B' = subst (λ z → z ≤ a 0) (sym step) (C e1)
    C' = λ e → ⊥-elim (1≢neg1 (sym (trans (sym (cong neg e1)) e)))
    D' = λ e →
           subst (λ z → b ≤ z) (sym step)
             (≤-trans (dec d)
               (subst (λ z → bp ≤ z) (+-comm bp (altSum a d))
                 (le-self-add {p = bp} {q = altSum a d} A)))
  in A' , B' , C' , D'
... | inj₂ e2 =
  let
    B  = proj₁ (proj₂ IH)
    D  = proj₂ (proj₂ (proj₂ IH))
    bp = a d
    b  = a (suc d)
    negTimes = begin
      sign d * bp
        ≡⟨ cong (λ z → z * bp) e2 ⟩
      (neg 1ℚ) * bp
        ≡⟨ sym (neg-distribˡ-* 1ℚ bp) ⟩
      neg (1ℚ * bp)
        ≡⟨ cong neg (*-identityˡ bp) ⟩
      neg bp
      ∎
    step = trans (altSum-suc a d) (cong (λ z → altSum a d + z) negTimes)
    negb≤0 : neg bp ≤ 0ℚ
    negb≤0 = subst (λ z → neg bp ≤ z) (sym neg-0)
               (neg-antimono-≤ {0ℚ} {bp} (0≤a d))
    subL : altSum a d + neg bp ≤ altSum a d
    subL = ≤-trans (+-monoʳ-≤ (altSum a d) negb≤0)
             (≤-reflexive (+-identityʳ (altSum a d)))
    leftEq : (altSum a d + neg bp) + bp ≤ altSum a d
    leftEq = begin≤
      (altSum a d + neg bp) + bp
        ≈⟨ +-assoc (altSum a d) (neg bp) bp ⟩
      altSum a d + (neg bp + bp)
        ≤⟨ +-monoʳ-≤ (altSum a d) (≤-reflexive (+-inverseˡ bp)) ⟩
      altSum a d + 0ℚ
        ≈⟨ +-identityʳ (altSum a d) ⟩
      altSum a d
      ≤∎
    leftPart : (altSum a d + neg bp) + b ≤ altSum a d
    leftPart = ≤-trans (+-monoʳ-≤ (altSum a d + neg bp) (dec d)) leftEq
    A' = subst (λ z → 0ℚ ≤ z) (sym step)
           (0≤diff {a = bp} {b = altSum a d} (D e2))
    B' = subst (λ z → z ≤ a 0) (sym step) (≤-trans subL B)
    C' = λ e → subst (λ z → z + b ≤ a 0) (sym step) (≤-trans leftPart B)
    D' = λ e → ⊥-elim (1≢neg1
           (trans (sym (trans (cong neg e2) (neg-involutive 1ℚ))) e))
  in A' , B' , C' , D'

-- The induction is structural on d; the step is kept as a separate
-- function so that the termination checker sees only `d -> suc d`.
--
-- 归纳对 d 结构进行；步进单独成函数，使终止检查只看到 `d -> suc d`。
altSum-info : (a : ℕ → ℚ) (dec : ∀ n → a (suc n) ≤ a n)
              (0≤a : ∀ n → 0ℚ ≤ a n) (d : ℕ) → AltInfo a d
altSum-info a dec 0≤a zero =
  ≤-refl {0ℚ} , 0≤a 0
  , (λ e → ≤-reflexive (+-identityˡ (a 0)))
  , (λ e → ⊥-elim (1≢neg1 e))
altSum-info a dec 0≤a (suc d) = altSum-step a dec 0≤a d (altSum-info a dec 0≤a d)

-- The bound consumed later, stated without the parity clauses.
--
-- 后续要用的界，去掉奇偶子句后即为下面的形式。
altSum-bounds : (a : ℕ → ℚ) (dec : ∀ n → a (suc n) ≤ a n)
                (0≤a : ∀ n → 0ℚ ≤ a n) (d : ℕ)
              → (0ℚ ≤ altSum a d) × (altSum a d ≤ a 0)
altSum-bounds a dec 0≤a d =
  let I = altSum-info a dec 0≤a d in proj₁ I , proj₁ (proj₂ I)

------------------------------------------------------------------------
-- The sign is multiplicative and the partial sums shift additively
--
-- 符号可乘，部分和可平移

-- The sign of a sum is the product of the signs.
--
-- 和的符号等于符号之积。
sign-add : (m n : ℕ) → sign (m +ℕ n) ≡ sign m * sign n
sign-add zero n = sym (*-identityˡ (sign n))
sign-add (suc m) n =
  trans (cong neg (sign-add m n)) (neg-distribˡ-* (sign m) (sign n))

-- Shifting the partial sum: from index `n` on, the tail factors out the sign and starts over from zero.
--
-- 部分和的平移：自下标 `n` 起，尾段把符号提出并从零重新起算。
shift : (a : ℕ → ℚ) (n d : ℕ)
      → altSum a (n +ℕ d)
        ≡ altSum a n + sign n * altSum (λ j → a (n +ℕ j)) d
shift a n zero = begin
  altSum a (n +ℕ 0)        ≡⟨ cong (altSum a) (NP.+-identityʳ n) ⟩
  altSum a n               ≡⟨ sym (+-identityʳ (altSum a n)) ⟩
  altSum a n + 0ℚ          ≡⟨ cong (altSum a n +_) (sym (*-zeroʳ (sign n))) ⟩
  altSum a n + sign n * 0ℚ ∎

shift a n (suc d) = begin
  altSum a (n +ℕ suc d)
    ≡⟨ cong (altSum a) (NP.+-suc n d) ⟩
  altSum a (suc (n +ℕ d))
    ≡⟨ altSum-suc a (n +ℕ d) ⟩
  altSum a (n +ℕ d) + sign (n +ℕ d) * a (n +ℕ d)
    ≡⟨ cong (_+ sign (n +ℕ d) * a (n +ℕ d)) (shift a n d) ⟩
  (altSum a n + sign n * altSum (λ j → a (n +ℕ j)) d)
    + sign (n +ℕ d) * a (n +ℕ d)
    ≡⟨ cong ((altSum a n + sign n * altSum (λ j → a (n +ℕ j)) d) +_) step2 ⟩
  (altSum a n + sign n * altSum (λ j → a (n +ℕ j)) d)
    + sign n * (sign d * a (n +ℕ d))
    ≡⟨ +-assoc (altSum a n)
         (sign n * altSum (λ j → a (n +ℕ j)) d)
         (sign n * (sign d * a (n +ℕ d))) ⟩
  altSum a n + (sign n * altSum (λ j → a (n +ℕ j)) d
                + sign n * (sign d * a (n +ℕ d)))
    ≡⟨ cong (altSum a n +_)
         (sym (*-distribˡ-+ (sign n)
                (altSum (λ j → a (n +ℕ j)) d)
                (sign d * a (n +ℕ d)))) ⟩
  altSum a n + sign n * (altSum (λ j → a (n +ℕ j)) d
                        + sign d * a (n +ℕ d))  ∎
  where
  step2 : sign (n +ℕ d) * a (n +ℕ d) ≡ sign n * (sign d * a (n +ℕ d))
  step2 = begin
    sign (n +ℕ d) * a (n +ℕ d)   ≡⟨ cong (_* a (n +ℕ d)) (sign-add n d) ⟩
    (sign n * sign d) * a (n +ℕ d) ≡⟨ *-assoc (sign n) (sign d) (a (n +ℕ d)) ⟩
    sign n * (sign d * a (n +ℕ d)) ∎

------------------------------------------------------------------------
-- The tail of the alternating sum is bounded by its first term
--
-- 交错和尾段由其首项界定

-- The absolute value of one is one.
--
-- 一的绝对值等于一。
one-abs : ∣ 1ℚ ∣ ≡ 1ℚ
one-abs = 0≤p⇒∣p∣≡p {1ℚ} 0≤1

-- The absolute value of the sign is one, whatever the index.
--
-- 无论下标为何，符号的绝对值都为一。
sign-abs : (n : ℕ) → ∣ sign n ∣ ≡ 1ℚ
sign-abs n with sign-eq n
... | inj₁ e = subst (λ z → ∣ z ∣ ≡ 1ℚ) (sym e) one-abs
... | inj₂ e = subst (λ z → ∣ z ∣ ≡ 1ℚ) (sym e)
                 (trans (∣-p∣≡∣p∣ 1ℚ) one-abs)

-- The tail of the alternating sum is bounded by its first term, because the tail is itself an alternating sum sitting in `[0, a n]`.
--
-- 交错和尾段由首项界定，因为尾段本身是落在 `[0, a n]` 内的交错和。
altSum-tail : (a : ℕ → ℚ) (dec : ∀ k → a (suc k) ≤ a k)
              (0≤a : ∀ k → 0ℚ ≤ a k) (n d : ℕ)
            → ∣ altSum a (n +ℕ d) - altSum a n ∣ ≤ a n
altSum-tail a dec 0≤a n d =
  let
    dec' : ∀ j → a (n +ℕ suc j) ≤ a (n +ℕ j)
    dec' j = subst (λ z → a z ≤ a (n +ℕ j)) (sym (NP.+-suc n j)) (dec (n +ℕ j))
    I : (0ℚ ≤ altSum (λ j → a (n +ℕ j)) d)
        × (altSum (λ j → a (n +ℕ j)) d ≤ a (n +ℕ 0))
    I = altSum-bounds (λ j → a (n +ℕ j)) dec' (λ j → 0≤a (n +ℕ j)) d
    tailEq : altSum a (n +ℕ d) - altSum a n
             ≡ sign n * altSum (λ j → a (n +ℕ j)) d
    tailEq = trans (cong (λ z → z - altSum a n) (shift a n d))
              (sub-sum-swap (altSum a n)
                (sign n * altSum (λ j → a (n +ℕ j)) d))
    absEq : ∣ altSum a (n +ℕ d) - altSum a n ∣
            ≡ altSum (λ j → a (n +ℕ j)) d
    absEq = begin
      ∣ altSum a (n +ℕ d) - altSum a n ∣
        ≡⟨ cong ∣_∣ tailEq ⟩
      ∣ sign n * altSum (λ j → a (n +ℕ j)) d ∣
        ≡⟨ ∣p*q∣≡∣p∣*∣q∣ (sign n) (altSum (λ j → a (n +ℕ j)) d) ⟩
      ∣ sign n ∣ * ∣ altSum (λ j → a (n +ℕ j)) d ∣
        ≡⟨ cong (_* ∣ altSum (λ j → a (n +ℕ j)) d ∣) (sign-abs n) ⟩
      1ℚ * ∣ altSum (λ j → a (n +ℕ j)) d ∣
        ≡⟨ *-identityˡ ∣ altSum (λ j → a (n +ℕ j)) d ∣ ⟩
      ∣ altSum (λ j → a (n +ℕ j)) d ∣
        ≡⟨ 0≤p⇒∣p∣≡p (proj₁ I) ⟩
      altSum (λ j → a (n +ℕ j)) d
      ∎
    bound : altSum (λ j → a (n +ℕ j)) d ≤ a n
    bound = subst (λ z → altSum (λ j → a (n +ℕ j)) d ≤ z)
              (cong (λ k → a k) (NP.+-identityʳ n)) (proj₂ I)
  in subst (λ z → z ≤ a n) (sym absEq) bound

------------------------------------------------------------------------
-- The atangent partial sums are Cauchy, with an explicit modulus
--
-- 反正切部分和是柯西列，且模数显式

-- The tail estimate compares any two positions once we know which one
-- comes first. On ℕ that order is decided by ≤-total, and the larger
-- index is written as the smaller one plus (larger ∸ smaller), which is
-- exactly the shape `altSum-tail` consumes; the transport happens on the
-- *values* of altSum (via cong) rather than on the index, so no motive
-- ever mentions a call-term applied to a variable.
-- The modulus is suc k. Since ε k = 1/(k+1) while atanInv (suc k) =
-- 1/(2k+3), the reciprocal is strictly antitone, so the tail bound a n
-- is below ε k as soon as n ≥ suc k.
--
-- 只要知道两个位置谁在前，尾差估计就能比较任意两项。ℕ 上的这个次序由
-- ≤-total 判定，而较大指标写成"较小指标 + (大 ∸ 小)"，正是 `altSum-tail`
-- 需要的形状；搬移发生在 altSum 的*值*上（经 cong），而不是在指标上，
-- 于是没有任何 motive 提及以变量为实参的 call-term。
-- 模数取 suc k。因为 ε k = 1/(k+1) 而 atanInv (suc k) = 1/(2k+3)，
-- 倒数严格反单调，所以只要 n ≥ suc k，尾界 a n 就低于 ε k。
atanInv-lt-ε : (k n : ℕ) → suc k NB.≤ n → atanInv n < ε k
atanInv-lt-ε k n k≤n =
  let
    hLt : suc k NB.< idx n
    hLt = NP.≤-trans (NB.s≤s k≤n) (NB.s≤s (NP.m≤m+n n n))
  in strict-recip (embed (suc k)) (embed (idx n)) (0<embed k)
       (embed-mono-< hLt)

-- Two sufficiently late partial sums differ by less than the tolerance: the tail bound is monotone and the reciprocal is strict.
--
-- 两个足够靠后的部分和之差小于容差：尾界单调，倒数严格。
atan-pair : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (k n m : ℕ)
          → suc k NB.≤ n → suc k NB.≤ m
          → ∣ altSum (atanTerm q) n - altSum (atanTerm q) m ∣ < ε k
atan-pair q 0≤q q≤1 k n m n≥ m≥ with NP.≤-total n m
... | inj₁ n≤m =
  let
    e : n +ℕ (m ∸ n) ≡ m
    e = NP.m+[n∸m]≡n {n} {m} n≤m
    tail : ∣ altSum (atanTerm q) (n +ℕ (m ∸ n)) - altSum (atanTerm q) n ∣
           ≤ atanTerm q n
    tail = altSum-tail (atanTerm q) (atanTerm-dec q 0≤q q≤1)
             (atanTerm-nonNeg q 0≤q) n (m ∸ n)
    atM : ∣ altSum (atanTerm q) m - altSum (atanTerm q) n ∣ ≤ atanTerm q n
    atM = subst (λ z → ∣ z - altSum (atanTerm q) n ∣ ≤ atanTerm q n)
            (cong (altSum (atanTerm q)) e) tail
    left : ∣ altSum (atanTerm q) m - altSum (atanTerm q) n ∣ < ε k
    left = begin< (∣ altSum (atanTerm q) m - altSum (atanTerm q) n ∣)
      ≤⟨ atM ⟩≤⟨ atanTerm-bound q 0≤q q≤1 n ⟩<[ atanInv-lt-ε k n n≥ ]
    absEq : ∣ altSum (atanTerm q) m - altSum (atanTerm q) n ∣
            ≡ ∣ altSum (atanTerm q) n - altSum (atanTerm q) m ∣
    absEq = trans
              (cong ∣_∣
                (sym (neg-sub (altSum (atanTerm q) n) (altSum (atanTerm q) m))))
              (∣-p∣≡∣p∣ (altSum (atanTerm q) n - altSum (atanTerm q) m))
  in subst (λ z → z < ε k) absEq left
... | inj₂ m≤n =
  let
    e : m +ℕ (n ∸ m) ≡ n
    e = NP.m+[n∸m]≡n {m} {n} m≤n
    tail : ∣ altSum (atanTerm q) (m +ℕ (n ∸ m)) - altSum (atanTerm q) m ∣
           ≤ atanTerm q m
    tail = altSum-tail (atanTerm q) (atanTerm-dec q 0≤q q≤1)
             (atanTerm-nonNeg q 0≤q) m (n ∸ m)
  in begin< (∣ altSum (atanTerm q) n - altSum (atanTerm q) m ∣)
       ≤⟨ subst (λ z → ∣ z - altSum (atanTerm q) m ∣ ≤ atanTerm q m)
              (cong (altSum (atanTerm q)) e) tail ⟩≤⟨
       atanTerm-bound q 0≤q q≤1 m ⟩<[ atanInv-lt-ε k m m≥ ]

-- The modulus is the successor: from index `suc k` on, the tail bound already sits below the tolerance.
--
-- 模数取后继：自下标 `suc k` 起，尾界已低于容差。
atan-cauchy : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (k : ℕ)
            → Σ ℕ (λ N → ∀ n m → N NB.≤ n → N NB.≤ m
                          → ∣ altSum (atanTerm q) n - altSum (atanTerm q) m ∣
                            < ε k)
atan-cauchy q 0≤q q≤1 k =
  suc k , λ n m n≥ m≥ → atan-pair q 0≤q q≤1 k n m n≥ m≥

-- The arctangent series as a Cauchy sequence, ready for the completion bridge.
--
-- 反正切级数作为柯西列，可直接交给完备化桥。
atanSeq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) → CauchySeq
atanSeq q 0≤q q≤1 = record
  { f      = λ n → altSum (atanTerm q) n
  ; μ      = λ k → suc k
  ; cauchy = λ k n m n≥ m≥ → atan-pair q 0≤q q≤1 k n m n≥ m≥
  }

------------------------------------------------------------------------
-- atan as a real interval
--
-- 反正切的实区间

-- The completion bridge turns the Cauchy sequence of partial sums into a
-- RealI; nothing else is needed at this layer, because the sequence of
-- rationals is itself the object that cauchy→realI rebuilds intervals
-- from. The argument hypotheses stay explicit so that no work is done
-- here that belongs to the real-order layer.
-- The bound q ≤ 1 carries content: the term estimate atanTerm q n ≤
-- atanInv n runs through qpow-le-one, so the definition covers [0,1] and
-- nothing beyond it. Extending it to [0,∞) needs a reduction of q into
-- that interval, and the two reductions at hand (q ↦ 1/q and q ↦
-- q/(1+√(1+q²))) both need the addition or doubling formula for atan,
-- which this library lacks; the standard proof of that formula passes
-- through a zero derivative, hence through the derivative layer. The
-- full line is therefore scheduled after that layer, and Pi/Core only
-- ever asks for the value at one.
--
-- 完备性桥把部分和柯西列变成 RealI；这一层不需要别的，因为有部分和
-- 有理序列本身就是 cauchy→realI 重建区间所用的对象。参数假设保持显式，
-- 以免在本层做本属于实数序层的工作。
-- 界 q ≤ 1 并非虚设：通项估计 atanTerm q n ≤ atanInv n 经 qpow-le-one，
-- 故该定义只覆盖 [0,1]，别处无效。要扩到 [0,∞)，须把 q 归约进该区间，而
-- 现成的两条归约（q ↦ 1/q 与 q ↦ q/(1+√(1+q²)))都要 atan 的加法或倍角
-- 公式，本库没有此公式；其通常证明经导数为零，因而经导数层。全直线因此排在
-- 该层之后；Pi/Core 只需一个点处的值。
atanq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) → RealI
atanq q 0≤q q≤1 = cauchy→realI (atanSeq q 0≤q q≤1)

------------------------------------------------------------------------
-- The first series term is q itself
--
-- 级数首项即 q

-- qpow q 1 is definitionally 1ℚ * q and atanInv 0 is definitionally
-- 1ℚ, so two identity laws close the equation. This is a statement
-- about the term layer, hence it lives at the end of Core rather than in
-- Atan/Order.
--
-- qpow q 1 定义性地等于 1ℚ * q，atanInv 0 定义性地等于 1ℚ，故两条单位律
-- 即可闭合该等式。这是关于通项层的事实，因此落在 Core 末尾而不是
-- Atan/Order。
atanTerm-zero : (q : ℚ) → atanTerm q 0 ≡ q
atanTerm-zero q = begin
  qpow q (idx 0) * atanInv 0
    ≡⟨ cong (λ z → z * atanInv 0) (*-identityˡ q) ⟩
  q * atanInv 0
    ≡⟨ *-identityʳ q ⟩
  q                         ∎

------------------------------------------------------------------------
-- Negation and the Cauchy bridge
--
-- 取负与柯西桥

-- An odd power of a negated base is the negation of the same power.
--
-- 取负底数的奇次幂等于同一幂的取负。
qpow-neg : (q : ℚ) (n : ℕ) → qpow (neg q) (idx n) ≡ neg (qpow q (idx n))
qpow-neg q zero =
  begin
    qpow (neg q) (idx 0)
  ≡⟨⟩
    1ℚ * neg q
  ≡⟨ *-identityˡ (neg q) ⟩
    neg q
  ≡⟨ sym (cong neg (*-identityˡ q)) ⟩
    neg (1ℚ * q)
  ≡⟨⟩
    neg (qpow q (idx 0))
  ∎
qpow-neg q (suc n) =
  begin
    qpow (neg q) (idx (suc n))
  ≡⟨ cong (qpow (neg q)) (idx-suc n) ⟩
    qpow (neg q) (suc (suc (idx n)))
  ≡⟨ qpow-step2 (neg q) (idx n) ⟩
    qpow (neg q) (idx n) * (neg q * neg q)
  ≡⟨ cong₂ _*_ (qpow-neg q n) (neg-neg-mul q q) ⟩
    neg (qpow q (idx n)) * (q * q)
  ≡⟨ sym (neg-distribˡ-* (qpow q (idx n)) (q * q)) ⟩
    neg (qpow q (idx n) * (q * q))
  ≡⟨ cong neg (sym (qpow-step2 q (idx n))) ⟩
    neg (qpow q (suc (suc (idx n))))
  ≡⟨ cong (λ k → neg (qpow q k)) (sym (idx-suc n)) ⟩
    neg (qpow q (idx (suc n)))
  ∎

-- The arctangent term is odd in its base.
--
-- 反正切通项关于底数为奇函数。
atanTerm-neg : (q : ℚ) (n : ℕ) → atanTerm (neg q) n ≡ neg (atanTerm q n)
atanTerm-neg q n =
  begin
    qpow (neg q) (idx n) * atanInv n
  ≡⟨ cong (_* atanInv n) (qpow-neg q n) ⟩
    neg (qpow q (idx n)) * atanInv n
  ≡⟨ sym (neg-distribˡ-* (qpow q (idx n)) (atanInv n)) ⟩
    neg (qpow q (idx n) * atanInv n)
  ∎

-- Partial sums of pointwise-negated terms are the negated partial sums.
--
-- 逐项取负后的部分和等于部分和的取负。
altSum-neg : (a a' : ℕ → ℚ) (h : ∀ n → a' n ≡ neg (a n)) (d : ℕ)
           → altSum a' d ≡ neg (altSum a d)
altSum-neg a a' h zero = sym neg-0
altSum-neg a a' h (suc d) =
  begin
    altSum a' (suc d)
  ≡⟨ altSum-suc a' d ⟩
    altSum a' d + sign d * a' d
  ≡⟨ cong₂ _+_ (altSum-neg a a' h d) (cong (sign d *_) (h d)) ⟩
    neg (altSum a d) + sign d * neg (a d)
  ≡⟨ cong (neg (altSum a d) +_) (sym (neg-distribʳ-* (sign d) (a d))) ⟩
    neg (altSum a d) + neg (sign d * a d)
  ≡⟨ sym (neg-distrib-+ (altSum a d) (sign d * a d)) ⟩
    neg (altSum a d + sign d * a d)
  ≡⟨ cong neg (sym (altSum-suc a d)) ⟩
    neg (altSum a (suc d))
  ∎

-- Negating every value of a Cauchy sequence keeps it Cauchy.
--
-- 逐项取负保持柯西性。
map-neg : CauchySeq → CauchySeq
map-neg x = record
  { f      = λ n → neg (f x n)
  ; μ      = μ x
  ; cauchy = λ k n m n≥ m≥ →
      subst (λ z → z < ε k)
        (sym (neg-diff-abs (f x n) (f x m)))
        (cauchy x k n m n≥ m≥)
  }

-- The sampling index does not see the negated values.
--
-- 采样下标对逐项取负不变。
M-same : (x : CauchySeq) (n : ℕ) → M (map-neg x) n ≡ M x n
M-same x zero = refl
M-same x (suc n) = cong₂ _⊔_ (M-same x n) refl

-- The negation of a Cauchy sequence and the negation of its
-- nested-interval real agree: the bridge exchanges with `negℝ`.
--
-- 有理柯西列的取负与其嵌套区间实数的取负一致：桥与 negℝ 可交换。
cauchy-neg : (x : CauchySeq)
           → cauchy→realI (map-neg x) ≈ℝ negℝ (cauchy→realI x)
cauchy-neg x = ≈ℝ-of-eq _ _ λ n →
  begin
    centre (cauchy→realI (map-neg x)) n
  ≡⟨ centre-cauchy→realI (map-neg x) n ⟩
    f (map-neg x) (M (map-neg x) n)
  ≡⟨⟩
    neg (f x (M (map-neg x) n))
  ≡⟨ cong (λ k → neg (f x k)) (M-same x n) ⟩
    neg (f x (M x n))
  ≡⟨ cong neg (sym (centre-cauchy→realI x n)) ⟩
    neg (centre (cauchy→realI x) n)
  ≡⟨ sym (centre-neg (cauchy→realI x) n) ⟩
    centre (negℝ (cauchy→realI x)) n
  ∎

-- The negated series has the same partial sums as the series at the
-- negated base.
--
-- 取负后的级数与取负底数处的级数有相同的部分和。
atanSeq-neg-f : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
              → f (map-neg (atanSeq r 0≤r r≤1)) n
                ≡ altSum (atanTerm (neg r)) n
atanSeq-neg-f r 0≤r r≤1 n =
  sym (altSum-neg (atanTerm r) (atanTerm (neg r)) (atanTerm-neg r) n)

-- The arctangent is odd on the unit interval: the series at a negative
-- base, read through the bridge, is the negation of the value at the
-- absolute value.
--
-- 反正切在单位区间上为奇函数：负底数处的级数经桥读出后，是绝对值处取值的取负。
atan-neg : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
         → cauchy→realI (map-neg (atanSeq r 0≤r r≤1))
           ≈ℝ negℝ (atanq r 0≤r r≤1)
atan-neg r 0≤r r≤1 = cauchy-neg (atanSeq r 0≤r r≤1)

------------------------------------------------------------------------
-- Laws of alternating partial sums
--
-- 交错部分和的定律

-- The partial sums are additive in the coefficient sequence.
--
-- 部分和关于系数列可加。
altSum-diff : (a b : ℕ → ℚ) (m : ℕ)
            → altSum a m - altSum b m ≡ altSum (λ j → a j - b j) m
altSum-diff a b zero = trans (cong (0ℚ +_) (neg-0)) (+-identityˡ 0ℚ)
altSum-diff a b (suc m) = begin
  altSum a (suc m) - altSum b (suc m)
    ≡⟨ cong₂ (λ u v → u - v) (altSum-suc a m) (altSum-suc b m) ⟩
  (altSum a m + sign m * a m) - (altSum b m + sign m * b m)
    ≡⟨ sub-add-split (altSum a m) (altSum b m) (sign m * a m) (sign m * b m) ⟩
  (altSum a m - altSum b m) + (sign m * a m - sign m * b m)
    ≡⟨ cong₂ _+_ (altSum-diff a b m) (mul-sub-right (sign m) (a m) (b m)) ⟩
  altSum (λ j → a j - b j) m + sign m * (a m - b m)
    ≡⟨ sym (altSum-suc (λ j → a j - b j) m) ⟩
  altSum (λ j → a j - b j) (suc m) ∎

-- Every partial sum of a decreasing non-negative alternating series stays
-- at most its first term.
--
-- 递减非负交错级数的每个部分和都不超过首项。
altSum-first : (a : ℕ → ℚ) (dec : ∀ n → a (suc n) ≤ a n)
             (0≤a : ∀ n → 0ℚ ≤ a n) (d : ℕ)
           → altSum a d ≤ a 0
altSum-first a dec 0≤a d =
  proj₁ (proj₂ (altSum-info a dec 0≤a d))
