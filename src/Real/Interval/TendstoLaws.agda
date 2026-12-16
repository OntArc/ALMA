------------------------------------------------------------------------
-- Laws of neighbourhood convergence
--
-- 邻域收敛的定律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.TendstoLaws where

open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_)

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; negℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RegLimitLaws using
  (RegTendsto-const; RegTendsto-neg; RegTendsto-sub; RegTendsto-unique)
open import Real.Interval.RegTendsto using (RegTendsto; RegTendsto-add)
open import Real.Interval.RegTendstoFromTendsto using (RegTendsto-of-Tendsto)
open import Real.Interval.RegTendstoMul using (RegTendsto-mul)
open import Real.Interval.RegTendstoRecip using (RegTendsto-recip)
open import Real.Interval.Tendsto using (Tendsto)
open import Real.Interval.TendstoReg using (Tendsto-of-RegTendsto)

------------------------------------------------------------------------
-- Uniqueness
--
-- 唯一性

-- A neighbourhood-convergent sequence has one limit up to equivalence: the
-- bridge reads both hypotheses as regular convergence, and the regular
-- uniqueness finishes the argument.
--
-- 邻域收敛的序列在等价意义下只有一个极限：桥把两个前提读成正则收敛，其余由
-- 正则唯一性完成。
Tendsto-unique : {f : ℕ → RealI} {L M : RealI} → Tendsto f L → Tendsto f M → L ≈ℝ M
Tendsto-unique {f} {L} {M} tL tM =
  RegTendsto-unique (RegTendsto-of-Tendsto {f} {L} tL) (RegTendsto-of-Tendsto {f} {M} tM)

------------------------------------------------------------------------
-- Constant sequences
--
-- 常序列

-- A constant sequence converges to its value, carried across from the
-- constant law of the regular reading.
--
-- 常序列收敛到它的取值，由正则读法的常序列律搬运而来。
Tendsto-const : (x : RealI) → Tendsto (λ _ → x) x
Tendsto-const x = Tendsto-of-RegTendsto (RegTendsto-const x)

------------------------------------------------------------------------
-- Addition
--
-- 加法

-- Both premises cross the bridge, the regular addition law adds them, and
-- the sum limit crosses back.
--
-- 两个前提过桥，正则加法律把它们相加，再桥回和的极限。
Tendsto-add : {f g : ℕ → RealI} {L M : RealI} →
  Tendsto f L → Tendsto g M → Tendsto (λ n → f n +ℝ g n) (L +ℝ M)
Tendsto-add {f} {g} {L} {M} tL tM =
  Tendsto-of-RegTendsto
    (RegTendsto-add (RegTendsto-of-Tendsto {f} {L} tL)
      (RegTendsto-of-Tendsto {g} {M} tM))

------------------------------------------------------------------------
-- Negation
--
-- 取负

-- The regular negation law is carried across the bridge.
--
-- 正则取负律经桥搬运而来。
Tendsto-neg : {f : ℕ → RealI} {L : RealI} →
  Tendsto f L → Tendsto (λ n → negℝ (f n)) (negℝ L)
Tendsto-neg {f} {L} tL =
  Tendsto-of-RegTendsto (RegTendsto-neg (RegTendsto-of-Tendsto {f} {L} tL))

------------------------------------------------------------------------
-- Subtraction
--
-- 减法

-- The regular subtraction law is carried across the bridge.
--
-- 正则减法律经桥搬运而来。
Tendsto-sub : {f g : ℕ → RealI} {L M : RealI} →
  Tendsto f L → Tendsto g M → Tendsto (λ n → f n -ℝ g n) (L -ℝ M)
Tendsto-sub {f} {g} {L} {M} tL tM =
  Tendsto-of-RegTendsto
    (RegTendsto-sub (RegTendsto-of-Tendsto {f} {L} tL)
      (RegTendsto-of-Tendsto {g} {M} tM))

------------------------------------------------------------------------
-- Multiplication
--
-- 乘法

-- The regular multiplication law is carried across the bridge, keeping its
-- explicit sequence and limit arguments.
--
-- 正则乘法律经桥搬运而来，保留其显式的序列与极限参数。
Tendsto-mul : (f g : ℕ → RealI) (L M : RealI) →
  Tendsto f L → Tendsto g M → Tendsto (λ n → f n *ℝ g n) (L *ℝ M)
Tendsto-mul f g L M tL tM =
  Tendsto-of-RegTendsto
    (RegTendsto-mul f g L M (RegTendsto-of-Tendsto tL) (RegTendsto-of-Tendsto tM))

------------------------------------------------------------------------
-- Reciprocal
--
-- 倒数

-- The regular reciprocal law is carried across the bridge; the positivity
-- witnesses are those of the sequence and of the limit.
--
-- 正则倒数律经桥搬运而来；正性见证取自序列与极限各自的那一份。
Tendsto-recip : (f : ℕ → RealI) (0<f : ∀ n → 0ℝ <ℝ f n)
  (L : RealI) (0<L : 0ℝ <ℝ L) → Tendsto f L →
  Tendsto (λ n → recipℝ (f n) (0<f n)) (recipℝ L 0<L)
Tendsto-recip f 0<f L 0<L tL =
  Tendsto-of-RegTendsto (RegTendsto-recip f 0<f L 0<L (RegTendsto-of-Tendsto tL))

------------------------------------------------------------------------
-- The two readings agree
--
-- 两种读法等价

-- The two readings of convergence are interderivable, recorded as a pair of
-- implications: the neighbourhood reading is read off the regular law and
-- conversely.
--
-- 两种收敛读法互推，记为一对蕴涵：邻域读法由正则律读出，反向亦然。
Tendsto-RegTendsto-equiv :
  {f : ℕ → RealI} {L : RealI}
  → (RegTendsto f L → Tendsto f L) × (Tendsto f L → RegTendsto f L)
Tendsto-RegTendsto-equiv = Tendsto-of-RegTendsto , RegTendsto-of-Tendsto
