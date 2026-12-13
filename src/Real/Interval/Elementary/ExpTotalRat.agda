------------------------------------------------------------------------
-- The total exponential at non-negative rational exponents
--
-- 非负有理指数处的全域指数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.ExpTotalRat where

open import Data.Rational using (ℚ; 0ℚ; _≤_; _<_) renaming (-_ to neg)
open import Data.Rational.Properties using (<⇒≤; neg-antimono-<)
open import Data.Sum.Base using (inj₁; inj₂)

open import Base.RationalRing using (neg-involutive)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; negℝ)
open import Real.Interval.ArithLaws using (negℝ-0ℝ)
open import Real.Interval.Continuity using (0<embedℚ)
open import Real.Interval.Embed using (embedℚ-neg)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans; ≈ℝ-refl)
open import Real.Interval.Exp.Core using (expq)
open import Real.Interval.Exp.Full using
  (expq-total; expq-total-nonNeg; expq-total-pos; expq-total-as-inv; expq-cong)
open import Real.Interval.Exp.Approx using (expq-pos)
open import Real.Interval.Elementary.ExpTotal using (expT; expT-eq; expT-pos)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-pos)
open import Real.Interval.Elementary.ExpRat using (expℝ-at-rat; embed-nonNeg)
open import Real.Interval.Elementary.ExpSigned using (expℝ')
open import Real.Interval.Elementary.ExpNeg using (expInv; nonNeg-neg)
open import Real.Interval.Elementary.ExpTCong using (expInv-cong)
open import Real.Interval.Kit using (neg-of-nonpos)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-cong)
open import Real.Interval.Log.RoundTrip using (log-expq-total)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.NegLaws using (neg-emb-neg)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ)
open import Real.Interval.OrderLaws using (<-neg; ≈-<-resp)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-cong)

------------------------------------------------------------------------
-- Agreement at a rational point
--
-- 有理点处的一致

-- At a non-negative rational the total exponential is the total rational
-- exponential: shift-real drops away through expT-eq, the cut collapses by
-- expℝ-at-rat, and the two total branches agree by expq-total-nonNeg.
--
-- 在非负有理点处，全域指数就是全域有理指数：shift-real 经 expT-eq 消去，
-- 割由 expℝ-at-rat 塌缩，两个全域分支由 expq-total-nonNeg 对齐。
expT-at-rat : (q : ℚ) (0≤q : 0ℚ ≤ q) → expT (embedℚ q) ≈ℝ expq-total q
expT-at-rat q 0≤q =
  beginℝ
    expT (embedℚ q)
  ≈ℝ⟨ expT-eq (embedℚ q) (inj₁ (embed-nonNeg q 0≤q)) ⟩
    expℝ (embedℚ q) (embed-nonNeg q 0≤q)
  ≈ℝ⟨ expℝ-at-rat q 0≤q ⟩
    expq q 0≤q
  ≈ℝ⟨ ≈ℝ-sym (expq-total-nonNeg q 0≤q) ⟩
    expq-total q
  ∎ℝ

------------------------------------------------------------------------
-- The logarithm of the total exponential at a rational point
--
-- 有理点处全域指数的对数

-- Applying the logarithm returns the exponent: log-total-cong moves the
-- agreement of the exponentials to the logarithms, and log-expq-total
-- supplies the value at the rational point.
--
-- 取对数返回指数本身：log-total-cong 把指数的一致搬到对数上，
-- log-expq-total 给出有理点处的值。
log-expT-at-rat : (q : ℚ) (0≤q : 0ℚ ≤ q)
  → logℝ-total (expT (embedℚ q)) (expT-pos (embedℚ q)) ≈ℝ embedℚ q
log-expT-at-rat q 0≤q =
  ≈ℝ-trans
    (log-total-cong (expT (embedℚ q)) (expq-total q)
      (expT-pos (embedℚ q)) (expq-total-pos q) (expT-at-rat q 0≤q))
    (log-expq-total q)

------------------------------------------------------------------------
-- Agreement at a negative rational point
--
-- 负有理点处的一致

-- The embedding of a negative rational lies below zero: the sign moves
-- inside the embedding, negation flips the strict order, and zero is
-- recovered from negℝ 0ℝ.
--
-- 负有理点的嵌入低于零：符号搬进嵌入内部，取负翻转严格序，
-- 再由 negℝ 0ℝ 还原零点。
emb-neg<0 : (q : ℚ) (0<q : 0ℚ < q) → embedℚ (neg q) <ℝ 0ℝ
emb-neg<0 q 0<q =
  ≈-<-resp (≈ℝ-sym (embedℚ-neg q))
    (≈-<-respʳ (negℝ-0ℝ) (<-neg 0ℝ (embedℚ q) (0<embedℚ q 0<q)))

-- At a negative rational the total exponential is the inverse of the
-- exponential at the mirrored positive rational: expT-eq sends the
-- argument into the negative branch of expℝ', the cong moves
-- negℝ (embedℚ (- q)) to embedℚ q, and expInv is defined by the cut at
-- that point.
--
-- 在负有理点处，全域指数是镜像正有理点处指数的逆：expT-eq 把自变量送进
-- expℝ' 的负支，同余把 negℝ (embedℚ (- q)) 搬到 embedℚ q，
-- expInv 由该点处的割定义。
expT-at-neg-rat : (q : ℚ) (0<q : 0ℚ < q)
  → expT (embedℚ (neg q)) ≈ℝ expInv (embedℚ q) (embed-nonNeg q (<⇒≤ 0<q))
expT-at-neg-rat q 0<q =
  beginℝ
    expT (embedℚ (neg q))
  ≈ℝ⟨ expT-eq (embedℚ (neg q)) (inj₂ (emb-neg<0 q 0<q)) ⟩
    expℝ' (embedℚ (neg q)) (inj₂ (emb-neg<0 q 0<q))
  ≈ℝ⟨ ≈ℝ-refl ⟩
    expInv (negℝ (embedℚ (neg q)))
      (nonNeg-neg (embedℚ (neg q)) (<⇒≤ℝ (emb-neg<0 q 0<q)))
  ≈ℝ⟨ expInv-cong
          (negℝ (embedℚ (neg q))) (embedℚ q)
          (nonNeg-neg (embedℚ (neg q)) (<⇒≤ℝ (emb-neg<0 q 0<q)))
          (embed-nonNeg q (<⇒≤ 0<q))
          (neg-emb-neg q) ⟩
    expInv (embedℚ q) (embed-nonNeg q (<⇒≤ 0<q))
  ∎ℝ

-- A positive rational has a negative counterpart below zero: negation
-- reverses the strict order, and -0ℚ is 0ℚ by computation.
--
-- 正有理点的相反数低于零：取负翻转严格序，-0ℚ 按计算即为 0ℚ。
neg-<0 : (q : ℚ) → 0ℚ < q → neg q < 0ℚ
neg-<0 q 0<q = neg-antimono-< 0<q

-- The total branch at a doubly negated rational is the branch at the
-- original point: the two points are equal by neg-involutive, and
-- expq-cong carries the bound proofs along.
--
-- 双重取负的有理点与原点处的全域分支相同：两点由 neg-involutive 相等，
-- expq-cong 把界证据一并对齐。
expq-double-neg : (q : ℚ) (0<q : 0ℚ < q)
  → expq (neg (neg q)) (neg-of-nonpos {x = neg q} (<⇒≤ (neg-<0 q 0<q)))
    ≈ℝ expq q (<⇒≤ 0<q)
expq-double-neg q 0<q =
  expq-cong (neg (neg q)) q (neg-involutive q)
    (neg-of-nonpos {x = neg q} (<⇒≤ (neg-<0 q 0<q)))
    (<⇒≤ 0<q)

-- At a negative rational the total exponential is the total rational
-- exponential of that point: the inverse form is rewritten through
-- recipℝ-cong at the cut, and expq-total-as-inv reads it back as the
-- total branch at the negative point.
--
-- 在负有理点处，全域指数就是该点的全域有理指数：逆形式在割处经
-- recipℝ-cong 改写，再由 expq-total-as-inv 读回负点处的全域分支。
expT-at-neg-rat-total : (q : ℚ) (0<q : 0ℚ < q)
  → expT (embedℚ (neg q)) ≈ℝ expq-total (neg q)
expT-at-neg-rat-total q 0<q =
  beginℝ
    expT (embedℚ (neg q))
  ≈ℝ⟨ expT-at-neg-rat q 0<q ⟩
    expInv (embedℚ q) (embed-nonNeg q (<⇒≤ 0<q))
  ≈ℝ⟨ ≈ℝ-refl ⟩
    recipℝ (expℝ (embedℚ q) (embed-nonNeg q (<⇒≤ 0<q)))
            (expℝ-pos (embedℚ q) (embed-nonNeg q (<⇒≤ 0<q)))
  ≈ℝ⟨ recipℝ-cong
          (expℝ (embedℚ q) (embed-nonNeg q (<⇒≤ 0<q)))
          (expq q (<⇒≤ 0<q))
          (expℝ-pos (embedℚ q) (embed-nonNeg q (<⇒≤ 0<q)))
          (expq-pos q (<⇒≤ 0<q))
          (expℝ-at-rat q (<⇒≤ 0<q)) ⟩
    recipℝ (expq q (<⇒≤ 0<q)) (expq-pos q (<⇒≤ 0<q))
  ≈ℝ⟨ ≈ℝ-sym
          (recipℝ-cong
            (expq (neg (neg q)) (neg-of-nonpos {x = neg q} (<⇒≤ (neg-<0 q 0<q))))
            (expq q (<⇒≤ 0<q))
            (expq-pos (neg (neg q)) (neg-of-nonpos {x = neg q} (<⇒≤ (neg-<0 q 0<q))))
            (expq-pos q (<⇒≤ 0<q))
            (expq-double-neg q 0<q)) ⟩
    recipℝ (expq (neg (neg q)) (neg-of-nonpos {x = neg q} (<⇒≤ (neg-<0 q 0<q))))
            (expq-pos (neg (neg q)) (neg-of-nonpos {x = neg q} (<⇒≤ (neg-<0 q 0<q))))
  ≈ℝ⟨ ≈ℝ-sym (expq-total-as-inv (neg q) (neg-<0 q 0<q)) ⟩
    expq-total (neg q)
  ∎ℝ
