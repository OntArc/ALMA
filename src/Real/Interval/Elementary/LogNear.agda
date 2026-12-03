------------------------------------------------------------------------
-- Bounds of the logarithm at a shifted argument
--
-- 平移自变量处对数的界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.LogNear where

open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_)
open import Data.Rational.Properties using (<⇒≤)

open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-comm; +ℝ-assoc; +ℝ-identityʳ; +ℝ-inverseˡ; +ℝ-inverseʳ; negℝ-0ℝ
  ; sub-add-cancelℝ)
open import Real.Interval.Embed using
  (0ℝ<ℝ1ℝ; embedℚ-+; embedℚ-*; embedℚ-cong)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.UpperBound using (expq-near-zero-one)
open import Real.Interval.Exp.Full using (expq-total; expq-total-nonNeg)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg; expℝ-at-rat)
open import Real.Interval.Elementary.ExpNear using
  (expℝ-ge-linear; embedℚ-near-bound)
open import Real.Interval.Elementary.LogAdjunction using
  (log-total-le-expq; rat-le-log-of-expq-lt)
open import Real.Interval.Infimum using (≤ℝ-neg)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-nonNeg)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-identityʳ; *ℝ-distribˡ-+)
open import Real.Interval.Mul.Order using
  (*ℝ-nonNeg; *ℝ-≤-mono; ≈-<-respʳ; +ℝ-cong)
open import Real.Interval.OrderLaws using (<-+mono; ≈-<-resp)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (<⇒≤ℝ; ≈⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; <-≤ℝ-trans; ≤ℝ-<trans
  ; ≤-of-rat-above; ≤-of-rat-below-pos)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using (beginℝ≤_; _≤ℝ⟨_⟩_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤; embedℚ-reflect)

------------------------------------------------------------------------
-- The shifted argument
--
-- 平移后的自变量

-- The argument one plus an embedded rational.
--
-- 一与一个嵌入有理数之和。
one-plus : (u : ℚ) → RealI
one-plus u = 1ℝ +ℝ embedℚ u

-- A positive shift keeps the shifted argument above one. The one at the
-- front is exactly one after dropping the zero shift, and the shift is
-- non-negative.
--
-- 正平移把平移后的自变量留在一之上。前端的一在去掉零平移后恰为一，
-- 而平移量非负。
one-plus-ge-one : (u : ℚ) (0<u : 0ℚ < u) → 1ℝ ≤ℝ one-plus u
one-plus-ge-one u 0<u =
  beginℝ≤
    1ℝ             ≤ℝ⟨ ≈⇒≤ℝ (≈ℝ-sym (+ℝ-identityʳ 1ℝ)) ⟩
    1ℝ +ℝ 0ℝ      ≤ℝ⟨ ≤ℝ-+-monoˡ {x = 0ℝ} {y = embedℚ u} {z = 1ℝ}
                           (embed-nonNeg u (<⇒≤ 0<u)) ⟩
    1ℝ +ℝ embedℚ u ≤ℝ∎

-- A positive shift keeps the shifted argument positive, since it stays
-- above one.
--
-- 正平移保持自变量为正，因它留在一之上。
one-plus-pos : (u : ℚ) (0<u : 0ℚ < u) → 0ℝ <ℝ one-plus u
one-plus-pos u 0<u = <-≤ℝ-trans 0ℝ<ℝ1ℝ (one-plus-ge-one u 0<u)

-- The linear prediction dominates one plus the shift, and the set of
-- members of the exponential cut stays above that prediction.
--
-- 线性预测支配一与平移之和，而指数割的成员集合在该预测之上。
one-plus-le-expq : (q : ℚ) (0≤q : 0ℚ ≤ q) → one-plus q ≤ℝ expq-total q
one-plus-le-expq q 0≤q =
  let
    0≤eq = embed-nonNeg q 0≤q
    linear = ≤ℝ-resp-≈ ≈ℝ-refl (expℝ-at-rat q 0≤q)
               (expℝ-ge-linear (embedℚ q) 0≤eq)
  in
  ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (expq-total-nonNeg q 0≤q)) linear

------------------------------------------------------------------------
-- The logarithm at the shifted argument
--
-- 平移处的对数

-- The logarithm of one plus a positive rational is bounded above by that
-- rational. The cut at the shift dominates the linear prediction, so the
-- adjunction between the logarithm and the exponential puts the logarithm
-- under the shift itself.
--
-- 一加正有理数的对数以该有理数为上界。该点处的割在线性预测之上，
-- 故对数与指数之间的伴随关系把对数压在平移量之下。
log-one-plus-le :
  (u : ℚ) (0<u : 0ℚ < u) →
  logℝ-total (one-plus u) (one-plus-pos u 0<u) ≤ℝ embedℚ u
log-one-plus-le u 0<u =
  log-total-le-expq (one-plus u) (one-plus-pos u 0<u) u
    (one-plus-le-expq u (<⇒≤ 0<u))

-- The same bound against any rational not below the shift.
--
-- 同一上界对任何不低于平移量的有理数成立。
log-one-plus-le-rat :
  (u q : ℚ) (0<u : 0ℚ < u) (u≤q : u ≤ q) →
  logℝ-total (one-plus u) (one-plus-pos u 0<u) ≤ℝ embedℚ q
log-one-plus-le-rat u q 0<u u≤q =
  ≤ℝ-trans (log-one-plus-le u 0<u) (embedℚ-≤ u q u≤q)

-- The logarithm of one plus a positive rational is non-negative, since
-- the argument stays above one.
--
-- 一加正有理数的对数非负，因自变量留在一之上。
log-one-plus-nonNeg :
  (u : ℚ) (0<u : 0ℚ < u) →
  0ℝ ≤ℝ logℝ-total (one-plus u) (one-plus-pos u 0<u)
log-one-plus-nonNeg u 0<u =
  log-total-nonNeg (one-plus u) (one-plus-pos u 0<u) (one-plus-ge-one u 0<u)

------------------------------------------------------------------------
-- Shifting by a real increment
--
-- 实数增量的平移

-- The argument one plus a non-negative real increment.
--
-- 一与一个非负实增量之和。
one-plus-real : (u : RealI) → RealI
one-plus-real u = 1ℝ +ℝ u

-- A non-negative real shift keeps the argument above one.
--
-- 非负实平移把自变量留在一之上。
one-plus-real-ge-one : (u : RealI) (0≤u : 0ℝ ≤ℝ u) → 1ℝ ≤ℝ one-plus-real u
one-plus-real-ge-one u 0≤u =
  beginℝ≤
    1ℝ        ≤ℝ⟨ ≈⇒≤ℝ (≈ℝ-sym (+ℝ-identityʳ 1ℝ)) ⟩
    1ℝ +ℝ 0ℝ ≤ℝ⟨ ≤ℝ-+-monoˡ {x = 0ℝ} {y = u} {z = 1ℝ} 0≤u ⟩
    1ℝ +ℝ u  ≤ℝ∎

-- A non-negative real shift keeps the argument positive.
--
-- 非负实平移保持自变量为正。
one-plus-real-pos : (u : RealI) (0≤u : 0ℝ ≤ℝ u) → 0ℝ <ℝ one-plus-real u
one-plus-real-pos u 0≤u = <-≤ℝ-trans 0ℝ<ℝ1ℝ (one-plus-real-ge-one u 0≤u)

-- The logarithm of one plus a non-negative real increment is bounded above
-- by that increment. Each rational above the increment bounds it, since the
-- linear prediction at that rational dominates the shifted argument.
--
-- 一加非负实增量的对数以该增量为上界。每个在该增量之上的有理数都成为界，
-- 因该有理数处的线性预测支配平移后的自变量。
log-one-plus-le-real :
  (u : RealI) (0≤u : 0ℝ ≤ℝ u) →
  logℝ-total (one-plus-real u) (one-plus-real-pos u 0≤u) ≤ℝ u
log-one-plus-le-real u 0≤u =
  let
    y = one-plus-real u
    0<y = one-plus-real-pos u 0≤u
  in
  ≤-of-rat-above (logℝ-total y 0<y) u
    (λ q u<eq →
      let
        0<eq = ≤ℝ-<trans {x = 0ℝ} {y = u} {z = embedℚ q} 0≤u u<eq
        0<q = embedℚ-reflect 0ℚ q 0<eq
        0≤q = <⇒≤ 0<q
        shift : y ≤ℝ one-plus q
        shift = ≤ℝ-+-monoˡ {x = u} {y = embedℚ q} {z = 1ℝ} (<⇒≤ℝ u<eq)
      in
      log-total-le-expq y 0<y q
        (≤ℝ-trans shift (one-plus-le-expq q 0≤q)))

------------------------------------------------------------------------
-- The squeeze with coefficient one
--
-- 系数为一的挤压

-- The logarithm of one plus a small non-negative real increment loses at
-- most the square of the increment. A rational below that quantity has its
-- exponential below the shifted argument, because the squared increment
-- dominates the square of the rational and one square is absorbed by the
-- subtraction.
--
-- 一加小的非负实增量的对数至多损失该增量的平方。在该量之下的有理数，
-- 其指数在平移后的自变量之下：因增量的平方支配该有理数的平方，
-- 而一个平方被减法吸收。
log-one-plus-ge-real-one :
  (u : RealI) (0≤u : 0ℝ ≤ℝ u) (u≤1 : u ≤ℝ 1ℝ) →
  u -ℝ (u *ℝ u)
    ≤ℝ logℝ-total (one-plus-real u) (one-plus-real-pos u 0≤u)
log-one-plus-ge-real-one u 0≤u u≤1 =
  let
    y = one-plus-real u
    0<y = one-plus-real-pos u 0≤u
    logY = logℝ-total y 0<y
    0≤logY = log-total-nonNeg y 0<y (one-plus-real-ge-one u 0≤u)
    0≤uu = *ℝ-nonNeg u u 0≤u 0≤u
    d : RealI
    d = u -ℝ (u *ℝ u)
    nS≤0 : negℝ (u *ℝ u) ≤ℝ 0ℝ
    nS≤0 = ≤ℝ-resp-≈ ≈ℝ-refl negℝ-0ℝ
             (≤ℝ-neg {x = 0ℝ} {y = u *ℝ u} 0≤uu)
    d≤u : d ≤ℝ u
    d≤u =
      beginℝ≤
        u +ℝ negℝ (u *ℝ u)
          ≤ℝ⟨ ≤ℝ-+-monoˡ {x = negℝ (u *ℝ u)} {y = 0ℝ} {z = u} nS≤0 ⟩
        u +ℝ 0ℝ  ≤ℝ⟨ ≈⇒≤ℝ (+ℝ-identityʳ u) ⟩
        u        ≤ℝ∎
  in
  ≤-of-rat-below-pos logY d 0≤logY
    (λ q 0≤q eq<d →
      let
        0≤eq = embed-nonNeg q 0≤q
        q<u = <-≤ℝ-trans {x = embedℚ q} {y = d} {z = u} eq<d d≤u
        q≤u = <⇒≤ℝ q<u
        q<1 = <-≤ℝ-trans {x = embedℚ q} {y = u} {z = 1ℝ} q<u u≤1
        q≤1 = <⇒≤ (embedℚ-reflect q 1ℚ q<1)
        A = embedℚ q *ℝ embedℚ q
        A≤ : A ≤ℝ u *ℝ u
        A≤ =
          beginℝ≤
            A              ≤ℝ⟨ *ℝ-≤-mono (embedℚ q) u (embedℚ q) q≤u 0≤eq ⟩
            u *ℝ embedℚ q  ≤ℝ⟨ ≈⇒≤ℝ (*ℝ-comm u (embedℚ q)) ⟩
            embedℚ q *ℝ u  ≤ℝ⟨ *ℝ-≤-mono (embedℚ q) u u q≤u 0≤u ⟩
            u *ℝ u         ≤ℝ∎
        add₁ : embedℚ q +ℝ A ≤ℝ embedℚ q +ℝ (u *ℝ u)
        add₁ = ≤ℝ-+-monoˡ {x = A} {y = u *ℝ u} {z = embedℚ q} A≤
        plus : embedℚ q +ℝ (u *ℝ u) <ℝ u
        plus = ≈-<-respʳ (sub-add-cancelℝ u (u *ℝ u))
                 (<-+mono (embedℚ q) d (u *ℝ u) eq<d)
        lt : embedℚ q +ℝ A <ℝ u
        lt = ≤ℝ-<trans add₁ plus
        expUpper : expq-total q ≤ℝ embedℚ (1ℚ + q + (q * q))
        expUpper = ≤ℝ-trans (≈⇒≤ℝ (expq-total-nonNeg q 0≤q))
                     (expq-near-zero-one q 0≤q q≤1)
        ea : (embedℚ q +ℝ A) +ℝ 1ℝ <ℝ u +ℝ 1ℝ
        ea = <-+mono (embedℚ q +ℝ A) u 1ℝ lt
        eb : 1ℝ +ℝ (embedℚ q +ℝ A) <ℝ 1ℝ +ℝ u
        eb = ≈-<-respʳ (≈ℝ-sym (+ℝ-comm 1ℝ u))
               (≈-<-resp (+ℝ-comm (embedℚ q +ℝ A) 1ℝ) ea)
        ec : (1ℝ +ℝ embedℚ q) +ℝ A <ℝ one-plus-real u
        ec = ≈-<-resp (≈ℝ-sym (+ℝ-assoc 1ℝ (embedℚ q) A)) eb
        ed : expq-total q ≤ℝ (1ℝ +ℝ embedℚ q) +ℝ A
        ed = ≤ℝ-resp-≈ ≈ℝ-refl (embedℚ-near-bound q) expUpper
        lt2 : expq-total q <ℝ one-plus-real u
        lt2 = ≤ℝ-<trans ed ec
      in
      rat-le-log-of-expq-lt y 0<y q lt2)

-- The logarithm at one plus a shift misses the shift by at most the squared
-- shift, and overshoots it not at all.
--
-- 一加平移处的对数与平移之差至多为平移平方，且从不超出平移。
log-one-plus-squeeze-one :
  (u : RealI) (0≤u : 0ℝ ≤ℝ u) (u≤1 : u ≤ℝ 1ℝ) →
  (logℝ-total (one-plus-real u) (one-plus-real-pos u 0≤u) -ℝ u ≤ℝ 0ℝ)
  × ((0ℝ -ℝ (u *ℝ u))
      ≤ℝ logℝ-total (one-plus-real u) (one-plus-real-pos u 0≤u) -ℝ u)
log-one-plus-squeeze-one u 0≤u u≤1 =
  let
    y = one-plus-real u
    0<y = one-plus-real-pos u 0≤u
    L = logℝ-total y 0<y
    upper : L -ℝ u ≤ℝ 0ℝ
    upper =
      beginℝ≤
        L -ℝ u       ≤ℝ⟨ ≤ℝ-+-mono {x = L} {y = u} {z = negℝ u}
                              (log-one-plus-le-real u 0≤u) ⟩
        u +ℝ negℝ u  ≤ℝ⟨ ≈⇒≤ℝ (+ℝ-inverseʳ u) ⟩
        0ℝ           ≤ℝ∎
    slide : (u -ℝ (u *ℝ u)) +ℝ negℝ u ≈ℝ 0ℝ -ℝ (u *ℝ u)
    slide =
      beginℝ
        (u +ℝ negℝ (u *ℝ u)) +ℝ negℝ u
          ≈ℝ⟨ +ℝ-comm (u +ℝ negℝ (u *ℝ u)) (negℝ u) ⟩
        negℝ u +ℝ (u +ℝ negℝ (u *ℝ u))
          ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc (negℝ u) u (negℝ (u *ℝ u))) ⟩
        (negℝ u +ℝ u) +ℝ negℝ (u *ℝ u)
          ≈ℝ⟨ +ℝ-cong (+ℝ-inverseˡ u) ≈ℝ-refl ⟩
        0ℝ +ℝ negℝ (u *ℝ u)
          ∎ℝ
    lower : 0ℝ -ℝ (u *ℝ u) ≤ℝ L -ℝ u
    lower =
      beginℝ≤
        0ℝ -ℝ (u *ℝ u)              ≤ℝ⟨ ≈⇒≤ℝ (≈ℝ-sym slide) ⟩
        (u -ℝ (u *ℝ u)) +ℝ negℝ u
          ≤ℝ⟨ ≤ℝ-+-mono {x = u -ℝ (u *ℝ u)} {y = L} {z = negℝ u}
                       (log-one-plus-ge-real-one u 0≤u u≤1) ⟩
        L +ℝ negℝ u                  ≤ℝ∎
  in
  upper , lower
