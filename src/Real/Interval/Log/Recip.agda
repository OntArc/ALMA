------------------------------------------------------------------------
-- The logarithm of a reciprocal
--
-- 倒数的对数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Log.Recip where

open import Data.Empty using (⊥)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _<_; -_)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; <⇒≤; <-cmp; neg-antimono-<)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; subst)

open import Base.RationalRing using (neg-0; neg-involutive)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; negℝ)
open import Real.Interval.ArithLaws using (negℝ-negℝ)
open import Real.Interval.DensityArch using (dense)
open import Real.Interval.Embed using (embedℚ-neg; 0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.LogAdjunction using (expq-gt-of-log-lt-rat)
open import Real.Interval.Exp.Approx using (expq-pos)
open import Real.Interval.Exp.Core using (expq)
open import Real.Interval.Exp.Full using
  (expq-total; expq-total-pos; expq-total-nonNeg; expq-total-mono; expq-cong
  ; expq-total-neg-pos; expq-total-as-inv)
open import Real.Interval.Exp.Order using (expq-zero)
open import Real.Interval.Infimum using (≤ℝ-neg; neg-emb-neg)
open import Real.Interval.Kit using (neg-of-nonpos)
open import Real.Interval.Log.Full as LogF using
  (logℝ-total; log-total-least; log-total-member; not-le-strict)
open import Real.Interval.Mul.Order using (≈-<-respʳ; ≈-neg)
open import Real.Interval.Order as Ord using (_<ℝ_; <-irrefl)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLaws using (≈-<-resp; <-neg)
open import Real.Interval.OrderLe using
  (≤ℝ-resp-≈; ≤ℝ-antisym; ≤ℝ-refl; <⇒≤ℝ)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using
  (recipℝ-pos; recipℝ-invol; recipℝ-cong; recipℝ-1)
open import Real.Interval.RecipOrder using (recipℝ-strict-antitone-of)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ<_; _≤ℝ⟨_⟩<_; _<ℝ⟨_⟩<_; _<ℝ⟨_⟩≤[_])
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)

------------------------------------------------------------------------
-- The exponent at a negated point
--
-- 取负点的指数

-- The total exponent at q equals one whenever q is zero, whatever proof
-- of nonnegativity is supplied.
--
-- q 为零时其全指数等于一，无论给出哪个非负性见证。
expq-total-one : (q : ℚ) → 0ℚ ≡ q → expq-total q ≈ℝ 1ℝ
expq-total-one q eq =
  beginℝ
    expq-total q
  ≈ℝ⟨ expq-total-nonNeg q (≤-reflexive eq) ⟩
    expq q (≤-reflexive eq)
  ≈ℝ⟨ expq-cong q 0ℚ (sym eq) (≤-reflexive eq) (≤-refl {0ℚ}) ⟩
    expq 0ℚ (≤-refl {0ℚ})
  ≈ℝ⟨ expq-zero ⟩
    1ℝ
  ∎ℝ

-- A zero equality survives the negation of its right end.
--
-- 零等式在右端取负后仍然成立。
neg-eq : (q : ℚ) → 0ℚ ≡ q → 0ℚ ≡ - q
neg-eq q eq = trans (sym neg-0) (cong -_ eq)

-- The total exponent at - r is the reciprocal of the one at r. The sign
-- of r is the only thing the proof needs: on either side of zero the
-- relation is the definition of the total exponent read backwards, and
-- at zero both sides collapse to one.
--
-- −r 处的全指数是 r 处全指数的倒数。证明只需要 r 的符号：零点两侧
-- 该关系都是全指数定义的逆向读法，在零点两侧同时塌缩为一。
expq-recip-branch :
  (r : ℚ) (t : Tri (0ℚ < r) (0ℚ ≡ r) (r < 0ℚ)) →
  recipℝ (expq-total r) (expq-total-pos r) ≈ℝ expq-total (- r)
expq-recip-branch r (tri< 0<r _ _) =
  beginℝ
    recipℝ (expq-total r) (expq-total-pos r)
  ≈ℝ⟨ recipℝ-cong (expq-total r) (expq r (<⇒≤ 0<r))
        (expq-total-pos r) (expq-pos r (<⇒≤ 0<r))
        (expq-total-nonNeg r (<⇒≤ 0<r)) ⟩
    recipℝ (expq r (<⇒≤ 0<r)) (expq-pos r (<⇒≤ 0<r))
  ≈ℝ⟨ ≈ℝ-sym (expq-total-neg-pos r 0<r) ⟩
    expq-total (- r)
  ∎ℝ

expq-recip-branch r (tri≈ _ eq _) =
  beginℝ
    recipℝ (expq-total r) (expq-total-pos r)
  ≈ℝ⟨ recipℝ-cong (expq-total r) 1ℝ
        (expq-total-pos r) 0ℝ<ℝ1ℝ
        (expq-total-one r eq) ⟩
    recipℝ 1ℝ 0ℝ<ℝ1ℝ
  ≈ℝ⟨ recipℝ-1 ⟩
    1ℝ
  ≈ℝ⟨ ≈ℝ-sym (expq-total-one (- r) (neg-eq r eq)) ⟩
    expq-total (- r)
  ∎ℝ

expq-recip-branch r (tri> _ _ r<0) =
  beginℝ
    recipℝ (expq-total r) (expq-total-pos r)
  ≈ℝ⟨ recipℝ-cong (expq-total r)
        (recipℝ (expq (- r) (neg-of-nonpos {x = r} (<⇒≤ r<0)))
                 (expq-pos (- r) (neg-of-nonpos {x = r} (<⇒≤ r<0))))
        (expq-total-pos r)
        (recipℝ-pos (expq (- r) (neg-of-nonpos {x = r} (<⇒≤ r<0)))
                    (expq-pos (- r) (neg-of-nonpos {x = r} (<⇒≤ r<0))))
        (expq-total-as-inv r r<0) ⟩
    recipℝ (recipℝ (expq (- r) (neg-of-nonpos {x = r} (<⇒≤ r<0)))
                   (expq-pos (- r) (neg-of-nonpos {x = r} (<⇒≤ r<0))))
            (recipℝ-pos (expq (- r) (neg-of-nonpos {x = r} (<⇒≤ r<0)))
                        (expq-pos (- r) (neg-of-nonpos {x = r} (<⇒≤ r<0))))
  ≈ℝ⟨ recipℝ-invol (expq (- r) (neg-of-nonpos {x = r} (<⇒≤ r<0)))
        (expq-pos (- r) (neg-of-nonpos {x = r} (<⇒≤ r<0))) ⟩
    expq (- r) (neg-of-nonpos {x = r} (<⇒≤ r<0))
  ≈ℝ⟨ ≈ℝ-sym (expq-total-nonNeg (- r) (neg-of-nonpos {x = r} (<⇒≤ r<0))) ⟩
    expq-total (- r)
  ∎ℝ

-- The branch on the sign of the rational.
--
-- 按有理数符号分支。
expq-recip : (r : ℚ) → recipℝ (expq-total r) (expq-total-pos r) ≈ℝ expq-total (- r)
expq-recip r = expq-recip-branch r (<-cmp 0ℚ r)

-- The same identity with the reciprocal taken at a negated point.
--
-- 同一条恒等式在取负点上的倒数一侧的读法。
expq-recip-neg :
  (r : ℚ) →
  recipℝ (expq-total (- r)) (expq-total-pos (- r)) ≈ℝ expq-total r
expq-recip-neg r =
  subst (λ z → recipℝ (expq-total (- r)) (expq-total-pos (- r)) ≈ℝ expq-total z)
    (neg-involutive r) (expq-recip (- r))

------------------------------------------------------------------------
-- The two cuts of a point and of its reciprocal
--
-- 一点与其倒数的两个割

-- The logarithm of the reciprocal of y is the negated logarithm of y.
--
-- y 的倒数的对数是被取负的 y 的对数。
module Recip (y : RealI) (0<y : 0ℝ <ℝ y) where

  -- A rational below y puts the reciprocal below the exponent at the
  -- negated rational: antitonicity turns expq-total r < y into
  -- 1/expq-total r < y⁻¹, and the exponent at the negated rational is
  -- that reciprocal.
  --
  -- y 之下的有理点使倒数落在取负有理点的指数之下：反单调性把
  -- expq-total r < y 变成 1/expq-total r < y⁻¹，而取负有理点的指数正是该倒数。
  key-upper :
    (r : ℚ) → expq-total r <ℝ y →
    recipℝ y 0<y <ℝ expq-total (- r)
  key-upper r r<y =
    ≈-<-respʳ (expq-recip r)
      (recipℝ-strict-antitone-of (expq-total r) y
        (expq-total-pos r) 0<y r<y)

  -- A rational in one cut and a rational in the other cannot add up to a
  -- nonnegative number: strict monotonicity of the exponent rules out
  -- - r ≤ q.
  --
  -- 两割中的有理点不可能加起来非负：指数的严格单调性排除 −r ≤ q。
  key :
    (q r : ℚ) → expq-total q <ℝ recipℝ y 0<y →
    expq-total r <ℝ y → q < - r
  key q r q<R r<y =
    not-le-strict q (- r) (<-cmp q (- r))
      (λ -r≤q →
        <-irrefl (expq-total (- r))
          (beginℝ<
            expq-total (- r)
          ≤ℝ⟨ expq-total-mono (- r) q -r≤q ⟩<
            expq-total q
          <ℝ⟨ q<R ⟩<
            recipℝ y 0<y
          <ℝ⟨ key-upper r r<y ⟩≤[
            ≤ℝ-refl ]))

  -- Negating both ends of a strict rational inequality.
  --
  -- 把有理严格不等式的两端同时取负。
  flip-< : (q r : ℚ) → q < - r → r < - q
  flip-< q r q<-r =
    subst (λ z → z < - q) (neg-involutive r) (neg-antimono-< q<-r)

  -- Negating a member of the cut at the reciprocal bounds log y from
  -- above.
  --
  -- 把倒数之割的成员取负，即从上方界住 log y。
  logY≤neg-of-mem :
    (q : ℚ) → expq-total q <ℝ recipℝ y 0<y →
    logℝ-total y 0<y ≤ℝ embedℚ (- q)
  logY≤neg-of-mem q q<R =
    log-total-least y 0<y (embedℚ (- q))
      (λ x (r , (x≈ , er<y)) →
        ≤ℝ-resp-≈ (≈ℝ-sym x≈) ≈ℝ-refl
          (embedℚ-≤ r (- q) (<⇒≤ (flip-< q r (key q r q<R er<y)))))

  -- Every member of the cut at the reciprocal lies below - log y.
  --
  -- 倒数之割的每个成员都落在 −log y 之下。
  mem≤neg-logY :
    (q : ℚ) → expq-total q <ℝ recipℝ y 0<y →
    embedℚ q ≤ℝ negℝ (logℝ-total y 0<y)
  mem≤neg-logY q q<R =
    ≤ℝ-resp-≈ (neg-emb-neg q) ≈ℝ-refl
      (≤ℝ-neg (logY≤neg-of-mem q q<R))

  -- The logarithm of the reciprocal is an upper bound of - log y.
  --
  -- 倒数的对数从上方界住 −log y。
  recip-upper :
    logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y) ≤ℝ
    negℝ (logℝ-total y 0<y)
  recip-upper =
    log-total-least (recipℝ y 0<y) (recipℝ-pos y 0<y)
      (negℝ (logℝ-total y 0<y))
      (λ x (q , (x≈ , eq<R)) →
        ≤ℝ-resp-≈ (≈ℝ-sym x≈) ≈ℝ-refl (mem≤neg-logY q eq<R))

  -- Every rational strictly below - log y has its exponent strictly below
  -- the reciprocal. Negating q turns the comparison into
  -- log y < embed (- q), whose exponent exceeds y, and reciprocals reverse
  -- the order.
  --
  -- 严格低于 −log y 的有理点，其指数严格在倒数之下：把 q 取负后比较
  -- 变成 log y < embed(−q)，其指数超过 y，而倒数反转这个次序。
  expq-of-neg-lt :
    (q : ℚ) → embedℚ q <ℝ negℝ (logℝ-total y 0<y) →
    expq-total q <ℝ recipℝ y 0<y
  expq-of-neg-lt q q<-log =
    ≈-<-resp (expq-recip-neg q)
      (recipℝ-strict-antitone-of y (expq-total (- q)) 0<y
        (expq-total-pos (- q))
        (expq-gt-of-log-lt-rat y 0<y (- q)
          (≈-<-respʳ (≈ℝ-sym (embedℚ-neg q))
            (≈-<-resp (negℝ-negℝ (logℝ-total y 0<y))
              (<-neg (embedℚ q) (negℝ (logℝ-total y 0<y)) q<-log)))))

  -- A rational strictly above the logarithm of the reciprocal cannot lie
  -- strictly below - log y: it would be a member of the cut at the
  -- reciprocal, and members stay below that logarithm.
  --
  -- 严格高于倒数之对数的有理点不可能严格低于 −log y：它会是倒数之割的成员，
  -- 而成员始终在该对数之下。
  neg-log-absorb :
    (h : logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y) <ℝ
         negℝ (logℝ-total y 0<y)) →
    Σ ℚ (λ q →
      (logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y) <ℝ embedℚ q) ×
      (embedℚ q <ℝ negℝ (logℝ-total y 0<y))) →
    ⊥
  neg-log-absorb h w =
    log-total-member (recipℝ y 0<y) (recipℝ-pos y 0<y) (proj₁ w)
      (expq-of-neg-lt (proj₁ w) (proj₂ (proj₂ w)))
      (proj₁ (proj₂ w))

  -- The logarithm of the reciprocal is bounded below by - log y; density
  -- supplies the intermediate rational for the contradiction.
  --
  -- 倒数的对数从下方被 −log y 界住；稠密性为反证提供中间有理点。
  neg-log-le :
    negℝ (logℝ-total y 0<y) ≤ℝ
    logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y)
  neg-log-le h = neg-log-absorb h (dense h)

  -- Both bounds hold, so the two sides agree.
  --
  -- 两个方向都成立，故两端相合。
  recip-eq :
    logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y) ≈ℝ
    negℝ (logℝ-total y 0<y)
  recip-eq = ≤ℝ-antisym recip-upper neg-log-le

------------------------------------------------------------------------
-- The identity at the reciprocal point
--
-- 倒数点处的恒等式

log-recip : (y : RealI) (0<y : 0ℝ <ℝ y) →
  logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y) ≈ℝ
  negℝ (logℝ-total y 0<y)
log-recip y 0<y = Recip.recip-eq y 0<y

-- The same identity with the negation moved to the other side.
--
-- 把取负移到另一侧的同一条恒等式。
log-inv : (y : RealI) (0<y : 0ℝ <ℝ y) →
  negℝ (logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y)) ≈ℝ
  logℝ-total y 0<y
log-inv y 0<y =
  beginℝ
    negℝ (logℝ-total (recipℝ y 0<y) (recipℝ-pos y 0<y))
  ≈ℝ⟨ ≈-neg (log-recip y 0<y) ⟩
    negℝ (negℝ (logℝ-total y 0<y))
  ≈ℝ⟨ negℝ-negℝ (logℝ-total y 0<y) ⟩
    logℝ-total y 0<y
  ∎ℝ
