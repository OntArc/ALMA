------------------------------------------------------------------------
-- The derivative of the logarithm at an arbitrary positive point
--
-- 任意正点处的对数导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.LogAny where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _<_; _≤_; _*_; NonZero)
open import Data.Rational.Base using (1/_; positive)
open import Data.Rational.Properties as ℚP using (<⇒≤; pos⇒nonZero)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (rat-shrink; ε-≤-1)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; +ℝ-identityˡ; +ℝ-identityʳ; +ℝ-inverseʳ)
open import Real.Interval.Continuity using (0<embedℚ)
open import Real.Interval.Derivative.Precision using (E0)
open import Real.Interval.Derivative.Log using (squeeze-upper; squeeze-lower-one)
open import Real.Interval.Derivative.LogArith using (pos-add)
open import Real.Interval.Derivative.Core using (add-sub-self)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Embed using (embedℚ-*; embedℚ-cong; 0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.Lipschitz using (embed-1)
open import Real.Interval.Elementary.Continuous using (rat-below-of-pos)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Elementary.LogMul using (log-mul-general)
open import Real.Interval.Elementary.LogNear using
  (one-plus-real; one-plus-real-pos)
open import Real.Interval.Infimum using (≤ℝ-neg)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Log.Order using (log-total-cong)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-identityˡ; *ℝ-identityʳ; *ℝ-distribˡ-+)
open import Real.Interval.Mul.Order using
  (*ℝ-≤-mono; *ℝ-nonNeg; pos*pos; +ℝ-cong; ≈-neg; ≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (<⇒≤ℝ; <-≤ℝ-trans; ≤ℝ-refl; ≤ℝ-<trans; ≤ℝ-+-mono; ≤ℝ-+-monoˡ)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos; embedℚ-recip)
open import Real.Interval.RecipOrder using (recipℝ-strict-antitone-of)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≈ℝ⟨_⟩≤_; _≤ℝ⟨_⟩_; _≤ℝ∎)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤; embedℚ-reflect)

------------------------------------------------------------------------
-- Splitting off the relative increment
--
-- 分出相对增量

-- The moved point is its own value multiplied by one plus the increment
-- relative to it, with no side condition on the size of the point.
--
-- 移动后的点是自身乘以一加相对增量，对该点的大小没有任何附加条件。
decomp :
  (y h : RealI) (0<y : 0ℝ <ℝ y) (0≤h : 0ℝ ≤ℝ h) →
  y +ℝ h ≈ℝ y *ℝ (1ℝ +ℝ (h *ℝ recipℝ y 0<y))
decomp y h 0<y 0≤h =
  let
    rY = recipℝ y 0<y
    u = h *ℝ rY
    inner : y *ℝ u ≈ℝ h
    inner =
      beginℝ
        y *ℝ (h *ℝ rY)     ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc y h rY) ⟩
        (y *ℝ h) *ℝ rY     ≈ℝ⟨ *ℝ-cong (*ℝ-comm y h) ≈ℝ-refl ⟩
        (h *ℝ y) *ℝ rY     ≈ℝ⟨ *ℝ-assoc h y rY ⟩
        h *ℝ (y *ℝ rY)     ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-inverse-pos y 0<y) ⟩
        h *ℝ 1ℝ            ≈ℝ⟨ *ℝ-identityʳ h ⟩
        h                  ∎ℝ
    forward : y *ℝ (1ℝ +ℝ u) ≈ℝ (y *ℝ 1ℝ) +ℝ (y *ℝ u)
    forward = *ℝ-distribˡ-+ y 1ℝ u
    outer : (y *ℝ 1ℝ) +ℝ (y *ℝ u) ≈ℝ y +ℝ (y *ℝ u)
    outer = +ℝ-cong (*ℝ-identityʳ y) ≈ℝ-refl
  in
  beginℝ
    y +ℝ h             ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym inner) ⟩
    y +ℝ (y *ℝ u)      ≈ℝ⟨ ≈ℝ-sym outer ⟩
    (y *ℝ 1ℝ) +ℝ (y *ℝ u)  ≈ℝ⟨ ≈ℝ-sym forward ⟩
    y *ℝ (1ℝ +ℝ u)     ∎ℝ

-- The logarithm of the moved point splits into the logarithm of the point
-- and the logarithm of one plus the relative increment.
--
-- 移动后的点的对数分成该点的对数与一加相对增量的对数。
log-shift-eq :
  (y h : RealI) (0<y : 0ℝ <ℝ y) (0≤h : 0ℝ ≤ℝ h)
  (p : 0ℝ <ℝ (y +ℝ h)) (q : 0ℝ <ℝ (1ℝ +ℝ (h *ℝ recipℝ y 0<y))) →
  logℝ-total (y +ℝ h) p
    ≈ℝ logℝ-total y 0<y +ℝ logℝ-total (1ℝ +ℝ (h *ℝ recipℝ y 0<y)) q
log-shift-eq y h 0<y 0≤h p q =
  let
    u = h *ℝ recipℝ y 0<y
  in
  ≈ℝ-trans
    (log-total-cong (y +ℝ h) (y *ℝ (1ℝ +ℝ u)) p
      (pos*pos y (1ℝ +ℝ u) 0<y q)
      (decomp y h 0<y 0≤h))
    (log-mul-general y (1ℝ +ℝ u) 0<y q)

------------------------------------------------------------------------
-- The increment and the residual
--
-- 增量与残差

-- The relative increment of the moved point.
--
-- 移动后的点的相对增量。
inc : (y : RealI) (0<y : 0ℝ <ℝ y) (h : RealI) → RealI
inc y 0<y h = h *ℝ recipℝ y 0<y

-- The residual at an arbitrary positive point equals the logarithm of one
-- plus the relative increment minus that increment; the three logarithm
-- terms are named once, so that every step of the chain writes the same
-- spellings.
--
-- 任意正点处的残差等于一加相对增量之对数减去该增量；三个对数项各命名一次，
-- 使链上每一步都写同一个拼法。
residual-eq :
  (y : RealI) (0<y : 0ℝ <ℝ y) (h : RealI) (0<h : 0ℝ <ℝ h)
  (p : 0ℝ <ℝ (y +ℝ h)) (q : 0ℝ <ℝ (1ℝ +ℝ inc y 0<y h)) →
  (logℝ-total (y +ℝ h) p -ℝ logℝ-total y 0<y) -ℝ inc y 0<y h
    ≈ℝ logℝ-total (1ℝ +ℝ inc y 0<y h) q -ℝ inc y 0<y h
residual-eq y 0<y h 0<h p q =
  let
    u = inc y 0<y h
    Lx = logℝ-total y 0<y
    L1 = logℝ-total (1ℝ +ℝ u) q
    0<x1u : 0ℝ <ℝ (y *ℝ (1ℝ +ℝ u))
    0<x1u = pos*pos y (1ℝ +ℝ u) 0<y q
  in
  beginℝ
    (logℝ-total (y +ℝ h) p -ℝ Lx) -ℝ u
      ≈ℝ⟨ +ℝ-cong
             (+ℝ-cong
               (log-total-cong (y +ℝ h) (y *ℝ (1ℝ +ℝ u)) p 0<x1u
                 (decomp y h 0<y (<⇒≤ℝ 0<h)))
               ≈ℝ-refl)
             ≈ℝ-refl ⟩
    (logℝ-total (y *ℝ (1ℝ +ℝ u)) 0<x1u -ℝ Lx) -ℝ u
      ≈ℝ⟨ +ℝ-cong
             (+ℝ-cong (log-mul-general y (1ℝ +ℝ u) 0<y q) ≈ℝ-refl)
             ≈ℝ-refl ⟩
    ((Lx +ℝ L1) -ℝ Lx) -ℝ u
      ≈ℝ⟨ +ℝ-cong (add-sub-self Lx L1) ≈ℝ-refl ⟩
    L1 -ℝ u
      ∎ℝ

------------------------------------------------------------------------
-- The upper side
--
-- 上侧

-- The residual is at most the slack of the squared increment at this
-- precision, once the increment is below one.
--
-- 增量一旦不超过一，残差就不超过该精度下平方增量的松弛量。
upper :
  (y : RealI) (0<y : 0ℝ <ℝ y) (k : ℕ) (h : RealI)
  (0<h : 0ℝ <ℝ h) (0≤u : 0ℝ ≤ℝ inc y 0<y h)
  (u≤1 : inc y 0<y h ≤ℝ 1ℝ)
  (p : 0ℝ <ℝ (y +ℝ h)) (q : 0ℝ <ℝ (1ℝ +ℝ inc y 0<y h)) →
  ((logℝ-total (y +ℝ h) p -ℝ logℝ-total y 0<y) -ℝ inc y 0<y h)
    ≤ℝ E0 k *ℝ h
upper y 0<y k h 0<h 0≤u u≤1 p q = beginℝ≤
    ((logℝ-total (y +ℝ h) p -ℝ logℝ-total y 0<y) -ℝ inc y 0<y h)
      ≈ℝ⟨ residual-eq y 0<y h 0<h p q ⟩≤
    (logℝ-total (1ℝ +ℝ inc y 0<y h) q -ℝ inc y 0<y h)
      ≈ℝ⟨ +ℝ-cong
             (log-total-cong (1ℝ +ℝ inc y 0<y h)
               (one-plus-real (inc y 0<y h)) q
               (one-plus-real-pos (inc y 0<y h) 0≤u) ≈ℝ-refl)
             ≈ℝ-refl ⟩≤
    (logℝ-total (one-plus-real (inc y 0<y h))
       (one-plus-real-pos (inc y 0<y h) 0≤u) -ℝ inc y 0<y h)
      ≤ℝ⟨ squeeze-upper (inc y 0<y h) 0≤u u≤1 ⟩
    0ℝ
      ≤ℝ⟨ *ℝ-nonNeg (E0 k) h
             (embed-nonNeg (ε k) (ℚP.<⇒≤ (0<ε k))) (<⇒≤ℝ 0<h) ⟩
    E0 k *ℝ h
      ≤ℝ∎

------------------------------------------------------------------------
-- The squared increment
--
-- 平方增量

-- The squared relative increment is the product of the squared increment
-- with the squared reciprocal.
--
-- 平方相对增量是平方增量与平方倒数之积。
sq-split : (y : RealI) (0<y : 0ℝ <ℝ y) (h : RealI) →
  (inc y 0<y h *ℝ inc y 0<y h)
    ≈ℝ (h *ℝ h) *ℝ (recipℝ y 0<y *ℝ recipℝ y 0<y)
sq-split y 0<y h = beginℝ
    (h *ℝ recipℝ y 0<y) *ℝ (h *ℝ recipℝ y 0<y)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm h (recipℝ y 0<y)) ⟩
    (h *ℝ recipℝ y 0<y) *ℝ (recipℝ y 0<y *ℝ h)
      ≈ℝ⟨ *ℝ-assoc h (recipℝ y 0<y) (recipℝ y 0<y *ℝ h) ⟩
    h *ℝ (recipℝ y 0<y *ℝ (recipℝ y 0<y *ℝ h))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-assoc (recipℝ y 0<y) (recipℝ y 0<y) h)) ⟩
    h *ℝ ((recipℝ y 0<y *ℝ recipℝ y 0<y) *ℝ h)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm (recipℝ y 0<y *ℝ recipℝ y 0<y) h) ⟩
    h *ℝ (h *ℝ (recipℝ y 0<y *ℝ recipℝ y 0<y))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc h h (recipℝ y 0<y *ℝ recipℝ y 0<y)) ⟩
    (h *ℝ h) *ℝ (recipℝ y 0<y *ℝ recipℝ y 0<y)
      ∎ℝ

-- The squared increment is absorbed at the squared level, provided the level
-- itself absorbs the squared reciprocal.
--
-- 只要该档精度能吸收平方倒数，平方增量就在该档被吸收。
sq-bound :
  (y : RealI) (0<y : 0ℝ <ℝ y) (k j : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
  (h≤ : h ≤ℝ embedℚ (ε j))
  (cap : (recipℝ y 0<y *ℝ recipℝ y 0<y) *ℝ embedℚ (ε j) ≤ℝ E0 k) →
  (inc y 0<y h *ℝ inc y 0<y h) ≤ℝ h *ℝ E0 k
sq-bound y 0<y k j h 0<h h≤ cap =
  let
    rY = recipℝ y 0<y
    0<rY : 0ℝ <ℝ rY
    0<rY = recipℝ-pos y 0<y
    0≤sq : 0ℝ ≤ℝ (rY *ℝ rY)
    0≤sq = *ℝ-nonNeg rY rY (<⇒≤ℝ 0<rY) (<⇒≤ℝ 0<rY)
    hh≤ : (h *ℝ h) ≤ℝ (embedℚ (ε j) *ℝ h)
    hh≤ = *ℝ-≤-mono h (embedℚ (ε j)) h h≤ (<⇒≤ℝ 0<h)
  in
  beginℝ≤
    (inc y 0<y h *ℝ inc y 0<y h)
      ≈ℝ⟨ sq-split y 0<y h ⟩≤
    (h *ℝ h) *ℝ (rY *ℝ rY)
      ≤ℝ⟨ *ℝ-≤-mono (h *ℝ h) (embedℚ (ε j) *ℝ h) (rY *ℝ rY) hh≤ 0≤sq ⟩
    ((embedℚ (ε j) *ℝ h) *ℝ (rY *ℝ rY))
      ≈ℝ⟨ *ℝ-assoc (embedℚ (ε j)) h (rY *ℝ rY) ⟩≤
    (embedℚ (ε j) *ℝ (h *ℝ (rY *ℝ rY)))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm h (rY *ℝ rY)) ⟩≤
    (embedℚ (ε j) *ℝ ((rY *ℝ rY) *ℝ h))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (embedℚ (ε j)) (rY *ℝ rY) h) ⟩≤
    ((embedℚ (ε j) *ℝ (rY *ℝ rY)) *ℝ h)
      ≈ℝ⟨ *ℝ-cong (*ℝ-comm (embedℚ (ε j)) (rY *ℝ rY)) ≈ℝ-refl ⟩≤
    (((rY *ℝ rY) *ℝ embedℚ (ε j)) *ℝ h)
      ≤ℝ⟨ *ℝ-≤-mono ((rY *ℝ rY) *ℝ embedℚ (ε j)) (E0 k) h cap
             (<⇒≤ℝ 0<h) ⟩
    (E0 k *ℝ h)
      ≈ℝ⟨ *ℝ-comm (E0 k) h ⟩≤
    (h *ℝ E0 k)
      ≤ℝ∎

------------------------------------------------------------------------
-- The increment stays below one
--
-- 增量不超过一

-- The increment inside the reach of the squared level is at most one, since
-- the squared increment is already absorbed there; the chain only compares
-- variables and the precision constants.
--
-- 落在平方档精度覆盖范围内的增量至多为一，因为平方增量在那里已被吸收；
-- 链上只比较变量与精度常数。
rel-le-one :
  (y : RealI) (0<y : 0ℝ <ℝ y) (k j : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
  (h≤ : h ≤ℝ embedℚ (ε j))
  (cap : (recipℝ y 0<y *ℝ recipℝ y 0<y) *ℝ embedℚ (ε j) ≤ℝ E0 k) →
  inc y 0<y h ≤ℝ 1ℝ
rel-le-one y 0<y k j h 0<h h≤ cap = λ 1<u →
  let
    u = inc y 0<y h

    1≤u : 1ℝ ≤ℝ u
    1≤u = <⇒≤ℝ 1<u

    0≤1 : 0ℝ ≤ℝ 1ℝ
    0≤1 = <⇒≤ℝ 0ℝ<ℝ1ℝ

    0≤u : 0ℝ ≤ℝ u
    0≤u = ≤ℝ-trans 0≤1 1≤u

    0≤E0 : 0ℝ ≤ℝ E0 k
    0≤E0 = embed-nonNeg (ε k) (ℚP.<⇒≤ (0<ε k))

    emb≤1 : embedℚ (ε j) ≤ℝ 1ℝ
    emb≤1 = beginℝ≤
        embedℚ (ε j)
          ≤ℝ⟨ embedℚ-≤ (ε j) 1ℚ (ε-≤-1 j) ⟩
        embedℚ 1ℚ
          ≈ℝ⟨ embedℚ-cong embed-1 ⟩≤
        1ℝ
          ≤ℝ∎

    E0≤1 : E0 k ≤ℝ 1ℝ
    E0≤1 = beginℝ≤
        E0 k
          ≤ℝ⟨ embedℚ-≤ (ε k) 1ℚ (ε-≤-1 k) ⟩
        embedℚ 1ℚ
          ≈ℝ⟨ embedℚ-cong embed-1 ⟩≤
        1ℝ
          ≤ℝ∎

    u≤uu : u ≤ℝ u *ℝ u
    u≤uu = beginℝ≤
        u
          ≈ℝ⟨ ≈ℝ-sym (*ℝ-identityˡ u) ⟩≤
        1ℝ *ℝ u
          ≤ℝ⟨ *ℝ-≤-mono 1ℝ u u 1≤u 0≤u ⟩
        u *ℝ u
          ≤ℝ∎

    uu≤ : u *ℝ u ≤ℝ h *ℝ E0 k
    uu≤ = sq-bound y 0<y k j h 0<h h≤ cap

    step≤ : h *ℝ E0 k ≤ℝ embedℚ (ε j) *ℝ E0 k
    step≤ = *ℝ-≤-mono h (embedℚ (ε j)) (E0 k) h≤ 0≤E0

    step≤' : embedℚ (ε j) *ℝ E0 k ≤ℝ 1ℝ *ℝ E0 k
    step≤' = *ℝ-≤-mono (embedℚ (ε j)) 1ℝ (E0 k) emb≤1 0≤E0
  in
  (beginℝ≤
    u
      ≤ℝ⟨ u≤uu ⟩
    u *ℝ u
      ≤ℝ⟨ uu≤ ⟩
    h *ℝ E0 k
      ≤ℝ⟨ step≤ ⟩
    embedℚ (ε j) *ℝ E0 k
      ≤ℝ⟨ step≤' ⟩
    1ℝ *ℝ E0 k
      ≈ℝ⟨ *ℝ-identityˡ (E0 k) ⟩≤
    E0 k
      ≤ℝ⟨ E0≤1 ⟩
    1ℝ
      ≤ℝ∎) 1<u

------------------------------------------------------------------------
-- The radius at each precision
--
-- 各精度下的半径

-- A rational point strictly below the point bounds its reciprocal from above,
-- and the square of that reciprocal stays rational; the shrinking is carried
-- out at the rational level alone, with no rational search above a computed
-- real.
--
-- 严格位于该点下方的一个有理点给出其倒数的上界，该倒数的平方仍是有理数；
-- 收缩因此只在有理层完成，不再对一个计算出的实数求有理上界。
module Shift (y : RealI) (0<y : 0ℝ <ℝ y) where

  rY : RealI
  rY = recipℝ y 0<y

  0<rY : 0ℝ <ℝ rY
  0<rY = recipℝ-pos y 0<y

  0≤rY : 0ℝ ≤ℝ rY
  0≤rY = <⇒≤ℝ 0<rY

  0<x : 0ℝ <ℝ rY *ℝ rY
  0<x = pos*pos rY rY 0<rY 0<rY

  below : Σ ℚ (λ b → (0ℚ < b) × (embedℚ b <ℝ y))
  below = rat-below-of-pos y 0<y

  b : ℚ
  b = proj₁ below

  0<b : 0ℚ < b
  0<b = proj₁ (proj₂ below)

  nz : NonZero b
  nz = pos⇒nonZero b {{positive 0<b}}

  emb<y : embedℚ b <ℝ y
  emb<y = proj₂ (proj₂ below)

  0<emb : 0ℝ <ℝ embedℚ b
  0<emb = 0<embedℚ b 0<b

  rb : ℚ
  rb = 1/_ b {{nz}}

  q : ℚ
  q = rb * rb

  rY<rb : rY <ℝ embedℚ rb
  rY<rb = ≈-<-respʳ (≈ℝ-sym (embedℚ-recip b {{nz}} 0<b))
    (recipℝ-strict-antitone-of (embedℚ b) y 0<emb 0<y emb<y)

  rY≤rb : rY ≤ℝ embedℚ rb
  rY≤rb = <⇒≤ℝ rY<rb

  0≤erb : 0ℝ ≤ℝ embedℚ rb
  0≤erb = ≤ℝ-trans 0≤rY rY≤rb

  x≤q : rY *ℝ rY ≤ℝ embedℚ q
  x≤q = beginℝ≤
      rY *ℝ rY
        ≤ℝ⟨ *ℝ-≤-mono rY (embedℚ rb) rY rY≤rb 0≤rY ⟩
      embedℚ rb *ℝ rY
        ≈ℝ⟨ *ℝ-comm (embedℚ rb) rY ⟩≤
      rY *ℝ embedℚ rb
        ≤ℝ⟨ *ℝ-≤-mono rY (embedℚ rb) (embedℚ rb) rY≤rb 0≤erb ⟩
      embedℚ rb *ℝ embedℚ rb
        ≈ℝ⟨ ≈ℝ-sym (embedℚ-* rb rb) ⟩≤
      embedℚ (rb * rb)
        ≤ℝ∎

  0<q : 0ℚ < q
  0<q = embedℚ-reflect 0ℚ q (<-≤ℝ-trans 0<x x≤q)

  q-nn : 0ℚ ≤ q
  q-nn = <⇒≤ 0<q

  shrink : (k : ℕ) → Σ ℕ (λ j → ε j * q < ε k)
  shrink k = rat-shrink q q-nn (ε k) (0<ε k)

  epsq : (k : ℕ) → ε (proj₁ (shrink k)) * q < ε k
  epsq k = proj₂ (shrink k)

  cap : (k : ℕ) →
    (rY *ℝ rY) *ℝ embedℚ (ε (proj₁ (shrink k))) ≤ℝ embedℚ (ε k)
  cap k = beginℝ≤
      (rY *ℝ rY) *ℝ embedℚ (ε (proj₁ (shrink k)))
        ≤ℝ⟨ *ℝ-≤-mono (rY *ℝ rY) (embedℚ q) (embedℚ (ε (proj₁ (shrink k))))
               x≤q
               (embed-nonNeg (ε (proj₁ (shrink k)))
                 (<⇒≤ (0<ε (proj₁ (shrink k)))) ) ⟩
      embedℚ q *ℝ embedℚ (ε (proj₁ (shrink k)))
        ≈ℝ⟨ *ℝ-comm (embedℚ q) (embedℚ (ε (proj₁ (shrink k)))) ⟩≤
      embedℚ (ε (proj₁ (shrink k))) *ℝ embedℚ q
        ≈ℝ⟨ ≈ℝ-sym (embedℚ-* (ε (proj₁ (shrink k))) q) ⟩≤
      embedℚ (ε (proj₁ (shrink k)) * q)
        ≤ℝ⟨ embedℚ-≤ (ε (proj₁ (shrink k)) * q) (ε k) (<⇒≤ (epsq k)) ⟩
      embedℚ (ε k)
        ≤ℝ∎

------------------------------------------------------------------------
-- Assembly
--
-- 组装

-- The residual at an arbitrary positive point, in the canonical shape.
--
-- 任意正点处的残差，规范形态。
canon :
  (y : RealI) (0<y : 0ℝ <ℝ y) (h : RealI) (p : 0ℝ <ℝ (y +ℝ h)) →
  RealI
canon y 0<y h p =
  (logℝ-total (y +ℝ h) p -ℝ logℝ-total y 0<y) -ℝ inc y 0<y h

-- The upper side, with the squared level as a parameter.
--
-- 上侧，平方档精度作为参数。
upper-canon :
  (y : RealI) (0<y : 0ℝ <ℝ y) (k j : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
  (h≤ : h ≤ℝ embedℚ (ε j))
  (cap : (recipℝ y 0<y *ℝ recipℝ y 0<y) *ℝ embedℚ (ε j) ≤ℝ E0 k)
  (p : 0ℝ <ℝ (y +ℝ h)) (q1 : 0ℝ <ℝ (1ℝ +ℝ inc y 0<y h)) →
  canon y 0<y h p ≤ℝ E0 k *ℝ h
upper-canon y 0<y k j h 0<h h≤ cap p q1 =
  let
    0≤rY : 0ℝ ≤ℝ recipℝ y 0<y
    0≤rY = <⇒≤ℝ (recipℝ-pos y 0<y)
    0≤u : 0ℝ ≤ℝ inc y 0<y h
    0≤u = *ℝ-nonNeg h (recipℝ y 0<y) (<⇒≤ℝ 0<h) 0≤rY
    u≤1 : inc y 0<y h ≤ℝ 1ℝ
    u≤1 = rel-le-one y 0<y k j h 0<h h≤ cap
  in
  upper y 0<y k h 0<h 0≤u u≤1 p q1

-- The lower side, with the squared level as a parameter.
--
-- 下侧，平方档精度作为参数。
lower-canon :
  (y : RealI) (0<y : 0ℝ <ℝ y) (k j : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
  (h≤ : h ≤ℝ embedℚ (ε j))
  (cap : (recipℝ y 0<y *ℝ recipℝ y 0<y) *ℝ embedℚ (ε j) ≤ℝ E0 k)
  (p : 0ℝ <ℝ (y +ℝ h)) (q1 : 0ℝ <ℝ (1ℝ +ℝ inc y 0<y h)) →
  0ℝ -ℝ (E0 k *ℝ h) ≤ℝ canon y 0<y h p
lower-canon y 0<y k j h 0<h h≤ cap p q1 =
  let
    u = inc y 0<y h
    0≤rY : 0ℝ ≤ℝ recipℝ y 0<y
    0≤rY = <⇒≤ℝ (recipℝ-pos y 0<y)
    0≤u : 0ℝ ≤ℝ u
    0≤u = *ℝ-nonNeg h (recipℝ y 0<y) (<⇒≤ℝ 0<h) 0≤rY
    u≤1 : u ≤ℝ 1ℝ
    u≤1 = rel-le-one y 0<y k j h 0<h h≤ cap
    uu≤ : (u *ℝ u) ≤ℝ h *ℝ E0 k
    uu≤ = sq-bound y 0<y k j h 0<h h≤ cap
  in
  beginℝ≤
    0ℝ -ℝ (E0 k *ℝ h)
      ≈ℝ⟨ +ℝ-identityˡ (negℝ (E0 k *ℝ h)) ⟩≤
    negℝ (E0 k *ℝ h)
      ≈ℝ⟨ ≈-neg (*ℝ-comm (E0 k) h) ⟩≤
    negℝ (h *ℝ E0 k)
      ≤ℝ⟨ ≤ℝ-neg uu≤ ⟩
    negℝ (u *ℝ u)
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-identityˡ (negℝ (u *ℝ u))) ⟩≤
    0ℝ -ℝ (u *ℝ u)
      ≤ℝ⟨ squeeze-lower-one u 0≤u u≤1 ⟩
    logℝ-total (one-plus-real u) (one-plus-real-pos u 0≤u) -ℝ u
      ≈ℝ⟨ +ℝ-cong
             (log-total-cong (one-plus-real u) (1ℝ +ℝ u)
               (one-plus-real-pos u 0≤u) q1 ≈ℝ-refl)
             ≈ℝ-refl ⟩≤
    logℝ-total (1ℝ +ℝ u) q1 -ℝ u
      ≈ℝ⟨ ≈ℝ-sym (residual-eq y 0<y h 0<h p q1) ⟩≤
    canon y 0<y h p
      ≤ℝ∎

-- The two residuals, the one at the vanishing argument and the one in the
-- canonical shape, are equal, because both endpoints of the difference are
-- congruent.
--
-- 消失变量处的残差与规范形态的残差相等，因为差式的两个端点都同余。
res-cong :
  (y : RealI) (0<y : 0ℝ <ℝ y) (h : RealI) (0<h : 0ℝ <ℝ h)
  (0≤0h : 0ℝ ≤ℝ (0ℝ +ℝ h)) →
  ((logℝ-total (y +ℝ (0ℝ +ℝ h)) (pos-add y (0ℝ +ℝ h) 0<y 0≤0h)
    -ℝ logℝ-total (y +ℝ 0ℝ) (pos-add y 0ℝ 0<y ≤ℝ-refl))
   -ℝ (recipℝ y 0<y *ℝ h))
    ≈ℝ canon y 0<y h (pos-add y h 0<y (<⇒≤ℝ 0<h))
res-cong y 0<y h 0<h 0≤0h =
  let
    pR = pos-add y (0ℝ +ℝ h) 0<y 0≤0h
    p0 = pos-add y 0ℝ 0<y ≤ℝ-refl
    p = pos-add y h 0<y (<⇒≤ℝ 0<h)
  in
  beginℝ
    ((logℝ-total (y +ℝ (0ℝ +ℝ h)) pR -ℝ logℝ-total (y +ℝ 0ℝ) p0)
     -ℝ (recipℝ y 0<y *ℝ h))
      ≈ℝ⟨ +ℝ-cong
             (+ℝ-cong
               (log-total-cong (y +ℝ (0ℝ +ℝ h)) (y +ℝ h) pR p
                 (+ℝ-cong ≈ℝ-refl (+ℝ-identityˡ h)))
               (≈-neg (log-total-cong (y +ℝ 0ℝ) y p0 0<y (+ℝ-identityʳ y))))
             ≈ℝ-refl ⟩
    ((logℝ-total (y +ℝ h) p -ℝ logℝ-total y 0<y)
     -ℝ (recipℝ y 0<y *ℝ h))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈-neg (*ℝ-comm (recipℝ y 0<y) h)) ⟩
    canon y 0<y h p
      ∎ℝ

-- The logarithm differentiated at an arbitrary positive point: the shift is
-- defined on the whole weakly positive half-line, and the derivative is the
-- reciprocal of the point, with no case split on its position.
--
-- 任意正点处的对数导数：平移在全条弱正半轴上都有定义，导数是该点的倒数，
-- 不需要对该点的位置作任何情形分析。
log-deriv-shift :
  (y : RealI) (0<y : 0ℝ <ℝ y) →
  DerivAtʳ-dom
    (λ t (0≤t : 0ℝ ≤ℝ t) → logℝ-total (y +ℝ t) (pos-add y t 0<y 0≤t))
    0ℝ ≤ℝ-refl (recipℝ y 0<y)
log-deriv-shift y 0<y k =
  let
    j = proj₁ (Shift.shrink y 0<y k)
    cap = Shift.cap y 0<y k
  in
  ε j , 0<ε j ,
  λ h 0<h h<d 0≤0h →
    let
      u = inc y 0<y h
      0≤rY : 0ℝ ≤ℝ recipℝ y 0<y
      0≤rY = <⇒≤ℝ (recipℝ-pos y 0<y)
      0≤u : 0ℝ ≤ℝ u
      0≤u = *ℝ-nonNeg h (recipℝ y 0<y) (<⇒≤ℝ 0<h) 0≤rY
      p = pos-add y h 0<y (<⇒≤ℝ 0<h)
      pR = pos-add y (0ℝ +ℝ h) 0<y 0≤0h
      p0 = pos-add y 0ℝ 0<y ≤ℝ-refl
      q1 = pos-add 1ℝ u 0ℝ<ℝ1ℝ 0≤u
      h≤ = <⇒≤ℝ h<d
    in
    ( beginℝ≤
        ((logℝ-total (y +ℝ (0ℝ +ℝ h)) pR -ℝ logℝ-total (y +ℝ 0ℝ) p0)
         -ℝ (recipℝ y 0<y *ℝ h))
          ≈ℝ⟨ res-cong y 0<y h 0<h 0≤0h ⟩≤
        canon y 0<y h p
          ≤ℝ⟨ upper-canon y 0<y k j h 0<h h≤ cap p q1 ⟩
        E0 k *ℝ h
          ≤ℝ∎ )
    ,
    ( beginℝ≤
        0ℝ -ℝ (E0 k *ℝ h)
          ≤ℝ⟨ lower-canon y 0<y k j h 0<h h≤ cap p q1 ⟩
        canon y 0<y h p
          ≈ℝ⟨ ≈ℝ-sym (res-cong y 0<y h 0<h 0≤0h) ⟩≤
        ((logℝ-total (y +ℝ (0ℝ +ℝ h)) pR -ℝ logℝ-total (y +ℝ 0ℝ) p0)
         -ℝ (recipℝ y 0<y *ℝ h))
          ≤ℝ∎ )
