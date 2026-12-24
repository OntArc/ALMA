------------------------------------------------------------------------
-- Local two-sided bounds obtained from a derivative
--
-- 由导数得到的局部双侧界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Local where

open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_)

open import Real using (ε)
open import Real.Archimedean using (ε-≤-1)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-comm; +ℝ-identityˡ; negℝ-negℝ; sub-add-cancelℝ)
open import Real.Interval.Derivative.Bounds using (rat-ceil)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Order using (+ℝ-cong; ≈-neg; negℝ-*ℝ; *ℝ-≤-mono)
open import Real.Interval.Mul.Laws using (*ℝ-distribʳ-+)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-neg; ≤ℝ-resp-≈; <⇒≤ℝ; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-self-add)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)

------------------------------------------------------------------------
-- The local statement
--
-- 局部陈述

-- A two-sided bound for the increment on a right neighbourhood
-- The bound is one increment-side at a time, so no absolute value is
-- needed.
--
-- 右邻域内增量的双侧界
-- 两侧分别陈述，故不需要绝对值。
LipAt : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
        (M : RealI) (r : ℚ) → Set
LipAt f x 0≤x M r =
  (h : RealI) (0<h : 0ℝ <ℝ h) (h<r : h <ℝ embedℚ r)
  (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
    ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) ≤ℝ M *ℝ h)
    × ((0ℝ -ℝ M *ℝ h) ≤ℝ (f (x +ℝ h) 0≤x+h -ℝ f x 0≤x))

------------------------------------------------------------------------
-- The two sides of the scaled residual
--
-- 缩放后残差的两侧

-- A residual bounded above by one epsilon times the increment is bounded
-- above by one plus the rational ceiling times the increment.
--
-- 残差若被一层容差乘以增量压住，则被「一加上有理上界」乘以增量压住。
upper-chain : (res l : RealI) (C : ℚ) (h : RealI) (0≤h : 0ℝ ≤ℝ h)
  (l≤C : l ≤ℝ embedℚ C) (ε0≤1 : embedℚ (ε 0) ≤ℝ 1ℝ)
  (upr : res ≤ℝ embedℚ (ε 0) *ℝ h) →
  res +ℝ (l *ℝ h) ≤ℝ (embedℚ C +ℝ 1ℝ) *ℝ h
upper-chain res l C h 0≤h l≤C ε0≤1 upr =
  let
    u1 : res +ℝ (l *ℝ h) ≤ℝ (embedℚ (ε 0) *ℝ h) +ℝ (l *ℝ h)
    u1 = ≤ℝ-+-mono {x = res} {y = embedℚ (ε 0) *ℝ h} {z = l *ℝ h} upr

    u2 : (embedℚ (ε 0) *ℝ h) +ℝ (l *ℝ h) ≤ℝ (1ℝ *ℝ h) +ℝ (l *ℝ h)
    u2 = ≤ℝ-+-mono {x = embedℚ (ε 0) *ℝ h} {y = 1ℝ *ℝ h} {z = l *ℝ h}
           (*ℝ-≤-mono (embedℚ (ε 0)) 1ℝ h ε0≤1 0≤h)

    u3 : (1ℝ *ℝ h) +ℝ (l *ℝ h) ≈ℝ (l *ℝ h) +ℝ (1ℝ *ℝ h)
    u3 = +ℝ-comm (1ℝ *ℝ h) (l *ℝ h)

    u4 : (l *ℝ h) +ℝ (1ℝ *ℝ h) ≤ℝ (embedℚ C *ℝ h) +ℝ (1ℝ *ℝ h)
    u4 = ≤ℝ-+-mono {x = l *ℝ h} {y = embedℚ C *ℝ h} {z = 1ℝ *ℝ h}
           (*ℝ-≤-mono l (embedℚ C) h l≤C 0≤h)

    u5 : (embedℚ C *ℝ h) +ℝ (1ℝ *ℝ h) ≈ℝ (embedℚ C +ℝ 1ℝ) *ℝ h
    u5 = ≈ℝ-sym (*ℝ-distribʳ-+ h (embedℚ C) 1ℝ)
  in
  beginℝ≤ res +ℝ (l *ℝ h)
    ≤ℝ⟨ u1 ⟩
      (embedℚ (ε 0) *ℝ h) +ℝ (l *ℝ h)
    ≤ℝ⟨ u2 ⟩
      (1ℝ *ℝ h) +ℝ (l *ℝ h)
    ≈ℝ⟨ u3 ⟩≤
      (l *ℝ h) +ℝ (1ℝ *ℝ h)
    ≤ℝ⟨ u4 ⟩
      (embedℚ C *ℝ h) +ℝ (1ℝ *ℝ h)
    ≈ℝ⟨ u5 ⟩≤
      (embedℚ C +ℝ 1ℝ) *ℝ h
  ≤ℝ∎

-- A residual bounded below by minus one epsilon times the increment
-- bounds the increment from below by minus one plus the ceiling times the
-- increment.
--
-- 残差若被「负的一层容差乘以增量」压住，则增量被「负的‘一加有理上界’乘以增量」压住。
lower-chain : (Δ res l : RealI) (C : ℚ) (h : RealI) (0≤h : 0ℝ ≤ℝ h)
  (Δ≈ : Δ ≈ℝ res +ℝ (l *ℝ h))
  (nC≤l : negℝ (embedℚ C) ≤ℝ l)
  (ε0≤1 : embedℚ (ε 0) ≤ℝ 1ℝ)
  (dnr : 0ℝ -ℝ embedℚ (ε 0) *ℝ h ≤ℝ res) →
  (0ℝ -ℝ (embedℚ C +ℝ 1ℝ) *ℝ h) ≤ℝ Δ
lower-chain Δ res l C h 0≤h Δ≈ nC≤l ε0≤1 dnr =
  let
    T : RealI
    T = 0ℝ -ℝ (embedℚ C +ℝ 1ℝ) *ℝ h

    A : RealI
    A = 0ℝ -ℝ 1ℝ *ℝ h

    B : RealI
    B = 0ℝ -ℝ embedℚ C *ℝ h

    U : RealI
    U = (0ℝ -ℝ embedℚ (ε 0) *ℝ h) +ℝ (l *ℝ h)

    t1 : T ≈ℝ negℝ ((embedℚ C +ℝ 1ℝ) *ℝ h)
    t1 = +ℝ-identityˡ (negℝ ((embedℚ C +ℝ 1ℝ) *ℝ h))

    t2 : negℝ ((embedℚ C +ℝ 1ℝ) *ℝ h) ≈ℝ negℝ ((embedℚ C *ℝ h) +ℝ (1ℝ *ℝ h))
    t2 = ≈-neg (*ℝ-distribʳ-+ h (embedℚ C) 1ℝ)

    t3 : negℝ ((embedℚ C *ℝ h) +ℝ (1ℝ *ℝ h))
         ≈ℝ negℝ (embedℚ C *ℝ h) +ℝ negℝ (1ℝ *ℝ h)
    t3 = negℝ-+-distrib (embedℚ C *ℝ h) (1ℝ *ℝ h)

    t4 : negℝ (embedℚ C *ℝ h) +ℝ negℝ (1ℝ *ℝ h) ≈ℝ B +ℝ A
    t4 = +ℝ-cong (≈ℝ-sym (+ℝ-identityˡ (negℝ (embedℚ C *ℝ h))))
                 (≈ℝ-sym (+ℝ-identityˡ (negℝ (1ℝ *ℝ h))))

    T≈AB : T ≈ℝ A +ℝ B
    T≈AB =
      beginℝ
        T
          ≈ℝ⟨ t1 ⟩
        negℝ ((embedℚ C +ℝ 1ℝ) *ℝ h)
          ≈ℝ⟨ t2 ⟩
        negℝ ((embedℚ C *ℝ h) +ℝ (1ℝ *ℝ h))
          ≈ℝ⟨ t3 ⟩
        negℝ (embedℚ C *ℝ h) +ℝ negℝ (1ℝ *ℝ h)
          ≈ℝ⟨ t4 ⟩
        B +ℝ A
          ≈ℝ⟨ +ℝ-comm B A ⟩
        A +ℝ B
        ∎ℝ

    mA : A ≤ℝ 0ℝ -ℝ embedℚ (ε 0) *ℝ h
    mA = ≤ℝ-resp-≈ (≈ℝ-sym (+ℝ-identityˡ (negℝ (1ℝ *ℝ h))))
                     (≈ℝ-sym (+ℝ-identityˡ (negℝ (embedℚ (ε 0) *ℝ h))))
                     (≤ℝ-neg {x = embedℚ (ε 0) *ℝ h} {y = 1ℝ *ℝ h}
                       (*ℝ-≤-mono (embedℚ (ε 0)) 1ℝ h ε0≤1 0≤h))

    b1 : B ≈ℝ negℝ (embedℚ C *ℝ h)
    b1 = +ℝ-identityˡ (negℝ (embedℚ C *ℝ h))

    b2 : negℝ (embedℚ C *ℝ h) ≈ℝ (negℝ (embedℚ C)) *ℝ h
    b2 = negℝ-*ℝ (embedℚ C) h

    b3 : (negℝ (embedℚ C)) *ℝ h ≤ℝ l *ℝ h
    b3 = *ℝ-≤-mono (negℝ (embedℚ C)) l h nC≤l 0≤h

    mB : B ≤ℝ l *ℝ h
    mB =
      beginℝ≤
        B
          ≈ℝ⟨ b1 ⟩≤
        negℝ (embedℚ C *ℝ h)
          ≈ℝ⟨ b2 ⟩≤
        (negℝ (embedℚ C)) *ℝ h
          ≤ℝ⟨ b3 ⟩
        l *ℝ h
        ≤ℝ∎

    s1 : A +ℝ B ≈ℝ B +ℝ A
    s1 = +ℝ-comm A B

    s2 : B +ℝ A ≤ℝ B +ℝ (0ℝ -ℝ embedℚ (ε 0) *ℝ h)
    s2 = ≤ℝ-+-monoˡ {x = A} {y = 0ℝ -ℝ embedℚ (ε 0) *ℝ h} {z = B} mA

    s3 : B +ℝ (0ℝ -ℝ embedℚ (ε 0) *ℝ h) ≈ℝ (0ℝ -ℝ embedℚ (ε 0) *ℝ h) +ℝ B
    s3 = +ℝ-comm B (0ℝ -ℝ embedℚ (ε 0) *ℝ h)

    s4 : (0ℝ -ℝ embedℚ (ε 0) *ℝ h) +ℝ B ≤ℝ U
    s4 = ≤ℝ-+-monoˡ {x = B} {y = l *ℝ h} {z = 0ℝ -ℝ embedℚ (ε 0) *ℝ h} mB

    s5 : U ≤ℝ res +ℝ (l *ℝ h)
    s5 = ≤ℝ-+-mono {x = 0ℝ -ℝ embedℚ (ε 0) *ℝ h} {y = res} {z = l *ℝ h} dnr
  in
  beginℝ≤ T
    ≈ℝ⟨ T≈AB ⟩≤
      A +ℝ B
    ≈ℝ⟨ s1 ⟩≤
      B +ℝ A
    ≤ℝ⟨ s2 ⟩
      B +ℝ (0ℝ -ℝ embedℚ (ε 0) *ℝ h)
    ≈ℝ⟨ s3 ⟩≤
      (0ℝ -ℝ embedℚ (ε 0) *ℝ h) +ℝ B
    ≤ℝ⟨ s4 ⟩
      U
    ≤ℝ⟨ s5 ⟩
      res +ℝ (l *ℝ h)
    ≈ℝ⟨ ≈ℝ-sym Δ≈ ⟩≤
      Δ
  ≤ℝ∎

-- The increment bound at a fixed ceiling, lifted from the derivative witness.
--
-- 固定有理上界处的增量界，由导数见证提出。
deriv-lip-lip : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l : RealI) (df : DerivAtʳ-dom f x 0≤x l) (C : ℚ)
  (l<C : l <ℝ embedℚ C) (nC≤l : negℝ (embedℚ C) ≤ℝ l)
  (ε0≤1 : embedℚ (ε 0) ≤ℝ 1ℝ) →
  LipAt f x 0≤x (embedℚ C +ℝ 1ℝ) (proj₁ (df 0))
deriv-lip-lip f x 0≤x l df C l<C nC≤l ε0≤1 h 0<h h<d0 0≤x+h =
      let
        Δ : RealI
        Δ = f (x +ℝ h) 0≤x+h -ℝ f x 0≤x

        res : RealI
        res = Δ -ℝ (l *ℝ h)

        bp = proj₂ (proj₂ (df 0)) h 0<h h<d0 0≤x+h

        upr : res ≤ℝ embedℚ (ε 0) *ℝ h
        upr = proj₁ bp

        dnr : 0ℝ -ℝ embedℚ (ε 0) *ℝ h ≤ℝ res
        dnr = proj₂ bp

        0≤h : 0ℝ ≤ℝ h
        0≤h = <⇒≤ℝ 0<h

        Δ≈ : Δ ≈ℝ res +ℝ (l *ℝ h)
        Δ≈ = ≈ℝ-sym (sub-add-cancelℝ Δ (l *ℝ h))
      in
      ( ( beginℝ≤ Δ
            ≈ℝ⟨ Δ≈ ⟩≤
              res +ℝ (l *ℝ h)
            ≤ℝ⟨ upper-chain res l C h 0≤h (<⇒≤ℝ l<C) ε0≤1 upr ⟩
              (embedℚ C +ℝ 1ℝ) *ℝ h
          ≤ℝ∎ )
      , lower-chain Δ res l C h 0≤h Δ≈ nC≤l ε0≤1 dnr
      )

------------------------------------------------------------------------
-- The bound derived from the derivative
--
-- 由导数导出的界

-- A derivative yields a two-sided increment bound on a right neighbourhood
-- The constant is one plus a rational ceiling of both the slope and its
-- negation; the radius is the modulus at level zero.
--
-- 导数给出右邻域上的增量双侧界
-- 常数取「一加斜率与其相反数的共同有理上界」，半径取第零层的模数。
deriv-lip : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
            (l : RealI) → DerivAtʳ-dom f x 0≤x l →
  Σ RealI (λ M → Σ ℚ (λ r → (0ℚ < r) × LipAt f x 0≤x M r
    × (l ≤ℝ M) × (negℝ l ≤ℝ M)))
deriv-lip f x 0≤x l df =
  let
    rc = rat-ceil l
    C = proj₁ rc
    l<C = proj₁ (proj₂ rc)
    nl<C = proj₂ (proj₂ rc)

    M : RealI
    M = embedℚ C +ℝ 1ℝ

    0≤1 : 0ℝ ≤ℝ 1ℝ
    0≤1 = <⇒≤ℝ 0ℝ<ℝ1ℝ

    l≤M : l ≤ℝ M
    l≤M = ≤ℝ-trans (<⇒≤ℝ l<C) (≤ℝ-self-add (embedℚ C) 1ℝ 0≤1)

    nl≤M : negℝ l ≤ℝ M
    nl≤M = ≤ℝ-trans (<⇒≤ℝ nl<C) (≤ℝ-self-add (embedℚ C) 1ℝ 0≤1)

    nC≤l : negℝ (embedℚ C) ≤ℝ l
    nC≤l = ≤ℝ-resp-≈ ≈ℝ-refl (negℝ-negℝ l)
             (≤ℝ-neg {x = negℝ l} {y = embedℚ C} (<⇒≤ℝ nl<C))

    ε0≤1 : embedℚ (ε 0) ≤ℝ 1ℝ
    ε0≤1 = embedℚ-≤ (ε 0) 1ℚ (ε-≤-1 0)

    d0 : ℚ
    d0 = proj₁ (df 0)

    0<d0 : 0ℚ < d0
    0<d0 = proj₁ (proj₂ (df 0))

    lip : LipAt f x 0≤x M d0
    lip = deriv-lip-lip f x 0≤x l df C l<C nC≤l ε0≤1
  in
    M , d0 , 0<d0 , lip , l≤M , nl≤M
