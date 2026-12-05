------------------------------------------------------------------------
-- The reciprocal difference scaled by the product of its arguments
--
-- 倒数之差乘上两个自变量的乘积
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Recip where

open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _*_; _<_)
open import Data.Rational.Properties using (<⇒≤)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (rat-shrink)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; negℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; negℝ-negℝ; negℝ-0ℝ; sub-add-cancelℝ)
open import Real.Interval.Derivative.Precision using (k1; E1; E0; halve-two)
open import Real.Interval.Derivative.Bounds using (scale-cap; rat-min; ≈⇒≤-l)
open import Real.Interval.Derivative.ProductBand using (mul-le-l; band-self)
open import Real.Interval.Derivative.Band using
  (InBand; zero-sub; nonNeg-add; band-neg; band-add; band-mul; band-weaken;
   band-pre)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Mul using (sub-cong; pos-above)
open import Real.Interval.Embed using (embedℚ-*)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Infimum using (≤ℝ-neg)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-identityˡ; *ℝ-identityʳ; *ℝ-distribˡ-+; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using
  (mul-sub-distrib; pos*pos; +ℝ-cong; negℝ-*ℝ; *ℝ-≤-mono;*ℝ-nonNeg; ≈-neg)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  ( <⇒≤ℝ; ≤ℝ-resp-≈; <-≤ℝ-trans; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-<trans )
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos; recipℝ-mul)
open import Real.Interval.RecipOrder using (inv-right; recipℝ-antitone)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)

------------------------------------------------------------------------
-- The scaled difference
--
-- 缩放后的差

-- The difference of two reciprocals, scaled by the product of the
-- arguments, is the difference of the arguments
--
-- 两个倒数之差乘上两个自变量的乘积，等于两个自变量之差
recip-diff-scaled :
  (u v : RealI) (0<u : 0ℝ <ℝ u) (0<v : 0ℝ <ℝ v) →
  (recipℝ v 0<v -ℝ recipℝ u 0<u) *ℝ (u *ℝ v) ≈ℝ u -ℝ v
recip-diff-scaled u v 0<u 0<v =
  let
    P : RealI
    P = u *ℝ v

    A : RealI
    A = recipℝ v 0<v

    B : RealI
    B = recipℝ u 0<u

    split : (A -ℝ B) *ℝ P ≈ℝ A *ℝ P -ℝ B *ℝ P
    split = mul-sub-distrib A B P

    a1 : A *ℝ (u *ℝ v) ≈ℝ A *ℝ (v *ℝ u)
    a1 = *ℝ-cong ≈ℝ-refl (*ℝ-comm u v)

    a2 : A *ℝ (v *ℝ u) ≈ℝ (A *ℝ v) *ℝ u
    a2 = ≈ℝ-sym (*ℝ-assoc A v u)

    a3 : (A *ℝ v) *ℝ u ≈ℝ 1ℝ *ℝ u
    a3 = *ℝ-cong (inv-right v 0<v) ≈ℝ-refl

    a4 : 1ℝ *ℝ u ≈ℝ u
    a4 = *ℝ-identityˡ u

    aP≈u : A *ℝ P ≈ℝ u
    aP≈u =
      beginℝ
        A *ℝ (u *ℝ v)
          ≈ℝ⟨ a1 ⟩
        A *ℝ (v *ℝ u)
          ≈ℝ⟨ a2 ⟩
        (A *ℝ v) *ℝ u
          ≈ℝ⟨ a3 ⟩
        1ℝ *ℝ u
          ≈ℝ⟨ a4 ⟩
        u
        ∎ℝ

    b1 : B *ℝ (u *ℝ v) ≈ℝ (B *ℝ u) *ℝ v
    b1 = ≈ℝ-sym (*ℝ-assoc B u v)

    b2 : (B *ℝ u) *ℝ v ≈ℝ 1ℝ *ℝ v
    b2 = *ℝ-cong (inv-right u 0<u) ≈ℝ-refl

    b3 : 1ℝ *ℝ v ≈ℝ v
    b3 = *ℝ-identityˡ v

    bP≈v : B *ℝ P ≈ℝ v
    bP≈v =
      beginℝ
        B *ℝ (u *ℝ v)
          ≈ℝ⟨ b1 ⟩
        (B *ℝ u) *ℝ v
          ≈ℝ⟨ b2 ⟩
        1ℝ *ℝ v
          ≈ℝ⟨ b3 ⟩
        v
        ∎ℝ

    sides : A *ℝ P -ℝ B *ℝ P ≈ℝ u -ℝ v
    sides = sub-cong (A *ℝ P) u (B *ℝ P) v aP≈u bP≈v
  in
    ≈ℝ-trans split sides

------------------------------------------------------------------------
-- The quotient difference
--
-- 商差

-- The difference of two reciprocals is the difference of the arguments
-- multiplied by the reciprocal of their product
--
-- 两个倒数之差等于两个自变量之差乘上它们乘积的倒数
recip-diff :
  (u v : RealI) (0<u : 0ℝ <ℝ u) (0<v : 0ℝ <ℝ v) →
  recipℝ v 0<v -ℝ recipℝ u 0<u
    ≈ℝ (u -ℝ v) *ℝ recipℝ (u *ℝ v) (pos*pos u v 0<u 0<v)
recip-diff u v 0<u 0<v =
  let
    P : RealI
    P = u *ℝ v

    0<P : 0ℝ <ℝ P
    0<P = pos*pos u v 0<u 0<v

    Q : RealI
    Q = recipℝ P 0<P

    S : RealI
    S = recipℝ v 0<v -ℝ recipℝ u 0<u

    scaled : S *ℝ P ≈ℝ u -ℝ v
    scaled = recip-diff-scaled u v 0<u 0<v

    pq : P *ℝ Q ≈ℝ 1ℝ
    pq = ≈ℝ-trans (*ℝ-comm P Q) (inv-right P 0<P)

    e1 : S ≈ℝ S *ℝ 1ℝ
    e1 = ≈ℝ-sym (*ℝ-identityʳ S)

    e2 : S *ℝ 1ℝ ≈ℝ S *ℝ (P *ℝ Q)
    e2 = *ℝ-cong ≈ℝ-refl (≈ℝ-sym pq)

    e3 : S *ℝ (P *ℝ Q) ≈ℝ (S *ℝ P) *ℝ Q
    e3 = ≈ℝ-sym (*ℝ-assoc S P Q)

    e4 : (S *ℝ P) *ℝ Q ≈ℝ (u -ℝ v) *ℝ Q
    e4 = *ℝ-cong scaled ≈ℝ-refl
  in
    beginℝ
      S
        ≈ℝ⟨ e1 ⟩
      S *ℝ 1ℝ
        ≈ℝ⟨ e2 ⟩
      S *ℝ (P *ℝ Q)
        ≈ℝ⟨ e3 ⟩
      (S *ℝ P) *ℝ Q
        ≈ℝ⟨ e4 ⟩
      (u -ℝ v) *ℝ Q
      ∎ℝ

------------------------------------------------------------------------
-- The residual of the reciprocal
--
-- 倒数的残差

-- The residual of the reciprocal splits into the negated increment error
-- and a second-order correction, so that no first-order term in the slope
-- survives
--
-- 倒数的残差分为增量误差的相反数与一个二阶修正项，斜率的一阶项不再残留
recip-res-form :
  (G G' m h : RealI) (0<G : 0ℝ <ℝ G) (0<G' : 0ℝ <ℝ G') →
  ((recipℝ G' 0<G' -ℝ recipℝ G 0<G)
     -ℝ ((negℝ (m *ℝ recipℝ (G *ℝ G) (pos*pos G G 0<G 0<G))) *ℝ h))
    ≈ℝ (((G -ℝ G') +ℝ (m *ℝ h))
          *ℝ recipℝ (G *ℝ G') (pos*pos G G' 0<G 0<G'))
        +ℝ ((m *ℝ h)
              *ℝ (recipℝ (G *ℝ G) (pos*pos G G 0<G 0<G)
                   -ℝ recipℝ (G *ℝ G') (pos*pos G G' 0<G 0<G')))
recip-res-form G G' m h 0<G 0<G' =
  let
    R : RealI
    R = recipℝ (G *ℝ G) (pos*pos G G 0<G 0<G)

    Q : RealI
    Q = recipℝ (G *ℝ G') (pos*pos G G' 0<G 0<G')

    mh : RealI
    mh = m *ℝ h

    lh : RealI
    lh = (negℝ (m *ℝ R)) *ℝ h

    x1 : negℝ lh ≈ℝ (m *ℝ R) *ℝ h
    x1 = ≈ℝ-trans (negℝ-*ℝ (negℝ (m *ℝ R)) h)
           (*ℝ-cong (negℝ-negℝ (m *ℝ R)) ≈ℝ-refl)

    x2 : (m *ℝ R) *ℝ h ≈ℝ mh *ℝ R
    x2 =
      beginℝ
        (m *ℝ R) *ℝ h
          ≈ℝ⟨ *ℝ-assoc m R h ⟩
        m *ℝ (R *ℝ h)
          ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm R h) ⟩
        m *ℝ (h *ℝ R)
          ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc m h R) ⟩
        (m *ℝ h) *ℝ R
        ∎ℝ

    x3 : negℝ lh ≈ℝ mh *ℝ R
    x3 = ≈ℝ-trans x1 x2

    s0 : ((recipℝ G' 0<G' -ℝ recipℝ G 0<G) -ℝ lh)
           ≈ℝ (recipℝ G' 0<G' -ℝ recipℝ G 0<G) +ℝ (mh *ℝ R)
    s0 = +ℝ-cong ≈ℝ-refl x3

    s1 : (recipℝ G' 0<G' -ℝ recipℝ G 0<G) +ℝ (mh *ℝ R)
           ≈ℝ ((G -ℝ G') *ℝ Q) +ℝ (mh *ℝ R)
    s1 = +ℝ-cong (recip-diff G G' 0<G 0<G') ≈ℝ-refl

    s2 : ((G -ℝ G') *ℝ Q) +ℝ (mh *ℝ R)
           ≈ℝ ((G -ℝ G') *ℝ Q) +ℝ (mh *ℝ ((R -ℝ Q) +ℝ Q))
    s2 = +ℝ-cong ≈ℝ-refl (*ℝ-cong ≈ℝ-refl (≈ℝ-sym (sub-add-cancelℝ R Q)))

    s3 : ((G -ℝ G') *ℝ Q) +ℝ (mh *ℝ ((R -ℝ Q) +ℝ Q))
           ≈ℝ ((G -ℝ G') *ℝ Q) +ℝ ((mh *ℝ (R -ℝ Q)) +ℝ (mh *ℝ Q))
    s3 = +ℝ-cong ≈ℝ-refl (*ℝ-distribˡ-+ mh (R -ℝ Q) Q)

    s4 : ((G -ℝ G') *ℝ Q) +ℝ ((mh *ℝ (R -ℝ Q)) +ℝ (mh *ℝ Q))
           ≈ℝ ((G -ℝ G') *ℝ Q) +ℝ ((mh *ℝ Q) +ℝ (mh *ℝ (R -ℝ Q)))
    s4 = +ℝ-cong ≈ℝ-refl (+ℝ-comm (mh *ℝ (R -ℝ Q)) (mh *ℝ Q))

    s5 : ((G -ℝ G') *ℝ Q) +ℝ ((mh *ℝ Q) +ℝ (mh *ℝ (R -ℝ Q)))
           ≈ℝ (((G -ℝ G') *ℝ Q) +ℝ (mh *ℝ Q)) +ℝ (mh *ℝ (R -ℝ Q))
    s5 = ≈ℝ-sym (+ℝ-assoc ((G -ℝ G') *ℝ Q) (mh *ℝ Q) (mh *ℝ (R -ℝ Q)))

    s6 : (((G -ℝ G') *ℝ Q) +ℝ (mh *ℝ Q)) +ℝ (mh *ℝ (R -ℝ Q))
           ≈ℝ (((G -ℝ G') +ℝ mh) *ℝ Q) +ℝ (mh *ℝ (R -ℝ Q))
    s6 = +ℝ-cong (≈ℝ-sym (*ℝ-distribʳ-+ Q (G -ℝ G') mh)) ≈ℝ-refl
  in
    beginℝ
      (recipℝ G' 0<G' -ℝ recipℝ G 0<G) -ℝ lh
        ≈ℝ⟨ s0 ⟩
      (recipℝ G' 0<G' -ℝ recipℝ G 0<G) +ℝ (mh *ℝ R)
        ≈ℝ⟨ s1 ⟩
      ((G -ℝ G') *ℝ Q) +ℝ (mh *ℝ R)
        ≈ℝ⟨ s2 ⟩
      ((G -ℝ G') *ℝ Q) +ℝ (mh *ℝ ((R -ℝ Q) +ℝ Q))
        ≈ℝ⟨ s3 ⟩
      ((G -ℝ G') *ℝ Q) +ℝ ((mh *ℝ (R -ℝ Q)) +ℝ (mh *ℝ Q))
        ≈ℝ⟨ s4 ⟩
      ((G -ℝ G') *ℝ Q) +ℝ ((mh *ℝ Q) +ℝ (mh *ℝ (R -ℝ Q)))
        ≈ℝ⟨ s5 ⟩
      (((G -ℝ G') *ℝ Q) +ℝ (mh *ℝ Q)) +ℝ (mh *ℝ (R -ℝ Q))
        ≈ℝ⟨ s6 ⟩
      (((G -ℝ G') +ℝ mh) *ℝ Q) +ℝ (mh *ℝ (R -ℝ Q))
      ∎ℝ

------------------------------------------------------------------------
-- The sign of the increment error
--
-- 增量误差的符号

-- The increment error of the outer function with its sign flipped is the
-- error of the negated increment, i.e. the error with the two arguments
-- exchanged
--
-- 外层函数的增量误差取负，等于把两个自变量对调后的增量误差
recip-en :
  (G G' mh : RealI) →
  ((G -ℝ G') +ℝ mh) ≈ℝ negℝ (((G' -ℝ G) -ℝ mh))
recip-en G G' mh =
  let
    e1 : negℝ ((G' +ℝ negℝ G) +ℝ negℝ mh)
           ≈ℝ negℝ (G' +ℝ negℝ G) +ℝ negℝ (negℝ mh)
    e1 = negℝ-+-distrib (G' +ℝ negℝ G) (negℝ mh)

    e2 : negℝ (G' +ℝ negℝ G) +ℝ negℝ (negℝ mh)
           ≈ℝ (negℝ G' +ℝ G) +ℝ mh
    e2 = ≈ℝ-trans
           (+ℝ-cong (negℝ-+-distrib G' (negℝ G)) (negℝ-negℝ mh))
           (+ℝ-cong (+ℝ-cong ≈ℝ-refl (negℝ-negℝ G)) ≈ℝ-refl)

    e3 : (negℝ G' +ℝ G) +ℝ mh ≈ℝ (G +ℝ negℝ G') +ℝ mh
    e3 = +ℝ-cong (+ℝ-comm (negℝ G') G) ≈ℝ-refl
  in
    beginℝ
      (G -ℝ G') +ℝ mh
        ≈ℝ⟨ ≈ℝ-sym e3 ⟩
      (negℝ G' +ℝ G) +ℝ mh
        ≈ℝ⟨ ≈ℝ-sym e2 ⟩
      negℝ (G' +ℝ negℝ G) +ℝ negℝ (negℝ mh)
        ≈ℝ⟨ ≈ℝ-sym e1 ⟩
      negℝ ((G' +ℝ negℝ G) +ℝ negℝ mh)
      ∎ℝ

------------------------------------------------------------------------
-- Order helpers for the reciprocal
--
-- 倒数的序关系辅助

-- The negation of a subtraction is the reversed subtraction
--
-- 减法的取负就是反向的减法
neg-sub : (x y : RealI) → negℝ (x -ℝ y) ≈ℝ y -ℝ x
neg-sub x y =
  beginℝ
    negℝ (x -ℝ y)
      ≈ℝ⟨ negℝ-+-distrib x (negℝ y) ⟩
    negℝ x +ℝ negℝ (negℝ y)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-negℝ y) ⟩
    negℝ x +ℝ y
      ≈ℝ⟨ +ℝ-comm (negℝ x) y ⟩
    y -ℝ x
    ∎ℝ

-- A value above a positive one is positive
--
-- 高于正数的取值是正的
above-pos : (c G : RealI) (0<c : 0ℝ <ℝ c) (c≤G : c ≤ℝ G) → 0ℝ <ℝ G
above-pos c G 0<c c≤G = <-≤ℝ-trans 0<c c≤G

-- A two-sided bound from an upper bound and a bound on the negation
--
-- 由上界与取负后的上界得到的双侧界
band-of-le : (m M : RealI) → m ≤ℝ M → negℝ m ≤ℝ M → InBand m M
band-of-le m M m≤M negm≤M = m≤M , lower
  where
    lower : 0ℝ -ℝ M ≤ℝ m
    lower = ≤ℝ-resp-≈ (≈ℝ-sym (zero-sub M)) (negℝ-negℝ m)
              (≤ℝ-neg {x = negℝ m} {y = M} negm≤M)

-- The reciprocal band of a positive value with a positive lower bound
--
-- 有正下界的正数的倒数带
recip-band :
  (G U : RealI) (0<U : 0ℝ <ℝ U) (U≤G : U ≤ℝ G) →
  InBand (recipℝ G (above-pos U G 0<U U≤G)) (recipℝ U 0<U)
recip-band G U 0<U U≤G = upper , lower
  where
    GU : 0ℝ <ℝ G
    GU = above-pos U G 0<U U≤G

    upper : recipℝ G GU ≤ℝ recipℝ U 0<U
    upper = recipℝ-antitone U G 0<U U≤G

    neg0 : negℝ (recipℝ U 0<U) ≤ℝ 0ℝ
    neg0 = ≤ℝ-resp-≈ ≈ℝ-refl (negℝ-0ℝ)
             (≤ℝ-neg {x = 0ℝ} {y = recipℝ U 0<U}
               (<⇒≤ℝ (recipℝ-pos U 0<U)))

    lower0 : 0ℝ -ℝ recipℝ U 0<U ≤ℝ 0ℝ
    lower0 = ≤ℝ-resp-≈ (≈ℝ-sym (zero-sub (recipℝ U 0<U))) ≈ℝ-refl neg0

    lower1 : 0ℝ ≤ℝ recipℝ G GU
    lower1 = <⇒≤ℝ (recipℝ-pos G GU)

    lower : 0ℝ -ℝ recipℝ U 0<U ≤ℝ recipℝ G GU
    lower = ≤ℝ-trans lower0 lower1

-- The product of two squared lower bounds stays under the product
--
-- 两个平方下界之积不超过乘积
sq-le :
  (c G G' : RealI) (0<c : 0ℝ <ℝ c) (c≤G : c ≤ℝ G) (c≤G' : c ≤ℝ G') →
  (c *ℝ c) ≤ℝ (G *ℝ G')
sq-le c G G' 0<c c≤G c≤G' =
  beginℝ≤
    c *ℝ c ≤ℝ⟨ s1 ⟩
    G *ℝ c ≤ℝ⟨ s2 ⟩
    c *ℝ G ≤ℝ⟨ s3 ⟩
    G' *ℝ G ≤ℝ⟨ s4 ⟩
    G *ℝ G' ≤ℝ∎
  where
    0≤c : 0ℝ ≤ℝ c
    0≤c = <⇒≤ℝ 0<c

    0≤G : 0ℝ ≤ℝ G
    0≤G = <⇒≤ℝ (above-pos c G 0<c c≤G)

    s1 : c *ℝ c ≤ℝ G *ℝ c
    s1 = *ℝ-≤-mono c G c c≤G 0≤c

    s2 : G *ℝ c ≤ℝ c *ℝ G
    s2 = ≈⇒≤-l (G *ℝ c) (c *ℝ G) (*ℝ-comm G c)

    s3 : c *ℝ G ≤ℝ G' *ℝ G
    s3 = *ℝ-≤-mono c G' G c≤G' 0≤G

    s4 : G' *ℝ G ≤ℝ G *ℝ G'
    s4 = ≈⇒≤-l (G' *ℝ G) (G *ℝ G') (*ℝ-comm G' G)

-- The band of the reciprocal of the product of two bounded values
--
-- 两个有界取值之积的倒数的带
recip-pair-band :
  (c G G' : RealI) (0<c : 0ℝ <ℝ c) (c≤G : c ≤ℝ G) (c≤G' : c ≤ℝ G') →
  InBand (recipℝ (G *ℝ G')
            (above-pos (c *ℝ c) (G *ℝ G')
              (pos*pos c c 0<c 0<c)
              (sq-le c G G' 0<c c≤G c≤G')))
         (recipℝ (c *ℝ c) (pos*pos c c 0<c 0<c))
recip-pair-band c G G' 0<c c≤G c≤G' =
  recip-band (G *ℝ G') (c *ℝ c) (pos*pos c c 0<c 0<c)
    (sq-le c G G' 0<c c≤G c≤G')

------------------------------------------------------------------------
-- Caps for the reciprocal certificate
--
-- 倒数证书的封顶

-- A reciprocal bounded by a rational is closed under multiplication by an
-- embedded level
--
-- 被有理数封顶的倒数与嵌入层级的乘积仍被目标层级封顶
scale-le :
  (j n : ℕ) (P : ℚ) (0≤P : 0ℚ ≤ P) (p : RealI)
  (p≤P : p ≤ℝ embedℚ P) (εjP : ε j * P ≤ ε n) →
  embedℚ (ε j) *ℝ p ≤ℝ embedℚ (ε n)
scale-le j n P 0≤P p p≤P εjP =
  let
    0≤el : 0ℝ ≤ℝ embedℚ (ε j)
    0≤el = embed-nonNeg (ε j) (<⇒≤ (0<ε j))

    s1 : embedℚ (ε j) *ℝ p ≤ℝ embedℚ (ε j) *ℝ embedℚ P
    s1 = mul-le-l (embedℚ (ε j)) p (embedℚ P) p≤P 0≤el

    s2 : embedℚ (ε j) *ℝ embedℚ P ≤ℝ embedℚ (ε j * P)
    s2 = ≈⇒≤-l (embedℚ (ε j) *ℝ embedℚ P) (embedℚ (ε j * P))
           (≈ℝ-sym (embedℚ-* (ε j) P))

    s3 : embedℚ (ε j * P) ≤ℝ embedℚ (ε n)
    s3 = embedℚ-≤ (ε j * P) (ε n) εjP
  in
    beginℝ≤
      embedℚ (ε j) *ℝ p ≤ℝ⟨ s1 ⟩
      embedℚ (ε j) *ℝ embedℚ P ≤ℝ⟨ s2 ⟩
      embedℚ (ε j * P) ≤ℝ⟨ s3 ⟩
      embedℚ (ε n) ≤ℝ∎

-- The level factor of an increment bound moves past the two reciprocal
-- bounds
--
-- 增量界的层级因子移到两个倒数界之后
star-exchange :
  (A B C D E : RealI) →
  A *ℝ (((B *ℝ E) *ℝ C) *ℝ D)
    ≈ℝ (((A *ℝ B) *ℝ C) *ℝ D) *ℝ E
star-exchange A B C D E =
  let
    t1 : (B *ℝ E) *ℝ C ≈ℝ (B *ℝ C) *ℝ E
    t1 =
      beginℝ
        (B *ℝ E) *ℝ C
          ≈ℝ⟨ *ℝ-assoc B E C ⟩
        B *ℝ (E *ℝ C)
          ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm E C) ⟩
        B *ℝ (C *ℝ E)
          ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc B C E) ⟩
        (B *ℝ C) *ℝ E
        ∎ℝ

    t2 : A *ℝ (((B *ℝ E) *ℝ C) *ℝ D) ≈ℝ A *ℝ (((B *ℝ C) *ℝ E) *ℝ D)
    t2 = *ℝ-cong ≈ℝ-refl (*ℝ-cong t1 ≈ℝ-refl)

    t3 : A *ℝ (((B *ℝ C) *ℝ E) *ℝ D) ≈ℝ (A *ℝ ((B *ℝ C) *ℝ E)) *ℝ D
    t3 = ≈ℝ-sym (*ℝ-assoc A ((B *ℝ C) *ℝ E) D)

    t4 : A *ℝ ((B *ℝ C) *ℝ E) ≈ℝ (A *ℝ (B *ℝ C)) *ℝ E
    t4 = ≈ℝ-sym (*ℝ-assoc A (B *ℝ C) E)

    t5 : (A *ℝ ((B *ℝ C) *ℝ E)) *ℝ D ≈ℝ ((A *ℝ (B *ℝ C)) *ℝ E) *ℝ D
    t5 = *ℝ-cong t4 ≈ℝ-refl

    t6 : A *ℝ (B *ℝ C) ≈ℝ (A *ℝ B) *ℝ C
    t6 = ≈ℝ-sym (*ℝ-assoc A B C)

    t7 : ((A *ℝ (B *ℝ C)) *ℝ E) *ℝ D ≈ℝ (((A *ℝ B) *ℝ C) *ℝ E) *ℝ D
    t7 = *ℝ-cong (*ℝ-cong t6 ≈ℝ-refl) ≈ℝ-refl

    t8 : (((A *ℝ B) *ℝ C) *ℝ E) *ℝ D ≈ℝ (((A *ℝ B) *ℝ C) *ℝ D) *ℝ E
    t8 =
      beginℝ
        (((A *ℝ B) *ℝ C) *ℝ E) *ℝ D
          ≈ℝ⟨ *ℝ-assoc ((A *ℝ B) *ℝ C) E D ⟩
        ((A *ℝ B) *ℝ C) *ℝ (E *ℝ D)
          ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm E D) ⟩
        ((A *ℝ B) *ℝ C) *ℝ (D *ℝ E)
          ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc ((A *ℝ B) *ℝ C) D E) ⟩
        (((A *ℝ B) *ℝ C) *ℝ D) *ℝ E
        ∎ℝ
  in
    beginℝ
      A *ℝ (((B *ℝ E) *ℝ C) *ℝ D)
        ≈ℝ⟨ t2 ⟩
      A *ℝ (((B *ℝ C) *ℝ E) *ℝ D)
        ≈ℝ⟨ t3 ⟩
      (A *ℝ ((B *ℝ C) *ℝ E)) *ℝ D
        ≈ℝ⟨ t5 ⟩
      ((A *ℝ (B *ℝ C)) *ℝ E) *ℝ D
        ≈ℝ⟨ t7 ⟩
      (((A *ℝ B) *ℝ C) *ℝ E) *ℝ D
        ≈ℝ⟨ t8 ⟩
      (((A *ℝ B) *ℝ C) *ℝ D) *ℝ E
      ∎ℝ

-- A level together with a rational bound above the reciprocal of the square
-- of the lower bound
--
-- 一个层级，连同平方下界倒数之上的有理上界
recip-tight :
  (Qc : RealI) (0≤Qc : 0ℝ ≤ℝ Qc) (k : ℕ) →
  Σ ℕ (λ j → Σ ℚ (λ cq →
    (0ℚ < cq) × ((Qc <ℝ embedℚ cq) × (ε j * cq ≤ ε (k1 k)))))
recip-tight Qc 0≤Qc k =
  let
    ag = pos-above Qc 0≤Qc

    cq : ℚ
    cq = proj₁ ag

    0<cq : 0ℚ < cq
    0<cq = proj₁ (proj₂ ag)

    Qc<cq : Qc <ℝ embedℚ cq
    Qc<cq = proj₂ (proj₂ ag)

    0≤cq : 0ℚ ≤ cq
    0≤cq = <⇒≤ 0<cq

    shr = rat-shrink cq 0≤cq (ε (k1 k)) (0<ε (k1 k))

    j : ℕ
    j = proj₁ shr

    εjcq≤ : ε j * cq ≤ ε (k1 k)
    εjcq≤ = <⇒≤ (proj₂ shr)
  in j , cq , 0<cq , Qc<cq , εjcq≤

-- The level that absorbs the increment and the two reciprocal bounds at once
--
-- 同时吸收增量与两个倒数界的层级
recip-cap :
  (M Qc Rgc el : RealI) (k : ℕ) →
  (0≤M : 0ℝ ≤ℝ M) (0≤Qc : 0ℝ ≤ℝ Qc) (0≤Rgc : 0ℝ ≤ℝ Rgc)
  (0≤el : 0ℝ ≤ℝ el) →
  Σ ℕ (λ jh →
    (((M *ℝ (el +ℝ M)) *ℝ Qc) *ℝ Rgc) *ℝ embedℚ (ε jh) ≤ℝ E1 k)
recip-cap M Qc Rgc el k 0≤M 0≤Qc 0≤Rgc 0≤el =
  let
    0≤eM : 0ℝ ≤ℝ (el +ℝ M)
    0≤eM = nonNeg-add el M 0≤el 0≤M

    0≤M_eM : 0ℝ ≤ℝ (M *ℝ (el +ℝ M))
    0≤M_eM = *ℝ-nonNeg M (el +ℝ M) 0≤M 0≤eM

    0≤M_eM_Q : 0ℝ ≤ℝ ((M *ℝ (el +ℝ M)) *ℝ Qc)
    0≤M_eM_Q = *ℝ-nonNeg (M *ℝ (el +ℝ M)) Qc 0≤M_eM 0≤Qc

    c4b : RealI
    c4b = ((M *ℝ (el +ℝ M)) *ℝ Qc) *ℝ Rgc

    0≤c4b : 0ℝ ≤ℝ c4b
    0≤c4b = *ℝ-nonNeg ((M *ℝ (el +ℝ M)) *ℝ Qc) Rgc 0≤M_eM_Q 0≤Rgc

    ag = pos-above c4b 0≤c4b

    ca : ℚ
    ca = proj₁ ag

    0<ca : 0ℚ < ca
    0<ca = proj₁ (proj₂ ag)

    c4b<ca : c4b <ℝ embedℚ ca
    c4b<ca = proj₂ (proj₂ ag)

    scl = scale-cap c4b (k1 k) ca 0<ca (<⇒≤ℝ c4b<ca)

    jh : ℕ
    jh = proj₁ scl

    capB : c4b *ℝ embedℚ (ε jh) ≤ℝ E1 k
    capB = proj₂ scl
  in jh , capB

------------------------------------------------------------------------
-- The residual band of the reciprocal
--
-- 倒数残差的带

-- The residual of the reciprocal is bounded by the top precision times the
-- increment, once the increment sits under the chosen level, the reciprocal
-- of the squared lower bound is capped at that level, and the level absorbs
-- the aggregate of the reciprocal bound and the slope bound
--
-- 只要增量落在所选层级之下、平方下界的倒数被该层级封顶、且该层级吸收倒数界
-- 与斜率界之积，倒数残差就被顶层精度与增量之积封顶
recip-step :
  (G G' R Rg Rg' Q Qc Rgc m M : RealI)
  (0<G : 0ℝ <ℝ G) (0<G' : 0ℝ <ℝ G') →
  InBand Q Qc → 0ℝ ≤ℝ Qc → InBand Rg Rgc → 0ℝ ≤ℝ Rgc →
  InBand m M → 0ℝ ≤ℝ M →
  R ≈ℝ Rg *ℝ Rg → Q ≈ℝ Rg' *ℝ Rg →
  (Rg' -ℝ Rg) ≈ℝ (G -ℝ G') *ℝ Q →
  (j : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h) →
  InBand ((G' -ℝ G) -ℝ (m *ℝ h)) (embedℚ (ε j) *ℝ h) →
  (jh : ℕ) (h≤jh : h ≤ℝ embedℚ (ε jh)) (k : ℕ) →
  (embedℚ (ε j) *ℝ Qc ≤ℝ E1 k) →
  ((((M *ℝ (embedℚ (ε j) +ℝ M)) *ℝ Qc) *ℝ Rgc)
     *ℝ embedℚ (ε jh) ≤ℝ E1 k) →
  InBand ((((G -ℝ G') +ℝ (m *ℝ h)) *ℝ Q)
            +ℝ ((m *ℝ h) *ℝ (R -ℝ Q)))
    (E0 k *ℝ h)
recip-step G G' R Rg Rg' Q Qc Rgc m M 0<G 0<G'
           bQ 0≤Qc bRg 0≤Rgc bM 0≤M eR eQ dRG j h 0<h beg jh h≤jh k capQ capB =
  let
    0≤h : 0ℝ ≤ℝ h
    0≤h = <⇒≤ℝ 0<h

    el : RealI
    el = embedℚ (ε j)

    0≤el : 0ℝ ≤ℝ el
    0≤el = embed-nonNeg (ε j) (<⇒≤ (0<ε j))

    mh : RealI
    mh = m *ℝ h

    Mh : RealI
    Mh = M *ℝ h

    0≤Mh : 0ℝ ≤ℝ Mh
    0≤Mh = *ℝ-nonNeg M h 0≤M 0≤h

    σh : RealI
    σh = el *ℝ h +ℝ Mh

    0≤σh : 0ℝ ≤ℝ σh
    0≤σh = nonNeg-add (el *ℝ h) Mh (*ℝ-nonNeg el h 0≤el 0≤h) 0≤Mh

    W : RealI
    W = (σh *ℝ Qc) *ℝ Rgc

    0≤W : 0ℝ ≤ℝ W
    0≤W = *ℝ-nonNeg (σh *ℝ Qc) Rgc
            (*ℝ-nonNeg σh Qc 0≤σh 0≤Qc) 0≤Rgc

    bmh : InBand mh Mh
    bmh = band-mul m M h h 0≤M 0≤h bM (band-self h 0≤h)

    bun : InBand ((G' -ℝ G) -ℝ mh) (el *ℝ h)
    bun = beg

    bng : InBand (negℝ ((G' -ℝ G) -ℝ mh)) (el *ℝ h)
    bng = band-neg ((G' -ℝ G) -ℝ mh) (el *ℝ h) bun

    ben : InBand ((G -ℝ G') +ℝ mh) (el *ℝ h)
    ben = band-pre (negℝ ((G' -ℝ G) -ℝ mh)) ((G -ℝ G') +ℝ mh) (el *ℝ h)
            (≈ℝ-sym (recip-en G G' mh)) bng

    bGG : InBand (G -ℝ G') σh
    bGG = band-pre (negℝ (G' -ℝ G)) (G -ℝ G') σh (neg-sub G' G)
            (band-neg (G' -ℝ G) σh
              (band-pre (((G' -ℝ G) -ℝ mh) +ℝ mh) (G' -ℝ G) σh
                (sub-add-cancelℝ (G' -ℝ G) mh)
                (band-add ((G' -ℝ G) -ℝ mh) (el *ℝ h) mh Mh bun bmh)))

    bT1 : InBand (((G -ℝ G') +ℝ mh) *ℝ Q) ((el *ℝ h) *ℝ Qc)
    bT1 = band-mul ((G -ℝ G') +ℝ mh) (el *ℝ h) Q Qc
            (*ℝ-nonNeg el h 0≤el 0≤h) 0≤Qc ben bQ

    rq0 : (R -ℝ Q) ≈ℝ ((Rg -ℝ Rg') *ℝ Rg)
    rq0 = ≈ℝ-trans (sub-cong R (Rg *ℝ Rg) Q (Rg' *ℝ Rg) eR eQ)
            (≈ℝ-sym (mul-sub-distrib Rg Rg' Rg))

    rq1 : ((Rg -ℝ Rg') *ℝ Rg) ≈ℝ ((negℝ (Rg' -ℝ Rg)) *ℝ Rg)
    rq1 = *ℝ-cong (≈ℝ-sym (neg-sub Rg' Rg)) ≈ℝ-refl

    rq2 : ((negℝ (Rg' -ℝ Rg)) *ℝ Rg)
            ≈ℝ ((negℝ ((G -ℝ G') *ℝ Q)) *ℝ Rg)
    rq2 = *ℝ-cong (≈-neg dRG) ≈ℝ-refl

    rq : (R -ℝ Q) ≈ℝ ((negℝ ((G -ℝ G') *ℝ Q)) *ℝ Rg)
    rq =
      beginℝ
        R -ℝ Q
          ≈ℝ⟨ rq0 ⟩
        (Rg -ℝ Rg') *ℝ Rg
          ≈ℝ⟨ rq1 ⟩
        (negℝ (Rg' -ℝ Rg)) *ℝ Rg
          ≈ℝ⟨ rq2 ⟩
        (negℝ ((G -ℝ G') *ℝ Q)) *ℝ Rg
        ∎ℝ

    bP : InBand ((negℝ ((G -ℝ G') *ℝ Q)) *ℝ Rg) W
    bP = band-mul (negℝ ((G -ℝ G') *ℝ Q)) (σh *ℝ Qc) Rg Rgc
           (*ℝ-nonNeg σh Qc 0≤σh 0≤Qc) 0≤Rgc
           (band-neg ((G -ℝ G') *ℝ Q) (σh *ℝ Qc)
             (band-mul (G -ℝ G') σh Q Qc 0≤σh 0≤Qc bGG bQ)) bRg

    bRQ : InBand (R -ℝ Q) W
    bRQ = band-pre ((negℝ ((G -ℝ G') *ℝ Q)) *ℝ Rg) (R -ℝ Q) W (≈ℝ-sym rq) bP

    bT2 : InBand (mh *ℝ (R -ℝ Q)) (Mh *ℝ W)
    bT2 = band-mul mh Mh (R -ℝ Q) W 0≤Mh 0≤W bmh bRQ

    d1 : (el *ℝ h +ℝ M *ℝ h) ≈ℝ (el +ℝ M) *ℝ h
    d1 = ≈ℝ-sym (*ℝ-distribʳ-+ h el M)

    0≤eM : 0ℝ ≤ℝ (el +ℝ M)
    0≤eM = nonNeg-add el M 0≤el 0≤M

    d2 : (el +ℝ M) *ℝ h ≤ℝ (el +ℝ M) *ℝ embedℚ (ε jh)
    d2 = mul-le-l (el +ℝ M) h (embedℚ (ε jh)) h≤jh 0≤eM

    σh≤ : σh ≤ℝ (el +ℝ M) *ℝ embedℚ (ε jh)
    σh≤ = ≤ℝ-resp-≈ (≈ℝ-sym d1) ≈ℝ-refl d2

    W≤ : W ≤ℝ ((((el +ℝ M) *ℝ embedℚ (ε jh)) *ℝ Qc) *ℝ Rgc)
    W≤ = *ℝ-≤-mono (σh *ℝ Qc) (((el +ℝ M) *ℝ embedℚ (ε jh)) *ℝ Qc) Rgc
           (*ℝ-≤-mono σh ((el +ℝ M) *ℝ embedℚ (ε jh)) Qc σh≤ 0≤Qc) 0≤Rgc

    capW : M *ℝ W ≤ℝ E1 k
    capW = beginℝ≤
             M *ℝ W
               ≤ℝ⟨ mul-le-l M W ((((el +ℝ M) *ℝ embedℚ (ε jh)) *ℝ Qc) *ℝ Rgc)
                      W≤ 0≤M ⟩
             M *ℝ ((((el +ℝ M) *ℝ embedℚ (ε jh)) *ℝ Qc) *ℝ Rgc)
               ≈ℝ⟨ star-exchange M (el +ℝ M) Qc Rgc (embedℚ (ε jh)) ⟩≤
             ((((M *ℝ (el +ℝ M)) *ℝ Qc) *ℝ Rgc) *ℝ embedℚ (ε jh))
               ≤ℝ⟨ capB ⟩
             E1 k
               ≤ℝ∎

    c1 : ((el *ℝ h) *ℝ Qc) ≈ℝ ((el *ℝ Qc) *ℝ h)
    c1 =
      beginℝ
        (el *ℝ h) *ℝ Qc
          ≈ℝ⟨ *ℝ-assoc el h Qc ⟩
        el *ℝ (h *ℝ Qc)
          ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm h Qc) ⟩
        el *ℝ (Qc *ℝ h)
          ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc el Qc h) ⟩
        (el *ℝ Qc) *ℝ h
        ∎ℝ

    r1≤ : ((el *ℝ h) *ℝ Qc) ≤ℝ E1 k *ℝ h
    r1≤ = ≤ℝ-resp-≈ (≈ℝ-sym c1) ≈ℝ-refl
            (*ℝ-≤-mono (el *ℝ Qc) (E1 k) h capQ 0≤h)

    c2 : Mh *ℝ W ≈ℝ (M *ℝ W) *ℝ h
    c2 =
      beginℝ
        (M *ℝ h) *ℝ W
          ≈ℝ⟨ *ℝ-assoc M h W ⟩
        M *ℝ (h *ℝ W)
          ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm h W) ⟩
        M *ℝ (W *ℝ h)
          ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc M W h) ⟩
        (M *ℝ W) *ℝ h
        ∎ℝ

    r2≤ : Mh *ℝ W ≤ℝ E1 k *ℝ h
    r2≤ = ≤ℝ-resp-≈ (≈ℝ-sym c2) ≈ℝ-refl
            (*ℝ-≤-mono (M *ℝ W) (E1 k) h capW 0≤h)

    e1h : (E1 k *ℝ h) +ℝ (E1 k *ℝ h) ≈ℝ E0 k *ℝ h
    e1h = ≈ℝ-trans (≈ℝ-sym (*ℝ-distribʳ-+ h (E1 k) (E1 k)))
            (*ℝ-cong (halve-two k) ≈ℝ-refl)

    s1 : ((el *ℝ h) *ℝ Qc) +ℝ (Mh *ℝ W)
           ≤ℝ (E1 k *ℝ h) +ℝ (Mh *ℝ W)
    s1 = ≤ℝ-+-mono {x = (el *ℝ h) *ℝ Qc} {y = E1 k *ℝ h} {z = Mh *ℝ W} r1≤

    s2 : (E1 k *ℝ h) +ℝ (Mh *ℝ W)
           ≤ℝ (E1 k *ℝ h) +ℝ (E1 k *ℝ h)
    s2 = ≤ℝ-+-monoˡ {x = Mh *ℝ W} {y = E1 k *ℝ h} {z = E1 k *ℝ h} r2≤

    rsum≤ : ((el *ℝ h) *ℝ Qc) +ℝ (Mh *ℝ W) ≤ℝ E0 k *ℝ h
    rsum≤ = ≤ℝ-resp-≈ ≈ℝ-refl e1h (≤ℝ-trans s1 s2)
  in
    band-weaken ((((G -ℝ G') +ℝ mh) *ℝ Q) +ℝ (mh *ℝ (R -ℝ Q)))
      (((el *ℝ h) *ℝ Qc) +ℝ (Mh *ℝ W)) (E0 k *ℝ h) rsum≤
      (band-add (((G -ℝ G') +ℝ mh) *ℝ Q) ((el *ℝ h) *ℝ Qc)
                (mh *ℝ (R -ℝ Q)) (Mh *ℝ W) bT1 bT2)

------------------------------------------------------------------------
-- The reciprocal rule
--
-- 倒数律

-- The reciprocal of a differentiable positive function is differentiable
-- with the slope minus the slope of the argument over its square, provided
-- the argument stays above a fixed positive lower bound
--
-- 正函数有正下界时其倒数可微，斜率是原斜率的相反数除以原函数的平方
deriv-recip-mono :
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (m M c : RealI)
  (0<c : 0ℝ <ℝ c)
  (c≤g : (y : RealI) (p : 0ℝ ≤ℝ y) → c ≤ℝ g y p)
  (dg : DerivAtʳ-dom g x 0≤x m)
  (bM : InBand m M) (0≤M : 0ℝ ≤ℝ M) →
  DerivAtʳ-dom (λ y p → recipℝ (g y p) (above-pos c (g y p) 0<c (c≤g y p)))
    x 0≤x
    (negℝ (m *ℝ recipℝ (g x 0≤x *ℝ g x 0≤x)
      (pos*pos (g x 0≤x) (g x 0≤x)
        (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x))
        (above-pos c (g x 0≤x) 0<c (c≤g x 0≤x)))))
deriv-recip-mono g x 0≤x m M c 0<c c≤g dg bM 0≤M k =
  let
    G : RealI
    G = g x 0≤x

    0<G : 0ℝ <ℝ G
    0<G = above-pos c G 0<c (c≤g x 0≤x)

    R : RealI
    R = recipℝ (G *ℝ G) (pos*pos G G 0<G 0<G)

    Rg : RealI
    Rg = recipℝ G 0<G

    Rgc : RealI
    Rgc = recipℝ c 0<c

    0≤Rgc : 0ℝ ≤ℝ Rgc
    0≤Rgc = <⇒≤ℝ (recipℝ-pos c 0<c)

    Qc : RealI
    Qc = Rgc *ℝ Rgc

    0≤Qc : 0ℝ ≤ℝ Qc
    0≤Qc = *ℝ-nonNeg Rgc Rgc 0≤Rgc 0≤Rgc

    tl = recip-tight Qc 0≤Qc k

    j : ℕ
    j = proj₁ tl

    inn = proj₂ tl

    cq : ℚ
    cq = proj₁ inn

    rest = proj₂ inn

    0<cq : 0ℚ < cq
    0<cq = proj₁ rest

    Qc<cq : Qc <ℝ embedℚ cq
    Qc<cq = proj₁ (proj₂ rest)

    εjcq≤ : ε j * cq ≤ ε (k1 k)
    εjcq≤ = proj₂ (proj₂ rest)

    capQ : embedℚ (ε j) *ℝ Qc ≤ℝ E1 k
    capQ = scale-le j (k1 k) cq (<⇒≤ 0<cq) Qc (<⇒≤ℝ Qc<cq) εjcq≤

    cb = recip-cap M Qc Rgc (embedℚ (ε j)) k 0≤M 0≤Qc 0≤Rgc
           (embed-nonNeg (ε j) (<⇒≤ (0<ε j)))

    jh : ℕ
    jh = proj₁ cb

    capB : (((M *ℝ (embedℚ (ε j) +ℝ M)) *ℝ Qc) *ℝ Rgc)
             *ℝ embedℚ (ε jh) ≤ℝ E1 k
    capB = proj₂ cb

    mn = rat-min (proj₁ (dg j)) (ε jh) (proj₁ (proj₂ (dg j))) (0<ε jh)

    d : ℚ
    d = proj₁ mn

    0<d : 0ℚ < d
    0<d = proj₁ (proj₁ (proj₂ mn))

    d≤df : d ≤ proj₁ (dg j)
    d≤df = proj₂ (proj₁ (proj₂ mn))

    d≤jh : d ≤ ε jh
    d≤jh = proj₂ (proj₂ mn)
  in
    d , 0<d , λ h 0<h h<d 0≤x+h →
      let
        G' : RealI
        G' = g (x +ℝ h) 0≤x+h

        0<G' : 0ℝ <ℝ G'
        0<G' = above-pos c G' 0<c (c≤g (x +ℝ h) 0≤x+h)

        Q : RealI
        Q = recipℝ (G *ℝ G') (pos*pos G G' 0<G 0<G')

        Rg' : RealI
        Rg' = recipℝ G' 0<G'

        h≤df : h <ℝ embedℚ (proj₁ (dg j))
        h≤df = <-≤ℝ-trans h<d (embedℚ-≤ d (proj₁ (dg j)) d≤df)

        h≤jh : h ≤ℝ embedℚ (ε jh)
        h≤jh = ≤ℝ-trans (<⇒≤ℝ h<d) (embedℚ-≤ d (ε jh) d≤jh)

        beg : InBand ((G' -ℝ G) -ℝ (m *ℝ h)) (embedℚ (ε j) *ℝ h)
        beg = proj₂ (proj₂ (dg j)) h 0<h h≤df 0≤x+h

        bRg : InBand Rg Rgc
        bRg = recip-band G c 0<c (c≤g x 0≤x)

        bRgp : InBand Rg' Rgc
        bRgp = recip-band G' c 0<c (c≤g (x +ℝ h) 0≤x+h)

        eR : R ≈ℝ Rg *ℝ Rg
        eR = recipℝ-mul G G 0<G 0<G

        eQ : Q ≈ℝ Rg' *ℝ Rg
        eQ = ≈ℝ-trans (recipℝ-mul G G' 0<G 0<G')
               (*ℝ-comm (recipℝ G 0<G) (recipℝ G' 0<G'))

        bQ : InBand Q Qc
        bQ = band-pre (Rg' *ℝ Rg) Q Qc (≈ℝ-sym eQ)
               (band-mul Rg' Rgc Rg Rgc 0≤Rgc 0≤Rgc bRgp bRg)

        dRG : (Rg' -ℝ Rg) ≈ℝ (G -ℝ G') *ℝ Q
        dRG = recip-diff G G' 0<G 0<G'

        ib = recip-step G G' R Rg Rg' Q Qc Rgc m M 0<G 0<G'
               bQ 0≤Qc bRg 0≤Rgc bM 0≤M eR eQ dRG
               j h 0<h beg jh h≤jh k capQ capB

        T : RealI
        T = (((G -ℝ G') +ℝ (m *ℝ h)) *ℝ Q) +ℝ ((m *ℝ h) *ℝ (R -ℝ Q))

        resT : RealI
        resT = ((recipℝ G' 0<G' -ℝ recipℝ G 0<G)
                  -ℝ ((negℝ (m *ℝ R)) *ℝ h))
      in
        band-pre T resT (E0 k *ℝ h)
          (≈ℝ-sym (recip-res-form G G' m h 0<G 0<G')) ib
