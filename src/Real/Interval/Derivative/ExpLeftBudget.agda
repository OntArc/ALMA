------------------------------------------------------------------------
-- The budget of the left derivative of the exponential at the origin
--
-- 指数在原点处左导数的预算
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.ExpLeftBudget where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Data.Rational.Properties using (<⇒≤)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (ε-≤-1)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (negℝ-negℝ; +ℝ-comm; +ℝ-identityˡ; +ℝ-identityʳ; sub-add-cancelℝ)
open import Real.Interval.Derivative.Band using (band-sub-nonNeg)
open import Real.Interval.Derivative.Exp using (exp-deriv)
open import Real.Interval.Derivative.Mul using (sub-cong)
open import Real.Interval.Derivative.ExpLeft using
  (expInv-sub-one; one-shift; expInv-residual-split)
open import Real.Interval.Derivative.Precision using (k3; E0; E3; p8)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using
  (expℝ-ge-one; expℝ-pos; expℝ-cong; expℝ-zero)
open import Real.Interval.Elementary.ExpNeg using (expInv; nonNeg-neg)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Elementary.ExpSigned using (negℝ-antitone; 0<-negℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.AddReal using (0≤add)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using
  (*ℝ-identityˡ; *ℝ-comm; *ℝ-distribˡ-+; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using
  (*ℝ-nonNeg; *ℝ-≤-mono; +ℝ-cong; ≈-neg; negℝ-*ℝ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-self-add; <⇒≤ℝ; ≤ℝ-refl; <-≤ℝ-trans)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.RecipOrder using (recipℝ-≤-1)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)

------------------------------------------------------------------------
-- The third-level precision against one and against the top precision
--
-- 第三层精度与壹、与顶层精度的比较

-- The third-level precision is nonnegative, so it can be multiplied away.
--
-- 第三层精度非负，可作乘法的非负因子。
E3-nonNeg : (k : ℕ) → 0ℝ ≤ℝ E3 k
E3-nonNeg k = embed-nonNeg (ε (k3 k)) (<⇒≤ (0<ε (k3 k)))

-- Three copies of the third-level precision stay below the top one, since
-- eight copies of it are the top one.
--
-- 第三层精度的三份不超过顶层精度，因为它的八份正是顶层精度。
three-E3≤E0 : (k : ℕ) → ((E3 k +ℝ E3 k) +ℝ E3 k) ≤ℝ E0 k
three-E3≤E0 k =
  ≤ℝ-trans step1
    (≤ℝ-resp-≈ {x = A +ℝ A} {x' = A +ℝ A}
      {y = (A +ℝ A) +ℝ (A +ℝ A)} {y' = E0 k}
      ≈ℝ-refl (p8 k) step2)
  where
    E : RealI
    E = E3 k

    A : RealI
    A = E +ℝ E

    0≤E : 0ℝ ≤ℝ E
    0≤E = E3-nonNeg k

    0≤A : 0ℝ ≤ℝ A
    0≤A = 0≤add E E 0≤E 0≤E

    E≤A : E ≤ℝ A
    E≤A = ≤ℝ-self-add E E 0≤E

    step1 : A +ℝ E ≤ℝ A +ℝ A
    step1 = ≤ℝ-+-monoˡ {x = E} {y = A} {z = A} E≤A

    step2 : A +ℝ A ≤ℝ (A +ℝ A) +ℝ (A +ℝ A)
    step2 = ≤ℝ-self-add (A +ℝ A) (A +ℝ A) (0≤add A A 0≤A 0≤A)

-- One copy of the third-level precision stays below the top one.
--
-- 第三层精度的一份不超过顶层精度。
E3≤E0 : (k : ℕ) → E3 k ≤ℝ E0 k
E3≤E0 k =
  beginℝ≤
    E3 k
      ≤ℝ⟨ ≤ℝ-self-add (E3 k) (E3 k) (E3-nonNeg k) ⟩
    E3 k +ℝ E3 k
      ≤ℝ⟨ ≤ℝ-self-add (E3 k +ℝ E3 k) (E3 k) (E3-nonNeg k) ⟩
    (E3 k +ℝ E3 k) +ℝ E3 k
      ≤ℝ⟨ three-E3≤E0 k ⟩
    E0 k
  ≤ℝ∎

-- The third-level precision is below one, so multiples of it cost no more
-- than the increment itself.
--
-- 第三层精度小于壹，故它的倍数不比增量本身更贵。
E3≤1 : (k : ℕ) → E3 k ≤ℝ 1ℝ
E3≤1 k = embedℚ-≤ (ε (k3 k)) 1ℚ (ε-≤-1 (k3 k))

-- The reciprocal of the exponential is positive and at most one.
-- Both are stated at a symbolic point: the positivity witness of the cut
-- has to be read off the cut itself, so it is available only while the
-- point is still a variable.
--
-- 指数之倒数正且不超过壹。
-- 两条都在符号点上陈述：割的正性见证要从割本身读出，故只有在该点仍是
-- 变量时才付得起这个价钱。
expInv-pos : (x : RealI) (0≤x : 0ℝ ≤ℝ x) → 0ℝ <ℝ expInv x 0≤x
expInv-pos x 0≤x = recipℝ-pos (expℝ x 0≤x) (expℝ-pos x 0≤x)

expInv-≤-1 : (x : RealI) (0≤x : 0ℝ ≤ℝ x) → expInv x 0≤x ≤ℝ 1ℝ
expInv-≤-1 x 0≤x = recipℝ-≤-1 (expℝ x 0≤x) (expℝ-ge-one x 0≤x)

------------------------------------------------------------------------
-- The budget at a negative increment
--
-- 负增量处的预算

module Budget (k : ℕ) (t : RealI) (0≤t : 0ℝ ≤ℝ t) (0<t : 0ℝ <ℝ t)
              (t<E : t <ℝ E3 k) where

  E : RealI
  E = E3 k

  X : RealI
  X = expℝ t 0≤t

  Q : RealI
  Q = expInv t 0≤t

  s : RealI
  s = X -ℝ 1ℝ

  r : RealI
  r = s -ℝ t

  0≤E : 0ℝ ≤ℝ E
  0≤E = E3-nonNeg k

  Et-nonNeg : 0ℝ ≤ℝ E *ℝ t
  Et-nonNeg = *ℝ-nonNeg E t 0≤E 0≤t

  0≤s : 0ℝ ≤ℝ s
  0≤s = band-sub-nonNeg 1ℝ X (expℝ-ge-one t 0≤t)

  0<Q : 0ℝ <ℝ Q
  0<Q = expInv-pos t 0≤t

  0≤Q : 0ℝ ≤ℝ Q
  0≤Q = <⇒≤ℝ 0<Q

  Q≤1 : Q ≤ℝ 1ℝ
  Q≤1 = expInv-≤-1 t 0≤t

  -- The reciprocal is at most one, so one minus it is nonnegative.
  --
  -- 倒数不超过壹，故一减它非负。
  0≤1-Q : 0ℝ ≤ℝ (1ℝ -ℝ Q)
  0≤1-Q = band-sub-nonNeg Q 1ℝ Q≤1

  -- One minus the reciprocal is the difference times the reciprocal.
  --
  -- 一减倒数等于差乘以倒数。
  1-Q≈sQ : (1ℝ -ℝ Q) ≈ℝ (s *ℝ Q)
  1-Q≈sQ =
    beginℝ
      1ℝ -ℝ Q
        ≈ℝ⟨ one-shift Q ⟩
      negℝ (Q -ℝ 1ℝ)
        ≈ℝ⟨ ≈-neg (expInv-sub-one t 0≤t) ⟩
      negℝ (negℝ (s *ℝ Q))
        ≈ℝ⟨ negℝ-negℝ (s *ℝ Q) ⟩
      s *ℝ Q
    ∎ℝ

  -- The difference times the reciprocal is at most the difference.
  --
  -- 差乘以倒数不超过差本身。
  sQ≤s : (s *ℝ Q) ≤ℝ s
  sQ≤s =
    ≤ℝ-resp-≈ (*ℝ-comm Q s) (*ℝ-identityˡ s)
      (*ℝ-≤-mono Q 1ℝ s Q≤1 0≤s)

  -- The difference is the residual plus the increment.
  --
  -- 差等于残差加增量。
  s≈rt : s ≈ℝ (r +ℝ t)
  s≈rt = ≈ℝ-sym (sub-add-cancelℝ s t)

  -- An upper bound for the residual bounds the difference by twice the
  -- increment: the tolerance is below one, so its multiple is cheaper.
  --
  -- 残差的上界把差压到增量的两倍：容差小于壹，它的倍数更便宜。
  s≤tt : (r ≤ℝ E *ℝ t) → s ≤ℝ (t +ℝ t)
  s≤tt r≤Et =
    beginℝ≤
      s
        ≈ℝ⟨ s≈rt ⟩≤
      r +ℝ t
        ≤ℝ⟨ ≤ℝ-+-mono r≤Et ⟩
      E *ℝ t +ℝ t
        ≈ℝ⟨ +ℝ-comm (E *ℝ t) t ⟩≤
      t +ℝ E *ℝ t
        ≤ℝ⟨ ≤ℝ-+-monoˡ Et≤t ⟩
      t +ℝ t
    ≤ℝ∎
    where
      Et≤t : E *ℝ t ≤ℝ t
      Et≤t =
        ≤ℝ-resp-≈ ≈ℝ-refl (*ℝ-identityˡ t)
          (*ℝ-≤-mono E 1ℝ t (E3≤1 k) 0≤t)

  1-Q≤tt : (r ≤ℝ E *ℝ t) → (1ℝ -ℝ Q) ≤ℝ (t +ℝ t)
  1-Q≤tt r≤Et =
    ≤ℝ-trans (≤ℝ-resp-≈ (≈ℝ-sym 1-Q≈sQ) ≈ℝ-refl sQ≤s) (s≤tt r≤Et)

  -- The increment times one minus the reciprocal is second order.
  --
  -- 增量乘“一减倒数”是二阶量。
  t1Q≤ttt : (r ≤ℝ E *ℝ t) →
    (t *ℝ (1ℝ -ℝ Q)) ≤ℝ (t *ℝ (t +ℝ t))
  t1Q≤ttt r≤Et =
    ≤ℝ-resp-≈ (*ℝ-comm (1ℝ -ℝ Q) t) (*ℝ-comm (t +ℝ t) t)
      (*ℝ-≤-mono (1ℝ -ℝ Q) (t +ℝ t) t (1-Q≤tt r≤Et) 0≤t)

  tt≤Et : t *ℝ t ≤ℝ E *ℝ t
  tt≤Et = *ℝ-≤-mono t E t (<⇒≤ℝ t<E) 0≤t

  tt≤EtEt : (t *ℝ (t +ℝ t)) ≤ℝ (E *ℝ t +ℝ E *ℝ t)
  tt≤EtEt =
    beginℝ≤
      t *ℝ (t +ℝ t)
        ≈ℝ⟨ *ℝ-distribˡ-+ t t t ⟩≤
      t *ℝ t +ℝ t *ℝ t
        ≤ℝ⟨ ≤ℝ-+-mono {x = t *ℝ t} {y = E *ℝ t} {z = t *ℝ t} tt≤Et ⟩
      E *ℝ t +ℝ t *ℝ t
        ≤ℝ⟨ ≤ℝ-+-monoˡ {x = t *ℝ t} {y = E *ℝ t} {z = E *ℝ t} tt≤Et ⟩
      E *ℝ t +ℝ E *ℝ t
    ≤ℝ∎

  -- The residual times the reciprocal stays below the tolerance.
  --
  -- 残差乘以倒数不超过容差。
  rQ≤Et : (r ≤ℝ E *ℝ t) → (r *ℝ Q) ≤ℝ (E *ℝ t)
  rQ≤Et r≤Et =
    ≤ℝ-trans
      (*ℝ-≤-mono r (E *ℝ t) Q r≤Et 0≤Q)
      (≤ℝ-resp-≈ (*ℝ-comm Q (E *ℝ t)) (*ℝ-identityˡ (E *ℝ t))
        (*ℝ-≤-mono Q 1ℝ (E *ℝ t) Q≤1 Et-nonNeg))

  EtQ≤Et : (E *ℝ t *ℝ Q) ≤ℝ (E *ℝ t)
  EtQ≤Et =
    ≤ℝ-resp-≈ (*ℝ-comm Q (E *ℝ t)) (*ℝ-identityˡ (E *ℝ t))
      (*ℝ-≤-mono Q 1ℝ (E *ℝ t) Q≤1 Et-nonNeg)

  -- A lower bound for the residual keeps its product with the reciprocal
  -- above the negated tolerance.
  --
  -- 残差的下界把残差与倒数之积压在容差的取负之上。
  negEt≤rQ : (negℝ (E *ℝ t) ≤ℝ r) → negℝ (E *ℝ t) ≤ℝ (r *ℝ Q)
  negEt≤rQ r≥ =
    ≤ℝ-trans
      (negℝ-antitone (E *ℝ t *ℝ Q) (E *ℝ t) EtQ≤Et)
      (≤ℝ-resp-≈ (≈ℝ-sym (negℝ-*ℝ (E *ℝ t) Q)) ≈ℝ-refl
        (*ℝ-≤-mono (negℝ (E *ℝ t)) r Q r≥ 0≤Q))

  negrQ≤Et : (negℝ (E *ℝ t) ≤ℝ r) → negℝ (r *ℝ Q) ≤ℝ (E *ℝ t)
  negrQ≤Et r≥ =
    ≤ℝ-resp-≈ ≈ℝ-refl (negℝ-negℝ (E *ℝ t))
      (negℝ-antitone (negℝ (E *ℝ t)) (r *ℝ Q) (negEt≤rQ r≥))

  -- The split residual is bounded by three tolerances.
  --
  -- 分解后的残差被三份容差界住。
  Rb≤3Et : (r ≤ℝ E *ℝ t) → (negℝ (E *ℝ t) ≤ℝ r) →
    ((t *ℝ (1ℝ -ℝ Q)) +ℝ negℝ (r *ℝ Q))
      ≤ℝ ((E *ℝ t +ℝ E *ℝ t) +ℝ E *ℝ t)
  Rb≤3Et r≤Et r≥ =
    beginℝ≤
      (t *ℝ (1ℝ -ℝ Q)) +ℝ negℝ (r *ℝ Q)
        ≤ℝ⟨ ≤ℝ-+-mono (t1Q≤ttt r≤Et) ⟩
      (t *ℝ (t +ℝ t)) +ℝ negℝ (r *ℝ Q)
        ≤ℝ⟨ ≤ℝ-+-monoˡ (negrQ≤Et r≥) ⟩
      (t *ℝ (t +ℝ t)) +ℝ E *ℝ t
        ≤ℝ⟨ ≤ℝ-+-mono tt≤EtEt ⟩
      (E *ℝ t +ℝ E *ℝ t) +ℝ E *ℝ t
    ≤ℝ∎

  three-Et≤E0t : ((E *ℝ t +ℝ E *ℝ t) +ℝ E *ℝ t) ≤ℝ (E0 k *ℝ t)
  three-Et≤E0t =
    beginℝ≤
      (E *ℝ t +ℝ E *ℝ t) +ℝ E *ℝ t
        ≈ℝ⟨ ≈ℝ-sym three-dist ⟩≤
      ((E +ℝ E) +ℝ E) *ℝ t
        ≤ℝ⟨ *ℝ-≤-mono ((E +ℝ E) +ℝ E) (E0 k) t (three-E3≤E0 k) 0≤t ⟩
      E0 k *ℝ t
    ≤ℝ∎
    where
      three-dist : ((E +ℝ E) +ℝ E) *ℝ t ≈ℝ
        (E *ℝ t +ℝ E *ℝ t) +ℝ E *ℝ t
      three-dist =
        ≈ℝ-trans (*ℝ-distribʳ-+ t (E +ℝ E) E)
          (+ℝ-cong (*ℝ-distribʳ-+ t E E) ≈ℝ-refl)

  Et≤E0t : (E *ℝ t) ≤ℝ (E0 k *ℝ t)
  Et≤E0t = *ℝ-≤-mono E (E0 k) t (E3≤E0 k) 0≤t

  -- The residual in the shape of the split is bounded from above.
  --
  -- 分解形状的残差有上界。
  residual-upper : (r ≤ℝ E *ℝ t) → (negℝ (E *ℝ t) ≤ℝ r) →
    ((Q -ℝ 1ℝ) +ℝ t) ≤ℝ (E0 k *ℝ t)
  residual-upper r≤Et r≥ =
    beginℝ≤
      (Q -ℝ 1ℝ) +ℝ t
        ≈ℝ⟨ expInv-residual-split t 0≤t ⟩≤
      (t *ℝ (1ℝ -ℝ Q)) +ℝ negℝ (r *ℝ Q)
        ≤ℝ⟨ Rb≤3Et r≤Et r≥ ⟩
      (E *ℝ t +ℝ E *ℝ t) +ℝ E *ℝ t
        ≤ℝ⟨ three-Et≤E0t ⟩
      E0 k *ℝ t
    ≤ℝ∎

  -- The residual in the shape of the split is bounded from below.
  --
  -- 分解形状的残差有下界。
  residual-lower : (r ≤ℝ E *ℝ t) → (negℝ (E *ℝ t) ≤ℝ r) →
    negℝ (E0 k *ℝ t) ≤ℝ ((Q -ℝ 1ℝ) +ℝ t)
  residual-lower r≤Et r≥ =
    beginℝ≤
      negℝ (E0 k *ℝ t)
        ≤ℝ⟨ negℝ-antitone (E *ℝ t) (E0 k *ℝ t) Et≤E0t ⟩
      negℝ (E *ℝ t)
        ≤ℝ⟨ negℝ-antitone (r *ℝ Q) (E *ℝ t) (rQ≤Et r≤Et) ⟩
      negℝ (r *ℝ Q)
        ≈ℝ⟨ ≈ℝ-sym (+ℝ-identityˡ (negℝ (r *ℝ Q))) ⟩≤
      0ℝ +ℝ negℝ (r *ℝ Q)
        ≤ℝ⟨ ≤ℝ-+-mono {x = 0ℝ} {y = t *ℝ (1ℝ -ℝ Q)} {z = negℝ (r *ℝ Q)}
              (*ℝ-nonNeg t (1ℝ -ℝ Q) 0≤t 0≤1-Q) ⟩
      t *ℝ (1ℝ -ℝ Q) +ℝ negℝ (r *ℝ Q)
        ≈ℝ⟨ ≈ℝ-sym (expInv-residual-split t 0≤t) ⟩≤
      (Q -ℝ 1ℝ) +ℝ t
    ≤ℝ∎

------------------------------------------------------------------------
-- The left derivative at the origin
--
-- 原点处的左导数

-- Below the origin the exponential is the reciprocal of the exponential of
-- the negated increment, so the left derivative is read off the right
-- derivative one halving rung deeper: the radius is the third-level
-- precision at the third level, so that the tolerance of the reciprocal
-- The residual at the deeper rung, bounded from above; the left derivative
-- is read off the right derivative one level down, and the reciprocal budget
-- covers the squared increment.
--
-- 更深一层折半处残差的上界；左导数由深一级的右导数读出，倒数预算覆盖增量的平方。
exp-left-res-upper : (k : ℕ) (t : RealI) (0≤t : 0ℝ ≤ℝ t) (0<t : 0ℝ <ℝ t)
  (t<d : t <ℝ embedℚ (ε (k3 (k3 k)))) →
  ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t) ≤ℝ (E3 k *ℝ t)
exp-left-res-upper k t 0≤t 0<t t<d =
  ≤ℝ-resp-≈ (≈ℝ-sym r≈) ≈ℝ-refl (proj₁ bounds)
  where
    0≤0t : 0ℝ ≤ℝ 0ℝ +ℝ t
    0≤0t = 0≤add 0ℝ t (≤ℝ-refl {0ℝ}) (<⇒≤ℝ 0<t)

    bounds :
      (((expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
          -ℝ (1ℝ *ℝ t)) ≤ℝ (E3 k *ℝ t))
      × ((0ℝ -ℝ (E3 k *ℝ t))
          ≤ℝ ((expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
            -ℝ (1ℝ *ℝ t)))
    bounds = proj₂ (proj₂ (exp-deriv (k3 k))) t 0<t t<d 0≤0t

    r≈ : ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t)
      ≈ℝ ((expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
        -ℝ (1ℝ *ℝ t))
    r≈ =
      sub-cong (expℝ t 0≤t -ℝ 1ℝ)
        (expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
        t (1ℝ *ℝ t)
        (sub-cong (expℝ t 0≤t) (expℝ (0ℝ +ℝ t) 0≤0t)
          1ℝ (expℝ 0ℝ (≤ℝ-refl {0ℝ}))
          (expℝ-cong t (0ℝ +ℝ t) 0≤t 0≤0t (≈ℝ-sym (+ℝ-identityˡ t)))
          (≈ℝ-sym expℝ-zero))
        (≈ℝ-sym (*ℝ-identityˡ t))

-- The residual at the deeper rung, bounded from below.
--
-- 更深一层折半处残差的下界。
exp-left-res-lower : (k : ℕ) (t : RealI) (0≤t : 0ℝ ≤ℝ t) (0<t : 0ℝ <ℝ t)
  (t<d : t <ℝ embedℚ (ε (k3 (k3 k)))) →
  negℝ (E3 k *ℝ t) ≤ℝ ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t)
exp-left-res-lower k t 0≤t 0<t t<d =
  ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym r≈)
    (≤ℝ-resp-≈ (+ℝ-identityˡ (negℝ (E3 k *ℝ t))) ≈ℝ-refl (proj₂ bounds))
  where
    0≤0t : 0ℝ ≤ℝ 0ℝ +ℝ t
    0≤0t = 0≤add 0ℝ t (≤ℝ-refl {0ℝ}) (<⇒≤ℝ 0<t)

    bounds :
      (((expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
          -ℝ (1ℝ *ℝ t)) ≤ℝ (E3 k *ℝ t))
      × ((0ℝ -ℝ (E3 k *ℝ t))
          ≤ℝ ((expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
            -ℝ (1ℝ *ℝ t)))
    bounds = proj₂ (proj₂ (exp-deriv (k3 k))) t 0<t t<d 0≤0t

    r≈ : ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t)
      ≈ℝ ((expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
        -ℝ (1ℝ *ℝ t))
    r≈ =
      sub-cong (expℝ t 0≤t -ℝ 1ℝ)
        (expℝ (0ℝ +ℝ t) 0≤0t -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ}))
        t (1ℝ *ℝ t)
        (sub-cong (expℝ t 0≤t) (expℝ (0ℝ +ℝ t) 0≤0t)
          1ℝ (expℝ 0ℝ (≤ℝ-refl {0ℝ}))
          (expℝ-cong t (0ℝ +ℝ t) 0≤t 0≤0t (≈ℝ-sym (+ℝ-identityˡ t)))
          (≈ℝ-sym expℝ-zero))
        (≈ℝ-sym (*ℝ-identityˡ t))

-- The residual bounds in the shape of the split give the upper side of the
-- left derivative.
--
-- 分解形状的残差界给出左导数的上侧。
residual-at-upper : (k : ℕ) (t : RealI) (0≤t : 0ℝ ≤ℝ t) (0<t : 0ℝ <ℝ t)
  (t<E : t <ℝ E3 k) →
  ( ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t) ≤ℝ (E3 k *ℝ t) ) →
  ( negℝ (E3 k *ℝ t) ≤ℝ ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t) ) →
  ((expInv t 0≤t -ℝ 1ℝ) +ℝ t) ≤ℝ (E0 k *ℝ t)
residual-at-upper k t 0≤t 0<t t<E up lo = residual-upper up lo
  where
    open Budget k t 0≤t 0<t t<E

-- The residual bounds in the shape of the split give the lower side of the
-- left derivative.
--
-- 分解形状的残差界给出左导数的下侧。
residual-at-lower : (k : ℕ) (t : RealI) (0≤t : 0ℝ ≤ℝ t) (0<t : 0ℝ <ℝ t)
  (t<E : t <ℝ E3 k) →
  ( ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t) ≤ℝ (E3 k *ℝ t) ) →
  ( negℝ (E3 k *ℝ t) ≤ℝ ((expℝ t 0≤t -ℝ 1ℝ) -ℝ t) ) →
  negℝ (E0 k *ℝ t) ≤ℝ ((expInv t 0≤t -ℝ 1ℝ) +ℝ t)
residual-at-lower k t 0≤t 0<t t<E up lo = residual-lower up lo
  where
    open Budget k t 0≤t 0<t t<E
