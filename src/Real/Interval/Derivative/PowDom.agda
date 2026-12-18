------------------------------------------------------------------------
-- Derivative of a power on the closed half-line
--
-- 闭半轴上的幂函数导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.PowDom where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _<_; _≤_)
open import Data.Rational.Properties using (≤-trans; <-≤-trans; <⇒≤; ≤-refl)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (le-add-right)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; +ℝ-identityˡ; +ℝ-identityʳ; +ℝ-inverseʳ)
open import Real.Interval.Derivative.Band using (swap-mid)
open import Real.Interval.Derivative.Bounds using
  (≈⇒≤-l; rat-above; rat-min; scale-cap)
open import Real.Interval.Derivative.Mul using (pos-above)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Laws using (deriv-cong)
open import Real.Interval.Derivative.Pow using
  (pslope; pslope-zero; pslope-step; deriv-pow-one; nℝ; nℝ-nonNeg)
open import Real.Interval.Derivative.Precision using
  (k1; k2; k3; E3; E0; E1; E1≤E0; E2; p2; p4; halve-two)
open import Real.Interval.Derivative.Product using (mul3-shift; res-recover)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Embed using (embedℚ-+)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-distribˡ-+; *ℝ-distribʳ-+; *ℝ-identityʳ; *ℝ-zeroʳ)
open import Real.Interval.Mul.Order using
  (+ℝ-cong; ≈-neg; *ℝ-nonNeg; *ℝ-≤-mono; negℝ-*ℝ)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-refl; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-self-add; <-≤ℝ-trans
  ; ≤ℝ-neg; ≤ℝ-<trans)
open import Real.Interval.Pow using (_^ℝ_; ^ℝ-nonNeg; ^ℝ-one; ^ℝ-of-zero)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using (beginℝ≤_; _≤ℝ⟨_⟩_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤; embedℚ-reflect)

------------------------------------------------------------------------
-- Shuffles of the product residual
--
-- 乘积残差的重排

-- Two copies of a common prefix cancel against a common suffix.
--
-- 两个相同前缀的副本对一个相同后缀相消。
cancel-left : (a b d : RealI) → (a +ℝ b) -ℝ (a +ℝ d) ≈ℝ b -ℝ d
cancel-left a b d =
  beginℝ
    (a +ℝ b) -ℝ (a +ℝ d)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-+-distrib a d) ⟩
    (a +ℝ b) +ℝ (negℝ a +ℝ negℝ d)
      ≈ℝ⟨ swap-mid a b (negℝ a) (negℝ d) ⟩
    (a +ℝ negℝ a) +ℝ (b +ℝ negℝ d)
      ≈ℝ⟨ +ℝ-cong (+ℝ-inverseʳ a) ≈ℝ-refl ⟩
    (0ℝ +ℝ (b +ℝ negℝ d))
      ≈ℝ⟨ +ℝ-identityˡ (b +ℝ negℝ d) ⟩
    b -ℝ d
  ∎ℝ

-- A leading copy at the front of a triple sum cancels its own copy of the
-- subtrahend.
--
-- 三项和开头的副本对自身那份被减量相消。
cancel-front : (P Q S : RealI) → ((P +ℝ Q) +ℝ S) -ℝ P ≈ℝ Q +ℝ S
cancel-front P Q S =
  beginℝ
    ((P +ℝ Q) +ℝ S) -ℝ P
      ≈ℝ⟨ +ℝ-assoc (P +ℝ Q) S (negℝ P) ⟩
    (P +ℝ Q) +ℝ (S +ℝ negℝ P)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-comm S (negℝ P)) ⟩
    (P +ℝ Q) +ℝ (negℝ P +ℝ S)
      ≈ℝ⟨ +ℝ-assoc P Q (negℝ P +ℝ S) ⟩
    P +ℝ (Q +ℝ (negℝ P +ℝ S))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (+ℝ-assoc Q (negℝ P) S)) ⟩
    P +ℝ ((Q +ℝ negℝ P) +ℝ S)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-cong (+ℝ-comm Q (negℝ P)) ≈ℝ-refl) ⟩
    P +ℝ ((negℝ P +ℝ Q) +ℝ S)
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc P (negℝ P +ℝ Q) S) ⟩
    (P +ℝ (negℝ P +ℝ Q)) +ℝ S
      ≈ℝ⟨ +ℝ-cong (≈ℝ-sym (+ℝ-assoc P (negℝ P) Q)) ≈ℝ-refl ⟩
    ((P +ℝ negℝ P) +ℝ Q) +ℝ S
      ≈ℝ⟨ +ℝ-cong (+ℝ-cong (+ℝ-inverseʳ P) ≈ℝ-refl) ≈ℝ-refl ⟩
    ((0ℝ +ℝ Q) +ℝ S)
      ≈ℝ⟨ +ℝ-cong (+ℝ-identityˡ Q) ≈ℝ-refl ⟩
    Q +ℝ S
  ∎ℝ

-- The two halves of the shifted pair after the distribution, the increment carried
-- past the base in the first and grouped with it in the second.
--
-- 平移对分配之后的两半：第一半把增量挪到基点之后，第二半把它与基点归并。
head-part : (p ρ x h : RealI) →
  (p *ℝ h +ℝ ρ) *ℝ x ≈ℝ (p *ℝ x) *ℝ h +ℝ ρ *ℝ x
head-part p ρ x h =
  beginℝ
    (p *ℝ h +ℝ ρ) *ℝ x
      ≈ℝ⟨ *ℝ-distribʳ-+ x (p *ℝ h) ρ ⟩
    (p *ℝ h) *ℝ x +ℝ ρ *ℝ x
      ≈ℝ⟨ +ℝ-cong (mul3-shift p h x) ≈ℝ-refl ⟩
    (p *ℝ x) *ℝ h +ℝ ρ *ℝ x
  ∎ℝ

-- The shifted product rearranges into the quadratic part plus the linear remainder.
--
-- 平移后的乘积重排为二次部分加线性余项。
tail-part : (p ρ h : RealI) →
  (p *ℝ h +ℝ ρ) *ℝ h ≈ℝ p *ℝ (h *ℝ h) +ℝ ρ *ℝ h
tail-part p ρ h =
  beginℝ
    (p *ℝ h +ℝ ρ) *ℝ h
      ≈ℝ⟨ *ℝ-distribʳ-+ h (p *ℝ h) ρ ⟩
    (p *ℝ h) *ℝ h +ℝ ρ *ℝ h
      ≈ℝ⟨ +ℝ-cong (*ℝ-assoc p h h) ≈ℝ-refl ⟩
    p *ℝ (h *ℝ h) +ℝ ρ *ℝ h
  ∎ℝ

-- Multiplying a shifted value out moves the first factor to the base pair.
--
-- 把平移后的取值乘开，第一个因子落到基点那一对上。
split-mul : (X p ρ x h : RealI) →
  (X +ℝ (p *ℝ h +ℝ ρ)) *ℝ (x +ℝ h)
    ≈ℝ (X *ℝ x +ℝ X *ℝ h)
       +ℝ (((p *ℝ x) *ℝ h +ℝ ρ *ℝ x) +ℝ (p *ℝ (h *ℝ h) +ℝ ρ *ℝ h))
split-mul X p ρ x h =
  beginℝ
    (X +ℝ (p *ℝ h +ℝ ρ)) *ℝ (x +ℝ h)
      ≈ℝ⟨ *ℝ-distribˡ-+ (X +ℝ (p *ℝ h +ℝ ρ)) x h ⟩
    (X +ℝ (p *ℝ h +ℝ ρ)) *ℝ x +ℝ (X +ℝ (p *ℝ h +ℝ ρ)) *ℝ h
      ≈ℝ⟨ +ℝ-cong (*ℝ-distribʳ-+ x X (p *ℝ h +ℝ ρ))
                   (*ℝ-distribʳ-+ h X (p *ℝ h +ℝ ρ)) ⟩
    (X *ℝ x +ℝ (p *ℝ h +ℝ ρ) *ℝ x) +ℝ (X *ℝ h +ℝ (p *ℝ h +ℝ ρ) *ℝ h)
      ≈ℝ⟨ swap-mid (X *ℝ x) ((p *ℝ h +ℝ ρ) *ℝ x)
                   (X *ℝ h) ((p *ℝ h +ℝ ρ) *ℝ h) ⟩
    (X *ℝ x +ℝ X *ℝ h) +ℝ ((p *ℝ h +ℝ ρ) *ℝ x +ℝ (p *ℝ h +ℝ ρ) *ℝ h)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-cong (head-part p ρ x h) (tail-part p ρ h)) ⟩
    (X *ℝ x +ℝ X *ℝ h)
      +ℝ (((p *ℝ x) *ℝ h +ℝ ρ *ℝ x) +ℝ (p *ℝ (h *ℝ h) +ℝ ρ *ℝ h))
  ∎ℝ

-- The predicted term multiplies out with the unit in front.
--
-- 预测项乘开时，单位因子在其前面。
slope-mul : (X x p h : RealI) →
  ((X *ℝ 1ℝ) +ℝ (x *ℝ p)) *ℝ h ≈ℝ (X *ℝ h) +ℝ (x *ℝ p) *ℝ h
slope-mul X x p h =
  beginℝ
    ((X *ℝ 1ℝ) +ℝ (x *ℝ p)) *ℝ h
      ≈ℝ⟨ *ℝ-distribʳ-+ h (X *ℝ 1ℝ) (x *ℝ p) ⟩
    (X *ℝ 1ℝ) *ℝ h +ℝ (x *ℝ p) *ℝ h
      ≈ℝ⟨ +ℝ-cong (*ℝ-cong (*ℝ-identityʳ X) ≈ℝ-refl) ≈ℝ-refl ⟩
    (X *ℝ h) +ℝ (x *ℝ p) *ℝ h
  ∎ℝ

-- The regrouped residual puts the moved point back with the increment it came from.
--
-- 重排后的残差把移动点放回它所来自的那个增量上。
res-regroup : (ρ p x h : RealI) →
  ρ *ℝ (x +ℝ h) +ℝ (p *ℝ (h *ℝ h))
    ≈ℝ ρ *ℝ x +ℝ (p *ℝ (h *ℝ h) +ℝ ρ *ℝ h)
res-regroup ρ p x h =
  beginℝ
    ρ *ℝ (x +ℝ h) +ℝ (p *ℝ (h *ℝ h))
      ≈ℝ⟨ +ℝ-cong (*ℝ-distribˡ-+ ρ x h) ≈ℝ-refl ⟩
    (ρ *ℝ x +ℝ ρ *ℝ h) +ℝ (p *ℝ (h *ℝ h))
      ≈ℝ⟨ +ℝ-assoc (ρ *ℝ x) (ρ *ℝ h) (p *ℝ (h *ℝ h)) ⟩
    ρ *ℝ x +ℝ (ρ *ℝ h +ℝ p *ℝ (h *ℝ h))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-comm (ρ *ℝ h) (p *ℝ (h *ℝ h))) ⟩
    ρ *ℝ x +ℝ (p *ℝ (h *ℝ h) +ℝ ρ *ℝ h)
  ∎ℝ

-- The residual of a product with a linear second factor is the residual of
-- the first factor times the moved point plus the slope applied twice to
-- the increment.
--
-- 第二因子为线性时，乘积残差等于第一因子的残差乘以移动点，加上斜率对增量
-- 的两次作用。
pow-step-res : (A X x p ρ h : RealI) → A ≈ℝ X +ℝ (p *ℝ h +ℝ ρ) →
  ((A *ℝ (x +ℝ h) -ℝ X *ℝ x) -ℝ (((X *ℝ 1ℝ) +ℝ (x *ℝ p)) *ℝ h))
    ≈ℝ (ρ *ℝ (x +ℝ h) +ℝ (p *ℝ (h *ℝ h)))
pow-step-res A X x p ρ h A≈ =
  beginℝ
    ((A *ℝ (x +ℝ h) -ℝ X *ℝ x) -ℝ (((X *ℝ 1ℝ) +ℝ (x *ℝ p)) *ℝ h))
      ≈ℝ⟨ +ℝ-cong (+ℝ-cong (*ℝ-cong A≈ ≈ℝ-refl) ≈ℝ-refl) ≈ℝ-refl ⟩
    (((X +ℝ (p *ℝ h +ℝ ρ)) *ℝ (x +ℝ h) -ℝ X *ℝ x)
      -ℝ (((X *ℝ 1ℝ) +ℝ (x *ℝ p)) *ℝ h))
      ≈ℝ⟨ +ℝ-cong (+ℝ-cong (split-mul X p ρ x h) ≈ℝ-refl)
                   (≈-neg (slope-mul X x p h)) ⟩
    ((((X *ℝ x +ℝ X *ℝ h)
        +ℝ (((p *ℝ x) *ℝ h +ℝ ρ *ℝ x) +ℝ (p *ℝ (h *ℝ h) +ℝ ρ *ℝ h)))
       -ℝ X *ℝ x)
      -ℝ ((X *ℝ h) +ℝ (x *ℝ p) *ℝ h))
      ≈ℝ⟨ +ℝ-cong (cancel-front (X *ℝ x) (X *ℝ h)
                     (((p *ℝ x) *ℝ h +ℝ ρ *ℝ x)
                       +ℝ (p *ℝ (h *ℝ h) +ℝ ρ *ℝ h)))
                   ≈ℝ-refl ⟩
    ((X *ℝ h +ℝ (((p *ℝ x) *ℝ h +ℝ ρ *ℝ x)
                   +ℝ (p *ℝ (h *ℝ h) +ℝ ρ *ℝ h)))
      -ℝ ((X *ℝ h) +ℝ (x *ℝ p) *ℝ h))
      ≈ℝ⟨ cancel-left (X *ℝ h)
            (((p *ℝ x) *ℝ h +ℝ ρ *ℝ x) +ℝ (p *ℝ (h *ℝ h) +ℝ ρ *ℝ h))
            ((x *ℝ p) *ℝ h) ⟩
    ((((p *ℝ x) *ℝ h +ℝ ρ *ℝ x) +ℝ (p *ℝ (h *ℝ h) +ℝ ρ *ℝ h))
      -ℝ ((x *ℝ p) *ℝ h))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈-neg (*ℝ-cong (*ℝ-comm x p) ≈ℝ-refl)) ⟩
    ((((p *ℝ x) *ℝ h +ℝ ρ *ℝ x) +ℝ (p *ℝ (h *ℝ h) +ℝ ρ *ℝ h))
      -ℝ ((p *ℝ x) *ℝ h))
      ≈ℝ⟨ cancel-front ((p *ℝ x) *ℝ h) (ρ *ℝ x) (p *ℝ (h *ℝ h) +ℝ ρ *ℝ h) ⟩
    (ρ *ℝ x +ℝ (p *ℝ (h *ℝ h) +ℝ ρ *ℝ h))
      ≈ℝ⟨ ≈ℝ-sym (res-regroup ρ p x h) ⟩
    (ρ *ℝ (x +ℝ h) +ℝ (p *ℝ (h *ℝ h)))
  ∎ℝ

------------------------------------------------------------------------
-- Adding two bounds
--
-- 两个界的相加

-- Two inequalities are added summand by summand.
--
-- 两条不等式逐项相加。
add2 : (a b a' b' : RealI) → a ≤ℝ a' → b ≤ℝ b' → a +ℝ b ≤ℝ a' +ℝ b'
add2 a b a' b' a≤a' b≤b' =
  ≤ℝ-trans (≤ℝ-+-mono {x = a} {y = a'} {z = b} a≤a')
            (≤ℝ-+-monoˡ {x = b} {y = b'} {z = a'} b≤b')

------------------------------------------------------------------------
-- The halving chain is monotone downwards
--
-- 折半链向下单调

-- The second-level precision is non-negative.
--
-- 第二层精度非负。
E2-nonNeg : (k : ℕ) → 0ℝ ≤ℝ E2 k
E2-nonNeg k = embed-nonNeg (ε (k2 k)) (<⇒≤ (0<ε (k2 k)))

-- The second-level precision sits below the first-level one, one halving
-- step of the chain being what separates the two.
--
-- 第二层精度低于第一层精度，两者之间只隔折半链上的一步。
E2≤E1 : (k : ℕ) → E2 k ≤ℝ E1 k
E2≤E1 k =
  ≤ℝ-resp-≈ ≈ℝ-refl (halve-two (k1 k))
    (≤ℝ-self-add (E2 k) (E2 k) (E2-nonNeg k))

-- Two second-level precisions fit inside the top one.
--
-- 两份第二层精度落在顶层精度之内。
E2≤E0 : (k : ℕ) → E2 k ≤ℝ E0 k
E2≤E0 k = ≤ℝ-trans (E2≤E1 k) (E1≤E0 k)

------------------------------------------------------------------------
-- One product-rule step without a positivity side condition
--
-- 不带正性副条件的一步乘积律

-- The increment radius and the two capped terms of one step. The radius is
-- the smaller of the certificate's own radius and the level that bounds the
-- squared increment; the band is the rational bound of the base plus that
-- level, so the caller supplies no band. Each of the two caps is paid out of
-- one eighth of the top precision.
--
-- 一步的增量半径与两个被封顶的项。半径取证书自身的半径与封住平方增量那一档
-- 中的较小者；界取底数的有理上界与该档之和，故调用方不提供界。两个封顶各从
-- 顶层精度的八分之一支付。
pow-step-kit : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) (k : ℕ)
  (df : DerivAtʳ-dom (λ y p → y ^ℝ suc n) x 0≤x (pslope x n)) →
  Σ ℚ (λ d → (0ℚ < d) ×
  Σ ℕ (λ j → (d ≤ proj₁ (df j)) ×
  Σ ℕ (λ jh → (d ≤ ε jh) ×
  Σ ℚ (λ Cx → (x <ℝ embedℚ Cx) ×
  (pslope x n *ℝ embedℚ (ε jh) ≤ℝ E3 k) ×
  (embedℚ (Cx + ε jh) *ℝ embedℚ (ε j) ≤ℝ E3 k)))))
pow-step-kit x 0≤x n k df =
  let
    p : RealI
    p = pslope x n

    0≤p : 0ℝ ≤ℝ p
    0≤p = *ℝ-nonNeg (nℝ (suc n)) (x ^ℝ n) (nℝ-nonNeg (suc n))
            (^ℝ-nonNeg x 0≤x n)

    pa = pos-above p 0≤p

    Cp : ℚ
    Cp = proj₁ pa

    0<Cp : 0ℚ < Cp
    0<Cp = proj₁ (proj₂ pa)

    p<Cp : p <ℝ embedℚ Cp
    p<Cp = proj₂ (proj₂ pa)

    capP = scale-cap p (k3 k) Cp 0<Cp (<⇒≤ℝ p<Cp)

    jh : ℕ
    jh = proj₁ capP

    capP≤ : p *ℝ embedℚ (ε jh) ≤ℝ E3 k
    capP≤ = proj₂ capP

    ra = rat-above x

    Cx : ℚ
    Cx = proj₁ ra

    x<Cx : x <ℝ embedℚ Cx
    x<Cx = proj₂ ra

    0<Cx : 0ℚ < Cx
    0<Cx = embedℚ-reflect 0ℚ Cx (≤ℝ-<trans 0≤x x<Cx)

    Cb : ℚ
    Cb = Cx + ε jh

    0<Cb : 0ℚ < Cb
    0<Cb = <-≤-trans 0<Cx (le-add-right Cx (ε jh) (<⇒≤ (0<ε jh)))

    capY = scale-cap (embedℚ Cb) (k3 k) Cb 0<Cb (≤ℝ-refl {embedℚ Cb})

    j : ℕ
    j = proj₁ capY

    capY≤ : embedℚ Cb *ℝ embedℚ (ε j) ≤ℝ E3 k
    capY≤ = proj₂ capY

    d1 : ℚ
    d1 = proj₁ (df j)

    0<d1 : 0ℚ < d1
    0<d1 = proj₁ (proj₂ (df j))

    mn = rat-min d1 (ε jh) 0<d1 (0<ε jh)

    d : ℚ
    d = proj₁ mn

    0<d : 0ℚ < d
    0<d = proj₁ (proj₁ (proj₂ mn))

    d≤d1 : d ≤ d1
    d≤d1 = proj₂ (proj₁ (proj₂ mn))

    d≤jh : d ≤ ε jh
    d≤jh = proj₂ (proj₂ mn)
  in
    d , 0<d , j , d≤d1 , jh , d≤jh , Cx , x<Cx , capP≤ , capY≤

-- The upper half of one step: the residual of the product against the
-- predicted increment is bounded by the top precision times the increment.
--
-- 一步的上半：乘积对预测增量的残差被顶层精度乘增量所界。
pow-step-upper : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n k : ℕ)
  (df : DerivAtʳ-dom (λ y p → y ^ℝ suc n) x 0≤x (pslope x n))
  (d : ℚ) (j jh : ℕ) (Cx : ℚ)
  (d≤d1 : d ≤ proj₁ (df j)) (d≤jh : d ≤ ε jh)
  (x<Cx : x <ℝ embedℚ Cx)
  (capP≤ : pslope x n *ℝ embedℚ (ε jh) ≤ℝ E3 k)
  (capY≤ : embedℚ (Cx + ε jh) *ℝ embedℚ (ε j) ≤ℝ E3 k)
  (h : RealI) (0<h : 0ℝ <ℝ h) (h<d : h <ℝ embedℚ d)
  (0≤xh : 0ℝ ≤ℝ x +ℝ h) →
  ((((x +ℝ h) ^ℝ suc n) *ℝ (x +ℝ h)) -ℝ ((x ^ℝ suc n) *ℝ x))
    -ℝ ((((x ^ℝ suc n) *ℝ 1ℝ) +ℝ (x *ℝ pslope x n)) *ℝ h)
  ≤ℝ E0 k *ℝ h
pow-step-upper x 0≤x n k df d j jh Cx d≤d1 d≤jh x<Cx capP≤ capY≤ h 0<h h<d 0≤xh =
  let
    p : RealI
    p = pslope x n

    0≤p : 0ℝ ≤ℝ p
    0≤p = *ℝ-nonNeg (nℝ (suc n)) (x ^ℝ n) (nℝ-nonNeg (suc n))
            (^ℝ-nonNeg x 0≤x n)

    Eb : RealI
    Eb = embedℚ (ε jh)

    E : RealI
    E = embedℚ (ε j)

    CE : RealI
    CE = embedℚ (Cx + ε jh)

    Et : RealI
    Et = E0 k

    0≤E : 0ℝ ≤ℝ E
    0≤E = embed-nonNeg (ε j) (<⇒≤ (0<ε j))

    0≤h : 0ℝ ≤ℝ h
    0≤h = <⇒≤ℝ 0<h

    h<d1 : h <ℝ embedℚ (proj₁ (df j))
    h<d1 = <-≤ℝ-trans h<d (embedℚ-≤ d (proj₁ (df j)) d≤d1)

    h≤Eb : h ≤ℝ Eb
    h≤Eb = <⇒≤ℝ (<-≤ℝ-trans h<d (embedℚ-≤ d (ε jh) d≤jh))

    bh = proj₂ (proj₂ (df j)) h 0<h h<d1 0≤xh

    0≤Eh : 0ℝ ≤ℝ E *ℝ h
    0≤Eh = *ℝ-nonNeg E h 0≤E 0≤h

    x≤Cx : x ≤ℝ embedℚ Cx
    x≤Cx = <⇒≤ℝ x<Cx

    xh≤CE : (x +ℝ h) ≤ℝ CE
    xh≤CE = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (embedℚ-+ Cx (ε jh)))
              (≤ℝ-trans
                (≤ℝ-+-mono {x = x} {y = embedℚ Cx} {z = h} x≤Cx)
                (≤ℝ-+-monoˡ {x = h} {y = Eb} {z = embedℚ Cx} h≤Eb))

    A : RealI
    A = (x +ℝ h) ^ℝ suc n

    X : RealI
    X = x ^ℝ suc n

    ρ : RealI
    ρ = (A -ℝ X) -ℝ (p *ℝ h)

    A≈ : A ≈ℝ X +ℝ (p *ℝ h +ℝ ρ)
    A≈ = res-recover A X (p *ℝ h) ρ ≈ℝ-refl

    id≈ = pow-step-res A X x p ρ h A≈

    up1 : ρ *ℝ (x +ℝ h) ≤ℝ (E *ℝ h) *ℝ (x +ℝ h)
    up1 = *ℝ-≤-mono ρ (E *ℝ h) (x +ℝ h) (proj₁ bh) 0≤xh

    up2 : (E *ℝ h) *ℝ (x +ℝ h) ≤ℝ (E *ℝ h) *ℝ CE
    up2 = ≤ℝ-resp-≈ (*ℝ-comm (x +ℝ h) (E *ℝ h))
                      (*ℝ-comm CE (E *ℝ h))
            (*ℝ-≤-mono (x +ℝ h) CE (E *ℝ h) xh≤CE 0≤Eh)

    up3 : (E *ℝ h) *ℝ CE ≤ℝ E3 k *ℝ h
    up3 = ≤ℝ-resp-≈ (≈ℝ-sym (mul3-shift E h CE)) ≈ℝ-refl
            (*ℝ-≤-mono (E *ℝ CE) (E3 k) h
              (≤ℝ-resp-≈ (*ℝ-comm CE E) ≈ℝ-refl capY≤) 0≤h)

    left≤ : ρ *ℝ (x +ℝ h) ≤ℝ E3 k *ℝ h
    left≤ = beginℝ≤
              ρ *ℝ (x +ℝ h) ≤ℝ⟨ up1 ⟩
              (E *ℝ h) *ℝ (x +ℝ h) ≤ℝ⟨ up2 ⟩
              (E *ℝ h) *ℝ CE ≤ℝ⟨ up3 ⟩
              E3 k *ℝ h ≤ℝ∎

    sq≤ : h *ℝ h ≤ℝ Eb *ℝ h
    sq≤ = *ℝ-≤-mono h Eb h h≤Eb 0≤h

    vp1 : p *ℝ (h *ℝ h) ≤ℝ p *ℝ (Eb *ℝ h)
    vp1 = ≤ℝ-resp-≈ (*ℝ-comm (h *ℝ h) p) (*ℝ-comm (Eb *ℝ h) p)
            (*ℝ-≤-mono (h *ℝ h) (Eb *ℝ h) p sq≤ 0≤p)

    vp2 : p *ℝ (Eb *ℝ h) ≤ℝ E3 k *ℝ h
    vp2 = ≤ℝ-trans
            (≈⇒≤-l (p *ℝ (Eb *ℝ h)) ((p *ℝ Eb) *ℝ h)
              (≈ℝ-sym (*ℝ-assoc p Eb h)))
            (*ℝ-≤-mono (p *ℝ Eb) (E3 k) h capP≤ 0≤h)

    upper₀ : (ρ *ℝ (x +ℝ h) +ℝ p *ℝ (h *ℝ h))
               ≤ℝ (E3 k *ℝ h) +ℝ (E3 k *ℝ h)
    upper₀ = add2 (ρ *ℝ (x +ℝ h)) (p *ℝ (h *ℝ h))
               (E3 k *ℝ h) (E3 k *ℝ h)
               left≤ (≤ℝ-trans vp1 vp2)

    two≤ : (E3 k *ℝ h) +ℝ (E3 k *ℝ h) ≤ℝ Et *ℝ h
    two≤ = beginℝ≤
             (E3 k *ℝ h) +ℝ (E3 k *ℝ h)
               ≤ℝ⟨ ≈⇒≤-l ((E3 k *ℝ h) +ℝ (E3 k *ℝ h)) ((E3 k +ℝ E3 k) *ℝ h)
                      (≈ℝ-sym (*ℝ-distribʳ-+ h (E3 k) (E3 k))) ⟩
             (E3 k +ℝ E3 k) *ℝ h
               ≤ℝ⟨ ≈⇒≤-l ((E3 k +ℝ E3 k) *ℝ h) (E2 k *ℝ h)
                      (*ℝ-cong (p2 k) ≈ℝ-refl) ⟩
             E2 k *ℝ h ≤ℝ⟨ *ℝ-≤-mono (E2 k) Et h (E2≤E0 k) 0≤h ⟩
             Et *ℝ h ≤ℝ∎
  in
    ≤ℝ-resp-≈ (≈ℝ-sym id≈) ≈ℝ-refl (≤ℝ-trans upper₀ two≤)

-- The lower half of one step: the same residual is bounded below by the
-- negated top precision times the increment.
--
-- 一步的下半：同一残差被取负的顶层精度乘增量所下界。
pow-step-lower : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n k : ℕ)
  (df : DerivAtʳ-dom (λ y p → y ^ℝ suc n) x 0≤x (pslope x n))
  (d : ℚ) (j jh : ℕ) (Cx : ℚ)
  (d≤d1 : d ≤ proj₁ (df j)) (d≤jh : d ≤ ε jh)
  (x<Cx : x <ℝ embedℚ Cx)
  (capP≤ : pslope x n *ℝ embedℚ (ε jh) ≤ℝ E3 k)
  (capY≤ : embedℚ (Cx + ε jh) *ℝ embedℚ (ε j) ≤ℝ E3 k)
  (h : RealI) (0<h : 0ℝ <ℝ h) (h<d : h <ℝ embedℚ d)
  (0≤xh : 0ℝ ≤ℝ x +ℝ h) →
  (0ℝ -ℝ (E0 k *ℝ h)) ≤ℝ
  ((((x +ℝ h) ^ℝ suc n) *ℝ (x +ℝ h)) -ℝ ((x ^ℝ suc n) *ℝ x))
    -ℝ ((((x ^ℝ suc n) *ℝ 1ℝ) +ℝ (x *ℝ pslope x n)) *ℝ h)
pow-step-lower x 0≤x n k df d j jh Cx d≤d1 d≤jh x<Cx capP≤ capY≤ h 0<h h<d 0≤xh =
  let
    p : RealI
    p = pslope x n

    0≤p : 0ℝ ≤ℝ p
    0≤p = *ℝ-nonNeg (nℝ (suc n)) (x ^ℝ n) (nℝ-nonNeg (suc n))
            (^ℝ-nonNeg x 0≤x n)

    Eb : RealI
    Eb = embedℚ (ε jh)

    E : RealI
    E = embedℚ (ε j)

    CE : RealI
    CE = embedℚ (Cx + ε jh)

    Et : RealI
    Et = E0 k

    0≤E : 0ℝ ≤ℝ E
    0≤E = embed-nonNeg (ε j) (<⇒≤ (0<ε j))

    0≤h : 0ℝ ≤ℝ h
    0≤h = <⇒≤ℝ 0<h

    h<d1 : h <ℝ embedℚ (proj₁ (df j))
    h<d1 = <-≤ℝ-trans h<d (embedℚ-≤ d (proj₁ (df j)) d≤d1)

    h≤Eb : h ≤ℝ Eb
    h≤Eb = <⇒≤ℝ (<-≤ℝ-trans h<d (embedℚ-≤ d (ε jh) d≤jh))

    bh = proj₂ (proj₂ (df j)) h 0<h h<d1 0≤xh

    0≤Eh : 0ℝ ≤ℝ E *ℝ h
    0≤Eh = *ℝ-nonNeg E h 0≤E 0≤h

    x≤Cx : x ≤ℝ embedℚ Cx
    x≤Cx = <⇒≤ℝ x<Cx

    xh≤CE : (x +ℝ h) ≤ℝ CE
    xh≤CE = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (embedℚ-+ Cx (ε jh)))
              (≤ℝ-trans
                (≤ℝ-+-mono {x = x} {y = embedℚ Cx} {z = h} x≤Cx)
                (≤ℝ-+-monoˡ {x = h} {y = Eb} {z = embedℚ Cx} h≤Eb))

    A : RealI
    A = (x +ℝ h) ^ℝ suc n

    X : RealI
    X = x ^ℝ suc n

    ρ : RealI
    ρ = (A -ℝ X) -ℝ (p *ℝ h)

    A≈ : A ≈ℝ X +ℝ (p *ℝ h +ℝ ρ)
    A≈ = res-recover A X (p *ℝ h) ρ ≈ℝ-refl

    id≈ = pow-step-res A X x p ρ h A≈

    up2 : (E *ℝ h) *ℝ (x +ℝ h) ≤ℝ (E *ℝ h) *ℝ CE
    up2 = ≤ℝ-resp-≈ (*ℝ-comm (x +ℝ h) (E *ℝ h))
                      (*ℝ-comm CE (E *ℝ h))
            (*ℝ-≤-mono (x +ℝ h) CE (E *ℝ h) xh≤CE 0≤Eh)

    up3 : (E *ℝ h) *ℝ CE ≤ℝ E3 k *ℝ h
    up3 = ≤ℝ-resp-≈ (≈ℝ-sym (mul3-shift E h CE)) ≈ℝ-refl
            (*ℝ-≤-mono (E *ℝ CE) (E3 k) h
              (≤ℝ-resp-≈ (*ℝ-comm CE E) ≈ℝ-refl capY≤) 0≤h)

    two≤ : (E3 k *ℝ h) +ℝ (E3 k *ℝ h) ≤ℝ Et *ℝ h
    two≤ = beginℝ≤
             (E3 k *ℝ h) +ℝ (E3 k *ℝ h)
               ≤ℝ⟨ ≈⇒≤-l ((E3 k *ℝ h) +ℝ (E3 k *ℝ h)) ((E3 k +ℝ E3 k) *ℝ h)
                      (≈ℝ-sym (*ℝ-distribʳ-+ h (E3 k) (E3 k))) ⟩
             (E3 k +ℝ E3 k) *ℝ h
               ≤ℝ⟨ ≈⇒≤-l ((E3 k +ℝ E3 k) *ℝ h) (E2 k *ℝ h)
                      (*ℝ-cong (p2 k) ≈ℝ-refl) ⟩
             E2 k *ℝ h ≤ℝ⟨ *ℝ-≤-mono (E2 k) Et h (E2≤E0 k) 0≤h ⟩
             Et *ℝ h ≤ℝ∎

    cap≤ : (E *ℝ h) *ℝ (x +ℝ h) ≤ℝ E3 k *ℝ h
    cap≤ = ≤ℝ-trans up2 up3

    sub-neg : (z : RealI) → (0ℝ -ℝ z) ≈ℝ negℝ z
    sub-neg z = +ℝ-identityˡ (negℝ z)

    lower₀ : (0ℝ -ℝ (E *ℝ h)) *ℝ (x +ℝ h) ≤ℝ ρ *ℝ (x +ℝ h)
    lower₀ = *ℝ-≤-mono (0ℝ -ℝ (E *ℝ h)) ρ (x +ℝ h) (proj₂ bh) 0≤xh

    lower₁ : negℝ ((E *ℝ h) *ℝ (x +ℝ h)) ≤ℝ ρ *ℝ (x +ℝ h)
    lower₁ = ≤ℝ-resp-≈
               (≈ℝ-sym (≈ℝ-trans (negℝ-*ℝ (E *ℝ h) (x +ℝ h))
                 (*ℝ-cong (≈ℝ-sym (sub-neg (E *ℝ h))) ≈ℝ-refl)))
               ≈ℝ-refl lower₀

    lower₂ : negℝ (E3 k *ℝ h) ≤ℝ negℝ ((E *ℝ h) *ℝ (x +ℝ h))
    lower₂ = ≤ℝ-neg cap≤

    0≤E3h : 0ℝ ≤ℝ E3 k *ℝ h
    0≤E3h = *ℝ-nonNeg (E3 k) h
              (embed-nonNeg (ε (k3 k)) (<⇒≤ (0<ε (k3 k)))) 0≤h

    E3≤Et : (E3 k *ℝ h) ≤ℝ Et *ℝ h
    E3≤Et = ≤ℝ-trans (≤ℝ-self-add (E3 k *ℝ h) (E3 k *ℝ h) 0≤E3h) two≤

    lower₃ : negℝ (Et *ℝ h) ≤ℝ negℝ (E3 k *ℝ h)
    lower₃ = ≤ℝ-neg E3≤Et

    0≤phh : 0ℝ ≤ℝ p *ℝ (h *ℝ h)
    0≤phh = *ℝ-nonNeg p (h *ℝ h) 0≤p (*ℝ-nonNeg h h 0≤h 0≤h)

    lower-neg : negℝ (Et *ℝ h) ≤ℝ (ρ *ℝ (x +ℝ h) +ℝ p *ℝ (h *ℝ h))
    lower-neg = beginℝ≤
                  negℝ (Et *ℝ h) ≤ℝ⟨ lower₃ ⟩
                  negℝ (E3 k *ℝ h) ≤ℝ⟨ lower₂ ⟩
                  negℝ ((E *ℝ h) *ℝ (x +ℝ h)) ≤ℝ⟨ lower₁ ⟩
                  ρ *ℝ (x +ℝ h)
                    ≤ℝ⟨ ≤ℝ-self-add (ρ *ℝ (x +ℝ h)) (p *ℝ (h *ℝ h)) 0≤phh ⟩
                  ρ *ℝ (x +ℝ h) +ℝ p *ℝ (h *ℝ h) ≤ℝ∎
  in
    ≤ℝ-resp-≈ (≈ℝ-sym (sub-neg (Et *ℝ h))) (≈ℝ-sym id≈) lower-neg

-- The next power is the current power times the identity. The identity's
-- slope is one and its residual is zero, so the step needs no lower bound on
-- the current slope: at the origin that slope is zero and the step still
-- goes through.
--
-- 下一个幂是当前幂与恒等映射之积。恒等映射的斜率为一、残差为零，故这一步
-- 不需要对当前斜率取下界：原点处该斜率为零，这一步依旧成立。
pow-step : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  DerivAtʳ-dom (λ y p → y ^ℝ suc n) x 0≤x (pslope x n) →
  DerivAtʳ-dom (λ y p → (y ^ℝ suc n) *ℝ y) x 0≤x
    ((x ^ℝ suc n) *ℝ 1ℝ +ℝ (x *ℝ pslope x n))
pow-step x 0≤x n df k =
  let
    d , 0<d , j , d≤d1 , jh , d≤jh , Cx , x<Cx , capP≤ , capY≤ =
      pow-step-kit x 0≤x n k df
  in
    d , 0<d ,
      (λ h 0<h h<d 0≤x+h →
        ( pow-step-upper x 0≤x n k df d j jh Cx d≤d1 d≤jh x<Cx
            capP≤ capY≤ h 0<h h<d 0≤x+h
        , pow-step-lower x 0≤x n k df d j jh Cx d≤d1 d≤jh x<Cx
            capP≤ capY≤ h 0<h h<d 0≤x+h ))

------------------------------------------------------------------------
-- The power rule on the closed half-line
--
-- 闭半轴上的幂律

-- Every positive power has the expected right derivative at every point of
-- the closed half-line, the origin included. The induction adds one factor
-- of the identity per step, so the slope of the origin is reached as the
-- limit of the vanishing slopes rather than through a case split.
--
-- 每个正整数次幂在闭半轴的每一点（含原点）都有预期的右导数。归纳每一步只
-- 乘上一个恒等映射的因子，故原点处的斜率是消失中的斜率取到的那一个，而不经
-- 过任何分情况讨论。
deriv-pow-dom : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) →
  DerivAtʳ-dom (λ y p → y ^ℝ suc n) x 0≤x (pslope x n)
deriv-pow-dom x 0≤x zero =
  deriv-cong (λ y p → y ^ℝ 1) x 0≤x 1ℝ (pslope x 0) (pslope-zero x)
    (deriv-pow-one x 0≤x)
deriv-pow-dom x 0≤x (suc n) =
  deriv-cong (λ y p → y ^ℝ suc (suc n)) x 0≤x
    ((x ^ℝ suc n) *ℝ 1ℝ +ℝ (x *ℝ pslope x n)) (pslope x (suc n))
    (pslope-step x n)
    (pow-step x 0≤x n (deriv-pow-dom x 0≤x n))

------------------------------------------------------------------------
-- The strict and the origin specialisations
--
-- 严格正与原点的特化

-- At a positive base the general rule applies unchanged, the strict
-- positivity only recording that the caller already knows the base is away
-- from the origin.
--
-- 底数为正时一般规律原样适用：严格正性只记录调用方已经知道底数偏离原点。
deriv-pow-pos : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (0<x : 0ℝ <ℝ x) (n : ℕ) →
  DerivAtʳ-dom (λ y p → y ^ℝ suc n) x 0≤x (pslope x n)
deriv-pow-pos x 0≤x 0<x n = deriv-pow-dom x 0≤x n

-- At the origin the slope the general rule returns is the vanished power
-- times the numeral, so the zero slope follows by rewriting the slope alone.
--
-- 原点处一般规律给出的斜率是消失的幂乘上自然数，故只须改写斜率即得零斜率。
pslope-at-zero : (m : ℕ) → pslope 0ℝ (suc m) ≈ℝ 0ℝ
pslope-at-zero m =
  beginℝ
    nℝ (suc (suc m)) *ℝ (0ℝ ^ℝ suc m)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (^ℝ-of-zero 0ℝ ≈ℝ-refl m) ⟩
    nℝ (suc (suc m)) *ℝ 0ℝ
      ≈ℝ⟨ *ℝ-zeroʳ (nℝ (suc (suc m))) ⟩
    0ℝ
  ∎ℝ

-- A power of exponent at least two has vanishing slope at the origin.
--
-- 指数至少为二的幂在原点处的斜率为零。
deriv-pow-zero : (m : ℕ) →
  DerivAtʳ-dom (λ y p → y ^ℝ suc (suc m)) 0ℝ ≤ℝ-refl 0ℝ
deriv-pow-zero m =
  deriv-cong (λ y p → y ^ℝ suc (suc m)) 0ℝ ≤ℝ-refl
    (pslope 0ℝ (suc m)) 0ℝ (pslope-at-zero m)
    (deriv-pow-dom 0ℝ ≤ℝ-refl (suc m))
