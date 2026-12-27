------------------------------------------------------------------------
-- The algebra of one-sided derivatives
--
-- 单侧导数的代数律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.LeftAlgebra where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Rational using (_*_)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_)
open import Data.Rational.Properties using (≤-trans; <⇒≤)

open import Real using (ε; 0<ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-identityˡ; x-ℝx; negℝ-negℝ; negℝ-0ℝ; -ℝ-zeroˡ)
open import Real.Interval.Continuity using (0<embedℚ)
open import Real.Interval.Derivative.BandBounds using
  (InBand; band-pre; band-weaken; nonNeg-add; band-self; prod-bandˡ)
open import Real.Interval.Derivative.Base using
  (k1; k3; E3; E0; rat-above; rat-min; scale-cap; scale-upper; scale-lower
  ; deriv-id-err; DerivAtʳ-dom; DerivAtˡ-dom-at; DerivAt-dom-at; deriv-two-sided)
open import Real.Interval.Derivative.Laws using
  (sum-res; sum-sides; res-neg; const-res; deriv-sum-dom; deriv-const-mul
  ; deriv-neg-dom; deriv-diff-dom)
open import Real.Interval.Derivative.Mul using
  (sub-cong; mul-pad; cap-sq; mul-bt-weaken; mul-cross-cap; mul-cross-capˡ
  ; mul-tight; mul-cap; mul-residual≈; deriv-mul-mono; le-add-ℝˡ)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Elementary.ExpSigned using (0<-negℝ)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-zeroˡ; *ℝ-identityʳ)
open import Real.Interval.Mul.Order using (+ℝ-cong; ≈-neg; *ℝ-nonNeg; pos*pos)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLaws using (<-neg; ≈-<-resp)
open import Real.Interval.OrderLe using
  (≤ℝ-neg; ≤ℝ-<trans; <-≤ℝ-trans; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-refl; ≈⇒≤ℝ
  ; sub-pos-lt; ≤ℝ-self-add)
open import Real.Interval.Pow using (_^ℝ_; ^ℝ-one)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect; embedℚ-≤)

------------------------------------------------------------------------
-- Positivity of the increment size
--
-- 增量大小的正性

-- A negative increment has a non negative negation.
--
-- 负增量的取负非负。
neg-incr-nonNeg : (h : RealI) → h <ℝ 0ℝ → 0ℝ ≤ℝ negℝ h
neg-incr-nonNeg h h<0 = <⇒≤ℝ (0<-negℝ h h<0)

------------------------------------------------------------------------
-- Left bounds at a level
--
-- 层级上的左侧界

-- The left reading of a bound: the increments are negative, the tolerance
-- grows with `-h`, and the radius is stated on the negated increment.
--
-- 界的左侧读法：增量为负，容差随 `-h` 增长，半径陈述在取负的增量上。
BoundsAtˡ : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l : RealI) (n : ℕ) (r : ℚ) → Set
BoundsAtˡ f x 0≤x l n r =
  ∀ (h : RealI) (h<0 : h <ℝ 0ℝ) (h>negd : negℝ h <ℝ embedℚ r)
  (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
    ( ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h))
        ≤ℝ embedℚ (ε n) *ℝ negℝ h )
    × ( (0ℝ -ℝ (embedℚ (ε n) *ℝ negℝ h))
        ≤ℝ ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) )

-- A left reading fixes a positive radius on the size of the increment, so
-- any smaller radius keeps the same bounds.
--
-- 左读法在增量大小上固定一个正半径，故更小的半径保留同样的界。
narrow-boundsˡ : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l : RealI) (n : ℕ) (r : ℚ) →
  (df : DerivAtˡ-dom-at f x 0≤x l) →
  embedℚ r ≤ℝ embedℚ (proj₁ (df n)) →
  BoundsAtˡ f x 0≤x l n r
narrow-boundsˡ f x 0≤x l n r df le h h<0 h>negd 0≤x+h =
  proj₂ (proj₂ (df n)) h h<0 (<-≤ℝ-trans h>negd le) 0≤x+h

------------------------------------------------------------------------
-- The sum law
--
-- 和律

-- A left derivative of a sum is the sum of the two left derivatives
-- The residual splits as on the right; the two halves of a precision are
-- added at the size of the increment, which is here `-h`.
--
-- 和之左导数是两个左导数之和
-- 残差如右侧一样分裂；两份半数精度按增量的大小相加，此处即 `-h`。
deriv-sumˡ :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg : RealI) (rk : ℕ → ℚ) →
  (∀ k → 0ℚ < rk k) →
  (∀ k → BoundsAtˡ f x 0≤x lf (k1 k) (rk k)) →
  (∀ k → BoundsAtˡ g x 0≤x lg (k1 k) (rk k)) →
  DerivAtˡ-dom-at (λ y p → f y p +ℝ g y p) x 0≤x (lf +ℝ lg)
deriv-sumˡ f g x 0≤x lf lg rk 0<rk bf bg k =
  ( rk k , 0<rk k ,
    λ h h<0 h>negd 0≤x+h →
      let
        fa : RealI
        fa = f (x +ℝ h) 0≤x+h

        ga : RealI
        ga = g (x +ℝ h) 0≤x+h

        fb : RealI
        fb = f x 0≤x

        gb : RealI
        gb = g x 0≤x

        sumr : RealI
        sumr = ((fa +ℝ ga) -ℝ (fb +ℝ gb)) -ℝ ((lf +ℝ lg) *ℝ h)

        fr : RealI
        fr = (fa -ℝ fb) -ℝ (lf *ℝ h)

        gr : RealI
        gr = (ga -ℝ gb) -ℝ (lg *ℝ h)
      in
        sum-sides k (negℝ h) fr gr sumr (sum-res fa fb ga gb lf lg h)
          (proj₁ (bf k h h<0 h>negd 0≤x+h))
          (proj₁ (bg k h h<0 h>negd 0≤x+h))
          (proj₂ (bf k h h<0 h>negd 0≤x+h))
          (proj₂ (bg k h h<0 h>negd 0≤x+h)) )

-- Two left derivatives at one point compose into the left derivative of
-- their sum; the shared radius is the smaller of the two.
--
-- 同一点的两个左导数合成其和之左导数；共用半径取二者中较小者。
deriv-sum-domˡ : (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg : RealI) →
  DerivAtˡ-dom-at f x 0≤x lf → DerivAtˡ-dom-at g x 0≤x lg →
  DerivAtˡ-dom-at (λ y p → f y p +ℝ g y p) x 0≤x (lf +ℝ lg)
deriv-sum-domˡ f g x 0≤x lf lg dlf dlg =
  let
    mn : (k : ℕ) → Σ ℚ (λ d → ((0ℚ < d) × (d ≤ proj₁ (dlf (k1 k))))
                            × (d ≤ proj₁ (dlg (k1 k))))
    mn k = rat-min (proj₁ (dlf (k1 k))) (proj₁ (dlg (k1 k)))
             (proj₁ (proj₂ (dlf (k1 k)))) (proj₁ (proj₂ (dlg (k1 k))))

    rk : ℕ → ℚ
    rk k = proj₁ (mn k)

    0<rk : ∀ k → 0ℚ < rk k
    0<rk k = proj₁ (proj₁ (proj₂ (mn k)))

    rk≤f : ∀ k → rk k ≤ proj₁ (dlf (k1 k))
    rk≤f k = proj₂ (proj₁ (proj₂ (mn k)))

    rk≤g : ∀ k → rk k ≤ proj₁ (dlg (k1 k))
    rk≤g k = proj₂ (proj₂ (mn k))

    bf : ∀ k → BoundsAtˡ f x 0≤x lf (k1 k) (rk k)
    bf k = narrow-boundsˡ f x 0≤x lf (k1 k) (rk k) dlf
             (embedℚ-≤ (rk k) (proj₁ (dlf (k1 k))) (rk≤f k))

    bg : ∀ k → BoundsAtˡ g x 0≤x lg (k1 k) (rk k)
    bg k = narrow-boundsˡ g x 0≤x lg (k1 k) (rk k) dlg
             (embedℚ-≤ (rk k) (proj₁ (dlg (k1 k))) (rk≤g k))
  in
    deriv-sumˡ f g x 0≤x lf lg rk 0<rk bf bg

------------------------------------------------------------------------
-- Negation and difference
--
-- 取负与差

-- The residual of a negated function is the negation of its residual, so
-- the two sides swap roles; the tolerance term is the same shape on both
-- readings, only its size argument differs.
--
-- 取负后的残差是原残差的取负，故两侧互换角色；容差项在两种读法上形状相同，
-- 只有它的大小参数不同。
neg-boundsˡ : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l : RealI) (n : ℕ) (r : ℚ) →
  BoundsAtˡ f x 0≤x l n r →
  BoundsAtˡ (λ y p → negℝ (f y p)) x 0≤x (negℝ l) n r
neg-boundsˡ f x 0≤x l n r bf h h<0 h>negd 0≤x+h =
  let
    fa : RealI
    fa = f (x +ℝ h) 0≤x+h

    fb : RealI
    fb = f x 0≤x

    ef : RealI
    ef = embedℚ (ε n) *ℝ negℝ h

    n0 : RealI
    n0 = 0ℝ -ℝ ef

    resf : RealI
    resf = (fa -ℝ fb) -ℝ (l *ℝ h)

    resg : RealI
    resg = ((negℝ fa -ℝ negℝ fb) -ℝ ((negℝ l) *ℝ h))

    same : resg ≈ℝ negℝ resf
    same = res-neg fa fb l h

    negn0 : negℝ n0 ≈ℝ ef
    negn0 =
      beginℝ
        negℝ n0
          ≈ℝ⟨ negℝ-+-distrib 0ℝ (negℝ ef) ⟩
        negℝ 0ℝ +ℝ negℝ (negℝ ef)
          ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-negℝ ef) ⟩
        negℝ 0ℝ +ℝ ef
          ≈ℝ⟨ +ℝ-cong negℝ-0ℝ ≈ℝ-refl ⟩
        0ℝ +ℝ ef
          ≈ℝ⟨ +ℝ-identityˡ ef ⟩
        ef
        ∎ℝ

    upper : resg ≤ℝ ef
    upper =
      beginℝ≤ resg
        ≈ℝ⟨ same ⟩≤
          negℝ resf
        ≤ℝ⟨ ≤ℝ-neg (proj₂ (bf h h<0 h>negd 0≤x+h)) ⟩
          negℝ n0
        ≈ℝ⟨ negn0 ⟩≤
          ef
      ≤ℝ∎

    lower : n0 ≤ℝ resg
    lower =
      beginℝ≤ n0
        ≈ℝ⟨ +ℝ-identityˡ (negℝ ef) ⟩≤
          negℝ ef
        ≤ℝ⟨ ≤ℝ-neg (proj₁ (bf h h<0 h>negd 0≤x+h)) ⟩
          negℝ resf
        ≈ℝ⟨ ≈ℝ-sym same ⟩≤
          resg
      ≤ℝ∎
  in
    (upper , lower)

-- A negated function has the negated left derivative.
--
-- 取负后的函数有取负的左导数。
deriv-negˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l : RealI) (rk : ℕ → ℚ) →
  (∀ k → 0ℚ < rk k) →
  (∀ k → BoundsAtˡ f x 0≤x l k (rk k)) →
  DerivAtˡ-dom-at (λ y p → negℝ (f y p)) x 0≤x (negℝ l)
deriv-negˡ f x 0≤x l rk 0<rk bf k =
  ( rk k , 0<rk k ,
    λ h h<0 h>negd 0≤x+h →
      neg-boundsˡ f x 0≤x l k (rk k) (bf k) h h<0 h>negd 0≤x+h )

-- The bounds are taken at the summand's own radius, so no narrowing is
-- needed on either side.
--
-- 界取在被加项自身的半径上，故两侧都不必收窄。
deriv-neg-domˡ : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l : RealI) →
  DerivAtˡ-dom-at f x 0≤x l →
  DerivAtˡ-dom-at (λ y p → negℝ (f y p)) x 0≤x (negℝ l)
deriv-neg-domˡ f x 0≤x l dl =
  let
    rk : ℕ → ℚ
    rk k = proj₁ (dl k)

    0<rk : ∀ k → 0ℚ < rk k
    0<rk k = proj₁ (proj₂ (dl k))

    bf : ∀ k → BoundsAtˡ f x 0≤x l k (rk k)
    bf k = narrow-boundsˡ f x 0≤x l k (rk k) dl ≤ℝ-refl
  in
    deriv-negˡ f x 0≤x l rk 0<rk bf

-- A difference of two left derivatives is the difference of the two
-- The sum law is applied to the negation of the subtrahend, whose bounds
-- sit one level deeper, exactly where the sum law asks for them.
--
-- 两个左导数之差是二者之差
-- 和律作用于减数的取负，其界位于更深一层的层级，正是和律所求的位置。
deriv-diffˡ :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg : RealI) (rk : ℕ → ℚ) →
  (∀ k → 0ℚ < rk k) →
  (∀ k → BoundsAtˡ f x 0≤x lf (k1 k) (rk k)) →
  (∀ k → BoundsAtˡ g x 0≤x lg (k1 k) (rk k)) →
  DerivAtˡ-dom-at (λ y p → f y p -ℝ g y p) x 0≤x (lf -ℝ lg)
deriv-diffˡ f g x 0≤x lf lg rk 0<rk bf bg =
  deriv-sumˡ f (λ y p → negℝ (g y p)) x 0≤x lf (negℝ lg) rk 0<rk bf
    (λ j → neg-boundsˡ g x 0≤x lg (k1 j) (rk j) (bg j))

-- A difference of two left differentiable functions is left
-- differentiable, with the difference of the slopes.
--
-- 两个左可微函数之差左可微，斜率取二者之差。
deriv-diff-domˡ : (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg : RealI) →
  DerivAtˡ-dom-at f x 0≤x lf → DerivAtˡ-dom-at g x 0≤x lg →
  DerivAtˡ-dom-at (λ y p → f y p -ℝ g y p) x 0≤x (lf -ℝ lg)
deriv-diff-domˡ f g x 0≤x lf lg dlf dlg =
  deriv-sum-domˡ f (λ y p → negℝ (g y p)) x 0≤x lf (negℝ lg) dlf
    (deriv-neg-domˡ g x 0≤x lg dlg)

------------------------------------------------------------------------
-- Multiplication by a constant
--
-- 常数倍

-- A nonnegative factor scales the left derivative and its bounds
-- The level search and the two scaled sides are those of the right
-- reading, with the size of the increment passed as `-h`.
--
-- 非负因子缩放左导数及其界
-- 层级搜索与两条缩放的界沿用右读法，增量大小以 `-h` 传入。
deriv-const-mulˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l c : RealI) (0≤c : 0ℝ ≤ℝ c) →
  DerivAtˡ-dom-at f x 0≤x l →
  DerivAtˡ-dom-at (λ y p → c *ℝ f y p) x 0≤x (c *ℝ l)
deriv-const-mulˡ f x 0≤x l c 0≤c dl k =
  let
    ew : Σ ℚ (λ C → c <ℝ embedℚ C)
    ew = rat-above c

    C : ℚ
    C = proj₁ ew

    c<C : c <ℝ embedℚ C
    c<C = proj₂ ew

    0<embedC : 0ℝ <ℝ embedℚ C
    0<embedC = ≤ℝ-<trans 0≤c c<C

    0<C : 0ℚ < C
    0<C = embedℚ-reflect 0ℚ C 0<embedC

    sc : Σ ℕ (λ j → c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k))
    sc = scale-cap c k C 0<C (<⇒≤ℝ c<C)

    j : ℕ
    j = proj₁ sc

    sc≤ : c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k)
    sc≤ = proj₂ sc

    dlj = dl j

    r : ℚ
    r = proj₁ dlj

    0<r : 0ℚ < r
    0<r = proj₁ (proj₂ dlj)

    bd = proj₂ (proj₂ dlj)
  in
    r , 0<r ,
      (λ h h<0 h>negd 0≤x+h →
        let
          0≤nh : 0ℝ ≤ℝ negℝ h
          0≤nh = neg-incr-nonNeg h h<0

          resf : RealI
          resf = (f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)

          shape : ((c *ℝ f (x +ℝ h) 0≤x+h -ℝ c *ℝ f x 0≤x) -ℝ ((c *ℝ l) *ℝ h))
                ≈ℝ c *ℝ resf
          shape = const-res c (f (x +ℝ h) 0≤x+h) (f x 0≤x) l h

          bounds = bd h h<0 h>negd 0≤x+h

          up0 : c *ℝ resf ≤ℝ embedℚ (ε k) *ℝ negℝ h
          up0 = scale-upper c 0≤c k j (negℝ h) resf 0≤nh sc≤ (proj₁ bounds)

          up : ((c *ℝ f (x +ℝ h) 0≤x+h -ℝ c *ℝ f x 0≤x) -ℝ ((c *ℝ l) *ℝ h))
             ≤ℝ embedℚ (ε k) *ℝ negℝ h
          up = ≤ℝ-resp-≈ (≈ℝ-sym shape) ≈ℝ-refl up0

          dn0 : (0ℝ -ℝ embedℚ (ε k) *ℝ negℝ h) ≤ℝ c *ℝ resf
          dn0 = scale-lower c 0≤c k j (negℝ h) resf 0≤nh sc≤ (proj₂ bounds)

          dn : (0ℝ -ℝ embedℚ (ε k) *ℝ negℝ h)
             ≤ℝ ((c *ℝ f (x +ℝ h) 0≤x+h -ℝ c *ℝ f x 0≤x) -ℝ ((c *ℝ l) *ℝ h))
          dn = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym shape) dn0
        in
          up , dn)

-- A nonnegative linear combination of two left differentiable functions
-- is left differentiable, with the same combination of the slopes.
--
-- 两个左可微函数的非负线性组合左可微，斜率作同样的组合。
deriv-lin-combˡ : (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg a b : RealI) (0≤a : 0ℝ ≤ℝ a)
  (0≤b : 0ℝ ≤ℝ b) →
  DerivAtˡ-dom-at f x 0≤x lf → DerivAtˡ-dom-at g x 0≤x lg →
  DerivAtˡ-dom-at (λ y p → (a *ℝ f y p) +ℝ (b *ℝ g y p)) x 0≤x
    ((a *ℝ lf) +ℝ (b *ℝ lg))
deriv-lin-combˡ f g x 0≤x lf lg a b 0≤a 0≤b dlf dlg =
  deriv-sum-domˡ (λ y p → a *ℝ f y p) (λ y p → b *ℝ g y p) x 0≤x
    (a *ℝ lf) (b *ℝ lg)
    (deriv-const-mulˡ f x 0≤x lf a 0≤a dlf)
    (deriv-const-mulˡ g x 0≤x lg b 0≤b dlg)

------------------------------------------------------------------------
-- Both readings from the two one-sided ones
--
-- 由两种单侧读法得到双侧读法

-- A right and a left reading at the same point give the two-sided reading,
-- each side keeping its own radius; the radius on the right is the one
-- produced by the right law, and the one on the left by the left law.
--
-- 同一点的右读法与左读法给出双侧读法，两侧各保留自己的半径；正半径由右律
-- 产出，负半径由左律产出。
deriv-sum-two :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg : RealI) →
  DerivAtʳ-dom f x 0≤x lf → DerivAtˡ-dom-at f x 0≤x lf →
  DerivAtʳ-dom g x 0≤x lg → DerivAtˡ-dom-at g x 0≤x lg →
  DerivAt-dom-at (λ y p → f y p +ℝ g y p) x 0≤x (lf +ℝ lg)
deriv-sum-two f g x 0≤x lf lg df dl dg dl' =
  deriv-two-sided (λ y p → f y p +ℝ g y p) x 0≤x (lf +ℝ lg)
    (deriv-sum-dom f g x 0≤x lf lg df dg)
    (deriv-sum-domˡ f g x 0≤x lf lg dl dl')

-- Matching one sided derivatives give the derivative of the negation.
--
-- 两侧导数一致时给出取负的导数。
deriv-neg-two :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l : RealI) → DerivAtʳ-dom f x 0≤x l → DerivAtˡ-dom-at f x 0≤x l →
  DerivAt-dom-at (λ y p → negℝ (f y p)) x 0≤x (negℝ l)
deriv-neg-two f x 0≤x l df dl =
  deriv-two-sided (λ y p → negℝ (f y p)) x 0≤x (negℝ l)
    (deriv-neg-dom f x 0≤x l df)
    (deriv-neg-domˡ f x 0≤x l dl)

-- Matching one sided derivatives give the derivative of the difference.
--
-- 两侧导数一致时给出差的导数。
deriv-diff-two :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg : RealI) →
  DerivAtʳ-dom f x 0≤x lf → DerivAtˡ-dom-at f x 0≤x lf →
  DerivAtʳ-dom g x 0≤x lg → DerivAtˡ-dom-at g x 0≤x lg →
  DerivAt-dom-at (λ y p → f y p -ℝ g y p) x 0≤x (lf -ℝ lg)
deriv-diff-two f g x 0≤x lf lg df dl dg dl' =
  deriv-two-sided (λ y p → f y p -ℝ g y p) x 0≤x (lf -ℝ lg)
    (deriv-diff-dom f g x 0≤x lf lg df dg)
    (deriv-diff-domˡ f g x 0≤x lf lg dl dl')

-- Matching one sided derivatives give the derivative of a constant multiple.
--
-- 两侧导数一致时给出常数倍的导数。
deriv-const-mul-two :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l c : RealI) (0≤c : 0ℝ ≤ℝ c) →
  DerivAtʳ-dom f x 0≤x l → DerivAtˡ-dom-at f x 0≤x l →
  DerivAt-dom-at (λ y p → c *ℝ f y p) x 0≤x (c *ℝ l)
deriv-const-mul-two f x 0≤x l c 0≤c df dl =
  deriv-two-sided (λ y p → c *ℝ f y p) x 0≤x (c *ℝ l)
    (deriv-const-mul f x 0≤x l c 0≤c df)
    (deriv-const-mulˡ f x 0≤x l c 0≤c dl)

-- Matching one sided derivatives give the derivative of a linear combination.
--
-- 两侧导数一致时给出线性组合的导数。
deriv-lin-comb-two :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg a b : RealI) (0≤a : 0ℝ ≤ℝ a)
  (0≤b : 0ℝ ≤ℝ b) →
  DerivAtʳ-dom f x 0≤x lf → DerivAtˡ-dom-at f x 0≤x lf →
  DerivAtʳ-dom g x 0≤x lg → DerivAtˡ-dom-at g x 0≤x lg →
  DerivAt-dom-at (λ y p → (a *ℝ f y p) +ℝ (b *ℝ g y p)) x 0≤x
    ((a *ℝ lf) +ℝ (b *ℝ lg))
deriv-lin-comb-two f g x 0≤x lf lg a b 0≤a 0≤b df dl dg dl' =
  deriv-two-sided (λ y p → (a *ℝ f y p) +ℝ (b *ℝ g y p)) x 0≤x
    ((a *ℝ lf) +ℝ (b *ℝ lg))
    (deriv-sum-dom (λ y p → a *ℝ f y p) (λ y p → b *ℝ g y p) x 0≤x
      (a *ℝ lf) (b *ℝ lg)
      (deriv-const-mul f x 0≤x lf a 0≤a df)
      (deriv-const-mul g x 0≤x lg b 0≤b dg))
    (deriv-lin-combˡ f g x 0≤x lf lg a b 0≤a 0≤b dl dl')

------------------------------------------------------------------------
-- The constant map read on the left
--
-- 常值映射的左读法

-- The residual of a constant map vanishes, so any tolerance covers it on the
-- left as well, the tolerance being read on the size of the increment.
--
-- 常值映射的残差为零，故任何容差在左侧也覆盖它，容差按增量的大小读出。
deriv-const-domˡ : (c x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtˡ-dom-at (λ y p → c) x 0≤x 0ℝ
deriv-const-domˡ c x 0≤x k =
  ε k , 0<ε k ,
    (λ h h<0 _ _ →
      let
        U : RealI
        U = embedℚ (ε k) *ℝ negℝ h

        0≤U : 0ℝ ≤ℝ U
        0≤U = *ℝ-nonNeg (embedℚ (ε k)) (negℝ h)
                (<⇒≤ℝ (0<embedℚ (ε k) (0<ε k))) (neg-incr-nonNeg h h<0)

        res : RealI
        res = (c -ℝ c) -ℝ (0ℝ *ℝ h)

        res≈ : res ≈ℝ 0ℝ
        res≈ = beginℝ
                 res
                   ≈ℝ⟨ sub-cong (c -ℝ c) 0ℝ (0ℝ *ℝ h) 0ℝ
                          (x-ℝx c) (*ℝ-zeroˡ h) ⟩
                 (0ℝ -ℝ 0ℝ)
                   ≈ℝ⟨ +ℝ-identityˡ (negℝ 0ℝ) ⟩
                 negℝ 0ℝ
                   ≈ℝ⟨ negℝ-0ℝ ⟩
                 0ℝ
                 ∎ℝ

        nU≤0 : (0ℝ -ℝ U) ≤ℝ 0ℝ
        nU≤0 = ≤ℝ-resp-≈ {x = negℝ U} {x' = 0ℝ -ℝ U}
                 {y = 0ℝ} {y' = 0ℝ} (≈ℝ-sym (-ℝ-zeroˡ U)) ≈ℝ-refl
                 (≤ℝ-resp-≈ ≈ℝ-refl (negℝ-0ℝ)
                   (≤ℝ-neg {x = 0ℝ} {y = U} 0≤U))
      in
        ≤ℝ-resp-≈ {x = 0ℝ} {x' = res} {y = U} {y' = U}
          (≈ℝ-sym res≈) ≈ℝ-refl 0≤U
        , ≤ℝ-resp-≈ {x = 0ℝ -ℝ U} {x' = 0ℝ -ℝ U} {y = 0ℝ} {y' = res}
            ≈ℝ-refl (≈ℝ-sym res≈) nU≤0)

------------------------------------------------------------------------
-- The identity under the left reading
--
-- 恒等映射的左读法

-- The residual of the identity vanishes identically, so the work is only
-- to place zero inside the negative tolerance window.
--
-- 恒等映射的残差恒为零，故只需把零放进负侧的容差窗内。
deriv-id-domˡ : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtˡ-dom-at (λ y p → y) x 0≤x 1ℝ
deriv-id-domˡ x 0≤x k =
  ε k , 0<ε k ,
  λ h h<0 h>negd 0≤x+h →
    let
      E : RealI
      E = embedℚ (ε k)

      0<E : 0ℝ <ℝ E
      0<E = 0<embedℚ (ε k) (0<ε k)

      0<neg-h : 0ℝ <ℝ negℝ h
      0<neg-h = ≈-<-resp negℝ-0ℝ (<-neg h 0ℝ h<0)

      0<E*neg-h : 0ℝ <ℝ E *ℝ negℝ h
      0<E*neg-h = pos*pos E (negℝ h) 0<E 0<neg-h
    in
      ≤ℝ-trans (≈⇒≤ℝ (deriv-id-err x h)) (<⇒≤ℝ 0<E*neg-h)
      , ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (deriv-id-err x h))
          (<⇒≤ℝ (sub-pos-lt 0ℝ (E *ℝ negℝ h) 0<E*neg-h))

------------------------------------------------------------------------
-- Congruence of the slope and of the function
--
-- 斜率与函数的同余

-- The left derivative is congruent in the value of the slope.
--
-- 左导数在斜率值上相容。
deriv-congˡ : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l l' : RealI) → l ≈ℝ l' →
  DerivAtˡ-dom-at f x 0≤x l → DerivAtˡ-dom-at f x 0≤x l'
deriv-congˡ f x 0≤x l l' l≈l' df k =
  let
    d : ℚ
    d = proj₁ (df k)

    0<d : 0ℚ < d
    0<d = proj₁ (proj₂ (df k))

    bd = proj₂ (proj₂ (df k))
  in
    d , 0<d ,
      (λ h h<0 h>negd 0≤x+h →
        let
          res1 : RealI
          res1 = (f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)

          res2 : RealI
          res2 = (f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l' *ℝ h)

          lh≈ : l *ℝ h ≈ℝ l' *ℝ h
          lh≈ = *ℝ-cong l≈l' ≈ℝ-refl

          shape : res1 ≈ℝ res2
          shape = +ℝ-cong ≈ℝ-refl (≈-neg lh≈)

          bounds = bd h h<0 h>negd 0≤x+h

          up : res2 ≤ℝ embedℚ (ε k) *ℝ negℝ h
          up = ≤ℝ-resp-≈ shape ≈ℝ-refl (proj₁ bounds)

          dn : (0ℝ -ℝ embedℚ (ε k) *ℝ negℝ h) ≤ℝ res2
          dn = ≤ℝ-resp-≈ ≈ℝ-refl shape (proj₂ bounds)
        in
          up , dn)

-- Pointwise equivalent functions share the same left derivative.
--
-- 点值等价的函数具有相同的左导数。
deriv-fun-congˡ :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l : RealI) → (∀ y p → f y p ≈ℝ g y p) →
  DerivAtˡ-dom-at f x 0≤x l → DerivAtˡ-dom-at g x 0≤x l
deriv-fun-congˡ f g x 0≤x l f≈g df k =
  let
    d : ℚ
    d = proj₁ (df k)

    0<d : 0ℚ < d
    0<d = proj₁ (proj₂ (df k))

    bd = proj₂ (proj₂ (df k))
  in
    d , 0<d ,
      (λ h h<0 h>negd 0≤x+h →
        let
          resf : RealI
          resf = (f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)

          resg : RealI
          resg = (g (x +ℝ h) 0≤x+h -ℝ g x 0≤x) -ℝ (l *ℝ h)

          shape : resf ≈ℝ resg
          shape = +ℝ-cong (+ℝ-cong (f≈g (x +ℝ h) 0≤x+h) (≈-neg (f≈g x 0≤x))) ≈ℝ-refl

          bounds = bd h h<0 h>negd 0≤x+h

          up : resg ≤ℝ embedℚ (ε k) *ℝ negℝ h
          up = ≤ℝ-resp-≈ shape ≈ℝ-refl (proj₁ bounds)

          dn : (0ℝ -ℝ embedℚ (ε k) *ℝ negℝ h) ≤ℝ resg
          dn = ≤ℝ-resp-≈ ≈ℝ-refl shape (proj₂ bounds)
        in
          up , dn)

------------------------------------------------------------------------
-- The first power under the left reading
--
-- 一次幂的左读法

-- The first power is the identity, so the slope is carried over unchanged.
--
-- 一次幂就是恒等映射，故斜率原样搬用。
deriv-pow-oneˡ : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtˡ-dom-at (λ y p → y ^ℝ 1) x 0≤x 1ℝ
deriv-pow-oneˡ x 0≤x =
  deriv-fun-congˡ (λ y p → y) (λ y p → y ^ℝ 1) x 0≤x 1ℝ
    (λ y p → ≈ℝ-sym (^ℝ-one y)) (deriv-id-domˡ x 0≤x)

------------------------------------------------------------------------
-- The radius of the left product rule
--
-- 左乘积律的半径

-- The two increment radii are stated on the size of the increment and
-- combined with the level radius, exactly as on the right.
--
-- 两个增量半径陈述在增量的大小上，并与层级半径合成，与右侧完全一致。
mul-radiusˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l m : RealI)
  (df : DerivAtˡ-dom-at f x 0≤x l) (dg : DerivAtˡ-dom-at g x 0≤x m)
  (j jh : ℕ) →
  Σ ℚ (λ d → (0ℚ < d) × (d ≤ proj₁ (df j))
              × (d ≤ proj₁ (dg j)) × (d ≤ ε jh))
mul-radiusˡ f g x 0≤x l m df dg j jh =
  let
    m1 : Σ ℚ (λ d → ((0ℚ < d) × (d ≤ proj₁ (df j)))
                          × (d ≤ proj₁ (dg j)))
    m1 = rat-min (proj₁ (df j)) (proj₁ (dg j))
           (proj₁ (proj₂ (df j))) (proj₁ (proj₂ (dg j)))

    d1 : ℚ
    d1 = proj₁ m1

    0<d1 : 0ℚ < d1
    0<d1 = proj₁ (proj₁ (proj₂ m1))

    d1≤df : d1 ≤ proj₁ (df j)
    d1≤df = proj₂ (proj₁ (proj₂ m1))

    d1≤dg : d1 ≤ proj₁ (dg j)
    d1≤dg = proj₂ (proj₂ m1)

    m2 : Σ ℚ (λ d → ((0ℚ < d) × (d ≤ d1)) × (d ≤ ε jh))
    m2 = rat-min d1 (ε jh) 0<d1 (0<ε jh)

    d : ℚ
    d = proj₁ m2

    0<d : 0ℚ < d
    0<d = proj₁ (proj₁ (proj₂ m2))

    d≤d1 : d ≤ d1
    d≤d1 = proj₂ (proj₁ (proj₂ m2))

    d≤jh : d ≤ ε jh
    d≤jh = proj₂ (proj₂ m2)

    d≤df : d ≤ proj₁ (df j)
    d≤df = ≤-trans d≤d1 d1≤df

    d≤dg : d ≤ proj₁ (dg j)
    d≤dg = ≤-trans d≤d1 d1≤dg
  in d , 0<d , d≤df , d≤dg , d≤jh

------------------------------------------------------------------------
-- The certificate step at a negative increment
--
-- 负增量处的证书步

-- The same six-term budget as on the right, with the size of the increment
-- as the variable of every tolerance and the squared-increment caps read
-- on that size, while the residual itself keeps the signed increment.
--
-- 与右侧相同的六项预算：每一处容差都以增量的大小为变量，平方增量的封顶按
-- 该大小读出，而残差本身保留带符号的增量。
mul-stepˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l L m M : RealI)
  (bl : InBand l L) (bm : InBand m M)
  (0≤L : 0ℝ ≤ℝ L) (0≤M : 0ℝ ≤ℝ M)
  (k j : ℕ)
  (Xb Yb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (0≤Yb : 0ℝ ≤ℝ Yb)
  (bx : InBand (f x 0≤x) Xb) (by : InBand (g x 0≤x) Yb)
  (d : ℚ) (0<d : 0ℚ < d)
  (df : DerivAtˡ-dom-at f x 0≤x l) (dg : DerivAtˡ-dom-at g x 0≤x m)
  (d≤df : d ≤ proj₁ (df j)) (d≤dg : d ≤ proj₁ (dg j))
  (jh : ℕ) (d≤jh : d ≤ ε jh)
  (cx cy : ℚ) (Yb<cy : Yb <ℝ embedℚ cy) (Xb<cx : Xb <ℝ embedℚ cx)
  (εjcy≤ : (ε j * cy) ≤ ε (k3 k)) (εjcx≤ : (ε j * cx) ≤ ε (k3 k))
  (agcap : (((L *ℝ M) +ℝ (L *ℝ embedℚ (ε j))) +ℝ ((embedℚ (ε j) *ℝ M) +ℝ (embedℚ (ε j) *ℝ embedℚ (ε j)))) *ℝ embedℚ (ε jh) ≤ℝ E3 k) →
  (h : RealI) (h<0 : h <ℝ 0ℝ) (h>negd : (negℝ h) <ℝ embedℚ d)
  (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
  InBand (((f (x +ℝ h) 0≤x+h *ℝ g (x +ℝ h) 0≤x+h)
             -ℝ f x 0≤x *ℝ g x 0≤x)
           -ℝ ((f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l) *ℝ h))
         (E0 k *ℝ (negℝ h))
mul-stepˡ f g x 0≤x l L m M bl bm 0≤L 0≤M k j Xb Yb 0≤Xb 0≤Yb bx by
          d 0<d df dg d≤df d≤dg jh d≤jh cx cy Yb<cy Xb<cx εjcy≤ εjcx≤
          agcap h h<0 h>negd 0≤x+h =
  let
    u : RealI
    u = negℝ h

    0≤u : 0ℝ ≤ℝ u
    0≤u = neg-incr-nonNeg h h<0

    h≈u : h ≈ℝ negℝ u
    h≈u = ≈ℝ-sym (negℝ-negℝ h)

    el : RealI
    el = embedℚ (ε j)

    0≤el : 0ℝ ≤ℝ el
    0≤el = embed-nonNeg (ε j) (<⇒≤ (0<ε j))

    0≤LM : 0ℝ ≤ℝ (L *ℝ M)
    0≤LM = *ℝ-nonNeg L M 0≤L 0≤M

    0≤LE : 0ℝ ≤ℝ (L *ℝ el)
    0≤LE = *ℝ-nonNeg L el 0≤L 0≤el

    0≤eM : 0ℝ ≤ℝ (el *ℝ M)
    0≤eM = *ℝ-nonNeg el M 0≤el 0≤M

    0≤ee : 0ℝ ≤ℝ (el *ℝ el)
    0≤ee = *ℝ-nonNeg el el 0≤el 0≤el

    0≤me : 0ℝ ≤ℝ (el *ℝ M +ℝ el *ℝ el)
    0≤me = nonNeg-add (el *ℝ M) (el *ℝ el) 0≤eM 0≤ee

    0≤ml : 0ℝ ≤ℝ (L *ℝ M +ℝ L *ℝ el)
    0≤ml = nonNeg-add (L *ℝ M) (L *ℝ el) 0≤LM 0≤LE

    c4l : RealI
    c4l = (L *ℝ M +ℝ L *ℝ el) +ℝ (el *ℝ M +ℝ el *ℝ el)

    lm≤c4 : (L *ℝ M) ≤ℝ c4l
    lm≤c4 = ≤ℝ-trans (≤ℝ-self-add (L *ℝ M) (L *ℝ el) 0≤LE)
              (≤ℝ-self-add (L *ℝ M +ℝ L *ℝ el) (el *ℝ M +ℝ el *ℝ el) 0≤me)

    lE≤c4 : (L *ℝ el) ≤ℝ c4l
    lE≤c4 = ≤ℝ-trans (le-add-ℝˡ (L *ℝ M) (L *ℝ el) 0≤LM)
              (≤ℝ-self-add (L *ℝ M +ℝ L *ℝ el) (el *ℝ M +ℝ el *ℝ el) 0≤me)

    eM≤c4 : (el *ℝ M) ≤ℝ c4l
    eM≤c4 = ≤ℝ-trans (≤ℝ-self-add (el *ℝ M) (el *ℝ el) 0≤ee)
              (le-add-ℝˡ (L *ℝ M +ℝ L *ℝ el) (el *ℝ M +ℝ el *ℝ el) 0≤ml)

    ee≤c4 : (el *ℝ el) ≤ℝ c4l
    ee≤c4 = ≤ℝ-trans (le-add-ℝˡ (el *ℝ M) (el *ℝ el) 0≤eM)
              (le-add-ℝˡ (L *ℝ M +ℝ L *ℝ el) (el *ℝ M +ℝ el *ℝ el) 0≤ml)

    e4 : RealI
    e4 = E3 k

    dsf = proj₂ (proj₂ (df j))

    dsg = proj₂ (proj₂ (dg j))

    A : RealI
    A = f (x +ℝ h) 0≤x+h

    B : RealI
    B = g (x +ℝ h) 0≤x+h

    lh : RealI
    lh = l *ℝ h

    mh : RealI
    mh = m *ℝ h

    ef : RealI
    ef = (A -ℝ f x 0≤x) -ℝ lh

    eg : RealI
    eg = (B -ℝ g x 0≤x) -ℝ mh

    DD : RealI
    DD = (f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l) *ℝ h

    R : RealI
    R = (A *ℝ B -ℝ f x 0≤x *ℝ g x 0≤x) -ℝ DD

    u<df : u <ℝ embedℚ (proj₁ (df j))
    u<df = <-≤ℝ-trans h>negd (embedℚ-≤ d (proj₁ (df j)) d≤df)

    u<dg' : u <ℝ embedℚ (proj₁ (dg j))
    u<dg' = <-≤ℝ-trans h>negd (embedℚ-≤ d (proj₁ (dg j)) d≤dg)

    u≤jh : u ≤ℝ embedℚ (ε jh)
    u≤jh = <⇒≤ℝ (<-≤ℝ-trans h>negd (embedℚ-≤ d (ε jh) d≤jh))

    bef = dsf h h<0 u<df 0≤x+h

    beg = dsg h h<0 u<dg' 0≤x+h

    cap-lm : ((L *ℝ M) *ℝ (u *ℝ u)) ≤ℝ e4 *ℝ u
    cap-lm = cap-sq (L *ℝ M) c4l e4 u jh 0≤LM lm≤c4 0≤u u≤jh agcap

    cap-lE : ((L *ℝ el) *ℝ (u *ℝ u)) ≤ℝ e4 *ℝ u
    cap-lE = cap-sq (L *ℝ el) c4l e4 u jh 0≤LE lE≤c4 0≤u u≤jh agcap

    cap-eM : ((el *ℝ M) *ℝ (u *ℝ u)) ≤ℝ e4 *ℝ u
    cap-eM = cap-sq (el *ℝ M) c4l e4 u jh 0≤eM eM≤c4 0≤u u≤jh agcap

    cap-ee : ((el *ℝ el) *ℝ (u *ℝ u)) ≤ℝ e4 *ℝ u
    cap-ee = cap-sq (el *ℝ el) c4l e4 u jh 0≤ee ee≤c4 0≤u u≤jh agcap

    cap-y : el *ℝ Yb ≤ℝ e4
    cap-y = mul-cross-cap j Yb cy (k3 k) (<⇒≤ℝ Yb<cy) εjcy≤

    cap-x : Xb *ℝ el ≤ℝ e4
    cap-x = mul-cross-capˡ j Xb cx (k3 k) (<⇒≤ℝ Xb<cx) εjcx≤

    sx : RealI
    sx = (f x 0≤x *ℝ eg +ℝ ef *ℝ g x 0≤x)
           +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
               +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))

    bt : RealI
    bt = ((Xb *ℝ el) *ℝ u +ℝ (el *ℝ Yb) *ℝ u)
           +ℝ (((L *ℝ M) *ℝ (u *ℝ u) +ℝ (L *ℝ el) *ℝ (u *ℝ u))
               +ℝ ((el *ℝ M) *ℝ (u *ℝ u) +ℝ (el *ℝ el) *ℝ (u *ℝ u)))

    six : InBand sx bt
    six = prod-bandˡ (f x 0≤x) (g x 0≤x) Xb Yb l L m M h u ef eg el el
            0≤L 0≤M 0≤Xb 0≤Yb 0≤u 0≤el 0≤el h≈u bx by
            bef beg bl bm

    sum2 : RealI
    sum2 = e4 *ℝ u +ℝ e4 *ℝ u

    bt' : RealI
    bt' = sum2 +ℝ (sum2 +ℝ sum2)

    b-weaken : bt ≤ℝ bt'
    b-weaken = mul-bt-weaken (Xb *ℝ el) (el *ℝ Yb) (L *ℝ M) (L *ℝ el)
                 (el *ℝ M) (el *ℝ el) e4 u
                 0≤u cap-x cap-y cap-lm cap-lE cap-eM cap-ee

    b-fund : bt' ≤ℝ E0 k *ℝ u
    b-fund = mul-pad k u 0≤u

    b-all : bt ≤ℝ E0 k *ℝ u
    b-all = ≤ℝ-trans b-weaken b-fund

    sixw : InBand sx (E0 k *ℝ u)
    sixw = band-weaken sx bt (E0 k *ℝ u) b-all six

    rres : R ≈ℝ sx
    rres = mul-residual≈ A B (f x 0≤x) (g x 0≤x) l m h ef eg ≈ℝ-refl ≈ℝ-refl

    rib : InBand R (E0 k *ℝ u)
    rib = band-pre sx R (E0 k *ℝ u) (≈ℝ-sym rres) sixw
  in rib

------------------------------------------------------------------------
-- The product rule for left derivatives
--
-- 左导数的乘积律

-- The certificate is the one of the right reading, with the level search
-- and the six-term budget left untouched and only the radii of the two
-- increments taken from the left readings.
--
-- 证书沿用右读法的那一套：层级搜索与六项预算不动，只有两个增量半径取自
-- 左读法的数据。
deriv-mul-monoˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l L m M : RealI)
  (bl : InBand l L) (bm : InBand m M)
  (0≤L : 0ℝ ≤ℝ L) (0≤M : 0ℝ ≤ℝ M)
  (Xb Yb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (0≤Yb : 0ℝ ≤ℝ Yb)
  (bx : InBand (f x 0≤x) Xb) (by : InBand (g x 0≤x) Yb)
  (dg : DerivAtˡ-dom-at g x 0≤x m) (df : DerivAtˡ-dom-at f x 0≤x l) →
  DerivAtˡ-dom-at (λ y p → f y p *ℝ g y p) x 0≤x
    (f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l)
deriv-mul-monoˡ f g x 0≤x l L m M bl bm 0≤L 0≤M Xb Yb 0≤Xb 0≤Yb bx by dg df k =
  let
    tg = mul-tight Xb Yb 0≤Xb 0≤Yb k

    j : ℕ
    j = proj₁ tg

    cx : ℚ
    cx = proj₁ (proj₂ tg)

    cy : ℚ
    cy = proj₁ (proj₂ (proj₂ tg))

    rs = proj₂ (proj₂ (proj₂ tg))

    Xb<cx : Xb <ℝ embedℚ cx
    Xb<cx = proj₁ rs

    Yb<cy : Yb <ℝ embedℚ cy
    Yb<cy = proj₁ (proj₂ rs)

    εjcx≤ : ε j * cx ≤ ε (k3 k)
    εjcx≤ = proj₁ (proj₂ (proj₂ rs))

    εjcy≤ : ε j * cy ≤ ε (k3 k)
    εjcy≤ = proj₂ (proj₂ (proj₂ rs))

    cs4 = mul-cap L M 0≤L 0≤M j k

    jh : ℕ
    jh = proj₁ cs4

    agcap : ((L *ℝ M +ℝ L *ℝ embedℚ (ε j))
               +ℝ (embedℚ (ε j) *ℝ M +ℝ embedℚ (ε j) *ℝ embedℚ (ε j)))
              *ℝ embedℚ (ε jh) ≤ℝ E3 k
    agcap = proj₂ cs4

    rad = mul-radiusˡ f g x 0≤x l m df dg j jh

    d : ℚ
    d = proj₁ rad

    0<d : 0ℚ < d
    0<d = proj₁ (proj₂ rad)

    d≤df : d ≤ proj₁ (df j)
    d≤df = proj₁ (proj₂ (proj₂ rad))

    d≤dg : d ≤ proj₁ (dg j)
    d≤dg = proj₁ (proj₂ (proj₂ (proj₂ rad)))

    d≤jh : d ≤ ε jh
    d≤jh = proj₂ (proj₂ (proj₂ (proj₂ rad)))

    step = mul-stepˡ f g x 0≤x l L m M bl bm 0≤L 0≤M k j Xb Yb 0≤Xb 0≤Yb
             bx by d 0<d df dg d≤df d≤dg jh d≤jh cx cy Yb<cy Xb<cx
             εjcy≤ εjcx≤ agcap
  in d , 0<d , step

-- The same with two strictly positive slopes, as the band form read at the
-- slopes themselves.
--
-- 两个斜率严格为正时的同一结论，即带形式以斜率自身为半径读出。
deriv-mul-posˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l m : RealI)
  (0<l : 0ℝ <ℝ l) (0<m : 0ℝ <ℝ m)
  (Xb Yb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (0≤Yb : 0ℝ ≤ℝ Yb)
  (bx : InBand (f x 0≤x) Xb) (by : InBand (g x 0≤x) Yb)
  (dg : DerivAtˡ-dom-at g x 0≤x m) (df : DerivAtˡ-dom-at f x 0≤x l) →
  DerivAtˡ-dom-at (λ y p → f y p *ℝ g y p) x 0≤x
    (f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l)
deriv-mul-posˡ f g x 0≤x l m 0<l 0<m Xb Yb 0≤Xb 0≤Yb bx by dg df =
  deriv-mul-monoˡ f g x 0≤x l l m m
    (band-self l (<⇒≤ℝ 0<l)) (band-self m (<⇒≤ℝ 0<m))
    (<⇒≤ℝ 0<l) (<⇒≤ℝ 0<m) Xb Yb 0≤Xb 0≤Yb bx by dg df

------------------------------------------------------------------------
-- Both readings of the product rule
--
-- 乘积律的两种读法

-- A right and a left reading of the two factors give the two-sided reading
-- of the product, each side keeping its own certificate.
--
-- 两个因子的右读法与左读法给出乘积的双侧读法，两侧各保留自己的证书。
deriv-mul-two :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l L m M : RealI)
  (bl : InBand l L) (bm : InBand m M)
  (0≤L : 0ℝ ≤ℝ L) (0≤M : 0ℝ ≤ℝ M)
  (Xb Yb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (0≤Yb : 0ℝ ≤ℝ Yb)
  (bx : InBand (f x 0≤x) Xb) (by : InBand (g x 0≤x) Yb)
  (dr : DerivAtʳ-dom g x 0≤x m) (dl : DerivAtˡ-dom-at g x 0≤x m)
  (dr' : DerivAtʳ-dom f x 0≤x l) (dl' : DerivAtˡ-dom-at f x 0≤x l) →
  DerivAt-dom-at (λ y p → f y p *ℝ g y p) x 0≤x
    (f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l)
deriv-mul-two f g x 0≤x l L m M bl bm 0≤L 0≤M Xb Yb 0≤Xb 0≤Yb bx by
               dr dl dr' dl' =
  deriv-two-sided (λ y p → f y p *ℝ g y p) x 0≤x
    (f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l)
    (deriv-mul-mono f g x 0≤x l L m M bl bm 0≤L 0≤M Xb Yb 0≤Xb 0≤Yb
       bx by dr dr')
    (deriv-mul-monoˡ f g x 0≤x l L m M bl bm 0≤L 0≤M Xb Yb 0≤Xb 0≤Yb
       bx by dl dl')

------------------------------------------------------------------------
-- The square as an instance of the product rule
--
-- 平方作为乘法律的实例

-- Both factors are the identity; the slope the rule returns is rewritten to
-- the symmetric form, the value the power engine expects at two.
--
-- 两个因子都取恒等映射，并把乘法律给出的斜率改写成对称形，
-- 即幂引擎在二处期望的值。
deriv-square-domˡ : (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtˡ-dom-at (λ y p → y *ℝ y) x 0≤x (x +ℝ x)
deriv-square-domˡ x 0≤x =
  deriv-congˡ (λ y p → y *ℝ y) x 0≤x
    (x *ℝ 1ℝ +ℝ x *ℝ 1ℝ) (x +ℝ x)
    (+ℝ-cong (*ℝ-identityʳ x) (*ℝ-identityʳ x))
    (deriv-mul-monoˡ (λ y p → y) (λ y p → y) x 0≤x
      1ℝ 1ℝ 1ℝ 1ℝ
      (band-self 1ℝ (<⇒≤ℝ 0ℝ<ℝ1ℝ))
      (band-self 1ℝ (<⇒≤ℝ 0ℝ<ℝ1ℝ))
      (<⇒≤ℝ 0ℝ<ℝ1ℝ) (<⇒≤ℝ 0ℝ<ℝ1ℝ)
      x x 0≤x 0≤x
      (band-self x 0≤x) (band-self x 0≤x)
      (deriv-id-domˡ x 0≤x) (deriv-id-domˡ x 0≤x))

------------------------------------------------------------------------
-- The slope recursion of the power law
--
-- 幂律的斜率递归

-- The slope at the successor level is the value of the current level plus the
-- base multiplied by the slope below, the shape the product rule returns when
-- the second factor is the identity.
--
-- 后继层的斜率是当前层的值加上底数与低一层斜率之积，正是乘积律在第二个因子
-- 取恒等映射时返回的形状。
dslope : (x : RealI) → ℕ → RealI
dslope x zero = 0ℝ
dslope x (suc n) = x ^ℝ n +ℝ x *ℝ dslope x n

------------------------------------------------------------------------
-- Non-negativity of the power and of its slope
--
-- 幂与其斜率的非负性

-- A non-negative base has non-negative powers.
--
-- 非负底数的各次幂非负。
pow-nonNeg : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) → 0ℝ ≤ℝ x ^ℝ n
pow-nonNeg x 0≤x zero = <⇒≤ℝ 0ℝ<ℝ1ℝ
pow-nonNeg x 0≤x (suc n) =
  *ℝ-nonNeg (x ^ℝ n) x (pow-nonNeg x 0≤x n) 0≤x

-- The slope recursion is a sum of such products and stays non-negative with
-- the base.
--
-- 斜率递归是这样的乘积之和，随底数一同非负。
dslope-nonNeg : (x : RealI) (0≤x : 0ℝ ≤ℝ x) (n : ℕ) → 0ℝ ≤ℝ dslope x n
dslope-nonNeg x 0≤x zero = ≤ℝ-refl
dslope-nonNeg x 0≤x (suc n) =
  nonNeg-add (x ^ℝ n) (x *ℝ dslope x n)
    (pow-nonNeg x 0≤x n)
    (*ℝ-nonNeg x (dslope x n) 0≤x (dslope-nonNeg x 0≤x n))

------------------------------------------------------------------------
-- The power law
--
-- 幂律

-- Induction on the exponent: the zeroth power is constant one, and the step
-- feeds the identity into the product rule with the lower power as the other
-- factor; the slope the rule returns is rewritten to the recursion's shape.
--
-- 对指数归纳：零次幂为常值一，后继步把恒等映射与低一层的幂送进乘积律；
-- 乘积律返回的斜率改写为递归本身的形状。
deriv-pow-domˡ : (n : ℕ) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  DerivAtˡ-dom-at (λ y p → y ^ℝ n) x 0≤x (dslope x n)
deriv-pow-domˡ zero x 0≤x = deriv-const-domˡ 1ℝ x 0≤x
deriv-pow-domˡ (suc n) x 0≤x =
  deriv-congˡ (λ y p → y ^ℝ suc n) x 0≤x
    (x ^ℝ n *ℝ 1ℝ +ℝ x *ℝ dslope x n)
    (x ^ℝ n +ℝ x *ℝ dslope x n)
    (+ℝ-cong (*ℝ-identityʳ (x ^ℝ n)) ≈ℝ-refl)
    (deriv-mul-monoˡ (λ y p → y ^ℝ n) (λ y p → y) x 0≤x
      (dslope x n) (dslope x n) 1ℝ 1ℝ
      (band-self (dslope x n) (dslope-nonNeg x 0≤x n))
      (band-self 1ℝ (<⇒≤ℝ 0ℝ<ℝ1ℝ))
      (dslope-nonNeg x 0≤x n) (<⇒≤ℝ 0ℝ<ℝ1ℝ)
      (x ^ℝ n) x (pow-nonNeg x 0≤x n) 0≤x
      (band-self (x ^ℝ n) (pow-nonNeg x 0≤x n)) (band-self x 0≤x)
      (deriv-id-domˡ x 0≤x)
      (deriv-pow-domˡ n x 0≤x))
