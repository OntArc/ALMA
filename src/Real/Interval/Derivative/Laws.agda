------------------------------------------------------------------------
-- Laws of right derivatives on a domain
--
-- 定义域上右导数的运算律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Laws where

open import Data.Nat using (ℕ; _*_)
open import Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_)

open import Real using (ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; +ℝ-identityˡ; negℝ-negℝ; negℝ-0ℝ)
open import Real.Interval.Derivative.Bounds using
  (mul-neg; rat-above; rat-min; scale-cap; scale-upper; scale-lower)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Precision using (k1; halve-two)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Infimum using (≤ℝ-neg)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-distribʳ-+; *ℝ-distribˡ-+; *ℝ-assoc; *ℝ-comm)
open import Real.Interval.Mul.Order using (+ℝ-cong; ≈-neg; negℝ-*ℝ)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-<trans; <-≤ℝ-trans; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-refl
  ; ≈⇒≤ℝ)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect; embedℚ-≤)

------------------------------------------------------------------------
-- The algebra of residuals

-- Swapping the two inner terms of a sum of two sums
-- The left bracket is opened first, the inner sum is turned around, and
-- the bracket is closed again on the new inner term
--
-- 两个和相加时交换内层项
-- 先打开左括号，把内层和掉头，再在新的内层项上收拢括号
swap-sum : (a b c d : RealI) →
  (a +ℝ b) +ℝ (c +ℝ d) ≈ℝ (a +ℝ c) +ℝ (b +ℝ d)
swap-sum a b c d =
  let
    inner : (a +ℝ b) +ℝ c ≈ℝ (a +ℝ c) +ℝ b
    inner =
      beginℝ
        (a +ℝ b) +ℝ c
      ≈ℝ⟨ +ℝ-assoc a b c ⟩
        a +ℝ (b +ℝ c)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-comm b c) ⟩
        a +ℝ (c +ℝ b)
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc a c b) ⟩
        (a +ℝ c) +ℝ b
      ∎ℝ
  in
  beginℝ
    (a +ℝ b) +ℝ (c +ℝ d)
  ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc (a +ℝ b) c d) ⟩
    ((a +ℝ b) +ℝ c) +ℝ d
  ≈ℝ⟨ +ℝ-cong inner ≈ℝ-refl ⟩
    ((a +ℝ c) +ℝ b) +ℝ d
  ≈ℝ⟨ +ℝ-assoc (a +ℝ c) b d ⟩
    (a +ℝ c) +ℝ (b +ℝ d)
  ∎ℝ

-- The residual of a sum splits into the two residuals
-- The subtracted predictions are merged first, then the negations are
-- distributed, and the four terms are transposed twice
--
-- 和的残差分裂为两个残差
-- 先把被减的预测合并，再把取负分配到两项，最后把四项转置两次
sum-res : (fa fb ga gb lf lg h : RealI) →
  ((fa +ℝ ga) -ℝ (fb +ℝ gb)) -ℝ ((lf +ℝ lg) *ℝ h)
  ≈ℝ ((fa -ℝ fb) -ℝ (lf *ℝ h)) +ℝ ((ga -ℝ gb) -ℝ (lg *ℝ h))
sum-res fa fb ga gb lf lg h =
  let
    nfb = negℝ fb
    ngb = negℝ gb
    nlf = negℝ (lf *ℝ h)
    nlg = negℝ (lg *ℝ h)

    a1 : (fa +ℝ ga) +ℝ negℝ (fb +ℝ gb) ≈ℝ (fa +ℝ ga) +ℝ (nfb +ℝ ngb)
    a1 = +ℝ-cong ≈ℝ-refl (negℝ-+-distrib fb gb)

    spread : (lf +ℝ lg) *ℝ h ≈ℝ (lf *ℝ h) +ℝ (lg *ℝ h)
    spread = *ℝ-distribʳ-+ h lf lg

    a3 : negℝ ((lf +ℝ lg) *ℝ h) ≈ℝ nlf +ℝ nlg
    a3 = ≈ℝ-trans (≈-neg spread) (negℝ-+-distrib (lf *ℝ h) (lg *ℝ h))
  in
  beginℝ
    ((fa +ℝ ga) -ℝ (fb +ℝ gb)) -ℝ ((lf +ℝ lg) *ℝ h)
  ≈ℝ⟨ +ℝ-cong a1 ≈ℝ-refl ⟩
    ((fa +ℝ ga) +ℝ (nfb +ℝ ngb)) +ℝ negℝ ((lf +ℝ lg) *ℝ h)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl a3 ⟩
    ((fa +ℝ ga) +ℝ (nfb +ℝ ngb)) +ℝ (nlf +ℝ nlg)
  ≈ℝ⟨ +ℝ-cong (swap-sum fa ga nfb ngb) ≈ℝ-refl ⟩
    ((fa +ℝ nfb) +ℝ (ga +ℝ ngb)) +ℝ (nlf +ℝ nlg)
  ≈ℝ⟨ swap-sum (fa +ℝ nfb) (ga +ℝ ngb) nlf nlg ⟩
    ((fa +ℝ nfb) +ℝ nlf) +ℝ ((ga +ℝ ngb) +ℝ nlg)
  ∎ℝ

------------------------------------------------------------------------
-- Bounds with a named radius and a named level

-- The two bounds of a right derivative at one precision level, on a
-- rectangle of increments with a fixed rational radius
--
-- 右导数在一个精度层级上的两条界，定义在半径固定的增量矩形上
BoundsAt : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l : RealI) (n : ℕ) (r : ℚ) → Set
BoundsAt f x 0≤x l n r =
  ∀ (h : RealI) (0<h : 0ℝ <ℝ h) (h<r : h <ℝ embedℚ r)
  (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
    (((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) ≤ℝ embedℚ (ε n) *ℝ h)
  × ((0ℝ -ℝ (embedℚ (ε n) *ℝ h))
      ≤ℝ ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)))

------------------------------------------------------------------------
-- Restricting a radius
--
-- 收窄半径

narrow-bounds : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l : RealI) (n : ℕ) (r : ℚ) →
  (df : DerivAtʳ-dom f x 0≤x l) →
  embedℚ r ≤ℝ embedℚ (proj₁ (df n)) →
  BoundsAt f x 0≤x l n r
narrow-bounds f x 0≤x l n r df le h 0<h h<r 0≤x+h =
  proj₂ (proj₂ (df n)) h 0<h (<-≤ℝ-trans h<r le) 0≤x+h

------------------------------------------------------------------------
-- The sum law

-- Two halves of a precision at one level add up to the precision above
--
-- 同一层级的两份半数精度相加回到上一层精度
precise-pair : (k : ℕ) (h : RealI) →
  (embedℚ (ε (k1 k)) *ℝ h) +ℝ (embedℚ (ε (k1 k)) *ℝ h)
  ≈ℝ embedℚ (ε k) *ℝ h
precise-pair k h =
  beginℝ
    (embedℚ (ε (k1 k)) *ℝ h) +ℝ (embedℚ (ε (k1 k)) *ℝ h)
  ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribʳ-+ h (embedℚ (ε (k1 k))) (embedℚ (ε (k1 k)))) ⟩
    (embedℚ (ε (k1 k)) +ℝ embedℚ (ε (k1 k))) *ℝ h
  ≈ℝ⟨ *ℝ-cong (halve-two k) ≈ℝ-refl ⟩
    embedℚ (ε k) *ℝ h
  ∎ℝ

-- The two bounds of the sum follow from the two bounds of the summands
-- The upper side folds two copies of the deeper precision into one
-- precision of the level; the lower side cancels the two zero prefixes
-- of the negated predictions
--
-- 和的界由两个加项的界推出
-- 上侧把两份更深精度的副本折成该层级的一份精度；下侧消去两个被取负预测
-- 的零前缀
sum-sides : (k : ℕ) (h fr gr sumr : RealI) →
  sumr ≈ℝ (fr +ℝ gr) →
  fr ≤ℝ embedℚ (ε (k1 k)) *ℝ h →
  gr ≤ℝ embedℚ (ε (k1 k)) *ℝ h →
  (0ℝ -ℝ (embedℚ (ε (k1 k)) *ℝ h)) ≤ℝ fr →
  (0ℝ -ℝ (embedℚ (ε (k1 k)) *ℝ h)) ≤ℝ gr →
  (sumr ≤ℝ embedℚ (ε k) *ℝ h)
  × ((0ℝ -ℝ (embedℚ (ε k) *ℝ h)) ≤ℝ sumr)
sum-sides k h fr gr sumr r≈ fr≤ gr≤ frl grl =
  let
    e1 = embedℚ (ε (k1 k))
    e0 = embedℚ (ε k)

    pair≈ : (e1 *ℝ h) +ℝ (e1 *ℝ h) ≈ℝ e0 *ℝ h
    pair≈ = precise-pair k h

    step-a : (fr +ℝ gr) ≤ℝ (e1 *ℝ h) +ℝ gr
    step-a = ≤ℝ-+-mono {x = fr} {y = e1 *ℝ h} {z = gr} fr≤

    step-b : (gr +ℝ (e1 *ℝ h)) ≤ℝ (e1 *ℝ h) +ℝ (e1 *ℝ h)
    step-b = ≤ℝ-+-mono {x = gr} {y = e1 *ℝ h} {z = e1 *ℝ h} gr≤

    n1 = 0ℝ -ℝ (e1 *ℝ h)
    n0 = 0ℝ -ℝ (e0 *ℝ h)

    bothl : (n1 +ℝ n1) ≤ℝ (fr +ℝ gr)
    bothl =
      ≤ℝ-trans
        (≤ℝ-+-mono {x = n1} {y = fr} {z = n1} frl)
        (≤ℝ-+-monoˡ {x = n1} {y = gr} {z = fr} grl)

    shift : (0ℝ +ℝ negℝ (e1 *ℝ h)) +ℝ (0ℝ +ℝ negℝ (e1 *ℝ h))
          ≈ℝ negℝ (e1 *ℝ h) +ℝ negℝ (e1 *ℝ h)
    shift =
      beginℝ
        (0ℝ +ℝ negℝ (e1 *ℝ h)) +ℝ (0ℝ +ℝ negℝ (e1 *ℝ h))
      ≈ℝ⟨ +ℝ-cong (+ℝ-identityˡ (negℝ (e1 *ℝ h))) ≈ℝ-refl ⟩
        negℝ (e1 *ℝ h) +ℝ (0ℝ +ℝ negℝ (e1 *ℝ h))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-identityˡ (negℝ (e1 *ℝ h))) ⟩
        negℝ (e1 *ℝ h) +ℝ negℝ (e1 *ℝ h)
      ∎ℝ

    lower≈ : n0 ≈ℝ (n1 +ℝ n1)
    lower≈ =
      beginℝ
        n0
      ≈ℝ⟨ +ℝ-identityˡ (negℝ (e0 *ℝ h)) ⟩
        negℝ (e0 *ℝ h)
      ≈ℝ⟨ ≈-neg (≈ℝ-sym pair≈) ⟩
        negℝ ((e1 *ℝ h) +ℝ (e1 *ℝ h))
      ≈ℝ⟨ negℝ-+-distrib (e1 *ℝ h) (e1 *ℝ h) ⟩
        negℝ (e1 *ℝ h) +ℝ negℝ (e1 *ℝ h)
      ≈ℝ⟨ ≈ℝ-sym shift ⟩
        n1 +ℝ n1
      ∎ℝ
  in
  ( ( beginℝ≤ sumr
        ≈ℝ⟨ r≈ ⟩≤
          fr +ℝ gr
        ≤ℝ⟨ ≤ℝ-trans step-a
              (≤ℝ-resp-≈ (+ℝ-comm gr (e1 *ℝ h)) ≈ℝ-refl step-b) ⟩
          (e1 *ℝ h) +ℝ (e1 *ℝ h)
        ≈ℝ⟨ pair≈ ⟩≤
          e0 *ℝ h
      ≤ℝ∎ )
  , ( beginℝ≤ n0
        ≈ℝ⟨ lower≈ ⟩≤
          n1 +ℝ n1
        ≤ℝ⟨ bothl ⟩
          fr +ℝ gr
        ≈ℝ⟨ ≈ℝ-sym r≈ ⟩≤
          sumr
      ≤ℝ∎ )
  )

-- A right derivative of a sum is the sum of the right derivatives
-- The radius of the sum at each level is the radius shared by the two
-- summands, whose bounds are stated one level deeper
--
-- 和之右导数是两个右导数之和
-- 和在各层级的半径取两个加项共用的半径，二者的界则在更深一层的层级上陈述
deriv-sum :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg : RealI) (rk : ℕ → ℚ) →
  (∀ k → 0ℚ < rk k) →
  (∀ k → BoundsAt f x 0≤x lf (k1 k) (rk k)) →
  (∀ k → BoundsAt g x 0≤x lg (k1 k) (rk k)) →
  DerivAtʳ-dom (λ y p → f y p +ℝ g y p) x 0≤x (lf +ℝ lg)
deriv-sum f g x 0≤x lf lg rk 0<rk bf bg k =
  ( rk k , 0<rk k ,
    λ h 0<h h<r 0≤x+h →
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
        sum-sides k h fr gr sumr (sum-res fa fb ga gb lf lg h)
          (proj₁ (bf k h 0<h h<r 0≤x+h))
          (proj₁ (bg k h 0<h h<r 0≤x+h))
          (proj₂ (bf k h 0<h h<r 0≤x+h))
          (proj₂ (bg k h 0<h h<r 0≤x+h)) )

------------------------------------------------------------------------
-- Negation and the order, and the negation law

-- The residual of a negated function is the negation of its residual
-- Both sides are brought to the common form of the negated shift plus
-- the prediction, the left side through double negation and the right
-- side through the distribution of the negation over the bracket
--
-- 取负后的函数的残差是其残差的取负
-- 两侧都归到「取负的移动量加预测」这一共同形式，左侧经双重取负，右侧经
-- 取负对括号的分配
res-neg : (fa fb l h : RealI) →
  ((negℝ fa -ℝ negℝ fb) -ℝ ((negℝ l) *ℝ h))
  ≈ℝ negℝ ((fa -ℝ fb) -ℝ (l *ℝ h))
res-neg fa fb l h =
  let
    c1 : ((negℝ fa) +ℝ negℝ (negℝ fb)) +ℝ negℝ ((negℝ l) *ℝ h)
       ≈ℝ ((negℝ fa) +ℝ fb) +ℝ negℝ ((negℝ l) *ℝ h)
    c1 = +ℝ-cong (+ℝ-cong ≈ℝ-refl (negℝ-negℝ fb)) ≈ℝ-refl

    c2 : negℝ ((negℝ l) *ℝ h) ≈ℝ negℝ (negℝ (l *ℝ h))
    c2 = ≈-neg (≈ℝ-sym (negℝ-*ℝ l h))

    c3 : ((negℝ fa) +ℝ fb) +ℝ negℝ (negℝ (l *ℝ h))
       ≈ℝ ((negℝ fa) +ℝ fb) +ℝ (l *ℝ h)
    c3 = +ℝ-cong ≈ℝ-refl (negℝ-negℝ (l *ℝ h))

    left : ((negℝ fa) +ℝ negℝ (negℝ fb)) +ℝ negℝ ((negℝ l) *ℝ h)
         ≈ℝ ((negℝ fa) +ℝ fb) +ℝ (l *ℝ h)
    left = ≈ℝ-trans c1 (≈ℝ-trans (+ℝ-cong ≈ℝ-refl c2) c3)

    d1 : negℝ ((fa +ℝ negℝ fb) +ℝ negℝ (l *ℝ h))
       ≈ℝ negℝ (fa +ℝ negℝ fb) +ℝ negℝ (negℝ (l *ℝ h))
    d1 = negℝ-+-distrib (fa +ℝ negℝ fb) (negℝ (l *ℝ h))

    d2 : negℝ (fa +ℝ negℝ fb) ≈ℝ (negℝ fa) +ℝ fb
    d2 = ≈ℝ-trans (negℝ-+-distrib fa (negℝ fb))
           (+ℝ-cong ≈ℝ-refl (negℝ-negℝ fb))

    d3 : (negℝ (fa +ℝ negℝ fb) +ℝ negℝ (negℝ (l *ℝ h)))
       ≈ℝ ((negℝ fa) +ℝ fb) +ℝ (l *ℝ h)
    d3 = ≈ℝ-trans (+ℝ-cong d2 ≈ℝ-refl)
           (+ℝ-cong ≈ℝ-refl (negℝ-negℝ (l *ℝ h)))

    right : negℝ ((fa +ℝ negℝ fb) +ℝ negℝ (l *ℝ h))
          ≈ℝ ((negℝ fa) +ℝ fb) +ℝ (l *ℝ h)
    right = ≈ℝ-trans d1 d3
  in
    ≈ℝ-trans left (≈ℝ-sym right)

-- Local bounds for a negated function
-- The two halves exchange their roles: the lower bound of the function
-- becomes the upper bound of its negation, and the zero prefix of the
-- negated precision is cancelled on the way
--
-- 取负后函数的局部界
-- 两侧互换角色：原函数的下界成为取负后函数的上界，被取负的精度在途中消去
-- 零前缀
neg-bounds : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l : RealI) (n : ℕ) (r : ℚ) →
  BoundsAt f x 0≤x l n r →
  BoundsAt (λ y p → negℝ (f y p)) x 0≤x (negℝ l) n r
neg-bounds f x 0≤x l n r bf h 0<h h<r 0≤x+h =
  let
    fa : RealI
    fa = f (x +ℝ h) 0≤x+h

    fb : RealI
    fb = f x 0≤x

    ef : RealI
    ef = embedℚ (ε n) *ℝ h

    n0 : RealI
    n0 = 0ℝ -ℝ ef

    resf : RealI
    resf = (fa -ℝ fb) -ℝ (l *ℝ h)

    resg : RealI
    resg = ((negℝ fa -ℝ negℝ fb) -ℝ ((negℝ l) *ℝ h))

    same : resg ≈ℝ negℝ resf
    same = res-neg fa fb l h

    negn0 : negℝ n0 ≈ℝ ef
    negn0 = ≈ℝ-trans (negℝ-+-distrib 0ℝ (negℝ ef))
              (≈ℝ-trans (+ℝ-cong ≈ℝ-refl (negℝ-negℝ ef))
                (≈ℝ-trans (+ℝ-cong negℝ-0ℝ ≈ℝ-refl)
                  (+ℝ-identityˡ ef)))

    upper : resg ≤ℝ ef
    upper =
      beginℝ≤ resg
        ≈ℝ⟨ same ⟩≤
          negℝ resf
        ≤ℝ⟨ ≤ℝ-neg (proj₂ (bf h 0<h h<r 0≤x+h)) ⟩
          negℝ n0
        ≈ℝ⟨ negn0 ⟩≤
          ef
      ≤ℝ∎

    lower : n0 ≤ℝ resg
    lower =
      beginℝ≤ n0
        ≈ℝ⟨ +ℝ-identityˡ (negℝ ef) ⟩≤
          negℝ ef
        ≤ℝ⟨ ≤ℝ-neg (proj₁ (bf h 0<h h<r 0≤x+h)) ⟩
          negℝ resf
        ≈ℝ⟨ ≈ℝ-sym same ⟩≤
          resg
      ≤ℝ∎
  in
    (upper , lower)

-- A negated function has the negated right derivative
--
-- 取负后的函数有取负的右导数
deriv-neg :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l : RealI) (rk : ℕ → ℚ) →
  (∀ k → 0ℚ < rk k) →
  (∀ k → BoundsAt f x 0≤x l k (rk k)) →
  DerivAtʳ-dom (λ y p → negℝ (f y p)) x 0≤x (negℝ l)
deriv-neg f x 0≤x l rk 0<rk bf k =
  ( rk k , 0<rk k ,
    λ h 0<h h<r 0≤x+h →
      neg-bounds f x 0≤x l k (rk k) (bf k) h 0<h h<r 0≤x+h )

-- A difference of two right derivatives is the difference of the two
-- The sum law is applied to the negation of the subtrahend, whose bounds
-- sit one level deeper, exactly where the sum law asks for them
--
-- 两个右导数之差是二者之差
-- 和律作用于减数的取负，其界位于更深一层的层级，正是和律所求的位置
deriv-diff :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg : RealI) (rk : ℕ → ℚ) →
  (∀ k → 0ℚ < rk k) →
  (∀ k → BoundsAt f x 0≤x lf (k1 k) (rk k)) →
  (∀ k → BoundsAt g x 0≤x lg (k1 k) (rk k)) →
  DerivAtʳ-dom (λ y p → f y p -ℝ g y p) x 0≤x (lf -ℝ lg)
deriv-diff f g x 0≤x lf lg rk 0<rk bf bg =
  deriv-sum f (λ y p → negℝ (g y p)) x 0≤x lf (negℝ lg) rk 0<rk bf
    (λ j → neg-bounds g x 0≤x lg (k1 j) (rk j) (bg j))

------------------------------------------------------------------------
-- Multiplication by a constant
--
-- 常数倍

-- The residual of a constant multiple is the multiple of the residual
--
-- 常数倍的残差是残差的常数倍
const-res : (c fa fb l h : RealI) →
  ((c *ℝ fa -ℝ c *ℝ fb) -ℝ ((c *ℝ l) *ℝ h))
  ≈ℝ c *ℝ ((fa -ℝ fb) -ℝ (l *ℝ h))
const-res c fa fb l h =
  let
    a : c *ℝ fa +ℝ negℝ (c *ℝ fb) ≈ℝ c *ℝ fa +ℝ c *ℝ (negℝ fb)
    a = +ℝ-cong ≈ℝ-refl (≈ℝ-sym (mul-neg c fb))

    b : c *ℝ fa +ℝ c *ℝ (negℝ fb) ≈ℝ c *ℝ (fa +ℝ negℝ fb)
    b = ≈ℝ-sym (*ℝ-distribˡ-+ c fa (negℝ fb))

    s1 : c *ℝ (fa -ℝ fb) +ℝ negℝ ((c *ℝ l) *ℝ h)
       ≈ℝ c *ℝ (fa -ℝ fb) +ℝ negℝ (c *ℝ (l *ℝ h))
    s1 = +ℝ-cong ≈ℝ-refl (≈-neg (*ℝ-assoc c l h))

    s2 : c *ℝ (fa -ℝ fb) +ℝ negℝ (c *ℝ (l *ℝ h))
       ≈ℝ c *ℝ (fa -ℝ fb) +ℝ c *ℝ negℝ (l *ℝ h)
    s2 = +ℝ-cong ≈ℝ-refl (≈ℝ-sym (mul-neg c (l *ℝ h)))

    s3 : c *ℝ (fa -ℝ fb) +ℝ c *ℝ negℝ (l *ℝ h)
       ≈ℝ c *ℝ ((fa -ℝ fb) +ℝ negℝ (l *ℝ h))
    s3 = ≈ℝ-sym (*ℝ-distribˡ-+ c (fa -ℝ fb) (negℝ (l *ℝ h)))
  in
  beginℝ
    (c *ℝ fa -ℝ c *ℝ fb) -ℝ ((c *ℝ l) *ℝ h)
  ≈ℝ⟨ +ℝ-cong (≈ℝ-trans a b) ≈ℝ-refl ⟩
    c *ℝ (fa -ℝ fb) +ℝ negℝ ((c *ℝ l) *ℝ h)
  ≈ℝ⟨ s1 ⟩
    c *ℝ (fa -ℝ fb) +ℝ negℝ (c *ℝ (l *ℝ h))
  ≈ℝ⟨ s2 ⟩
    c *ℝ (fa -ℝ fb) +ℝ c *ℝ negℝ (l *ℝ h)
  ≈ℝ⟨ s3 ⟩
    c *ℝ ((fa -ℝ fb) -ℝ (l *ℝ h))
  ∎ℝ

-- A nonnegative factor scales the derivative and its bounds
--
-- 非负因子缩放导数及其界
deriv-const-mul :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l c : RealI) (0≤c : 0ℝ ≤ℝ c) →
  DerivAtʳ-dom f x 0≤x l →
  DerivAtʳ-dom (λ y p → c *ℝ f y p) x 0≤x (c *ℝ l)
deriv-const-mul f x 0≤x l c 0≤c df k =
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

    dj = df j

    r : ℚ
    r = proj₁ dj

    0<r : 0ℚ < r
    0<r = proj₁ (proj₂ dj)

    bd = proj₂ (proj₂ dj)
  in
    r , 0<r ,
      (λ h 0<h h<d 0≤x+h →
        let
          0≤h : 0ℝ ≤ℝ h
          0≤h = <⇒≤ℝ 0<h

          resf : RealI
          resf = (f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)

          shape : ((c *ℝ f (x +ℝ h) 0≤x+h -ℝ c *ℝ f x 0≤x) -ℝ ((c *ℝ l) *ℝ h))
                ≈ℝ c *ℝ resf
          shape = const-res c (f (x +ℝ h) 0≤x+h) (f x 0≤x) l h

          bounds = bd h 0<h h<d 0≤x+h

          up0 : c *ℝ resf ≤ℝ embedℚ (ε k) *ℝ h
          up0 = scale-upper c 0≤c k j h resf 0≤h sc≤ (proj₁ bounds)

          up : ((c *ℝ f (x +ℝ h) 0≤x+h -ℝ c *ℝ f x 0≤x) -ℝ ((c *ℝ l) *ℝ h))
             ≤ℝ embedℚ (ε k) *ℝ h
          up = ≤ℝ-resp-≈ (≈ℝ-sym shape) ≈ℝ-refl up0

          dn0 : (0ℝ -ℝ embedℚ (ε k) *ℝ h) ≤ℝ c *ℝ resf
          dn0 = scale-lower c 0≤c k j h resf 0≤h sc≤ (proj₂ bounds)

          dn : (0ℝ -ℝ embedℚ (ε k) *ℝ h)
             ≤ℝ ((c *ℝ f (x +ℝ h) 0≤x+h -ℝ c *ℝ f x 0≤x) -ℝ ((c *ℝ l) *ℝ h))
          dn = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym shape) dn0
        in
          up , dn)

------------------------------------------------------------------------
-- Transporting the derivative value
--
-- 搬运导数值

-- The predicted term of the residual may be replaced by an equal point
--
-- 残差中的预测项可以用等价的点替换
deriv-cong : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l l' : RealI) → l ≈ℝ l' →
  DerivAtʳ-dom f x 0≤x l → DerivAtʳ-dom f x 0≤x l'
deriv-cong f x 0≤x l l' l≈l' df k =
  let
    d : ℚ
    d = proj₁ (df k)

    0<d : 0ℚ < d
    0<d = proj₁ (proj₂ (df k))

    bd = proj₂ (proj₂ (df k))
  in
    d , 0<d ,
      (λ h 0<h h<d 0≤x+h →
        let
          res1 : RealI
          res1 = (f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)

          res2 : RealI
          res2 = (f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l' *ℝ h)

          lh≈ : l *ℝ h ≈ℝ l' *ℝ h
          lh≈ = *ℝ-cong l≈l' ≈ℝ-refl

          shape : res1 ≈ℝ res2
          shape = +ℝ-cong ≈ℝ-refl (≈-neg lh≈)

          bounds = bd h 0<h h<d 0≤x+h

          up : res2 ≤ℝ embedℚ (ε k) *ℝ h
          up = ≤ℝ-resp-≈ shape ≈ℝ-refl (proj₁ bounds)

          dn : (0ℝ -ℝ embedℚ (ε k) *ℝ h) ≤ℝ res2
          dn = ≤ℝ-resp-≈ ≈ℝ-refl shape (proj₂ bounds)
        in
          up , dn)

-- The derivative is unchanged when the function is replaced pointwise
-- Both sides of the residual are moved by the pointwise equality, the
-- prediction is common to both, and the bounds are transported
--
-- 函数逐点替换时导数不变
-- 残差两端由逐点等式搬运，预测项为二者共有，界随之搬运
deriv-fun-cong :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l : RealI) → (∀ y p → f y p ≈ℝ g y p) →
  DerivAtʳ-dom f x 0≤x l → DerivAtʳ-dom g x 0≤x l
deriv-fun-cong f g x 0≤x l f≈g df k =
  let
    d : ℚ
    d = proj₁ (df k)

    0<d : 0ℚ < d
    0<d = proj₁ (proj₂ (df k))

    bd = proj₂ (proj₂ (df k))
  in
    d , 0<d ,
      (λ h 0<h h<d 0≤x+h →
        let
          resf : RealI
          resf = (f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)

          resg : RealI
          resg = (g (x +ℝ h) 0≤x+h -ℝ g x 0≤x) -ℝ (l *ℝ h)

          shape : resf ≈ℝ resg
          shape = +ℝ-cong (+ℝ-cong (f≈g (x +ℝ h) 0≤x+h) (≈-neg (f≈g x 0≤x))) ≈ℝ-refl

          bounds = bd h 0<h h<d 0≤x+h

          up : resg ≤ℝ embedℚ (ε k) *ℝ h
          up = ≤ℝ-resp-≈ shape ≈ℝ-refl (proj₁ bounds)

          dn : (0ℝ -ℝ embedℚ (ε k) *ℝ h) ≤ℝ resg
          dn = ≤ℝ-resp-≈ ≈ℝ-refl shape (proj₂ bounds)
        in
          up , dn)

-- A nonpositive factor is handled by negating twice
-- The factor is written as a negation, the negation law flips the
-- derivative back, and the pointwise reading is matched at the end
--
-- 非正因子经两次取负处理
-- 因子先写成取负形式，取负律把导数翻回来，最后对齐逐点读法
deriv-const-mul-neg :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l c : RealI) (c≤0 : c ≤ℝ 0ℝ) →
  DerivAtʳ-dom f x 0≤x l →
  DerivAtʳ-dom (λ y p → c *ℝ f y p) x 0≤x (c *ℝ l)
deriv-const-mul-neg f x 0≤x l c c≤0 df =
  let
    d : RealI
    d = negℝ c

    0≤d : 0ℝ ≤ℝ d
    0≤d = ≤ℝ-resp-≈ negℝ-0ℝ ≈ℝ-refl (≤ℝ-neg c≤0)

    dm : DerivAtʳ-dom (λ y p → d *ℝ f y p) x 0≤x (d *ℝ l)
    dm = deriv-const-mul f x 0≤x l d 0≤d df

    ng : DerivAtʳ-dom (λ y p → negℝ ((λ z q → d *ℝ f z q) y p)) x 0≤x (negℝ (d *ℝ l))
    ng = deriv-neg (λ z q → d *ℝ f z q) x 0≤x (d *ℝ l)
           (λ k → proj₁ (dm k)) (λ k → proj₁ (proj₂ (dm k))) (λ k → proj₂ (proj₂ (dm k)))

    pt : ∀ y p → negℝ (d *ℝ f y p) ≈ℝ c *ℝ f y p
    pt y p = ≈ℝ-trans (negℝ-*ℝ d (f y p)) (*ℝ-cong (negℝ-negℝ c) ≈ℝ-refl)

    fd : DerivAtʳ-dom (λ y p → c *ℝ f y p) x 0≤x (negℝ (d *ℝ l))
    fd = deriv-fun-cong (λ y p → negℝ (d *ℝ f y p)) (λ y p → c *ℝ f y p)
           x 0≤x (negℝ (d *ℝ l)) pt ng
  in
    deriv-cong (λ y p → c *ℝ f y p) x 0≤x (negℝ (d *ℝ l)) (c *ℝ l)
      (≈ℝ-trans (negℝ-*ℝ d l) (*ℝ-cong (negℝ-negℝ c) ≈ℝ-refl)) fd

------------------------------------------------------------------------
-- The sum law from two derivatives
--
-- 由两个导数直接给出的和律

-- The radius of the sum at each level is the smaller of the two radii
-- of the summands, so both summands keep their own moduli
-- The bounds of each summand are then narrowed onto that radius
--
-- 和在各层级的半径取两个加项半径中较小者，故两个加项各自保留自己的模数
-- 随后把各加项的界收窄到该半径上
deriv-sum-dom :
  (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg : RealI) →
  DerivAtʳ-dom f x 0≤x lf → DerivAtʳ-dom g x 0≤x lg →
  DerivAtʳ-dom (λ y p → f y p +ℝ g y p) x 0≤x (lf +ℝ lg)
deriv-sum-dom f g x 0≤x lf lg df dg =
  let
    mn : (k : ℕ) → Σ ℚ (λ d → ((0ℚ < d) × (d ≤ proj₁ (df (k1 k))))
                            × (d ≤ proj₁ (dg (k1 k))))
    mn k = rat-min (proj₁ (df (k1 k))) (proj₁ (dg (k1 k)))
             (proj₁ (proj₂ (df (k1 k)))) (proj₁ (proj₂ (dg (k1 k))))

    rk : ℕ → ℚ
    rk k = proj₁ (mn k)

    0<rk : ∀ k → 0ℚ < rk k
    0<rk k = proj₁ (proj₁ (proj₂ (mn k)))

    rk≤f : ∀ k → rk k ≤ proj₁ (df (k1 k))
    rk≤f k = proj₂ (proj₁ (proj₂ (mn k)))

    rk≤g : ∀ k → rk k ≤ proj₁ (dg (k1 k))
    rk≤g k = proj₂ (proj₂ (mn k))

    bf : ∀ k → BoundsAt f x 0≤x lf (k1 k) (rk k)
    bf k = narrow-bounds f x 0≤x lf (k1 k) (rk k) df
             (embedℚ-≤ (rk k) (proj₁ (df (k1 k))) (rk≤f k))

    bg : ∀ k → BoundsAt g x 0≤x lg (k1 k) (rk k)
    bg k = narrow-bounds g x 0≤x lg (k1 k) (rk k) dg
             (embedℚ-≤ (rk k) (proj₁ (dg (k1 k))) (rk≤g k))
  in
    deriv-sum f g x 0≤x lf lg rk 0<rk bf bg

------------------------------------------------------------------------
-- Negation, difference and linear combinations from derivatives
--
-- 由导数直接给出的取负、差与线性组合

-- A derivative of a negated function is the negation of the derivative
-- The bounds are taken at the summand's own radius, so no narrowing is
-- needed
--
-- 取负后的函数的导数是被取负的导数
-- 界取在被加项自身的半径上，故不必收窄
deriv-neg-dom : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (l : RealI) →
  DerivAtʳ-dom f x 0≤x l →
  DerivAtʳ-dom (λ y p → negℝ (f y p)) x 0≤x (negℝ l)
deriv-neg-dom f x 0≤x l df =
  let
    rk : ℕ → ℚ
    rk k = proj₁ (df k)

    0<rk : ∀ k → 0ℚ < rk k
    0<rk k = proj₁ (proj₂ (df k))

    bf : ∀ k → BoundsAt f x 0≤x l k (rk k)
    bf k = narrow-bounds f x 0≤x l k (rk k) df ≤ℝ-refl
  in
    deriv-neg f x 0≤x l rk 0<rk bf

-- A difference of two differentiable functions is differentiable
--
-- 两个可微函数之差可微
deriv-diff-dom : (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg : RealI) →
  DerivAtʳ-dom f x 0≤x lf → DerivAtʳ-dom g x 0≤x lg →
  DerivAtʳ-dom (λ y p → f y p -ℝ g y p) x 0≤x (lf -ℝ lg)
deriv-diff-dom f g x 0≤x lf lg df dg =
  deriv-sum-dom f (λ y p → negℝ (g y p)) x 0≤x lf (negℝ lg) df
    (deriv-neg-dom g x 0≤x lg dg)

-- A nonnegative linear combination of two differentiable functions is
-- differentiable, with the same combination of the slopes
--
-- 两个可微函数的非负线性组合可微，斜率作同样的组合
deriv-lin-comb : (f g : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI)
  (0≤x : 0ℝ ≤ℝ x) (lf lg a b : RealI) (0≤a : 0ℝ ≤ℝ a)
  (0≤b : 0ℝ ≤ℝ b) →
  DerivAtʳ-dom f x 0≤x lf → DerivAtʳ-dom g x 0≤x lg →
  DerivAtʳ-dom (λ y p → (a *ℝ f y p) +ℝ (b *ℝ g y p)) x 0≤x
    ((a *ℝ lf) +ℝ (b *ℝ lg))
deriv-lin-comb f g x 0≤x lf lg a b 0≤a 0≤b df dg =
  deriv-sum-dom (λ y p → a *ℝ f y p) (λ y p → b *ℝ g y p) x 0≤x
    (a *ℝ lf) (b *ℝ lg)
    (deriv-const-mul f x 0≤x lf a 0≤a df)
    (deriv-const-mul g x 0≤x lg b 0≤b dg)
