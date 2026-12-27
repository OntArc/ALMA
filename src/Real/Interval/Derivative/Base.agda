------------------------------------------------------------------------
-- The base layer of one-sided derivatives: core, domain, precision and bounds
--
-- 单侧导数的基座：核心速率形、定义域、精度与界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Base where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; suc) renaming (_*_ to _*ℕ_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (1ℚ)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _*_; _⊔_)
open import Data.Rational.Properties using (<⇒≤; p≤p⊔q; ⊔-comm; <-cmp; ≤-refl)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; _≡_)

open import Base.RationalRing using (0<1)
open import Real using (ε; 0<ε; ε-half)
open import Real.Archimedean using (rat-shrink)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (x-ℝx; negℝ-0ℝ; +ℝ-identityˡ; +ℝ-identityʳ; +ℝ-comm; +ℝ-assoc)
open import Real.Interval.Continuity using (0<embedℚ)
open import Real.Interval.DensityArch using (dense)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Embed using (embedℚ-+; embedℚ-*; 0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-zeroˡ; *ℝ-identityˡ; *ℝ-comm; *ℝ-assoc)
open import Real.Interval.Mul.Order using
  (≈-neg; +ℝ-cong; pos*pos; ≈-<-respʳ; *ℝ-≤-mono; negℝ-*ℝ; *ℝ-neg)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLaws using (<-neg; ≈-<-resp; <-+mono)
open import Real.Interval.OrderLe using
  (<⇒≤ℝ; ≈⇒≤ℝ; ≤ℝ-resp-≈; sub-pos-lt; ≤ℝ-refl; ≤ℝ-self-add; ≤ℝ-neg
  ; <-≤ℝ-trans)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)

------------------------------------------------------------------------
-- The residual of the linear prediction
--
-- 线性预测的残差

-- The gap between the actual increment of `f` and the slope times the
-- increment. Every comparison about a derivative is a bound on this
-- single expression, so it gets a name of its own.
--
-- `f` 的实际增量与斜率乘增量之差。关于导数的每个比较都是对这个单一表达式
-- 的界，故给它一个名字。
deriv-error : (f : RealI → RealI) (x l h : RealI) → RealI
deriv-error f x l h = (f (x +ℝ h) -ℝ f x) -ℝ (l *ℝ h)

------------------------------------------------------------------------
-- The right derivative
--
-- 右导数

-- A slope `l` is a right derivative of `f` at `x` when, at every level
-- `k`, some positive radius `d` makes every positive increment below `d`
-- bound the residual `deriv-error f x l h` in absolute value by the
-- tolerance `ε k * h`
-- The tolerance is proportional to the increment, so the bound carries
-- the rate rather than an absolute error, which is what pins `l` down
-- Only right-hand increments occur, because the exponential of this
-- library lives on the non-negative half-line.
--
-- 斜率 `l` 是 `f` 在 `x` 处的右导数，指：对每个层级 `k`，存在正半径 `d`，
-- 使得所有小于 `d` 的正增量都把残差 `deriv-error f x l h` 的绝对值压在
-- 容差 `ε k * h` 之内
-- 容差与增量成正比，故这个界携带的是速率而不是绝对误差，正是它把 `l`
-- 唯一确定。这里只取右增量，因为本库的指数定义在非负半轴上。
DerivAtʳ : (f : RealI → RealI) (x l : RealI) → Set
DerivAtʳ f x l =
  ∀ k → Σ ℚ (λ d → (0ℚ < d) ×
    ∀ h → (0ℝ <ℝ h) → (h <ℝ embedℚ d) →
      (deriv-error f x l h ≤ℝ embedℚ (ε k) *ℝ h)
      × ((0ℝ -ℝ (embedℚ (ε k) *ℝ h)) ≤ℝ deriv-error f x l h))

------------------------------------------------------------------------
-- The error of a constant map
--
-- 常值映射的误差

-- The residual of a constant map with zero slope is zero
-- The two subtractions collapse to `0ℝ +ℝ 0ℝ` once each factor is
-- replaced by its value.
--
-- 常值映射在零斜率下的残差为零
-- 两个因子各自换成其值后，两次减法收缩为 `0ℝ +ℝ 0ℝ`。
deriv-const-err : (c h : RealI) →
  ((c -ℝ c) -ℝ (0ℝ *ℝ h)) ≈ℝ 0ℝ
deriv-const-err c h =
  beginℝ
    (c -ℝ c) -ℝ (0ℝ *ℝ h)
  ≈ℝ⟨ +ℝ-cong (x-ℝx c) (≈-neg (*ℝ-zeroˡ h)) ⟩
    0ℝ +ℝ negℝ 0ℝ
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-0ℝ) ⟩
    0ℝ +ℝ 0ℝ
  ≈ℝ⟨ +ℝ-identityˡ 0ℝ ⟩
    0ℝ
  ∎ℝ

-- The upper side of the error bound
-- The error is zero and the tolerance is non-negative, so the comparison
-- holds once the error is replaced by zero.
--
-- 误差界的上侧
-- 误差为零、容差非负，故把误差换成零后比较即成立。
deriv-const-upper : (c h E : RealI) → 0ℝ <ℝ (E *ℝ h) →
  ((c -ℝ c) -ℝ (0ℝ *ℝ h)) ≤ℝ (E *ℝ h)
deriv-const-upper c h E 0<E*h =
  beginℝ≤ ((c -ℝ c) -ℝ (0ℝ *ℝ h))
    ≈ℝ⟨ deriv-const-err c h ⟩≤
      0ℝ
    ≤ℝ⟨ <⇒≤ℝ 0<E*h ⟩
      E *ℝ h
  ≤ℝ∎

-- The lower side of the error bound
-- The negative tolerance lies strictly below `0ℝ`, and the error is
-- `0ℝ`, so the comparison survives the replacement of the right end.
--
-- 误差界的下侧
-- 负容差严格低于 `0ℝ`，而误差就是 `0ℝ`，故把右端换成误差后比较仍成立。
deriv-const-lower : (c h E : RealI) → 0ℝ <ℝ (E *ℝ h) →
  (0ℝ -ℝ (E *ℝ h)) ≤ℝ ((c -ℝ c) -ℝ (0ℝ *ℝ h))
deriv-const-lower c h E 0<E*h =
  beginℝ≤ (0ℝ -ℝ (E *ℝ h))
    ≤ℝ⟨ <⇒≤ℝ (sub-pos-lt 0ℝ (E *ℝ h) 0<E*h) ⟩
      0ℝ
    ≈ℝ⟨ ≈ℝ-sym (deriv-const-err c h) ⟩≤
      ((c -ℝ c) -ℝ (0ℝ *ℝ h))
  ≤ℝ∎

------------------------------------------------------------------------
-- Constant maps have zero right derivative
--
-- 常值映射的右导数为零

-- Every constant map has right derivative `0ℝ` at every point, at every
-- level
-- The radius is the level's own `ε k`, the product `0ℝ *ℝ h` is zero,
-- and `E *ℝ h` is the tolerance of that level scaled by the increment.
--
-- 任何常值映射在任何点、任何层级都以 `0ℝ` 为右导数
-- 半径取该层级自身的 `ε k`，积 `0ℝ *ℝ h` 为零，`E *ℝ h` 则是该层级容差
-- 按增量缩放的结果。
deriv-const : (c x : RealI) → DerivAtʳ (λ _ → c) x 0ℝ
deriv-const c x k =
  let
    E : RealI
    E = embedℚ (ε k)

    0<E : 0ℝ <ℝ E
    0<E = 0<embedℚ (ε k) (0<ε k)
  in ε k , 0<ε k ,
     λ h 0<h _ →
       let
         0<E*h : 0ℝ <ℝ (E *ℝ h)
         0<E*h = pos*pos E h 0<E 0<h
       in deriv-const-upper c h E 0<E*h
          , deriv-const-lower c h E 0<E*h

------------------------------------------------------------------------
-- The identity map has right derivative one
--
-- 恒等映射的右导数为壹

-- The increment added to the base point cancels against it, so the
-- increment of the identity map is the increment itself.
--
-- 加在基点上的增量会与之相消，故恒等映射的增量就是增量本身。
add-sub-self : (x h : RealI) → (x +ℝ h) -ℝ x ≈ℝ h
add-sub-self x h =
  beginℝ
    (x +ℝ h) -ℝ x
  ≈ℝ⟨ +ℝ-cong (+ℝ-comm x h) ≈ℝ-refl ⟩
    (h +ℝ x) +ℝ negℝ x
  ≈ℝ⟨ +ℝ-assoc h x (negℝ x) ⟩
    h +ℝ (x +ℝ negℝ x)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (x-ℝx x) ⟩
    h +ℝ 0ℝ
  ≈ℝ⟨ +ℝ-identityʳ h ⟩
    h
  ∎ℝ

-- The slope term of the identity map is also the increment, so the
-- residual is `h - h`.
--
-- 恒等映射的斜率项同样是增量，故残差为 `h - h`。
deriv-id-err : (x h : RealI) → deriv-error (λ y → y) x 1ℝ h ≈ℝ 0ℝ
deriv-id-err x h =
  beginℝ
    deriv-error (λ y → y) x 1ℝ h
  ≈ℝ⟨ +ℝ-cong (add-sub-self x h) (≈-neg (*ℝ-identityˡ h)) ⟩
    h +ℝ negℝ h
  ≈ℝ⟨ x-ℝx h ⟩
    0ℝ
  ∎ℝ

-- Hence the identity map has right derivative `1ℝ` at every point, with
-- the same level-wise radius as a constant map.
--
-- 于是恒等映射在每点都以 `1ℝ` 为右导数，半径与常值映射逐层级相同。
deriv-id : (x : RealI) → DerivAtʳ (λ y → y) x 1ℝ
deriv-id x k =
  let
    E : RealI
    E = embedℚ (ε k)

    0<E : 0ℝ <ℝ E
    0<E = 0<embedℚ (ε k) (0<ε k)
  in ε k , 0<ε k ,
     λ h 0<h _ →
       let
         0<E*h : 0ℝ <ℝ (E *ℝ h)
         0<E*h = pos*pos E h 0<E 0<h
       in ≤ℝ-trans (≈⇒≤ℝ (deriv-id-err x h)) (<⇒≤ℝ 0<E*h)
          , ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (deriv-id-err x h))
              (<⇒≤ℝ (sub-pos-lt 0ℝ (E *ℝ h) 0<E*h))

------------------------------------------------------------------------
-- The right derivative inside a domain
--
-- 定义域内的右导数

-- A partial function needs a proof of membership at every point where it
-- is evaluated, so the moved point carries its proof as a parameter
-- The residual is written inline rather than through a defined
-- subtraction: a defined residual is closed under `RealI`, so Agda has to
-- unfold it to expose the two endpoints of the comparison, and that
-- unfolding would drag the cut itself into every comparison
-- The membership proof stays a variable for the same reason.
--
-- 偏函数在每一处被求值的点上都需要成员证明，故被移动的那个点把它的证明作为
-- 参数携带。
-- 残差直接写出而不经定义过的减法：定义过的残差对 `RealI` 封闭，Agda 必须
-- 展开它才能露出比较的两端，而这种展开会把割本身拖进每一次比较。
-- 成员证明保持为变量，也是同一个理由。
DerivAtʳ-dom : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
               (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l : RealI) → Set
DerivAtʳ-dom f x 0≤x l =
  ∀ k → Σ ℚ (λ d → (0ℚ < d) ×
    ∀ h (0<h : 0ℝ <ℝ h) (h<d : h <ℝ embedℚ d)
      (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
        ( ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) ≤ℝ embedℚ (ε k) *ℝ h )
        × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ h)) ≤ℝ ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) ) )

------------------------------------------------------------------------
-- The left derivative inside a domain
--
-- 定义域内的左导数

-- The left derivative is the mirror image: the increments are negative,
-- the moved point carries its own membership proof, and the tolerance is
-- proportional to the size of the increment, `ε k * (-h)`.
--
-- 左导数是镜像的读法：增量取负，被移动的点自带成员证明，容差与增量的大小
-- 成正比，即 `ε k * (-h)`。
DerivAtˡ-dom : (f : (h : RealI) → h <ℝ 0ℝ → RealI)
               (c l : RealI) → Set
DerivAtˡ-dom f c l =
  ∀ k → Σ ℚ (λ d → (0ℚ < d) ×
    ∀ h (h<0 : h <ℝ 0ℝ) (h>negd : negℝ h <ℝ embedℚ d) →
      ( ((f h h<0 -ℝ c) -ℝ (l *ℝ h)) ≤ℝ embedℚ (ε k) *ℝ negℝ h )
      × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ negℝ h))
          ≤ℝ ((f h h<0 -ℝ c) -ℝ (l *ℝ h)) ) )

------------------------------------------------------------------------
-- The size of a signed increment
--
-- 带符号增量的大小

-- The size of an increment is the increment itself on the positive half
-- and its negation on the negative half: the sign is data, so the size is
-- computed by case rather than decided by a test.
--
-- 增量的大小在正半轴取增量本身，在负半轴取其取负值：符号作为数据传入，故大小
-- 由分支算出而不由判定得出。
incr-size : (h : RealI) → (h <ℝ 0ℝ) ⊎ (0ℝ <ℝ h) → RealI
incr-size h (inj₁ _) = negℝ h
incr-size h (inj₂ _) = h

------------------------------------------------------------------------
-- The two-sided derivative inside a domain
--
-- 定义域内的双侧导数

-- Both sides at once: one radius fixes a punctured neighbourhood, and the
-- increment of either sign is measured against its own size
-- The sign stays data, as everywhere else on the line, because the order
-- of the reals is not decidable
-- The moved point is excluded, since a derivative only constrains the
-- increments around it, and a sign-split domain supplies no value at the
-- point itself.
--
-- 两侧一并处理：一个半径固定住一个穿孔邻域，两种符号的增量各自与自己大小比较。
-- 符号与全直线上的其它定义一样作为数据传入，因为实数序不可判定。
-- 被移动的点不在其中，因为导数只约束它周围的增量，而按符号分域的读法在点
-- 自身处给不出取值。
DerivAt-dom : (f : (h : RealI) → (h <ℝ 0ℝ) ⊎ (0ℝ <ℝ h) → RealI)
              (c l : RealI) → Set
DerivAt-dom f c l =
  ∀ k → Σ ℚ (λ d → (0ℚ < d) ×
    ∀ h (h<d : h <ℝ embedℚ d) (h>negd : negℝ h <ℝ embedℚ d)
      (s : (h <ℝ 0ℝ) ⊎ (0ℝ <ℝ h)) →
      ( ((f h s -ℝ c) -ℝ (l *ℝ h))
          ≤ℝ embedℚ (ε k) *ℝ incr-size h s )
      × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ incr-size h s))
          ≤ℝ ((f h s -ℝ c) -ℝ (l *ℝ h)) ) )

------------------------------------------------------------------------
-- Derivatives at a point inside a domain
--
-- 定义域内一点处的导数

-- Both signs of increment at a point that need not be the origin: the
-- point and its translate carry their own membership proofs, because the
-- domain contains the translate only for small increments, and the
-- tolerance is measured against the size of the increment. The two signs
-- carry their own radius, so that their estimates can come from separate
-- theorems. The sign stays data, and the zero increment is absent, as in
-- the version at the origin.
--
-- 在不必为原点的点处同时处理两种符号的增量：点与其平移各自携带成员证明，
-- 因为定义域只在增量小时才含平移点；容差按增量的大小计。两种符号各带自己
-- 的半径，两侧的估计因此可以来自不同的定理。符号仍作为数据传入，零增量
-- 一如原点处的版本不在其中。
DerivAt-dom-at : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
                 (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l : RealI) → Set
DerivAt-dom-at f x 0≤x l =
  ∀ k → Σ ℚ (λ d⁺ → Σ ℚ (λ d⁻ → (0ℚ < d⁺) × (0ℚ < d⁻) ×
    ∀ h (h<d : h <ℝ embedℚ d⁺) (h>negd : negℝ h <ℝ embedℚ d⁻)
      (s : (h <ℝ 0ℝ) ⊎ (0ℝ <ℝ h))
      (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
      ( ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h))
          ≤ℝ embedℚ (ε k) *ℝ incr-size h s )
      × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ incr-size h s))
          ≤ℝ ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) ) ) )

-- The left-hand derivative at a point inside a domain: the increments are
-- negative, so the tolerance is proportional to their negation.
--
-- 定义域内一点处的左导数：增量为负，故容差与其取负成正比。
DerivAtˡ-dom-at : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
                  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l : RealI) → Set
DerivAtˡ-dom-at f x 0≤x l =
  ∀ k → Σ ℚ (λ d → (0ℚ < d) ×
    ∀ h (h<0 : h <ℝ 0ℝ) (h>negd : negℝ h <ℝ embedℚ d)
      (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
      ( ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h))
          ≤ℝ embedℚ (ε k) *ℝ negℝ h )
      × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ negℝ h))
          ≤ℝ ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) ) )

------------------------------------------------------------------------
-- The left reading is vacuous at the origin
--
-- 左读法在原点处空真

-- At the origin the two hypotheses on the increment cannot hold together:
-- a negative increment moves the point below zero, while the membership
-- proof demands the moved point be non-negative. Every slope therefore
-- satisfies the left reading there, and the punctured two-sided reading
-- above is the one to take at the origin.
--
-- 在原点处关于增量的两个前提不能同时成立：负增量把点移到零以下，而成员证明
-- 要求移动后的点非负。于是任何斜率在该处都满足左读法，原点处应改用上文的穿孔
-- 双侧读法。
deriv-left-at-origin-vacuous : (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (l : RealI)
  → DerivAtˡ-dom-at f 0ℝ ≤ℝ-refl l
deriv-left-at-origin-vacuous f l k =
  1ℚ , 0<1 , λ h h<0 h>negd 0≤0+h →
    ⊥-elim (0≤0+h (≈-<-resp (≈ℝ-sym (+ℝ-identityˡ h)) h<0))

------------------------------------------------------------------------
-- The two-sided reading implies each one-sided reading
--
-- 双侧读法蕴含两种单侧读法

-- The negation of a positive increment is negative, which is what puts a
-- right increment inside the negative radius as well.
--
-- 正增量的取负为负，右增量因此也落在负侧半径之内。
neg-of-pos : (h : RealI) → 0ℝ <ℝ h → negℝ h <ℝ 0ℝ
neg-of-pos h 0<h = ≈-<-respʳ negℝ-0ℝ (<-neg 0ℝ h 0<h)

-- The right-hand reading takes the same radius on both sides, and the
-- estimate of the second summand
--
-- 右导数读法两侧取同一半径，并取第二支的估计。
DerivAt-dom-at⇒ʳ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l : RealI) → DerivAt-dom-at f x 0≤x l → DerivAtʳ-dom f x 0≤x l
DerivAt-dom-at⇒ʳ f x 0≤x l df k =
  proj₁ (df k) , proj₁ (proj₂ (proj₂ (df k))) ,
    (λ h 0<h h<d 0≤x+h →
      proj₂ (proj₂ (proj₂ (proj₂ (df k)))) h h<d
        (<-trans (neg-of-pos h 0<h)
          (0<embedℚ (proj₁ (proj₂ (df k)))
            (proj₁ (proj₂ (proj₂ (proj₂ (df k)))))))
        (inj₂ 0<h) 0≤x+h)

-- The left-hand reading keeps the negative radius; the positive one is
-- not used, and a negative increment is below any positive radius
--
-- 左导数读法保留负侧半径；正侧半径不被使用，而负增量落在任何正半径之下。
DerivAt-dom-at⇒ˡ :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l : RealI) → DerivAt-dom-at f x 0≤x l → DerivAtˡ-dom-at f x 0≤x l
DerivAt-dom-at⇒ˡ f x 0≤x l df k =
  proj₁ (proj₂ (df k)) , proj₁ (proj₂ (proj₂ (proj₂ (df k)))) ,
    (λ h h<0 h>negd 0≤x+h →
      proj₂ (proj₂ (proj₂ (proj₂ (df k)))) h
        (<-trans h<0
          (0<embedℚ (proj₁ (df k)) (proj₁ (proj₂ (proj₂ (df k))))))
        h>negd (inj₁ h<0) 0≤x+h)

------------------------------------------------------------------------
-- The one-sided readings combine into the two-sided one
--
-- 两种单侧读法合成双侧读法

-- The estimate at a given sign, the size of the increment already reduced
-- to that sign: the negative summand gives the left-hand estimate, the
-- positive one the right-hand estimate.
--
-- 给定符号处的估计，增量的大小已按该符号归约：第一支给左导数估计，
-- 第二支给右导数估计。
two-sided-at-goal :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l : RealI) (k : ℕ) (d⁺ d⁻ : ℚ)
  (w₁ : ∀ h (0<h : 0ℝ <ℝ h) (h<d : h <ℝ embedℚ d⁺)
          (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
          ( ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h))
              ≤ℝ embedℚ (ε k) *ℝ h )
          × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ h))
              ≤ℝ ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) ))
  (w₂ : ∀ h (h<0 : h <ℝ 0ℝ) (h>negd : negℝ h <ℝ embedℚ d⁻)
          (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
          ( ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h))
              ≤ℝ embedℚ (ε k) *ℝ negℝ h )
          × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ negℝ h))
              ≤ℝ ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) ))
  (h : RealI) (h<d : h <ℝ embedℚ d⁺) (h>negd : negℝ h <ℝ embedℚ d⁻)
  (s : (h <ℝ 0ℝ) ⊎ (0ℝ <ℝ h))
  (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
  ( ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h))
      ≤ℝ embedℚ (ε k) *ℝ incr-size h s )
  × ( (0ℝ -ℝ (embedℚ (ε k) *ℝ incr-size h s))
      ≤ℝ ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) )
two-sided-at-goal f x 0≤x l k d⁺ d⁻ w₁ w₂ h h<d h>negd (inj₁ h<0) 0≤x+h =
  w₂ h h<0 h>negd 0≤x+h
two-sided-at-goal f x 0≤x l k d⁺ d⁻ w₁ w₂ h h<d h>negd (inj₂ 0<h) 0≤x+h =
  w₁ h 0<h h<d 0≤x+h

-- A right-hand reading at a point and a left-hand reading at the same
-- point give the two-sided reading, each side keeping its own radius.
--
-- 同一点的右导数读法与左导数读法给出双侧读法，两侧各保留自己的半径。
deriv-two-sided :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI) (x : RealI) (0≤x : 0ℝ ≤ℝ x)
  (l : RealI) → DerivAtʳ-dom f x 0≤x l → DerivAtˡ-dom-at f x 0≤x l →
  DerivAt-dom-at f x 0≤x l
deriv-two-sided f x 0≤x l dr dl k =
  proj₁ (dr k) , proj₁ (dl k) ,
  proj₁ (proj₂ (dr k)) , proj₁ (proj₂ (dl k)) ,
    (λ h h<d h>negd s 0≤x+h →
      two-sided-at-goal f x 0≤x l k
        (proj₁ (dr k)) (proj₁ (dl k))
        (proj₂ (proj₂ (dr k))) (proj₂ (proj₂ (dl k)))
        h h<d h>negd s 0≤x+h)

------------------------------------------------------------------------
-- The halving chain of the precision, at the real level
--
-- 精度折半链的实数层面读法

-- Indices of the halving chain: each step doubles the level, so that
-- the precision at `k1 k` is half of the precision at `k`, and so on.
--
-- 折半链的层级：每进一步把层级加倍，故 `k1 k` 处的精度是 `k` 处精度的一半，
-- 依此类推。
k1 : ℕ → ℕ
k1 k = suc (2 *ℕ k)

k2 : ℕ → ℕ
k2 k = suc (2 *ℕ k1 k)

k3 : ℕ → ℕ
k3 k = suc (2 *ℕ k2 k)

-- The chain of embedded precisions, from the top precision down to the
-- deepest one.
--
-- 嵌入后的精度链，从顶层精度直到最深一层。
E0 : ℕ → RealI
E0 k = embedℚ (ε k)

E1 : ℕ → RealI
E1 k = embedℚ (ε (k1 k))

E2 : ℕ → RealI
E2 k = embedℚ (ε (k2 k))

E3 : ℕ → RealI
E3 k = embedℚ (ε (k3 k))

-- Halving at the real level: the two halves of a precision add up to it.
--
-- 实数层面的折半：某精度的两份半数相加回到该精度。
halve-two : (n : ℕ) →
  embedℚ (ε (suc (2 *ℕ n))) +ℝ embedℚ (ε (suc (2 *ℕ n))) ≈ℝ embedℚ (ε n)
halve-two n =
  subst (λ z → embedℚ (ε (suc (2 *ℕ n))) +ℝ embedℚ (ε (suc (2 *ℕ n))) ≈ℝ z)
    (cong embedℚ (ε-half n))
    (≈ℝ-sym (embedℚ-+ (ε (suc (2 *ℕ n))) (ε (suc (2 *ℕ n)))))

-- Halvings up from the third-level precision: two, four and eight copies
-- of it are the second-level, the first-level and the top precisions.
--
-- 从第三层精度向上的折半：它的两份、四份与八份分别是第二层、第一层与顶层精度。
p2 : (k : ℕ) → E3 k +ℝ E3 k ≈ℝ E2 k
p2 k = halve-two (k2 k)

p4 : (k : ℕ) →
  (E3 k +ℝ E3 k) +ℝ (E3 k +ℝ E3 k) ≈ℝ E1 k
p4 k = ≈ℝ-trans (+ℝ-cong (p2 k) (p2 k)) (halve-two (k1 k))

p8 : (k : ℕ) →
  ((E3 k +ℝ E3 k) +ℝ (E3 k +ℝ E3 k))
    +ℝ ((E3 k +ℝ E3 k) +ℝ (E3 k +ℝ E3 k)) ≈ℝ E0 k
p8 k = ≈ℝ-trans (+ℝ-cong (p4 k) (p4 k)) (halve-two k)

-- One halving rung is monotone: the first-level precision lies below the
-- top one.
--
-- 一次折半是单调的：第一层精度低于顶层精度。
E1≤E0 : (k : ℕ) → E1 k ≤ℝ E0 k
E1≤E0 k =
  ≤ℝ-trans
    (≤ℝ-self-add (E1 k) (E1 k)
      (embed-nonNeg (ε (k1 k)) (<⇒≤ (0<ε (k1 k)))))
    (≤ℝ-resp-≈ ≈ℝ-refl (halve-two k) (≤ℝ-refl {E1 k +ℝ E1 k}))

------------------------------------------------------------------------
-- Order facts
--
-- 序事实

-- A point lies strictly below itself plus a positive increment.
--
-- 点严格低于自身加上正增量。
lt-self-add : (x y : RealI) → 0ℝ <ℝ y → x <ℝ x +ℝ y
lt-self-add x y 0<y =
  ≈-<-respʳ (+ℝ-comm y x) (≈-<-resp (+ℝ-identityˡ x) (<-+mono 0ℝ y x 0<y))

-- The ceiling of a point, read off the densified witness.
--
-- 从稠密化得到的见证读出点的有理上界。
rat-above-of : (c : RealI)
               (w : Σ ℚ (λ q → (c <ℝ embedℚ q) × (embedℚ q <ℝ c +ℝ 1ℝ)))
             → Σ ℚ (λ C → c <ℝ embedℚ C)
rat-above-of c (q , c<q , _) = q , c<q

-- A rational strictly above any point.
--
-- 任意点之上严格更大的有理数。
rat-above : (c : RealI) → Σ ℚ (λ C → c <ℝ embedℚ C)
rat-above c = rat-above-of c (dense (lt-self-add c 1ℝ 0ℝ<ℝ1ℝ))

------------------------------------------------------------------------
-- Products and transport
--
-- 积与搬运

-- A difference whose subtrahend is a product is the negated product.
--
-- 减数为乘积的差就是取负后的乘积。
sub-product : (x y : RealI) → (0ℝ -ℝ x *ℝ y) ≈ℝ negℝ x *ℝ y
sub-product x y =
  ≈ℝ-trans (+ℝ-identityˡ (negℝ (x *ℝ y))) (negℝ-*ℝ x y)

-- Pulling a factor out of a negated product, in the direction the lower
-- scaling needs.
--
-- 按下侧缩放所需的方向，把因子从取负的乘积中提出来。
neg-pull : (c d h : RealI) → negℝ (c *ℝ d) *ℝ h ≈ℝ c *ℝ (0ℝ -ℝ d *ℝ h)
neg-pull c d h =
  beginℝ
    negℝ (c *ℝ d) *ℝ h
      ≈ℝ⟨ ≈ℝ-sym (negℝ-*ℝ (c *ℝ d) h) ⟩
    negℝ (c *ℝ d *ℝ h)
      ≈ℝ⟨ ≈-neg (*ℝ-assoc c d h) ⟩
    negℝ (c *ℝ (d *ℝ h))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-neg c (d *ℝ h)) ⟩
    c *ℝ negℝ (d *ℝ h)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (+ℝ-identityˡ (negℝ (d *ℝ h)))) ⟩
    c *ℝ (0ℝ -ℝ d *ℝ h)
  ∎ℝ

-- Transport a bound in either direction with an equality.
--
-- 在等价的两端搬运界。
≈⇒≤-l : (a b : RealI) → a ≈ℝ b → a ≤ℝ b
≈⇒≤-l a b a≈b = ≤ℝ-resp-≈ (≈ℝ-sym a≈b) ≈ℝ-refl (≤ℝ-refl {b})

------------------------------------------------------------------------
-- A tolerance level that absorbs the factor
--
-- 吸收该因子的容差层

-- For a factor bounded above by a rational, some level makes the scaled
-- tolerance fit the target tolerance.
--
-- 因子被有理数从上界定，则某一层使缩放后的容差落入目标容差。
scale-cap : (c : RealI) (k : ℕ) (C : ℚ) (0<C : 0ℚ < C)
  (c≤C : c ≤ℝ embedℚ C) →
  Σ ℕ (λ j → c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k))

-- Once the shrunken level is fixed, the scaled tolerance sits below the
-- target tolerance, so the level search and the comparison are checked apart.
--
-- 缩小后的层一旦固定，缩放后的容差就落在目标容差之下，因此层的搜索与比较
-- 分开检查。
scale-cap-chain : (c : RealI) (k : ℕ) (C : ℚ) (j : ℕ)
                → 0ℚ < C → c ≤ℝ embedℚ C → ε j * C < ε k
                → c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k)
scale-cap-chain c k C j 0<C c≤C epsC =
  beginℝ≤ c *ℝ embedℚ (ε j)
    ≤ℝ⟨ *ℝ-≤-mono c (embedℚ C) (embedℚ (ε j)) c≤C
                  (embed-nonNeg (ε j) (<⇒≤ (0<ε j))) ⟩
      embedℚ C *ℝ embedℚ (ε j)
    ≈ℝ⟨ *ℝ-comm (embedℚ C) (embedℚ (ε j)) ⟩≤
      embedℚ (ε j) *ℝ embedℚ C
    ≈ℝ⟨ ≈ℝ-sym (embedℚ-* (ε j) C) ⟩≤
      embedℚ (ε j * C)
    ≤ℝ⟨ embedℚ-≤ (ε j * C) (ε k) (<⇒≤ epsC) ⟩
      embedℚ (ε k)
  ≤ℝ∎

-- The level search of the scaled tolerance, read off the shrinking witness.
--
-- 从收缩见证读出缩放容差的层。
scale-cap-at : (c : RealI) (k : ℕ) (C : ℚ) → 0ℚ < C → c ≤ℝ embedℚ C
             → (p : Σ ℕ (λ j → ε j * C < ε k))
             → Σ ℕ (λ j → c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k))
scale-cap-at c k C 0<C c≤C (j , epsC) = j , scale-cap-chain c k C j 0<C c≤C epsC

scale-cap c k C 0<C c≤C =
  scale-cap-at c k C 0<C c≤C (rat-shrink C (<⇒≤ 0<C) (ε k) (0<ε k))

------------------------------------------------------------------------
-- Scaling the two sides of a certified bound
--
-- 缩放已认证界的两侧

-- A certified bound on one side is scaled by a nonnegative factor.
--
-- 一侧的界被非负因子放大。
scale-upper : (c : RealI) (0≤c : 0ℝ ≤ℝ c) (k j : ℕ) (h orig : RealI)
  (0≤h : 0ℝ ≤ℝ h) →
  c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k) →
  orig ≤ℝ embedℚ (ε j) *ℝ h →
  c *ℝ orig ≤ℝ embedℚ (ε k) *ℝ h
scale-upper c 0≤c k j h orig 0≤h cap b =
  beginℝ≤ c *ℝ orig
    ≈ℝ⟨ *ℝ-comm c orig ⟩≤
      orig *ℝ c
    ≤ℝ⟨ *ℝ-≤-mono orig (embedℚ (ε j) *ℝ h) c b 0≤c ⟩
      (embedℚ (ε j) *ℝ h) *ℝ c
    ≈ℝ⟨ *ℝ-comm (embedℚ (ε j) *ℝ h) c ⟩≤
      c *ℝ (embedℚ (ε j) *ℝ h)
    ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc c (embedℚ (ε j)) h) ⟩≤
      (c *ℝ embedℚ (ε j)) *ℝ h
    ≤ℝ⟨ *ℝ-≤-mono (c *ℝ embedℚ (ε j)) (embedℚ (ε k)) h cap 0≤h ⟩
      embedℚ (ε k) *ℝ h
  ≤ℝ∎

-- The same for the negated side.
--
-- 被取负的一侧同样。
scale-lower : (c : RealI) (0≤c : 0ℝ ≤ℝ c) (k j : ℕ) (h orig : RealI)
  (0≤h : 0ℝ ≤ℝ h) →
  c *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε k) →
  (0ℝ -ℝ embedℚ (ε j) *ℝ h) ≤ℝ orig →
  (0ℝ -ℝ embedℚ (ε k) *ℝ h) ≤ℝ c *ℝ orig
scale-lower c 0≤c k j h orig 0≤h cap b =
  beginℝ≤ (0ℝ -ℝ embedℚ (ε k) *ℝ h)
    ≈ℝ⟨ sub-product (embedℚ (ε k)) h ⟩≤
      negℝ (embedℚ (ε k)) *ℝ h
    ≤ℝ⟨ *ℝ-≤-mono (negℝ (embedℚ (ε k))) (negℝ (c *ℝ embedℚ (ε j))) h
                  (≤ℝ-neg cap) 0≤h ⟩
      negℝ (c *ℝ embedℚ (ε j)) *ℝ h
    ≈ℝ⟨ neg-pull c (embedℚ (ε j)) h ⟩≤
      c *ℝ (0ℝ -ℝ embedℚ (ε j) *ℝ h)
    ≈ℝ⟨ ≈ℝ-sym (*ℝ-comm (0ℝ -ℝ embedℚ (ε j) *ℝ h) c) ⟩≤
      (0ℝ -ℝ embedℚ (ε j) *ℝ h) *ℝ c
    ≤ℝ⟨ *ℝ-≤-mono (0ℝ -ℝ embedℚ (ε j) *ℝ h) orig c b 0≤c ⟩
      orig *ℝ c
    ≈ℝ⟨ *ℝ-comm orig c ⟩≤
      c *ℝ orig
  ≤ℝ∎

------------------------------------------------------------------------
-- A rational ceiling of a point and its negation
--
-- 点与其相反数的共同有理上界

-- Every point and its negation lie below one common rational, obtained
-- as the maximum of the two separate ceilings.
--
-- 点与其相反数同处一个有理数之下，取两个上界的有理最大值。
rat-ceil-of : (c : RealI) (a : Σ ℚ (λ C1 → c <ℝ embedℚ C1))
              (b : Σ ℚ (λ C2 → negℝ c <ℝ embedℚ C2))
            → Σ ℚ (λ C → (c <ℝ embedℚ C) × (negℝ c <ℝ embedℚ C))
rat-ceil-of c (C1 , c<C1) (C2 , nc<C2) =
  C1 ⊔ C2
  , <-≤ℝ-trans c<C1 (embedℚ-≤ C1 (C1 ⊔ C2) (p≤p⊔q C1 C2))
  , <-≤ℝ-trans nc<C2
      (embedℚ-≤ C2 (C1 ⊔ C2)
        (subst (λ t → C2 ≤ t) (sym (⊔-comm C1 C2)) (p≤p⊔q C2 C1)))

-- Every interval admits a rational bound above it and above its negation.
--
-- 每个区间都存在有理界，同时界住其自身与其取负。
rat-ceil : (c : RealI) → Σ ℚ (λ C → (c <ℝ embedℚ C) × (negℝ c <ℝ embedℚ C))
rat-ceil c = rat-ceil-of c (rat-above c) (rat-above (negℝ c))

------------------------------------------------------------------------
-- The rational minimum
--
-- 有理数的最小值

-- The smaller of two positive rationals, with both of its comparisons.
-- The trichotomy decides which of the two is taken, so no case can
-- leave the radius undecided.
--
-- 两个正有理数中较小者，连同它与二者的大小关系。
-- 三分法决定取哪一个，因此不留下未定的半径。
rat-min-of : (p q : ℚ) (0<p : 0ℚ < p) (0<q : 0ℚ < q) →
  Tri (p < q) (p ≡ q) (q < p) →
  Σ ℚ (λ d → ((0ℚ < d) × (d ≤ p)) × (d ≤ q))
rat-min-of p q 0<p 0<q (tri< p<q _ _) =
  (p , ((0<p , ≤-refl {p}) , <⇒≤ p<q))
rat-min-of p q 0<p 0<q (tri≈ _ p≡q _) =
  (p , ((0<p , ≤-refl {p}) , subst (λ t → p ≤ t) p≡q ≤-refl))
rat-min-of p q 0<p 0<q (tri> _ _ q<p) =
  (q , ((0<q , <⇒≤ q<p) , ≤-refl {q}))

-- Two positive rationals have a common positive lower bound.
--
-- 两个正有理数存在共同正下界。
rat-min : (p q : ℚ) → 0ℚ < p → 0ℚ < q →
  Σ ℚ (λ d → ((0ℚ < d) × (d ≤ p)) × (d ≤ q))
rat-min p q 0<p 0<q = rat-min-of p q 0<p 0<q (<-cmp p q)

------------------------------------------------------------------------
-- Capping a product by an embedded product
--
-- 用嵌入的乘积封顶一个乘积

-- Two factors capped by two embedded rationals have a product capped
-- by the embedded product.
-- The second factor is the one multiplied on the right, so only the
-- right cap needs a nonnegativity side condition.
--
-- 两个因子分别被两个嵌入有理数封顶时，其乘积被嵌入的乘积封顶。
-- 第二个因子是右侧的被乘量，故只有右侧的封顶需要非负前提。
cap-mul : (u v : RealI) (r s : ℚ) → 0ℝ ≤ℝ v → 0ℝ ≤ℝ embedℚ r →
  u ≤ℝ embedℚ r → v ≤ℝ embedℚ s → u *ℝ v ≤ℝ embedℚ (r * s)
cap-mul u v r s 0≤v 0≤r u≤r v≤s =
  beginℝ≤ u *ℝ v
    ≤ℝ⟨ *ℝ-≤-mono u (embedℚ r) v u≤r 0≤v ⟩
      embedℚ r *ℝ v
    ≈ℝ⟨ *ℝ-comm (embedℚ r) v ⟩≤
      v *ℝ embedℚ r
    ≤ℝ⟨ *ℝ-≤-mono v (embedℚ s) (embedℚ r) v≤s 0≤r ⟩
      embedℚ s *ℝ embedℚ r
    ≈ℝ⟨ *ℝ-comm (embedℚ s) (embedℚ r) ⟩≤
      embedℚ r *ℝ embedℚ s
    ≈ℝ⟨ ≈ℝ-sym (embedℚ-* r s) ⟩≤
      embedℚ (r * s)
  ≤ℝ∎

-- Exchange of the middle pair of a four-term sum.
--
-- 四项之和里交换中间两项。
swap-mid : (a b c d : RealI) →
  (a +ℝ b) +ℝ (c +ℝ d) ≈ℝ (a +ℝ c) +ℝ (b +ℝ d)
swap-mid a b c d =
  let
    s1 : (a +ℝ b) +ℝ (c +ℝ d) ≈ℝ a +ℝ (b +ℝ (c +ℝ d))
    s1 = +ℝ-assoc a b (c +ℝ d)

    s2 : a +ℝ (b +ℝ (c +ℝ d)) ≈ℝ a +ℝ ((b +ℝ c) +ℝ d)
    s2 = +ℝ-cong ≈ℝ-refl (≈ℝ-sym (+ℝ-assoc b c d))

    s3 : a +ℝ ((b +ℝ c) +ℝ d) ≈ℝ a +ℝ ((c +ℝ b) +ℝ d)
    s3 = +ℝ-cong ≈ℝ-refl (+ℝ-cong (+ℝ-comm b c) ≈ℝ-refl)

    s4 : a +ℝ ((c +ℝ b) +ℝ d) ≈ℝ a +ℝ (c +ℝ (b +ℝ d))
    s4 = +ℝ-cong ≈ℝ-refl (+ℝ-assoc c b d)

    s5 : a +ℝ (c +ℝ (b +ℝ d)) ≈ℝ (a +ℝ c) +ℝ (b +ℝ d)
    s5 = ≈ℝ-sym (+ℝ-assoc a c (b +ℝ d))
  in
    beginℝ
      (a +ℝ b) +ℝ (c +ℝ d)
        ≈ℝ⟨ s1 ⟩
      a +ℝ (b +ℝ (c +ℝ d))
        ≈ℝ⟨ s2 ⟩
      a +ℝ ((b +ℝ c) +ℝ d)
        ≈ℝ⟨ s3 ⟩
      a +ℝ ((c +ℝ b) +ℝ d)
        ≈ℝ⟨ s4 ⟩
      a +ℝ (c +ℝ (b +ℝ d))
        ≈ℝ⟨ s5 ⟩
      (a +ℝ c) +ℝ (b +ℝ d)
      ∎ℝ
