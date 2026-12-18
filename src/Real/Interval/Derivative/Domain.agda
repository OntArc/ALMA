------------------------------------------------------------------------
-- One-sided and two-sided derivatives of functions on a domain
--
-- 定义域上的函数的单侧与双侧导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Domain where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _<_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import Base.RationalRing using (0<1)
open import Real using (ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using (negℝ-0ℝ; +ℝ-identityˡ)
open import Real.Interval.Continuity using (0<embedℚ)
open import Real.Interval.Equiv using (≈ℝ-sym)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Order using (≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (≤ℝ-refl)
open import Real.Interval.OrderLaws using (<-neg; ≈-<-resp)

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
