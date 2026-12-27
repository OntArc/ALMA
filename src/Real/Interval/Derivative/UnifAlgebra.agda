------------------------------------------------------------------------
-- Closure of uniform differentiability under algebraic constructions
--
-- 一致可微性对代数构造的封闭
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.UnifAlgebra where

open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _<_; _≤_; _*_; 1ℚ)

open import Base.RationalRing using (0≤1)
open import Real using (ε; 0<ε; embed; 0<embed; 0≤embed)
open import Real.Archimedean using (rat-under-nat; ε-scale)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-assoc; x-ℝx; -ℝ-zeroˡ)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.Derivative.Base using
  (rat-min; deriv-error; k1; add-sub-self)
open import Real.Interval.Derivative.Laws using (sum-res; sum-sides)
open import Real.Interval.Derivative.MonoZero using
  (DerivUnif; derivUnif-lower; derivUnif-upper)
open import Real.Interval.Embed using (embedℚ-*)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using
  (*ℝ-distribˡ-+; *ℝ-comm; *ℝ-assoc; *ℝ-distribʳ-+; *ℝ-identityˡ)
open import Real.Interval.Mul.Order using
  (+ℝ-cong; pos*pos; *ℝ-nonNeg; *ℝ-≤-mono)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (<-≤ℝ-trans; <⇒≤ℝ; ≈⇒≤ℝ; ≤ℝ-resp-≈; sub-pos-lt; ≤ℝ-<trans; ≤ℝ-neg)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)
open import Real.Interval.Tendsto using (sub-cong)

------------------------------------------------------------------------
-- The sum of two uniform derivatives
--
-- 两个一致导数之和

-- Two functions uniformly differentiable on the same segment with the
-- same radius per level add up to a uniformly differentiable one, with
-- the sum of the slopes
-- The two summands are read one level deeper, where both tolerances are
-- half of the announced one, so the residual split and the folding of
-- the two halves are the sum law of the pointwise layer
--
-- 两个在同一段上、对每一层级共用一个半径的一致可微函数之和仍一致可微，
-- 斜率为两者之和
-- 两个加项都在更深一层的层级上读出，该层级的容差恰为所欲声明者的一半，
-- 于是残差的分裂与两份半容差的折叠都取自逐点层的和律
derivUnif-add : (f g l m : RealI → RealI) (a b : RealI) →
  DerivUnif f l a b → DerivUnif g m a b →
  DerivUnif (λ x → f x +ℝ g x) (λ x → l x +ℝ m x) a b
derivUnif-add f g l m a b Df Dg k = d , 0<d , body

  where
  -- 残差界的两个加项在同一深层级上读出。
  --
  -- Both summands are read at the same deeper level.
  n : ℕ
  n = k1 k

  p : ℚ
  p = proj₁ (Df n)

  q : ℚ
  q = proj₁ (Dg n)

  0<p : 0ℚ < p
  0<p = proj₁ (proj₂ (Df n))

  0<q : 0ℚ < q
  0<q = proj₁ (proj₂ (Dg n))

  -- 半径取两个半径中较小者，使两个加项的界同时被覆盖。
  --
  -- The radius is the smaller of the two, covering both summand bounds.
  small : Σ ℚ (λ e → ((0ℚ < e) × (e ≤ p)) × (e ≤ q))
  small = rat-min p q 0<p 0<q

  d : ℚ
  d = proj₁ small

  0<d : 0ℚ < d
  0<d = proj₁ (proj₁ (proj₂ small))

  d≤p : d ≤ p
  d≤p = proj₂ (proj₁ (proj₂ small))

  d≤q : d ≤ q
  d≤q = proj₂ (proj₂ small)

  body : (x h : RealI) → a ≤ℝ x → (x +ℝ h) ≤ℝ b
    → 0ℝ <ℝ h → h <ℝ embedℚ d
    → (deriv-error (λ y → f y +ℝ g y) x (l x +ℝ m x) h
        ≤ℝ embedℚ (ε k) *ℝ h)
      × ((0ℝ -ℝ (embedℚ (ε k) *ℝ h))
          ≤ℝ deriv-error (λ y → f y +ℝ g y) x (l x +ℝ m x) h)
  body x h ax xb 0<h h<d =
    sum-sides k h
      (deriv-error f x (l x) h)
      (deriv-error g x (m x) h)
      (deriv-error (λ y → f y +ℝ g y) x (l x +ℝ m x) h)
      (sum-res (f (x +ℝ h)) (f x) (g (x +ℝ h)) (g x) (l x) (m x) h)
      (derivUnif-upper f l a b Df n x h ax xb 0<h h<n-p)
      (derivUnif-upper g m a b Dg n x h ax xb 0<h h<n-q)
      (derivUnif-lower f l a b Df n x h ax xb 0<h h<n-p)
      (derivUnif-lower g m a b Dg n x h ax xb 0<h h<n-q)

    where
    -- 收窄半径后两个加项各自的增量界。
    --
    -- The narrowed radius still confines both increments.
    h<n-p : h <ℝ embedℚ p
    h<n-p = <-≤ℝ-trans h<d (embedℚ-≤ d p d≤p)

    h<n-q : h <ℝ embedℚ q
    h<n-q = <-≤ℝ-trans h<d (embedℚ-≤ d q d≤q)

------------------------------------------------------------------------
-- The residual of an affine map vanishes
--
-- 仿射映射的残差消失

-- The increment of an affine map is the slope times the increment, so the
-- residual collapses to `h - h`
-- The two nested differences are pushed through the distributivity of
-- multiplication over addition and then through associativity, after which
-- the shared translation cancels.
--
-- 仿射映射的增量就是斜率乘增量，故残差收缩为 `h - h`
-- 两层减法依次穿过乘法对加法的分配律与加法结合律，共同的平移项随后相消。
deriv-affine-err : (c k x h : RealI) →
  deriv-error (λ y → c +ℝ (k *ℝ y)) x k h ≈ℝ 0ℝ
deriv-affine-err c k x h =
  beginℝ
    ((c +ℝ (k *ℝ (x +ℝ h))) -ℝ (c +ℝ (k *ℝ x))) -ℝ (k *ℝ h)
  ≈ℝ⟨ +ℝ-cong
         (sub-cong (c +ℝ (k *ℝ (x +ℝ h)))
                   (c +ℝ (k *ℝ x +ℝ k *ℝ h))
                   (c +ℝ (k *ℝ x)) (c +ℝ (k *ℝ x))
                   (+ℝ-cong ≈ℝ-refl (*ℝ-distribˡ-+ k x h)) ≈ℝ-refl)
         ≈ℝ-refl ⟩
    ((c +ℝ (k *ℝ x +ℝ k *ℝ h)) -ℝ (c +ℝ (k *ℝ x))) -ℝ (k *ℝ h)
  ≈ℝ⟨ +ℝ-cong
         (sub-cong (c +ℝ (k *ℝ x +ℝ k *ℝ h))
                   ((c +ℝ (k *ℝ x)) +ℝ (k *ℝ h))
                   (c +ℝ (k *ℝ x)) (c +ℝ (k *ℝ x))
                   (≈ℝ-sym (+ℝ-assoc c (k *ℝ x) (k *ℝ h))) ≈ℝ-refl)
         ≈ℝ-refl ⟩
    (((c +ℝ (k *ℝ x)) +ℝ (k *ℝ h)) -ℝ (c +ℝ (k *ℝ x))) -ℝ (k *ℝ h)
  ≈ℝ⟨ +ℝ-cong (add-sub-self (c +ℝ (k *ℝ x)) (k *ℝ h)) ≈ℝ-refl ⟩
    (k *ℝ h) -ℝ (k *ℝ h)
  ≈ℝ⟨ x-ℝx (k *ℝ h) ⟩
    0ℝ
  ∎ℝ

------------------------------------------------------------------------
-- The uniform derivative of an affine map
--
-- 仿射映射的一致右导数

-- Every affine map `x ↦ c + k x` is uniformly differentiable on every
-- segment, with the constant slope `k` and the level's own `ε` as radius
-- The residual is zero, so both sides of the level bound follow from the
-- positivity of the tolerance times the increment.
--
-- 每个仿射映射 `x ↦ c + k x` 在任意段上一致可微，斜率恒为 `k`，半径取该
-- 层级自身的 `ε`
-- 残差为零，故层级界的两侧都由「容差乘增量为正」得到。
derivUnif-affine : (c k : RealI) (a b : RealI) →
  DerivUnif (λ x → c +ℝ (k *ℝ x)) (λ _ → k) a b
derivUnif-affine c k a b lev = ε lev , 0<ε lev , body

  where
  E : RealI
  E = embedℚ (ε lev)

  0<E : 0ℝ <ℝ E
  0<E = 0<embedℚ (ε lev) (0<ε lev)

  body : (x h : RealI) → a ≤ℝ x → (x +ℝ h) ≤ℝ b → 0ℝ <ℝ h
    → h <ℝ embedℚ (ε lev)
    → (deriv-error (λ y → c +ℝ (k *ℝ y)) x k h ≤ℝ E *ℝ h)
      × ((0ℝ -ℝ (E *ℝ h)) ≤ℝ deriv-error (λ y → c +ℝ (k *ℝ y)) x k h)
  body x h _ _ 0<h _ =
    ≤ℝ-trans (≈⇒≤ℝ (deriv-affine-err c k x h)) (<⇒≤ℝ 0<E*h)
    , ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (deriv-affine-err c k x h))
        (<⇒≤ℝ (sub-pos-lt 0ℝ (E *ℝ h) 0<E*h))

    where
    0<E*h : 0ℝ <ℝ (E *ℝ h)
    0<E*h = pos*pos E h 0<E 0<h

------------------------------------------------------------------------
-- The template
--
-- 模板

-- If the residual of `f` at every base point of the segment is bounded
-- above and below by the quadratic term `Bq * h * h`, then `l` is a
-- uniform right derivative of `f` on that segment
-- The level radius shrinks the rational bound `Bq` against the level's
-- own tolerance, so the quadratic term turns into the linear tolerance
-- of the predicate
--
-- 若 `f` 在每个基点处的残差都被二次项 `Bq * h * h` 从上下两侧压住，则 `l`
-- 是该段上 `f` 的一致右导数
-- 层级半径把有理界 `Bq` 压到该层级自身的容差之下，于是二次项化为谓词里
-- 的线性容差
derivUnif-quad :
  (f l : RealI → RealI) (a b : RealI) (Bq : ℚ)
  (0≤Bq : 0ℚ ≤ Bq)
  (Q : ∀ (x h : RealI) → a ≤ℝ x → (x +ℝ h) ≤ℝ b → 0ℝ <ℝ h →
        (deriv-error f x (l x) h ≤ℝ embedℚ Bq *ℝ (h *ℝ h))
        × ((0ℝ -ℝ (embedℚ Bq *ℝ (h *ℝ h)))
            ≤ℝ deriv-error f x (l x) h))
  → DerivUnif f l a b
derivUnif-quad f l a b Bq 0≤Bq Q k = ε (j k) , 0<ε (j k) , body

  where
  sc : Σ ℕ (λ N → Bq ≤ embed (suc N))
  sc = rat-under-nat Bq 0≤Bq

  N : ℕ
  N = proj₁ sc

  Bq≤N : Bq ≤ embed (suc N)
  Bq≤N = proj₂ sc

  Eq : ℚ
  Eq = embed (suc N)

  j : ℕ → ℕ
  j n = proj₁ (ε-scale N n)

  -- The rational comparison at the chosen depth.
  --
  -- 在选定深度上的有理比较。
  step-rat : Eq * ε (j k) < ε k
  step-rat = proj₂ (ε-scale N k)

  0≤Eqℝ : 0ℝ ≤ℝ embedℚ Eq
  0≤Eqℝ = embedℚ-≤ 0ℚ Eq (0≤embed (suc N))

  eB≤eE : embedℚ Bq ≤ℝ embedℚ Eq
  eB≤eE = embedℚ-≤ Bq Eq Bq≤N

  -- The shifted bound sits below the tolerance of the level.
  --
  -- 搬过的界落在该层级容差之下。
  shift : (h : RealI) → 0ℝ <ℝ h → h <ℝ embedℚ (ε (j k))
    → embedℚ Eq *ℝ h <ℝ embedℚ (ε k)
  shift h 0<h h<d = ≤ℝ-<trans
    (≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (embedℚ-* Eq (ε (j k))))
      (≤ℝ-resp-≈ (*ℝ-comm h (embedℚ Eq))
                 (*ℝ-comm (embedℚ (ε (j k))) (embedℚ Eq))
                 (*ℝ-≤-mono h (embedℚ (ε (j k))) (embedℚ Eq)
                    (<⇒≤ℝ h<d) 0≤Eqℝ)))
    (embedℚ-mono (Eq * ε (j k)) (ε k) step-rat)

  -- The quadratic term is dominated by the linear tolerance.
  --
  -- 二次项被线性容差压住。
  core : (h : RealI) → 0ℝ <ℝ h → h <ℝ embedℚ (ε (j k))
    → embedℚ Bq *ℝ (h *ℝ h) ≤ℝ embedℚ (ε k) *ℝ h
  core h 0<h h<d =
    ≤ℝ-trans
      (*ℝ-≤-mono (embedℚ Bq) (embedℚ Eq) (h *ℝ h) eB≤eE
         (*ℝ-nonNeg h h (<⇒≤ℝ 0<h) (<⇒≤ℝ 0<h)))
      (≤ℝ-resp-≈ (*ℝ-assoc (embedℚ Eq) h h) ≈ℝ-refl
        (*ℝ-≤-mono (embedℚ Eq *ℝ h) (embedℚ (ε k)) h
           (<⇒≤ℝ (shift h 0<h h<d)) (<⇒≤ℝ 0<h)))

  body : (x h : RealI) → a ≤ℝ x → (x +ℝ h) ≤ℝ b → 0ℝ <ℝ h
    → h <ℝ embedℚ (ε (j k))
    → (deriv-error f x (l x) h ≤ℝ embedℚ (ε k) *ℝ h)
      × ((0ℝ -ℝ (embedℚ (ε k) *ℝ h)) ≤ℝ deriv-error f x (l x) h)
  body x h ax xb 0<h h<d =
    ≤ℝ-trans (proj₁ (Q x h ax xb 0<h)) (core h 0<h h<d)
    , ≤ℝ-trans
        (≤ℝ-resp-≈ (≈ℝ-sym (-ℝ-zeroˡ (embedℚ (ε k) *ℝ h)))
                   (≈ℝ-sym (-ℝ-zeroˡ (embedℚ Bq *ℝ (h *ℝ h))))
                   (≤ℝ-neg (core h 0<h h<d)))
        (proj₂ (Q x h ax xb 0<h))

------------------------------------------------------------------------
-- Expanding a square
--
-- 展开平方

-- The square of a sum splits into four products.
--
-- 和之平方拆成四个乘积。
square-expand : (x h : RealI) →
  (x +ℝ h) *ℝ (x +ℝ h)
    ≈ℝ (x *ℝ x +ℝ h *ℝ x) +ℝ (x *ℝ h +ℝ h *ℝ h)
square-expand x h =
  beginℝ
    (x +ℝ h) *ℝ (x +ℝ h)
  ≈ℝ⟨ *ℝ-distribˡ-+ (x +ℝ h) x h ⟩
    (x +ℝ h) *ℝ x +ℝ (x +ℝ h) *ℝ h
  ≈ℝ⟨ +ℝ-cong (*ℝ-distribʳ-+ x x h) (*ℝ-distribʳ-+ h x h) ⟩
    (x *ℝ x +ℝ h *ℝ x) +ℝ (x *ℝ h +ℝ h *ℝ h)
  ∎ℝ

------------------------------------------------------------------------
-- The residual of the square
--
-- 平方的残差

-- The residual of the square at slope `x + x` is the square of the
-- increment: the four-product expansion loses `x * x` and the two cross
-- terms against the doubled slope, and the commuting cross term leaves the
-- square behind.
--
-- 平方在斜率 `x + x` 处的残差就是增量之平方：四项展开式与二倍斜率相互
-- 抵消掉 `x * x` 与两个交叉项，交换一个交叉项后只剩下平方。
square-err : (x h : RealI) →
  deriv-error (λ y → y *ℝ y) x (x +ℝ x) h ≈ℝ h *ℝ h
square-err x h =
  beginℝ
    ((x +ℝ h) *ℝ (x +ℝ h) -ℝ (x *ℝ x)) -ℝ ((x +ℝ x) *ℝ h)
  ≈ℝ⟨ +ℝ-cong
         (sub-cong ((x +ℝ h) *ℝ (x +ℝ h))
                   ((x *ℝ x +ℝ h *ℝ x) +ℝ (x *ℝ h +ℝ h *ℝ h))
                   (x *ℝ x) (x *ℝ x) (square-expand x h) ≈ℝ-refl)
         ≈ℝ-refl ⟩
    (((x *ℝ x +ℝ h *ℝ x) +ℝ (x *ℝ h +ℝ h *ℝ h)) -ℝ (x *ℝ x))
      -ℝ ((x +ℝ x) *ℝ h)
  ≈ℝ⟨ +ℝ-cong
         (sub-cong ((x *ℝ x +ℝ h *ℝ x) +ℝ (x *ℝ h +ℝ h *ℝ h))
                   (x *ℝ x +ℝ (h *ℝ x +ℝ (x *ℝ h +ℝ h *ℝ h)))
                   (x *ℝ x) (x *ℝ x)
                   (+ℝ-assoc (x *ℝ x) (h *ℝ x) (x *ℝ h +ℝ h *ℝ h))
                   ≈ℝ-refl)
         ≈ℝ-refl ⟩
    ((x *ℝ x +ℝ (h *ℝ x +ℝ (x *ℝ h +ℝ h *ℝ h))) -ℝ (x *ℝ x))
      -ℝ ((x +ℝ x) *ℝ h)
  ≈ℝ⟨ +ℝ-cong
         (add-sub-self (x *ℝ x) (h *ℝ x +ℝ (x *ℝ h +ℝ h *ℝ h)))
         ≈ℝ-refl ⟩
    ((h *ℝ x +ℝ (x *ℝ h +ℝ h *ℝ h)) -ℝ ((x +ℝ x) *ℝ h))
  ≈ℝ⟨ sub-cong (h *ℝ x +ℝ (x *ℝ h +ℝ h *ℝ h))
              (h *ℝ x +ℝ (x *ℝ h +ℝ h *ℝ h))
              ((x +ℝ x) *ℝ h) (x *ℝ h +ℝ x *ℝ h)
              ≈ℝ-refl (*ℝ-distribʳ-+ h x x) ⟩
    ((h *ℝ x +ℝ (x *ℝ h +ℝ h *ℝ h)) -ℝ (x *ℝ h +ℝ x *ℝ h))
  ≈ℝ⟨ sub-cong (h *ℝ x +ℝ (x *ℝ h +ℝ h *ℝ h))
              ((x *ℝ h +ℝ x *ℝ h) +ℝ h *ℝ h)
              (x *ℝ h +ℝ x *ℝ h) (x *ℝ h +ℝ x *ℝ h)
              mid-shape ≈ℝ-refl ⟩
    (((x *ℝ h +ℝ x *ℝ h) +ℝ h *ℝ h) -ℝ (x *ℝ h +ℝ x *ℝ h))
  ≈ℝ⟨ add-sub-self (x *ℝ h +ℝ x *ℝ h) (h *ℝ h) ⟩
    h *ℝ h
  ∎ℝ

  where
  -- The commuting cross term lets the two cross products sit side by side.
  --
  -- 交换交叉项，使两个交叉乘积并排。
  mid-shape : h *ℝ x +ℝ (x *ℝ h +ℝ h *ℝ h)
    ≈ℝ (x *ℝ h +ℝ x *ℝ h) +ℝ h *ℝ h
  mid-shape =
    beginℝ
      h *ℝ x +ℝ (x *ℝ h +ℝ h *ℝ h)
    ≈ℝ⟨ +ℝ-cong (*ℝ-comm h x) ≈ℝ-refl ⟩
      x *ℝ h +ℝ (x *ℝ h +ℝ h *ℝ h)
    ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc (x *ℝ h) (x *ℝ h) (h *ℝ h)) ⟩
      (x *ℝ h +ℝ x *ℝ h) +ℝ h *ℝ h
    ∎ℝ

------------------------------------------------------------------------
-- The uniform derivative of the square
--
-- 平方的一致右导数

-- The square is uniformly differentiable on every segment, with slope
-- `x + x` and the rational bound one: the residual is exactly the square
-- of the increment.
--
-- 平方在任意段上一致可微，斜率 `x + x`，有理界取一：残差恰是增量之平方。
derivUnif-square : (a b : RealI) →
  DerivUnif (λ y → y *ℝ y) (λ y → y +ℝ y) a b
derivUnif-square a b =
  derivUnif-quad (λ y → y *ℝ y) (λ y → y +ℝ y) a b 1ℚ 0≤1 Q

  where
  Q : ∀ (x h : RealI) → a ≤ℝ x → (x +ℝ h) ≤ℝ b → 0ℝ <ℝ h →
        (deriv-error (λ y → y *ℝ y) x (x +ℝ x) h
          ≤ℝ embedℚ 1ℚ *ℝ (h *ℝ h))
        × ((0ℝ -ℝ (embedℚ 1ℚ *ℝ (h *ℝ h)))
            ≤ℝ deriv-error (λ y → y *ℝ y) x (x +ℝ x) h)
  Q x h _ _ 0<h = upper , lower

    where
    0<hh : 0ℝ <ℝ h *ℝ h
    0<hh = pos*pos h h 0<h 0<h

    -- The rational bound one is the unit of the product.
    --
    -- 有理界一即乘积的单位元。
    one-eq : embedℚ 1ℚ *ℝ (h *ℝ h) ≈ℝ h *ℝ h
    one-eq = *ℝ-identityˡ (h *ℝ h)

    upper : deriv-error (λ y → y *ℝ y) x (x +ℝ x) h
      ≤ℝ embedℚ 1ℚ *ℝ (h *ℝ h)
    upper = ≈⇒≤ℝ (≈ℝ-trans (square-err x h) (≈ℝ-sym one-eq))

    0≤hh : 0ℝ ≤ℝ h *ℝ h
    0≤hh = <⇒≤ℝ 0<hh

    lower : (0ℝ -ℝ (embedℚ 1ℚ *ℝ (h *ℝ h)))
      ≤ℝ deriv-error (λ y → y *ℝ y) x (x +ℝ x) h
    lower = ≤ℝ-resp-≈
      (sub-cong 0ℝ 0ℝ (h *ℝ h) (embedℚ 1ℚ *ℝ (h *ℝ h))
        ≈ℝ-refl (≈ℝ-sym one-eq))
      (≈ℝ-sym (square-err x h))
      (≤ℝ-trans (<⇒≤ℝ (sub-pos-lt 0ℝ (h *ℝ h) 0<hh)) 0≤hh)
