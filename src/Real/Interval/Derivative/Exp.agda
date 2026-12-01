------------------------------------------------------------------------
-- Derivatives of the exponential at the origin
--
-- 指数在原点处的导数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Exp where

open import Data.Nat using (ℕ; suc; _*_)
open import Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_; _<_)
open import Data.Rational.Properties using (<⇒≤)
open import Relation.Binary.PropositionalEquality using (cong; subst)

open import Real using (ε; 0<ε; 2ℚ; 2ℚ≡1+1)
open import Real.Archimedean using (ε-≤-1)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; +ℝ-identityˡ; +ℝ-identityʳ; +ℝ-inverseˡ; +ℝ-inverseʳ)
open import Real.Interval.Continuity using (0<embedℚ)
open import Real.Interval.Derivative.Bounds using (lt-self-add)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Precision using
  (k1; k3; k4; E0; E1; E2; E4; halve-two; p2; p4; p16)
open import Real.Interval.DensityArch using (dense)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-zero; expℝ-mono)
open import Real.Interval.Elementary.ExpNear using
  (expℝ-ge-linear; expℝ-le-of-rat-above; embedℚ-near-bound)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Embed using (embedℚ-+)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Order using (*ℝ-nonNeg)
open import Real.Interval.Mul.Laws using
  (*ℝ-identityˡ; *ℝ-comm; *ℝ-distribˡ-+; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using
  (+ℝ-cong; pos*pos; ≈-neg; ≈-<-respʳ; *ℝ-≤-mono)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; <⇒≤ℝ; ≤ℝ-refl; sub-pos-lt; ≈⇒≤ℝ
  ; <-≤ℝ-trans)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎; _≤ℝ⟨_⟩<[_])
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect; embedℚ-≤)
open import Real.Interval.Series.Bounds using (0≤2ℚ)

------------------------------------------------------------------------
-- The residual at the origin in the shape of the derivative
--
-- 原点处残差按导数的形状排列

-- The cut at the origin is `expℝ 0ℝ` applied to the reflexivity proof
-- spelled out literally, so that every statement below compares against
-- the very same term `expℝ-zero` is stated about
--
-- 原点处的割取 `expℝ 0ℝ` 作用于逐字写出的自反性证明，于是下文每一条陈述
-- 都与 `expℝ-zero` 所陈述的项逐字相合
exp-at-zero : expℝ 0ℝ (≤ℝ-refl {0ℝ}) ≈ℝ 1ℝ
exp-at-zero = expℝ-zero

-- A subtraction of a sum splits into two subtractions
-- This is the negation law for addition read backwards, followed by
-- associativity
--
-- 减去一个和分裂为两次减法
-- 这是加法取负律的逆向读法，再接结合律
sub-frame : (A u v : RealI) → (A -ℝ (u +ℝ v)) ≈ℝ ((A -ℝ u) -ℝ v)
sub-frame A u v =
  beginℝ
    A -ℝ (u +ℝ v)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-+-distrib u v) ⟩
    A +ℝ (negℝ u +ℝ negℝ v)
  ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc A (negℝ u) (negℝ v)) ⟩
    (A -ℝ u) -ℝ v
  ∎ℝ

-- The residual at the origin replaces its two distinguished points by
-- `1ℝ` and by the increment itself
-- The zero point is rewritten inside the left operand of the outer sum,
-- so the two steps compose along one and the same intermediate term
--
-- 原点处的残差把两个受注目的点分别换成 `1ℝ` 与增量本身
-- 零点在外层加法左操作数内部改写，故两步沿同一个中间项衔接
res-rewrite : (A h : RealI) →
  ((A -ℝ 1ℝ) -ℝ h) ≈ℝ ((A -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ})) -ℝ (1ℝ *ℝ h))
res-rewrite A h =
  beginℝ
    (A -ℝ 1ℝ) -ℝ h
  ≈ℝ⟨ +ℝ-cong (+ℝ-cong ≈ℝ-refl (≈-neg (≈ℝ-sym exp-at-zero))) ≈ℝ-refl ⟩
    (A -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ})) -ℝ h
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (≈-neg (*ℝ-identityˡ h))) ⟩
    (A -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ})) -ℝ (1ℝ *ℝ h)
  ∎ℝ

------------------------------------------------------------------------
-- The lower side of the residual at the origin
--
-- 原点处残差的下侧

-- The lower side needs no radius: as soon as the increment is positive,
-- the linear prediction `1 + h` lies below the cut, so the residual sits
-- above `-ε k * h` for every level
-- The comparison is carried through the point `A` alone, so that the cut
-- itself is never unfolded inside the proof
--
-- 下侧不需要半径：只要增量是正的，线性预测 `1 + h` 就落在割之下，故残差在
-- 每个层级都位于 `-ε k * h` 之上
-- 整个比较只沿点 `A` 搬运，割本身在证明内部始终不被展开
exp-lower-core : (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h) (A : RealI)
                 (1+h≤A : (1ℝ +ℝ h) ≤ℝ A) →
  (0ℝ -ℝ (embedℚ (ε k) *ℝ h)) ≤ℝ
  ((A -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ})) -ℝ (1ℝ *ℝ h))
exp-lower-core k h 0<h A 1+h≤A =
  let
    E : RealI
    E = embedℚ (ε k)

    0<E : 0ℝ <ℝ E
    0<E = 0<embedℚ (ε k) (0<ε k)

    0<E*h : 0ℝ <ℝ (E *ℝ h)
    0<E*h = pos*pos E h 0<E 0<h

    h1 : (1ℝ +ℝ h) +ℝ negℝ (1ℝ +ℝ h) ≤ℝ A +ℝ negℝ (1ℝ +ℝ h)
    h1 = ≤ℝ-+-mono {z = negℝ (1ℝ +ℝ h)} 1+h≤A

    h2 : 0ℝ ≤ℝ (A -ℝ (1ℝ +ℝ h))
    h2 = ≤ℝ-resp-≈ (+ℝ-inverseʳ (1ℝ +ℝ h)) ≈ℝ-refl h1

    h3 : 0ℝ ≤ℝ ((A -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ})) -ℝ (1ℝ *ℝ h))
    h3 = ≤ℝ-resp-≈ ≈ℝ-refl
           (≈ℝ-trans (sub-frame A 1ℝ h) (res-rewrite A h))
           h2
  in
  beginℝ≤ (0ℝ -ℝ (E *ℝ h))
    ≤ℝ⟨ <⇒≤ℝ (sub-pos-lt 0ℝ (E *ℝ h) 0<E*h) ⟩
      0ℝ
    ≤ℝ⟨ h3 ⟩
      ((A -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ})) -ℝ (1ℝ *ℝ h))
  ≤ℝ∎

-- At the origin the cut receives the increment through `0ℝ +ℝ h`, and
-- the linear prediction `1 + (0ℝ + ℝ h)` coincides with `1 + h`
-- The membership proof of the moved point stays a parameter of the
-- statement, so the cut keeps the shape of a named application
--
-- 在原点处，割经 `0ℝ +ℝ h` 收到增量，而线性预测 `1 + (0ℝ + ℝ h)` 与 `1 + h`
-- 相合
-- 被移动点的成员证明留在陈述里作参数，故割始终保持具名应用的外形
exp-deriv-lower : (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h)
                  (0≤0h : 0ℝ ≤ℝ 0ℝ +ℝ h) →
  (0ℝ -ℝ (embedℚ (ε k) *ℝ h)) ≤ℝ
  ((expℝ (0ℝ +ℝ h) 0≤0h -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ})) -ℝ (1ℝ *ℝ h))
exp-deriv-lower k h 0<h 0≤0h =
  let
    geq : 1ℝ +ℝ (0ℝ +ℝ h) ≤ℝ expℝ (0ℝ +ℝ h) 0≤0h
    geq = expℝ-ge-linear (0ℝ +ℝ h) 0≤0h

    geq' : 1ℝ +ℝ h ≤ℝ expℝ (0ℝ +ℝ h) 0≤0h
    geq' = ≤ℝ-resp-≈ (+ℝ-cong ≈ℝ-refl (+ℝ-identityˡ h)) ≈ℝ-refl geq
  in
    exp-lower-core k h 0<h (expℝ (0ℝ +ℝ h) 0≤0h) geq'

-- A common factor distributes over a sum of products
--
-- 公因子对乘积之和的分配律
scale-sum : (x y h : RealI) → (x *ℝ h) +ℝ (y *ℝ h) ≈ℝ (x +ℝ y) *ℝ h
scale-sum x y h = ≈ℝ-sym (*ℝ-distribʳ-+ h x y)

-- Two is one added to itself
--
-- 二是一与一之和
two-real : embedℚ 2ℚ ≈ℝ 1ℝ +ℝ 1ℝ
two-real =
  subst (λ z → embedℚ z ≈ℝ (1ℝ +ℝ 1ℝ)) 2ℚ≡1+1 (embedℚ-+ 1ℚ 1ℚ)

-- Multiplying by two doubles the product
--
-- 乘以二即把乘积加倍
dot-two : (x : RealI) → (x *ℝ embedℚ 2ℚ) ≈ℝ (x +ℝ x)
dot-two x =
  beginℝ
    x *ℝ embedℚ 2ℚ
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl two-real ⟩
    x *ℝ (1ℝ +ℝ 1ℝ)
  ≈ℝ⟨ *ℝ-distribˡ-+ x 1ℝ 1ℝ ⟩
    x *ℝ 1ℝ +ℝ x *ℝ 1ℝ
  ≈ℝ⟨ +ℝ-cong (*ℝ-comm x 1ℝ) (*ℝ-comm x 1ℝ) ⟩
    1ℝ *ℝ x +ℝ 1ℝ *ℝ x
  ≈ℝ⟨ +ℝ-cong (*ℝ-identityˡ x) (*ℝ-identityˡ x) ⟩
    x +ℝ x
  ∎ℝ

-- The rational window above the increment: a rational point lying above
-- the increment and below it widened by its own square
--
-- 增量上方的有理窗：落在增量与按自身平方加宽的增量之间的有理点
exp-window : (h : RealI) (0<h : 0ℝ <ℝ h) →
  Σ ℚ (λ q → (h <ℝ embedℚ q) × (embedℚ q <ℝ h +ℝ (h *ℝ h)))
exp-window h 0<h =
  let
    0<hh : 0ℝ <ℝ (h *ℝ h)
    0<hh = pos*pos h h 0<h 0<h
  in
    dense (lt-self-add h (h *ℝ h) 0<hh)

-- Eight copies of a product fold into the eight copies of the factor
-- multiplied by the same second argument
--
-- 乘积的八份归并为该因子的八份与同一第二参数的乘积
scale-eight : (x h : RealI) →
  (((x *ℝ h) +ℝ (x *ℝ h)) +ℝ ((x *ℝ h) +ℝ (x *ℝ h)))
    +ℝ (((x *ℝ h) +ℝ (x *ℝ h)) +ℝ ((x *ℝ h) +ℝ (x *ℝ h)))
  ≈ℝ (((x +ℝ x) +ℝ (x +ℝ x)) +ℝ ((x +ℝ x) +ℝ (x +ℝ x))) *ℝ h
scale-eight x h =
  let
    q : RealI
    q = x *ℝ h

    p : RealI
    p = x +ℝ x

    quad : (q +ℝ q) +ℝ (q +ℝ q) ≈ℝ (p +ℝ p) *ℝ h
    quad =
      beginℝ
        (q +ℝ q) +ℝ (q +ℝ q)
      ≈ℝ⟨ +ℝ-cong (scale-sum x x h) (scale-sum x x h) ⟩
        (p *ℝ h) +ℝ (p *ℝ h)
      ≈ℝ⟨ scale-sum p p h ⟩
        (p +ℝ p) *ℝ h
      ∎ℝ
  in
  beginℝ
    ((q +ℝ q) +ℝ (q +ℝ q)) +ℝ ((q +ℝ q) +ℝ (q +ℝ q))
  ≈ℝ⟨ +ℝ-cong quad quad ⟩
    ((p +ℝ p) *ℝ h) +ℝ ((p +ℝ p) *ℝ h)
  ≈ℝ⟨ scale-sum (p +ℝ p) (p +ℝ p) h ⟩
    ((p +ℝ p) +ℝ (p +ℝ p)) *ℝ h
  ∎ℝ

-- Sixteen copies of a product fold into the sixteen copies of the factor
-- multiplied by the same second argument
--
-- 乘积的十六份归并为该因子的十六份与同一第二参数的乘积
scale-sixteen : (x h : RealI) →
  ((((x *ℝ h) +ℝ (x *ℝ h)) +ℝ ((x *ℝ h) +ℝ (x *ℝ h)))
    +ℝ (((x *ℝ h) +ℝ (x *ℝ h)) +ℝ ((x *ℝ h) +ℝ (x *ℝ h))))
    +ℝ ((((x *ℝ h) +ℝ (x *ℝ h)) +ℝ ((x *ℝ h) +ℝ (x *ℝ h)))
      +ℝ (((x *ℝ h) +ℝ (x *ℝ h)) +ℝ ((x *ℝ h) +ℝ (x *ℝ h))))
  ≈ℝ ((((x +ℝ x) +ℝ (x +ℝ x)) +ℝ ((x +ℝ x) +ℝ (x +ℝ x)))
       +ℝ (((x +ℝ x) +ℝ (x +ℝ x)) +ℝ ((x +ℝ x) +ℝ (x +ℝ x)))) *ℝ h
scale-sixteen x h =
  let
    p : RealI
    p = ((x +ℝ x) +ℝ (x +ℝ x)) +ℝ ((x +ℝ x) +ℝ (x +ℝ x))
  in
    ≈ℝ-trans
      (+ℝ-cong (scale-eight x h) (scale-eight x h))
      (scale-sum p p h)

-- Adding a nonnegative quantity leaves a point where it is or moves it
-- upwards
--
-- 加上非负量使点不动或向上移动
pad-left : (x y : RealI) → 0ℝ ≤ℝ y → x ≤ℝ x +ℝ y
pad-left x y 0≤y =
  ≤ℝ-resp-≈ (+ℝ-identityʳ x) ≈ℝ-refl (≤ℝ-+-monoˡ {z = x} 0≤y)

-- Sixteen copies of the squared increment stay below the top precision
-- multiplied by the increment: each copy is below the deeper precision
-- times the increment, and sixteen copies of the deeper precision are
-- the top one
--
-- 增量平方的十六份合计不超过顶层精度乘以增量：每一份都不超过更深一层精度
-- 乘以增量，而更深精度的十六份即顶层精度
sixteen-square :
  (k : ℕ) (h : RealI) (0≤h : 0ℝ ≤ℝ h) (h≤d : h ≤ℝ E4 k) →
  ((((h *ℝ h) +ℝ (h *ℝ h)) +ℝ ((h *ℝ h) +ℝ (h *ℝ h)))
    +ℝ (((h *ℝ h) +ℝ (h *ℝ h)) +ℝ ((h *ℝ h) +ℝ (h *ℝ h))))
    +ℝ ((((h *ℝ h) +ℝ (h *ℝ h)) +ℝ ((h *ℝ h) +ℝ (h *ℝ h)))
      +ℝ (((h *ℝ h) +ℝ (h *ℝ h)) +ℝ ((h *ℝ h) +ℝ (h *ℝ h))))
  ≤ℝ (E0 k) *ℝ h
sixteen-square k h 0≤h h≤d =
  let
    P : RealI
    P = h *ℝ h

    R : RealI
    R = (E4 k) *ℝ h

    leaf : P ≤ℝ R
    leaf = *ℝ-≤-mono h (E4 k) h h≤d 0≤h

    pair : P +ℝ P ≤ℝ R +ℝ R
    pair = ≤ℝ-trans (≤ℝ-+-monoˡ {z = P} leaf) (≤ℝ-+-mono {z = R} leaf)

    quad : (P +ℝ P) +ℝ (P +ℝ P) ≤ℝ (R +ℝ R) +ℝ (R +ℝ R)
    quad =
      ≤ℝ-trans
        (≤ℝ-+-monoˡ {z = P +ℝ P} pair)
        (≤ℝ-+-mono {z = R +ℝ R} pair)

    oct : ((P +ℝ P) +ℝ (P +ℝ P)) +ℝ ((P +ℝ P) +ℝ (P +ℝ P))
        ≤ℝ ((R +ℝ R) +ℝ (R +ℝ R)) +ℝ ((R +ℝ R) +ℝ (R +ℝ R))
    oct =
      ≤ℝ-trans
        (≤ℝ-+-monoˡ {z = (P +ℝ P) +ℝ (P +ℝ P)} quad)
        (≤ℝ-+-mono {z = (R +ℝ R) +ℝ (R +ℝ R)} quad)

    six :
      (((P +ℝ P) +ℝ (P +ℝ P)) +ℝ ((P +ℝ P) +ℝ (P +ℝ P)))
        +ℝ (((P +ℝ P) +ℝ (P +ℝ P)) +ℝ ((P +ℝ P) +ℝ (P +ℝ P)))
      ≤ℝ (((R +ℝ R) +ℝ (R +ℝ R)) +ℝ ((R +ℝ R) +ℝ (R +ℝ R)))
        +ℝ (((R +ℝ R) +ℝ (R +ℝ R)) +ℝ ((R +ℝ R) +ℝ (R +ℝ R)))
    six =
      ≤ℝ-trans
        (≤ℝ-+-monoˡ
          {z = ((P +ℝ P) +ℝ (P +ℝ P)) +ℝ ((P +ℝ P) +ℝ (P +ℝ P))} oct)
        (≤ℝ-+-mono
          {z = ((R +ℝ R) +ℝ (R +ℝ R)) +ℝ ((R +ℝ R) +ℝ (R +ℝ R))} oct)

    rtree≈ : (((R +ℝ R) +ℝ (R +ℝ R)) +ℝ ((R +ℝ R) +ℝ (R +ℝ R)))
              +ℝ (((R +ℝ R) +ℝ (R +ℝ R)) +ℝ ((R +ℝ R) +ℝ (R +ℝ R)))
            ≈ℝ (E0 k) *ℝ h
    rtree≈ =
      ≈ℝ-trans
        (scale-sixteen (E4 k) h)
        (*ℝ-cong (p16 k) ≈ℝ-refl)
  in
    ≤ℝ-resp-≈ ≈ℝ-refl rtree≈ six

-- Squaring a bound: a point below twice the increment has its square
-- below four copies of the squared increment
--
-- 平方保持界：不超过增量两倍的点，其平方不超过增量平方的四份
square-four :
  (Q h : RealI) (Q≤2h : Q ≤ℝ h +ℝ h)
  (0≤Q : 0ℝ ≤ℝ Q) (0≤2h : 0ℝ ≤ℝ h +ℝ h) →
  Q *ℝ Q ≤ℝ (h *ℝ h +ℝ h *ℝ h) +ℝ (h *ℝ h +ℝ h *ℝ h)
square-four Q h Q≤2h 0≤Q 0≤2h =
  let
    exp≈ : (h +ℝ h) *ℝ (h +ℝ h)
        ≈ℝ (h *ℝ h +ℝ h *ℝ h) +ℝ (h *ℝ h +ℝ h *ℝ h)
    exp≈ =
      ≈ℝ-trans
        (*ℝ-distribʳ-+ (h +ℝ h) h h)
        (+ℝ-cong (*ℝ-distribˡ-+ h h h) (*ℝ-distribˡ-+ h h h))
  in
  beginℝ≤ Q *ℝ Q
    ≤ℝ⟨ ≤ℝ-resp-≈ ≈ℝ-refl (*ℝ-comm (h +ℝ h) Q)
          (*ℝ-≤-mono Q (h +ℝ h) Q Q≤2h 0≤Q) ⟩
      Q *ℝ (h +ℝ h)
    ≤ℝ⟨ *ℝ-≤-mono Q (h +ℝ h) (h +ℝ h) Q≤2h 0≤2h ⟩
      (h +ℝ h) *ℝ (h +ℝ h)
    ≈ℝ⟨ exp≈ ⟩≤
      (h *ℝ h +ℝ h *ℝ h) +ℝ (h *ℝ h +ℝ h *ℝ h)
  ≤ℝ∎

-- Doubling the square stays within eight copies of the squared
-- increment
--
-- 平方的加倍落在增量平方的八份之内
square-eight :
  (Q h : RealI) (Q≤2h : Q ≤ℝ h +ℝ h)
  (0≤Q : 0ℝ ≤ℝ Q) (0≤2h : 0ℝ ≤ℝ h +ℝ h) →
  (Q *ℝ Q) *ℝ embedℚ 2ℚ
  ≤ℝ ((h *ℝ h +ℝ h *ℝ h) +ℝ (h *ℝ h +ℝ h *ℝ h))
     +ℝ ((h *ℝ h +ℝ h *ℝ h) +ℝ (h *ℝ h +ℝ h *ℝ h))
square-eight Q h Q≤2h 0≤Q 0≤2h =
  let
    P : RealI
    P = h *ℝ h

    four : RealI
    four = (P +ℝ P) +ℝ (P +ℝ P)

    0≤E : 0ℝ ≤ℝ embedℚ 2ℚ
    0≤E = embed-nonNeg 2ℚ 0≤2ℚ
  in
  beginℝ≤ (Q *ℝ Q) *ℝ embedℚ 2ℚ
    ≤ℝ⟨ *ℝ-≤-mono (Q *ℝ Q) four (embedℚ 2ℚ)
          (square-four Q h Q≤2h 0≤Q 0≤2h) 0≤E ⟩
      four *ℝ embedℚ 2ℚ
    ≈ℝ⟨ dot-two four ⟩≤
      four +ℝ four
  ≤ℝ∎

-- Cost of the rational majorant: the linear prediction at the wanted
-- point plus twice its square stays under the unadjusted prediction
-- widened by the top precision times the increment
--
-- 有理界的代价：所求点上的线性预测与其平方的两倍，合计不超过未调整的
-- 线性预测加上顶层精度乘以增量
cost-bound :
  (k : ℕ) (h : RealI) (Q : RealI)
  (0≤h : 0ℝ ≤ℝ h) (h≤1 : h ≤ℝ 1ℝ) (h≤d : h ≤ℝ E4 k)
  (0≤Q : 0ℝ ≤ℝ Q) (Q≤ : Q ≤ℝ h +ℝ (h *ℝ h)) →
  (1ℝ +ℝ Q) +ℝ ((Q *ℝ Q) *ℝ embedℚ 2ℚ)
  ≤ℝ (1ℝ +ℝ h) +ℝ (E0 k *ℝ h)
cost-bound k h Q 0≤h h≤1 h≤d 0≤Q Q≤ =
  let
    P : RealI
    P = h *ℝ h

    four : RealI
    four = (P +ℝ P) +ℝ (P +ℝ P)

    eight : RealI
    eight = four +ℝ four

    0≤P : 0ℝ ≤ℝ P
    0≤P = *ℝ-nonNeg h h 0≤h 0≤h

    sq≤id : h *ℝ h ≤ℝ h
    sq≤id = ≤ℝ-resp-≈ ≈ℝ-refl (*ℝ-identityˡ h)
              (*ℝ-≤-mono h 1ℝ h h≤1 0≤h)

    Q≤2h : Q ≤ℝ h +ℝ h
    Q≤2h = ≤ℝ-trans Q≤ (≤ℝ-+-monoˡ {z = h} sq≤id)

    0≤2h : 0ℝ ≤ℝ h +ℝ h
    0≤2h = ≤ℝ-trans 0≤h (pad-left h h 0≤h)

    p1 : P ≤ℝ P +ℝ P
    p1 = pad-left P P 0≤P

    p2 : P +ℝ P ≤ℝ four
    p2 = pad-left (P +ℝ P) (P +ℝ P) (≤ℝ-trans 0≤P p1)

    p3 : four ≤ℝ eight
    p3 = pad-left four four (≤ℝ-trans (≤ℝ-trans 0≤P p1) p2)

    P≤eight : P ≤ℝ eight
    P≤eight = ≤ℝ-trans p1 (≤ℝ-trans p2 p3)

    t1 : 1ℝ +ℝ Q ≤ℝ (1ℝ +ℝ h) +ℝ P
    t1 = ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (+ℝ-assoc 1ℝ h P))
           (≤ℝ-+-monoˡ {z = 1ℝ} Q≤)

    t2 : (Q *ℝ Q) *ℝ embedℚ 2ℚ ≤ℝ eight
    t2 = square-eight Q h Q≤2h 0≤Q 0≤2h
  in
  beginℝ≤ (1ℝ +ℝ Q) +ℝ ((Q *ℝ Q) *ℝ embedℚ 2ℚ)
    ≤ℝ⟨ ≤ℝ-+-mono {z = (Q *ℝ Q) *ℝ embedℚ 2ℚ} t1 ⟩
      ((1ℝ +ℝ h) +ℝ P) +ℝ ((Q *ℝ Q) *ℝ embedℚ 2ℚ)
    ≤ℝ⟨ ≤ℝ-+-monoˡ {z = (1ℝ +ℝ h) +ℝ P} t2 ⟩
      ((1ℝ +ℝ h) +ℝ P) +ℝ eight
    ≤ℝ⟨ ≤ℝ-+-mono {z = eight}
          (≤ℝ-+-monoˡ {z = 1ℝ +ℝ h} P≤eight) ⟩
      ((1ℝ +ℝ h) +ℝ eight) +ℝ eight
    ≈ℝ⟨ +ℝ-assoc (1ℝ +ℝ h) eight eight ⟩≤
      (1ℝ +ℝ h) +ℝ (eight +ℝ eight)
    ≤ℝ⟨ ≤ℝ-+-monoˡ {z = 1ℝ +ℝ h}
          (sixteen-square k h 0≤h h≤d) ⟩
      (1ℝ +ℝ h) +ℝ (E0 k *ℝ h)
  ≤ℝ∎

-- The upper side of the residual at the origin
--
-- 原点处残差的上侧

-- On the upper side the cut is first bounded by the rational majorant
-- above the increment, then the rational point is charged to the
-- increment itself: its excess over the increment is the squared
-- increment, which the top precision pays for through sixteen copies of
-- the deeper one
--
-- 上侧先把割约束到增量上方的有理界，再把有理点记到增量本身：它超出增量的
-- 部分正是增量的平方，由顶层精度经更深一层的十六份支付
exp-deriv-upper :
  (k : ℕ) (h : RealI) (0<h : 0ℝ <ℝ h) (h<d : h <ℝ E4 k)
  (0≤0h : 0ℝ ≤ℝ 0ℝ +ℝ h) →
  ((expℝ (0ℝ +ℝ h) 0≤0h -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ})) -ℝ (1ℝ *ℝ h))
  ≤ℝ embedℚ (ε k) *ℝ h
exp-deriv-upper k h 0<h h<d 0≤0h =
  let
    E : RealI
    E = embedℚ (ε k)

    0≤h : 0ℝ ≤ℝ h
    0≤h = <⇒≤ℝ 0<h

    h≤d : h ≤ℝ E4 k
    h≤d = <⇒≤ℝ h<d

    E4≤1 : E4 k ≤ℝ 1ℝ
    E4≤1 = embedℚ-≤ (ε (k4 k)) 1ℚ (ε-≤-1 (k4 k))

    h≤1 : h ≤ℝ 1ℝ
    h≤1 = ≤ℝ-trans h≤d E4≤1

    sq≤id : h *ℝ h ≤ℝ h
    sq≤id = ≤ℝ-resp-≈ ≈ℝ-refl (*ℝ-identityˡ h) (*ℝ-≤-mono h 1ℝ h h≤1 0≤h)

    two-E4 : (E4 k +ℝ E4 k) ≤ℝ 1ℝ
    two-E4 = ≤ℝ-trans (≈⇒≤ℝ (p2 k))
               (embedℚ-≤ (ε (k3 k)) 1ℚ (ε-≤-1 (k3 k)))

    hh≤two : (h +ℝ h) ≤ℝ (E4 k +ℝ E4 k)
    hh≤two =
      ≤ℝ-trans
        (≤ℝ-+-monoˡ {z = h} h≤d)
        (≤ℝ-+-mono {z = E4 k} h≤d)

    hP≤1 : (h +ℝ (h *ℝ h)) ≤ℝ 1ℝ
    hP≤1 = ≤ℝ-trans (≤ℝ-trans (≤ℝ-+-monoˡ {z = h} sq≤id) hh≤two) two-E4

    win : Σ ℚ (λ q → (h <ℝ embedℚ q) × (embedℚ q <ℝ h +ℝ (h *ℝ h)))
    win = exp-window h 0<h

    q : ℚ
    q = proj₁ win

    h<Q : h <ℝ embedℚ q
    h<Q = proj₁ (proj₂ win)

    Q<hP : embedℚ q <ℝ h +ℝ (h *ℝ h)
    Q<hP = proj₂ (proj₂ win)

    Q : RealI
    Q = embedℚ q

    h≤Q : h ≤ℝ Q
    h≤Q = <⇒≤ℝ h<Q

    0<Q : 0ℝ <ℝ Q
    0<Q = <-≤ℝ-trans 0<h h≤Q

    0≤Q : 0ℝ ≤ℝ Q
    0≤Q = <⇒≤ℝ 0<Q

    Q≤hP : Q ≤ℝ h +ℝ (h *ℝ h)
    Q≤hP = <⇒≤ℝ Q<hP

    Q<1 : Q <ℝ 1ℝ
    Q<1 = <-≤ℝ-trans Q<hP hP≤1

    q<1 : q < 1ℚ
    q<1 = embedℚ-reflect q 1ℚ Q<1

    0<q : 0ℚ < q
    0<q = embedℚ-reflect 0ℚ q 0<Q

    0≤q : 0ℚ ≤ q
    0≤q = <⇒≤ 0<q

    q≤1 : q ≤ 1ℚ
    q≤1 = <⇒≤ q<1

    geq : expℝ (0ℝ +ℝ h) 0≤0h ≤ℝ expℝ h 0≤h
    geq = expℝ-mono (0ℝ +ℝ h) h 0≤0h 0≤h (≈⇒≤ℝ (+ℝ-identityˡ h))

    at-h : expℝ h 0≤h ≤ℝ (1ℝ +ℝ h) +ℝ (E *ℝ h)
    at-h =
      ≤ℝ-trans
        (≤ℝ-resp-≈ ≈ℝ-refl (embedℚ-near-bound q)
          (expℝ-le-of-rat-above h 0≤h q 0≤q q≤1 h≤Q))
        (cost-bound k h Q 0≤h h≤1 h≤d 0≤Q Q≤hP)

    upper : expℝ (0ℝ +ℝ h) 0≤0h ≤ℝ (1ℝ +ℝ h) +ℝ (E *ℝ h)
    upper = ≤ℝ-trans geq at-h

    h1 : (expℝ (0ℝ +ℝ h) 0≤0h) +ℝ negℝ (1ℝ +ℝ h)
       ≤ℝ ((1ℝ +ℝ h) +ℝ (E *ℝ h)) +ℝ negℝ (1ℝ +ℝ h)
    h1 = ≤ℝ-+-mono {z = negℝ (1ℝ +ℝ h)} upper

    r1 : ((1ℝ +ℝ h) +ℝ (E *ℝ h)) +ℝ negℝ (1ℝ +ℝ h)
       ≈ℝ (1ℝ +ℝ h) +ℝ ((E *ℝ h) +ℝ negℝ (1ℝ +ℝ h))
    r1 = +ℝ-assoc (1ℝ +ℝ h) (E *ℝ h) (negℝ (1ℝ +ℝ h))

    r2 : (1ℝ +ℝ h) +ℝ ((E *ℝ h) +ℝ negℝ (1ℝ +ℝ h))
       ≈ℝ (1ℝ +ℝ h) +ℝ (negℝ (1ℝ +ℝ h) +ℝ (E *ℝ h))
    r2 = +ℝ-cong ≈ℝ-refl (+ℝ-comm (E *ℝ h) (negℝ (1ℝ +ℝ h)))

    r3 : (1ℝ +ℝ h) +ℝ (negℝ (1ℝ +ℝ h) +ℝ (E *ℝ h))
       ≈ℝ ((1ℝ +ℝ h) +ℝ negℝ (1ℝ +ℝ h)) +ℝ (E *ℝ h)
    r3 = ≈ℝ-sym (+ℝ-assoc (1ℝ +ℝ h) (negℝ (1ℝ +ℝ h)) (E *ℝ h))

    r4 : ((1ℝ +ℝ h) +ℝ negℝ (1ℝ +ℝ h)) +ℝ (E *ℝ h)
       ≈ℝ 0ℝ +ℝ (E *ℝ h)
    r4 = +ℝ-cong (+ℝ-inverseʳ (1ℝ +ℝ h)) ≈ℝ-refl

    r5 : 0ℝ +ℝ (E *ℝ h) ≈ℝ E *ℝ h
    r5 = +ℝ-identityˡ (E *ℝ h)

    right≈ : ((1ℝ +ℝ h) +ℝ (E *ℝ h)) +ℝ negℝ (1ℝ +ℝ h) ≈ℝ E *ℝ h
    right≈ = ≈ℝ-trans r1 (≈ℝ-trans r2 (≈ℝ-trans r3 (≈ℝ-trans r4 r5)))

    left≈ : (expℝ (0ℝ +ℝ h) 0≤0h) +ℝ negℝ (1ℝ +ℝ h)
          ≈ℝ ((expℝ (0ℝ +ℝ h) 0≤0h -ℝ expℝ 0ℝ (≤ℝ-refl {0ℝ})) -ℝ (1ℝ *ℝ h))
    left≈ = ≈ℝ-trans (sub-frame (expℝ (0ℝ +ℝ h) 0≤0h) 1ℝ h)
               (res-rewrite (expℝ (0ℝ +ℝ h) 0≤0h) h)
  in
    ≤ℝ-resp-≈ left≈ right≈ h1

-- The right derivative of the cut at the origin is one: the radius is
-- the sixteenth of the tolerance, the lower side needs no radius at all
--
-- 割在原点处的右导数为壹：半径取容差的十六分之一，下侧并不需要半径
exp-deriv : DerivAtʳ-dom expℝ 0ℝ (≤ℝ-refl {0ℝ}) 1ℝ
exp-deriv k = (ε (k4 k)) , (0<ε (k4 k)) ,
  (λ h 0<h h<d 0≤0h →
    ( exp-deriv-upper k h 0<h h<d 0≤0h
    , exp-deriv-lower k h 0<h 0≤0h ))
