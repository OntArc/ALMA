------------------------------------------------------------------------
-- The residual of a product, split into its six terms
--
-- 乘积残差及其六项分解
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Product where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; +ℝ-identityʳ; +ℝ-inverseˡ)
open import Real.Interval.Derivative.Band using (swap-mid)
open import Real.Interval.Derivative.Core using (add-sub-self)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-comm; *ℝ-assoc; *ℝ-distribˡ-+; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using (+ℝ-cong; ≈-neg)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Subtracting a pair term by term
--
-- 一次减去两项时逐项相减

split-sub : (a b c s t : RealI) →
  ((a +ℝ b) +ℝ c) -ℝ (s +ℝ t) ≈ℝ ((a -ℝ s) +ℝ (b -ℝ t)) +ℝ c
split-sub a b c s t =
  let
    ns : RealI
    ns = negℝ s

    nt : RealI
    nt = negℝ t

    s0 : ((a +ℝ b) +ℝ c) +ℝ negℝ (s +ℝ t)
       ≈ℝ ((a +ℝ b) +ℝ c) +ℝ (ns +ℝ nt)
    s0 = +ℝ-cong ≈ℝ-refl (negℝ-+-distrib s t)

    s1 : ((a +ℝ b) +ℝ c) +ℝ (ns +ℝ nt)
       ≈ℝ ((a +ℝ b) +ℝ (ns +ℝ nt)) +ℝ c
    s1 =
      beginℝ
        ((a +ℝ b) +ℝ c) +ℝ (ns +ℝ nt)
          ≈ℝ⟨ +ℝ-assoc (a +ℝ b) c (ns +ℝ nt) ⟩
        (a +ℝ b) +ℝ (c +ℝ (ns +ℝ nt))
          ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-comm c (ns +ℝ nt)) ⟩
        (a +ℝ b) +ℝ ((ns +ℝ nt) +ℝ c)
          ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc (a +ℝ b) (ns +ℝ nt) c) ⟩
        ((a +ℝ b) +ℝ (ns +ℝ nt)) +ℝ c
        ∎ℝ

    s2 : ((a +ℝ b) +ℝ (ns +ℝ nt)) +ℝ c
       ≈ℝ ((a +ℝ ns) +ℝ (b +ℝ nt)) +ℝ c
    s2 = +ℝ-cong (swap-mid a b ns nt) ≈ℝ-refl
  in
    beginℝ
      ((a +ℝ b) +ℝ c) +ℝ negℝ (s +ℝ t)
        ≈ℝ⟨ s0 ⟩
      ((a +ℝ b) +ℝ c) +ℝ (ns +ℝ nt)
        ≈ℝ⟨ s1 ⟩
      ((a +ℝ b) +ℝ (ns +ℝ nt)) +ℝ c
        ≈ℝ⟨ s2 ⟩
      ((a +ℝ ns) +ℝ (b +ℝ nt)) +ℝ c
      ∎ℝ

------------------------------------------------------------------------
-- Expansion of a double sum
--
-- 两个和的相乘展开

-- Two sums multiply out into four products.
--
-- 两个和相乘展开成四个乘积。
prod-four : (X u Y v : RealI) →
  (X +ℝ u) *ℝ (Y +ℝ v) ≈ℝ (X *ℝ Y +ℝ X *ℝ v) +ℝ (u *ℝ Y +ℝ u *ℝ v)
prod-four X u Y v =
  let
    s1 : (X +ℝ u) *ℝ (Y +ℝ v) ≈ℝ X *ℝ (Y +ℝ v) +ℝ u *ℝ (Y +ℝ v)
    s1 = *ℝ-distribʳ-+ (Y +ℝ v) X u

    s2 : X *ℝ (Y +ℝ v) ≈ℝ X *ℝ Y +ℝ X *ℝ v
    s2 = *ℝ-distribˡ-+ X Y v

    s3 : u *ℝ (Y +ℝ v) ≈ℝ u *ℝ Y +ℝ u *ℝ v
    s3 = *ℝ-distribˡ-+ u Y v
  in
    ≈ℝ-trans s1 (+ℝ-cong s2 s3)

------------------------------------------------------------------------
-- Shuffles of the factors
--
-- 因子的重排

-- The middle factor of a triple product moves to the front.
--
-- 三个因子的乘积中，中间的因子换到最前。
mul3-shift : (a h x : RealI) → (a *ℝ h) *ℝ x ≈ℝ (a *ℝ x) *ℝ h
mul3-shift a h x =
  beginℝ
    (a *ℝ h) *ℝ x
      ≈ℝ⟨ *ℝ-assoc a h x ⟩
    a *ℝ (h *ℝ x)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm h x) ⟩
    a *ℝ (x *ℝ h)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc a x h) ⟩
    (a *ℝ x) *ℝ h
    ∎ℝ

-- The order of the factors of a quadruple product can be regrouped.
--
-- 四个因子的乘法可以重新结合。
mul4-shuffle : (l m h : RealI) →
  (l *ℝ h) *ℝ (m *ℝ h) ≈ℝ (l *ℝ m) *ℝ (h *ℝ h)
mul4-shuffle l m h =
  let
    s1 : (l *ℝ h) *ℝ (m *ℝ h) ≈ℝ l *ℝ (h *ℝ (m *ℝ h))
    s1 = *ℝ-assoc l h (m *ℝ h)

    s2 : l *ℝ (h *ℝ (m *ℝ h)) ≈ℝ l *ℝ ((m *ℝ h) *ℝ h)
    s2 = *ℝ-cong ≈ℝ-refl (*ℝ-comm h (m *ℝ h))

    s3 : l *ℝ ((m *ℝ h) *ℝ h) ≈ℝ l *ℝ (m *ℝ (h *ℝ h))
    s3 = *ℝ-cong ≈ℝ-refl (*ℝ-assoc m h h)

    s4 : l *ℝ (m *ℝ (h *ℝ h)) ≈ℝ (l *ℝ m) *ℝ (h *ℝ h)
    s4 = ≈ℝ-sym (*ℝ-assoc l m (h *ℝ h))
  in
    beginℝ
      (l *ℝ h) *ℝ (m *ℝ h)
        ≈ℝ⟨ s1 ⟩
      l *ℝ (h *ℝ (m *ℝ h))
        ≈ℝ⟨ s2 ⟩
      l *ℝ ((m *ℝ h) *ℝ h)
        ≈ℝ⟨ s3 ⟩
      l *ℝ (m *ℝ (h *ℝ h))
        ≈ℝ⟨ s4 ⟩
      (l *ℝ m) *ℝ (h *ℝ h)
      ∎ℝ

-- A slope times a spread increment resolves into its two parts, the
-- increment part carrying the slope on the outside.
--
-- 斜率乘展开后的增量，化为两部分，增量部分把斜率提到外侧。
v-shuffle : (X m h eg : RealI) →
  X *ℝ (m *ℝ h +ℝ eg) ≈ℝ (X *ℝ m) *ℝ h +ℝ X *ℝ eg
v-shuffle X m h eg =
  let
    s1 : X *ℝ (m *ℝ h +ℝ eg) ≈ℝ X *ℝ (m *ℝ h) +ℝ X *ℝ eg
    s1 = *ℝ-distribˡ-+ X (m *ℝ h) eg

    s2 : X *ℝ (m *ℝ h) ≈ℝ (X *ℝ m) *ℝ h
    s2 = ≈ℝ-sym (*ℝ-assoc X m h)
  in
    ≈ℝ-trans s1 (+ℝ-cong s2 ≈ℝ-refl)

-- The same on the other side, where the pair sits on the left.
--
-- 另一侧同样，只是两部分居于左侧。
u-shuffle : (l h ef Y : RealI) →
  (l *ℝ h +ℝ ef) *ℝ Y ≈ℝ (Y *ℝ l) *ℝ h +ℝ ef *ℝ Y
u-shuffle l h ef Y =
  let
    s1 : (l *ℝ h +ℝ ef) *ℝ Y ≈ℝ (l *ℝ h) *ℝ Y +ℝ ef *ℝ Y
    s1 = *ℝ-distribʳ-+ Y (l *ℝ h) ef

    s2 : (l *ℝ h) *ℝ Y ≈ℝ (Y *ℝ l) *ℝ h
    s2 =
      beginℝ
        (l *ℝ h) *ℝ Y
          ≈ℝ⟨ *ℝ-assoc l h Y ⟩
        l *ℝ (h *ℝ Y)
          ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-comm h Y) ⟩
        l *ℝ (Y *ℝ h)
          ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc l Y h) ⟩
        (l *ℝ Y) *ℝ h
          ≈ℝ⟨ *ℝ-cong (*ℝ-comm l Y) ≈ℝ-refl ⟩
        (Y *ℝ l) *ℝ h
        ∎ℝ
  in
    ≈ℝ-trans s1 (+ℝ-cong s2 ≈ℝ-refl)

------------------------------------------------------------------------
-- The two halves of the product of the increments
--
-- 增量乘积的两半

-- One slope-sided half of the increment product.
--
-- 增量乘积中由一个斜率承担的一半。
lh-expand : (l h m eg : RealI) →
  (l *ℝ h) *ℝ (m *ℝ h +ℝ eg)
    ≈ℝ (l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg
lh-expand l h m eg =
  let
    s1 : (l *ℝ h) *ℝ (m *ℝ h +ℝ eg)
       ≈ℝ (l *ℝ h) *ℝ (m *ℝ h) +ℝ (l *ℝ h) *ℝ eg
    s1 = *ℝ-distribˡ-+ (l *ℝ h) (m *ℝ h) eg
  in
    ≈ℝ-trans s1 (+ℝ-cong (mul4-shuffle l m h) ≈ℝ-refl)

-- The half carried by the residual.
--
-- 由残差承担的一半。
ef-expand : (ef m h eg : RealI) →
  ef *ℝ (m *ℝ h +ℝ eg) ≈ℝ (ef *ℝ m) *ℝ h +ℝ ef *ℝ eg
ef-expand ef m h eg =
  let
    s1 : ef *ℝ (m *ℝ h +ℝ eg) ≈ℝ ef *ℝ (m *ℝ h) +ℝ ef *ℝ eg
    s1 = *ℝ-distribˡ-+ ef (m *ℝ h) eg

    s2 : ef *ℝ (m *ℝ h) ≈ℝ (ef *ℝ m) *ℝ h
    s2 = ≈ℝ-sym (*ℝ-assoc ef m h)
  in
    ≈ℝ-trans s1 (+ℝ-cong s2 ≈ℝ-refl)

-- The whole product of the two increments.
--
-- 两个增量的整个乘积。
u-expand : (l h ef m eg : RealI) →
  (l *ℝ h +ℝ ef) *ℝ (m *ℝ h +ℝ eg)
    ≈ℝ ((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
         +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)
u-expand l h ef m eg =
  let
    s1 : (l *ℝ h +ℝ ef) *ℝ (m *ℝ h +ℝ eg)
       ≈ℝ (l *ℝ h) *ℝ (m *ℝ h +ℝ eg) +ℝ ef *ℝ (m *ℝ h +ℝ eg)
    s1 = *ℝ-distribʳ-+ (m *ℝ h +ℝ eg) (l *ℝ h) ef
  in
    ≈ℝ-trans s1 (+ℝ-cong (lh-expand l h m eg) (ef-expand ef m h eg))

-- The product of the two slopes splits along the increment.
--
-- 两个斜率之积沿增量拆开。
D-split : (X m Y l h : RealI) →
  (X *ℝ m +ℝ Y *ℝ l) *ℝ h ≈ℝ (X *ℝ m) *ℝ h +ℝ (Y *ℝ l) *ℝ h
D-split X m Y l h = *ℝ-distribʳ-+ h (X *ℝ m) (Y *ℝ l)

------------------------------------------------------------------------
-- Recovering the moved value from its residual
--
-- 由残差回推移动后的取值

-- A value equals the base plus the linear part plus its residual.
--
-- 取值等于基点加线性部分再加残差。
res-recover :
  (A X r ef : RealI) → ef ≈ℝ (A -ℝ X) -ℝ r →
  A ≈ℝ X +ℝ (r +ℝ ef)
res-recover A X r ef p =
  let
    s : RealI
    s = (A -ℝ X) -ℝ r

    q1 : r +ℝ ef ≈ℝ r +ℝ s
    q1 = +ℝ-cong ≈ℝ-refl p

    q2 : r +ℝ s ≈ℝ A -ℝ X
    q2 =
      beginℝ
        r +ℝ s
          ≈ℝ⟨ +ℝ-comm r s ⟩
        s +ℝ r
          ≈ℝ⟨ +ℝ-assoc (A -ℝ X) (negℝ r) r ⟩
        (A -ℝ X) +ℝ (negℝ r +ℝ r)
          ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-inverseˡ r) ⟩
        (A -ℝ X) +ℝ 0ℝ
          ≈ℝ⟨ +ℝ-identityʳ (A -ℝ X) ⟩
        A -ℝ X
        ∎ℝ

    q5 : X +ℝ (r +ℝ ef) ≈ℝ X +ℝ (A -ℝ X)
    q5 = +ℝ-cong ≈ℝ-refl (≈ℝ-trans q1 q2)

    q6 : X +ℝ (A -ℝ X) ≈ℝ A
    q6 =
      beginℝ
        X +ℝ (A -ℝ X)
          ≈ℝ⟨ +ℝ-comm X (A -ℝ X) ⟩
        (A -ℝ X) +ℝ X
          ≈ℝ⟨ +ℝ-assoc A (negℝ X) X ⟩
        A +ℝ (negℝ X +ℝ X)
          ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-inverseˡ X) ⟩
        A +ℝ 0ℝ
          ≈ℝ⟨ +ℝ-identityʳ A ⟩
        A
        ∎ℝ
  in
    ≈ℝ-sym (≈ℝ-trans q5 q6)

------------------------------------------------------------------------
-- The residual identity
--
-- 残差恒等式

-- With both increments split into a slope part and a residual part, the
-- product residual becomes six terms: a squared increment, two crossed
-- increments, two residual-source terms, and one residual product.
--
-- 两处增量都拆成斜率部分与残差部分后，乘积残差化为六项：一个增量平方、
-- 两个交叉增量、两个残差与已知量的乘积，以及一个残差乘积。
prod-res :
  (X Y l m h ef eg : RealI) →
  (((X +ℝ (l *ℝ h +ℝ ef)) *ℝ (Y +ℝ (m *ℝ h +ℝ eg)) -ℝ X *ℝ Y)
    -ℝ ((X *ℝ m +ℝ Y *ℝ l) *ℝ h))
  ≈ℝ (X *ℝ eg +ℝ ef *ℝ Y)
     +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
         +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))
prod-res X Y l m h ef eg =
  let
    A : RealI
    A = X +ℝ (l *ℝ h +ℝ ef)

    B : RealI
    B = Y +ℝ (m *ℝ h +ℝ eg)

    u : RealI
    u = l *ℝ h +ℝ ef

    v : RealI
    v = m *ℝ h +ℝ eg

    D : RealI
    D = (X *ℝ m +ℝ Y *ℝ l) *ℝ h

    D' : RealI
    D' = (X *ℝ m) *ℝ h +ℝ (Y *ℝ l) *ℝ h

    s : RealI
    s = (X *ℝ m) *ℝ h

    t : RealI
    t = (Y *ℝ l) *ℝ h

    S : RealI
    S = X *ℝ v +ℝ (u *ℝ Y +ℝ u *ℝ v)

    r1 : A *ℝ B ≈ℝ X *ℝ Y +ℝ S
    r1 = ≈ℝ-trans (prod-four X u Y v)
           (+ℝ-assoc (X *ℝ Y) (X *ℝ v) (u *ℝ Y +ℝ u *ℝ v))

    r2 : (A *ℝ B -ℝ X *ℝ Y) ≈ℝ S
    r2 = ≈ℝ-trans (+ℝ-cong r1 ≈ℝ-refl)
           (add-sub-self (X *ℝ Y) S)

    r3 : (A *ℝ B -ℝ X *ℝ Y) -ℝ D ≈ℝ S -ℝ D'
    r3 = ≈ℝ-trans (+ℝ-cong r2 ≈ℝ-refl)
           (+ℝ-cong ≈ℝ-refl (≈-neg (D-split X m Y l h)))

    r4 : S -ℝ D' ≈ℝ ((X *ℝ v +ℝ u *ℝ Y) +ℝ u *ℝ v) -ℝ D'
    r4 = +ℝ-cong (≈ℝ-sym (+ℝ-assoc (X *ℝ v) (u *ℝ Y) (u *ℝ v))) ≈ℝ-refl

    r5 : ((X *ℝ v +ℝ u *ℝ Y) +ℝ u *ℝ v) -ℝ D'
       ≈ℝ ((X *ℝ v -ℝ s) +ℝ (u *ℝ Y -ℝ t)) +ℝ u *ℝ v
    r5 = split-sub (X *ℝ v) (u *ℝ Y) (u *ℝ v) s t

    rv : X *ℝ v -ℝ s ≈ℝ X *ℝ eg
    rv = ≈ℝ-trans (+ℝ-cong (v-shuffle X m h eg) ≈ℝ-refl)
           (add-sub-self s (X *ℝ eg))

    ru : u *ℝ Y -ℝ t ≈ℝ ef *ℝ Y
    ru = ≈ℝ-trans (+ℝ-cong (u-shuffle l h ef Y) ≈ℝ-refl)
           (add-sub-self t (ef *ℝ Y))

    r6 : ((X *ℝ v -ℝ s) +ℝ (u *ℝ Y -ℝ t)) +ℝ u *ℝ v
       ≈ℝ (X *ℝ eg +ℝ ef *ℝ Y) +ℝ u *ℝ v
    r6 = +ℝ-cong (+ℝ-cong rv ru) ≈ℝ-refl

    r7 : (X *ℝ eg +ℝ ef *ℝ Y) +ℝ u *ℝ v
       ≈ℝ (X *ℝ eg +ℝ ef *ℝ Y)
          +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
              +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))
    r7 = +ℝ-cong ≈ℝ-refl (u-expand l h ef m eg)
  in
    beginℝ
      (A *ℝ B -ℝ X *ℝ Y) -ℝ D
        ≈ℝ⟨ r3 ⟩
      S -ℝ D'
        ≈ℝ⟨ r4 ⟩
      ((X *ℝ v +ℝ u *ℝ Y) +ℝ u *ℝ v) -ℝ D'
        ≈ℝ⟨ r5 ⟩
      ((X *ℝ v -ℝ s) +ℝ (u *ℝ Y -ℝ t)) +ℝ u *ℝ v
        ≈ℝ⟨ r6 ⟩
      (X *ℝ eg +ℝ ef *ℝ Y) +ℝ u *ℝ v
        ≈ℝ⟨ r7 ⟩
      (X *ℝ eg +ℝ ef *ℝ Y)
        +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
            +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))
      ∎ℝ
