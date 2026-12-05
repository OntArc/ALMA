------------------------------------------------------------------------
-- The exponential addition law at real points
--
-- 实数点处的指数加法律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Exp.AddReal where

open import Data.Nat using (ℕ; zero)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _<_; _≤_)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; <⇒≤; +-mono-≤; +-assoc; +-comm; *-assoc
  ; *-identityʳ; *-distribˡ-+)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0<1)
open import Real using (embed; ε; 0<ε)
open import Real.Archimedean using (rat-shrink; ε-≤-1; le-add-right)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.ArithLaws using
  (+ℝ-comm; sub-add-cancelℝ; +ℝ-identityˡ)
open import Real.Interval.Continuity using (Close; 0<embedℚ)
open import Real.Interval.DensityArch using (dense; ≤ℝ-of-slack)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using
  (expℝ-close-window; expℝ-mono; expℝ-nonNeg)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Embed using (embedℚ-+)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Exp.Core using (expPartial; expPartial-zero)
open import Real.Interval.Exp.Lipschitz using
  (expPartial-bound; prod-nonNeg)
open import Real.Interval.Exp.Order using (expPartial-le-param)
open import Real.Interval.Exp.AddShift using
  (expℝ-add-shift-le; expℝ-add-shift-ge; rat-window-nonNeg; 0≤shift)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Order using (*ℝ-≤-mono; ≈-<-respʳ)
open import Real.Interval.Mul.Laws using (*ℝ-comm)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (<⇒≤ℝ; ≈⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-<trans; ≤ℝ-antisym)
open import Real.Interval.OrderLaws using (≈-<-resp; <-+mono)
open import Real.Interval.Rational using (+rearrange)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Reasoning.Order using (beginℝ≤_; _≤ℝ⟨_⟩_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤; embedℚ-reflect)

------------------------------------------------------------------------
-- Rearranging window endpoints
--
-- 窗端点的重排

-- The second window shifts the left endpoint by its whole width.
--
-- 第二个窗把左端点平移它自己的整个宽度。
qshift : (a b h : ℚ) → 0ℚ ≤ h → (a + h) + b ≤ (a + b) + (h + h)
qshift a b h 0≤h =
  let
    grown : (a + b) + h ≤ (a + b) + (h + h)
    grown = ≤-trans
              (le-add-right ((a + b) + h) h 0≤h)
              (≤-reflexive (+-assoc (a + b) h h))
  in
    ≤-trans (≤-reflexive (+rearrange a h b)) grown

-- Two summed windows carry twice the single width.
--
-- 两个窗相加，宽度是单窗的两倍。
qdouble : (a b h : ℚ) → (a + h) + (b + h) ≡ (a + b) + (h + h)
qdouble a b h =
  begin
    (a + h) + (b + h)
      ≡⟨ sym (+-assoc (a + h) b h) ⟩
    ((a + h) + b) + h
      ≡⟨ cong (λ z → z + h) (+rearrange a h b) ⟩
    ((a + b) + h) + h
      ≡⟨ +-assoc (a + b) h h ⟩
    (a + b) + (h + h)
  ∎

-- The pair window stays below the point where the partial sums are bounded.
--
-- 并窗落在部分和被界住的那个点之下。
qbelow : (a b h U V : ℚ) → h ≤ 1ℚ → a + 1ℚ ≤ U → b + 1ℚ ≤ V
       → (a + b) + (h + h) ≤ U + V
qbelow a b h U V h≤1 a≤U b≤V =
  begin≤
    (a + b) + (h + h)
      ≤⟨ +-mono-≤ (≤-refl {a + b}) (+-mono-≤ h≤1 h≤1) ⟩
    (a + b) + (1ℚ + 1ℚ)
      ≈⟨ sym (qdouble a b 1ℚ) ⟩
    (a + 1ℚ) + (b + 1ℚ)
      ≤⟨ +-mono-≤ a≤U b≤V ⟩
    U + V
      ≤∎

-- The doubled width expressed against the tolerance.
--
-- 双倍宽度换算成容差。
qbudget : (hh B : ℚ)
       → (hh + hh) * (1ℚ + B) + hh ≡ hh * (((1ℚ + 1ℚ) * (1ℚ + B)) + 1ℚ)
qbudget hh B =
  let
    twice : hh + hh ≡ hh * (1ℚ + 1ℚ)
    twice = trans (sym (cong₂ (λ u v → u + v) (*-identityʳ hh) (*-identityʳ hh)))
              (sym (*-distribˡ-+ hh 1ℚ 1ℚ))

    merged : (hh + hh) * (1ℚ + B) ≡ hh * ((1ℚ + 1ℚ) * (1ℚ + B))
    merged = trans (cong (λ z → z * (1ℚ + B)) twice)
               (*-assoc hh (1ℚ + 1ℚ) (1ℚ + B))

    summed : hh * ((1ℚ + 1ℚ) * (1ℚ + B)) + hh
           ≡ hh * (((1ℚ + 1ℚ) * (1ℚ + B)) + 1ℚ)
    summed = trans (cong (λ z → hh * ((1ℚ + 1ℚ) * (1ℚ + B)) + z)
                      (sym (*-identityʳ hh)))
               (sym (*-distribˡ-+ hh ((1ℚ + 1ℚ) * (1ℚ + B)) 1ℚ))
  in
    trans (cong (λ z → z + hh) merged) summed

-- A sum of embedded rationals is the embedded sum.
--
-- 嵌入有理数之和是嵌入的和。
sum-emb : (p q : ℚ) → embedℚ p +ℝ embedℚ q ≈ℝ embedℚ (p + q)
sum-emb p q = ≈ℝ-sym (embedℚ-+ p q)

------------------------------------------------------------------------
-- Sums and tolerances at the real level
--
-- 实数层的和与容差

-- Every real point lies strictly below itself plus one.
--
-- 每个实数点都严格位于它自身加一之下。
lt-self-plus-one : (z : RealI) → z <ℝ z +ℝ embedℚ 1ℚ
lt-self-plus-one z =
  ≈-<-respʳ (+ℝ-comm (embedℚ 1ℚ) z)
    (≈-<-resp (+ℝ-identityˡ z)
      (<-+mono 0ℝ (embedℚ 1ℚ) z (0<embedℚ 1ℚ 0<1)))

-- Two nonnegative reals have a nonnegative sum.
--
-- 两个非负实数之和非负。
0≤add : (a b : RealI) → 0ℝ ≤ℝ a → 0ℝ ≤ℝ b → 0ℝ ≤ℝ a +ℝ b
0≤add a b 0≤a 0≤b =
  ≤ℝ-resp-≈ (+ℝ-identityˡ 0ℝ) (≈ℝ-refl {a +ℝ b})
    (≤ℝ-trans (≤ℝ-+-mono 0≤a) (≤ℝ-+-monoˡ 0≤b))

-- A tolerance subtracted on one side reappears added on the other.
--
-- 一侧减去的容差在另一侧加回来。
lt-of-sub-lt : (a b : RealI) (d : ℚ)
             → a -ℝ embedℚ d <ℝ b → a <ℝ b +ℝ embedℚ d
lt-of-sub-lt a b d h =
  ≈-<-resp (sub-add-cancelℝ a (embedℚ d))
    (<-+mono (a -ℝ embedℚ d) b (embedℚ d) h)

-- The lower branch of closeness.
--
-- 邻近关系的下界支。
close-below : (d : ℚ) (A B : RealI) → Close d A B → A ≤ℝ B +ℝ embedℚ d
close-below d A B c = <⇒≤ℝ (lt-of-sub-lt A B d (proj₁ c))

-- The upper branch of closeness.
--
-- 邻近关系的上界支。
close-above : (d : ℚ) (A B : RealI) → Close d A B → B ≤ℝ A +ℝ embedℚ d
close-above d A B c = <⇒≤ℝ (proj₂ c)

------------------------------------------------------------------------
-- Steps of the window assembly
--
-- 窗装配的中间步骤

-- Two nonnegative rationals have a nonnegative sum.
--
-- 两个非负有理数之和非负。
qadd-nonNeg : (p q : ℚ) → 0ℚ ≤ p → 0ℚ ≤ q → 0ℚ ≤ p + q
qadd-nonNeg p q 0≤p 0≤q = ≤-trans 0≤p (le-add-right p q 0≤q)

-- A rational point above a nonnegative argument that also clears one.
--
-- 一个既在非负自变元之上、又越过其加一的有理点。
dense-above-one :
    (z : RealI) (0≤z : 0ℝ ≤ℝ z)
  → Σ ℚ (λ t → (z +ℝ embedℚ 1ℚ <ℝ embedℚ t)
              × (embedℚ t <ℝ (z +ℝ embedℚ 1ℚ) +ℝ embedℚ 1ℚ)
              × (0ℚ ≤ t))
dense-above-one z 0≤z =
  let
    z1<z2 : z +ℝ embedℚ 1ℚ <ℝ (z +ℝ embedℚ 1ℚ) +ℝ embedℚ 1ℚ
    z1<z2 = lt-self-plus-one (z +ℝ embedℚ 1ℚ)

    up : Σ ℚ (λ t → (z +ℝ embedℚ 1ℚ <ℝ embedℚ t)
                  × (embedℚ t <ℝ (z +ℝ embedℚ 1ℚ) +ℝ embedℚ 1ℚ))
    up = dense {z +ℝ embedℚ 1ℚ} {(z +ℝ embedℚ 1ℚ) +ℝ embedℚ 1ℚ} z1<z2

    0≤z1 : 0ℝ ≤ℝ z +ℝ embedℚ 1ℚ
    0≤z1 = 0≤add z (embedℚ 1ℚ) 0≤z (<⇒≤ℝ (0<embedℚ 1ℚ 0<1))
  in
    ( proj₁ up
    , proj₁ (proj₂ up)
    , proj₂ (proj₂ up)
    , <⇒≤ (embedℚ-reflect 0ℚ (proj₁ up)
             (≤ℝ-<trans 0≤z1 (proj₁ (proj₂ up)))
          )
    )

-- A window end one above the start stays below a bound.
--
-- 起点加一的窗端落在某个界之下。
embed-plus-one-lt :
    (p U₀ : ℚ) (z : RealI)
  → embedℚ p ≤ℝ z → z +ℝ embedℚ 1ℚ <ℝ embedℚ U₀
  → p + 1ℚ < U₀
embed-plus-one-lt p U₀ z p≤z z1<U₀ =
  embedℚ-reflect (p + 1ℚ) U₀
    (≤ℝ-<trans
      (≤ℝ-resp-≈ (sum-emb p 1ℚ) (≈ℝ-refl {z +ℝ embedℚ 1ℚ})
        (≤ℝ-+-mono {embedℚ p} {z} {embedℚ 1ℚ} p≤z))
      z1<U₀)

-- A pair of rational ends bounds a pair of real points from below.
--
-- 一对有理端点从下方界定一对实数点。
window-low : (p q : ℚ) (u v : RealI)
           → embedℚ p ≤ℝ u → embedℚ q ≤ℝ v
           → embedℚ (p + q) ≤ℝ u +ℝ v
window-low p q u v p≤u q≤v =
  ≤ℝ-resp-≈ (sum-emb p q) (≈ℝ-refl {u +ℝ v})
    (≤ℝ-trans
      (≤ℝ-+-mono {embedℚ p} {u} {embedℚ q} p≤u)
      (≤ℝ-+-monoˡ {embedℚ q} {v} {u} q≤v))

-- A pair of points inside the shifted windows stays inside the sum window.
--
-- 落在平移窗内的一对点落在和窗之内。
window-high : (p q h : ℚ) (u v : RealI)
            → u ≤ℝ embedℚ (p + h) → v ≤ℝ embedℚ (q + h)
            → u +ℝ v ≤ℝ embedℚ ((p + q) + (h + h))
window-high p q h u v u≤ph v≤qh =
  ≤ℝ-trans
    (≤ℝ-trans
      (≤ℝ-+-mono {u} {embedℚ (p + h)} {v} u≤ph)
      (≤ℝ-+-monoˡ {v} {embedℚ (q + h)} {embedℚ (p + h)} v≤qh))
    (≤ℝ-trans
      (≈⇒≤ℝ (sum-emb (p + h) (q + h)))
      (embedℚ-≤ ((p + h) + (q + h)) ((p + q) + (h + h))
        (≤-reflexive (qdouble p q h))))

-- A bound on the partial sums at the zeroth step is nonnegative.
--
-- 第零步的部分和界是非负的。
bound-nonNeg : (p : ℚ) (B : ℚ) → ((j : ℕ) → expPartial p j ≤ B)
             → 0ℚ ≤ B
bound-nonNeg p B bnd = subst (λ z → z ≤ B) (expPartial-zero p) (bnd zero)

-- A bound at a larger parameter bounds every smaller one.
--
-- 较大参数处的界同样界住较小参数。
window-bound : (p u : ℚ) (0≤p : 0ℚ ≤ p) (p≤u : p ≤ u) (B : ℚ)
             → ((j : ℕ) → expPartial u j ≤ B)
             → (j : ℕ) → expPartial p j ≤ B
window-bound p u 0≤p p≤u B bnd j =
  ≤-trans (expPartial-le-param p u 0≤p p≤u j) (bnd j)

------------------------------------------------------------------------
-- The lower half
--
-- 下界半支

-- The lower branch at a fixed tolerance.
--
-- 固定容差下的下界支。
expℝ-add-real-le-of-tol :
    (x : RealI) (0≤x : 0ℝ ≤ℝ x) (y : RealI) (0≤y : 0ℝ ≤ℝ y)
    (e : ℚ) (0<e : 0ℚ < e)
  → expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y)
    ≤ℝ expℝ x 0≤x *ℝ expℝ y 0≤y +ℝ embedℚ e
expℝ-add-real-le-of-tol x 0≤x y 0≤y e 0<e =
  let
    X : RealI
    X = expℝ x 0≤x

    Y : RealI
    Y = expℝ y 0≤y

    XY : RealI
    XY = X *ℝ Y

    -- Rational points above the two arguments plus one.
    --
    -- 两个自变元加一之上的有理点。
    upx : Σ ℚ (λ t → (x +ℝ embedℚ 1ℚ <ℝ embedℚ t)
                  × (embedℚ t <ℝ (x +ℝ embedℚ 1ℚ) +ℝ embedℚ 1ℚ)
                  × (0ℚ ≤ t))
    upx = dense-above-one x 0≤x

    U₀ : ℚ
    U₀ = proj₁ upx

    x1<U₀ : x +ℝ embedℚ 1ℚ <ℝ embedℚ U₀
    x1<U₀ = proj₁ (proj₂ upx)

    0≤U₀ : 0ℚ ≤ U₀
    0≤U₀ = proj₂ (proj₂ (proj₂ upx))

    upy : Σ ℚ (λ t → (y +ℝ embedℚ 1ℚ <ℝ embedℚ t)
                  × (embedℚ t <ℝ (y +ℝ embedℚ 1ℚ) +ℝ embedℚ 1ℚ)
                  × (0ℚ ≤ t))
    upy = dense-above-one y 0≤y

    V₀ : ℚ
    V₀ = proj₁ upy

    y1<V₀ : y +ℝ embedℚ 1ℚ <ℝ embedℚ V₀
    y1<V₀ = proj₁ (proj₂ upy)

    0≤V₀ : 0ℚ ≤ V₀
    0≤V₀ = proj₂ (proj₂ (proj₂ upy))

    U : ℚ
    U = U₀ + V₀

    0≤U : 0ℚ ≤ U
    0≤U = qadd-nonNeg U₀ V₀ 0≤U₀ 0≤V₀

    ub : Σ ℚ (λ B → (j : ℕ) → expPartial U j ≤ B)
    ub = expPartial-bound U 0≤U 1ℚ 0<1

    B : ℚ
    B = proj₁ ub

    bndU : (j : ℕ) → expPartial U j ≤ B
    bndU = proj₂ ub

    0≤B : 0ℚ ≤ B
    0≤B = bound-nonNeg U B bndU

    0≤1B : 0ℚ ≤ 1ℚ + B
    0≤1B = qadd-nonNeg 1ℚ B (<⇒≤ 0<1) 0≤B

    0≤2 : 0ℚ ≤ 1ℚ + 1ℚ
    0≤2 = qadd-nonNeg 1ℚ 1ℚ (<⇒≤ 0<1) (<⇒≤ 0<1)

    cc : ℚ
    cc = ((1ℚ + 1ℚ) * (1ℚ + B)) + 1ℚ

    0≤cc : 0ℚ ≤ cc
    0≤cc = ≤-trans (prod-nonNeg (1ℚ + 1ℚ) (1ℚ + B) 0≤2 0≤1B)
             (le-add-right ((1ℚ + 1ℚ) * (1ℚ + B)) 1ℚ (<⇒≤ 0<1))

    sh : Σ ℕ (λ j → ε j * cc < e)
    sh = rat-shrink cc 0≤cc e 0<e

    jj : ℕ
    jj = proj₁ sh

    shr : ε jj * cc < e
    shr = proj₂ sh

    hh : ℚ
    hh = ε jj

    0<hh : 0ℚ < hh
    0<hh = 0<ε jj

    0≤hh : 0ℚ ≤ hh
    0≤hh = <⇒≤ 0<hh

    hh≤1 : hh ≤ 1ℚ
    hh≤1 = ε-≤-1 jj

    -- The same width serves both arguments.
    --
    -- 两个自变元共用同一个宽度。
    winx : Σ ℚ (λ p → (0ℚ ≤ p)
                   × (embedℚ p ≤ℝ x × x ≤ℝ embedℚ (p + hh)))
    winx = rat-window-nonNeg x 0≤x hh 0<hh

    winy : Σ ℚ (λ p → (0ℚ ≤ p)
                   × (embedℚ p ≤ℝ y × y ≤ℝ embedℚ (p + hh)))
    winy = rat-window-nonNeg y 0≤y hh 0<hh

    a : ℚ
    a = proj₁ winx

    0≤a : 0ℚ ≤ a
    0≤a = proj₁ (proj₂ winx)

    a≤x : embedℚ a ≤ℝ x
    a≤x = proj₁ (proj₂ (proj₂ winx))

    x≤ah : x ≤ℝ embedℚ (a + hh)
    x≤ah = proj₂ (proj₂ (proj₂ winx))

    b : ℚ
    b = proj₁ winy

    0≤b : 0ℚ ≤ b
    0≤b = proj₁ (proj₂ winy)

    b≤y : embedℚ b ≤ℝ y
    b≤y = proj₁ (proj₂ (proj₂ winy))

    y≤bh : y ≤ℝ embedℚ (b + hh)
    y≤bh = proj₂ (proj₂ (proj₂ winy))

    q : ℚ
    q = a + b

    0≤q : 0ℚ ≤ q
    0≤q = qadd-nonNeg a b 0≤a 0≤b

    w : ℚ
    w = hh + hh

    0≤w : 0ℚ ≤ w
    0≤w = qadd-nonNeg hh hh 0≤hh 0≤hh

    0≤qw : 0ℚ ≤ q + w
    0≤qw = qadd-nonNeg q w 0≤q 0≤w

    -- The endpoints of the pair window stay inside the bounded point.
    --
    -- 并窗的端点落在受界的点之内。
    a1<U₀ : a + 1ℚ < U₀
    a1<U₀ = embed-plus-one-lt a U₀ x a≤x x1<U₀

    b1<V₀ : b + 1ℚ < V₀
    b1<V₀ = embed-plus-one-lt b V₀ y b≤y y1<V₀

    qw≤U : q + w ≤ U
    qw≤U = qbelow a b hh U₀ V₀ hh≤1 (<⇒≤ a1<U₀) (<⇒≤ b1<V₀)

    bndq : (j : ℕ) → expPartial (q + w) j ≤ B
    bndq = window-bound (q + w) U 0≤qw qw≤U B bndU

    -- The point at the lower rational end of the pair window.
    --
    -- 并窗有理下端处的那个点。
    X0 : RealI
    X0 = x +ℝ embedℚ b

    0≤X0 : 0ℝ ≤ℝ X0
    0≤X0 = 0≤shift x 0≤x b 0≤b

    wpl : embedℚ q ≤ℝ X0
    wpl = window-low a b x (embedℚ b) a≤x (≈⇒≤ℝ (≈ℝ-refl {embedℚ b}))

    wqu : X0 ≤ℝ embedℚ (q + w)
    wqu = window-high a b hh x (embedℚ b) x≤ah
            (embedℚ-≤ b (b + hh) (le-add-right b hh 0≤hh))

    wypl : embedℚ q ≤ℝ x +ℝ y
    wypl = window-low a b x y a≤x b≤y

    wyqu : x +ℝ y ≤ℝ embedℚ (q + w)
    wyqu = window-high a b hh x y x≤ah y≤bh

    -- The tolerance supplied by the closeness statement.
    --
    -- 邻近关系给出的容差。
    d : ℚ
    d = w * (1ℚ + B) + hh

    d≤e : d ≤ e
    d≤e = ≤-trans (≤-reflexive (qbudget hh B)) (<⇒≤ shr)

    cX0 : Close d (expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y)) (expℝ X0 0≤X0)
    cX0 = expℝ-close-window q w 0≤q 0≤w B bndq hh 0<hh
            (x +ℝ y) X0 (0≤add x y 0≤x 0≤y) 0≤X0 wypl wyqu wpl wqu

    -- Closing the argument chain.
    --
    -- 收束论证链。
    Y1 : RealI
    Y1 = expℝ (embedℚ b) (embed-nonNeg b 0≤b)

    Y1≤Y : Y1 ≤ℝ Y
    Y1≤Y = expℝ-mono (embedℚ b) y (embed-nonNeg b 0≤b) 0≤y b≤y

    XY1 : RealI
    XY1 = X *ℝ Y1

    P0 : expℝ X0 0≤X0 ≤ℝ XY1
    P0 = expℝ-add-shift-le x 0≤x b 0≤b

    M1 : Y1 *ℝ X ≤ℝ Y *ℝ X
    M1 = *ℝ-≤-mono Y1 Y X Y1≤Y (expℝ-nonNeg x 0≤x)

    P1 : XY1 ≤ℝ XY
    P1 = ≤ℝ-resp-≈ (≈ℝ-sym (*ℝ-comm X Y1)) (≈ℝ-sym (*ℝ-comm X Y)) M1

    P2 : XY1 +ℝ embedℚ d ≤ℝ XY +ℝ embedℚ d
    P2 = ≤ℝ-+-mono {XY1} {XY} {embedℚ d} P1

    P3 : XY +ℝ embedℚ d ≤ℝ XY +ℝ embedℚ e
    P3 = ≤ℝ-+-monoˡ {embedℚ d} {embedℚ e} {XY} (embedℚ-≤ d e d≤e)
  in
    beginℝ≤ expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y)
      ≤ℝ⟨ close-below d (expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y))
             (expℝ X0 0≤X0) cX0 ⟩
    expℝ X0 0≤X0 +ℝ embedℚ d
      ≤ℝ⟨ ≤ℝ-+-mono {expℝ X0 0≤X0} {XY1} {embedℚ d} P0 ⟩
    XY1 +ℝ embedℚ d
      ≤ℝ⟨ P2 ⟩
    XY +ℝ embedℚ d
      ≤ℝ⟨ P3 ⟩
    XY +ℝ embedℚ e
      ≤ℝ∎

-- The lower half of the addition law.
--
-- 加法律的下界半支。
expℝ-add-real-le :
    (x : RealI) (0≤x : 0ℝ ≤ℝ x) (y : RealI) (0≤y : 0ℝ ≤ℝ y)
  → expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y)
    ≤ℝ expℝ x 0≤x *ℝ expℝ y 0≤y
expℝ-add-real-le x 0≤x y 0≤y =
  ≤ℝ-of-slack (expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y))
    (expℝ x 0≤x *ℝ expℝ y 0≤y)
    (λ e 0<e → expℝ-add-real-le-of-tol x 0≤x y 0≤y e 0<e)

------------------------------------------------------------------------
-- The upper half
--
-- 上界半支

-- The upper branch at a fixed tolerance.
--
-- 固定容差下的上界支。
expℝ-add-real-ge-of-tol :
    (x : RealI) (0≤x : 0ℝ ≤ℝ x) (y : RealI) (0≤y : 0ℝ ≤ℝ y)
    (e : ℚ) (0<e : 0ℚ < e)
  → expℝ x 0≤x *ℝ expℝ y 0≤y
    ≤ℝ expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y) +ℝ embedℚ e
expℝ-add-real-ge-of-tol x 0≤x y 0≤y e 0<e =
  let
    X : RealI
    X = expℝ x 0≤x

    Y : RealI
    Y = expℝ y 0≤y

    upx : Σ ℚ (λ t → (x +ℝ embedℚ 1ℚ <ℝ embedℚ t)
                  × (embedℚ t <ℝ (x +ℝ embedℚ 1ℚ) +ℝ embedℚ 1ℚ)
                  × (0ℚ ≤ t))
    upx = dense-above-one x 0≤x

    U₀ : ℚ
    U₀ = proj₁ upx

    x1<U₀ : x +ℝ embedℚ 1ℚ <ℝ embedℚ U₀
    x1<U₀ = proj₁ (proj₂ upx)

    0≤U₀ : 0ℚ ≤ U₀
    0≤U₀ = proj₂ (proj₂ (proj₂ upx))

    upy : Σ ℚ (λ t → (y +ℝ embedℚ 1ℚ <ℝ embedℚ t)
                  × (embedℚ t <ℝ (y +ℝ embedℚ 1ℚ) +ℝ embedℚ 1ℚ)
                  × (0ℚ ≤ t))
    upy = dense-above-one y 0≤y

    V₀ : ℚ
    V₀ = proj₁ upy

    y1<V₀ : y +ℝ embedℚ 1ℚ <ℝ embedℚ V₀
    y1<V₀ = proj₁ (proj₂ upy)

    0≤V₀ : 0ℚ ≤ V₀
    0≤V₀ = proj₂ (proj₂ (proj₂ upy))

    U : ℚ
    U = U₀ + V₀

    0≤U : 0ℚ ≤ U
    0≤U = qadd-nonNeg U₀ V₀ 0≤U₀ 0≤V₀

    ub : Σ ℚ (λ B → (j : ℕ) → expPartial U j ≤ B)
    ub = expPartial-bound U 0≤U 1ℚ 0<1

    B : ℚ
    B = proj₁ ub

    bndU : (j : ℕ) → expPartial U j ≤ B
    bndU = proj₂ ub

    0≤B : 0ℚ ≤ B
    0≤B = bound-nonNeg U B bndU

    0≤1B : 0ℚ ≤ 1ℚ + B
    0≤1B = qadd-nonNeg 1ℚ B (<⇒≤ 0<1) 0≤B

    0≤2 : 0ℚ ≤ 1ℚ + 1ℚ
    0≤2 = qadd-nonNeg 1ℚ 1ℚ (<⇒≤ 0<1) (<⇒≤ 0<1)

    cc : ℚ
    cc = ((1ℚ + 1ℚ) * (1ℚ + B)) + 1ℚ

    0≤cc : 0ℚ ≤ cc
    0≤cc = ≤-trans (prod-nonNeg (1ℚ + 1ℚ) (1ℚ + B) 0≤2 0≤1B)
             (le-add-right ((1ℚ + 1ℚ) * (1ℚ + B)) 1ℚ (<⇒≤ 0<1))

    sh : Σ ℕ (λ j → ε j * cc < e)
    sh = rat-shrink cc 0≤cc e 0<e

    jj : ℕ
    jj = proj₁ sh

    shr : ε jj * cc < e
    shr = proj₂ sh

    hh : ℚ
    hh = ε jj

    0<hh : 0ℚ < hh
    0<hh = 0<ε jj

    0≤hh : 0ℚ ≤ hh
    0≤hh = <⇒≤ 0<hh

    hh≤1 : hh ≤ 1ℚ
    hh≤1 = ε-≤-1 jj

    -- The same width serves both arguments.
    --
    -- 两个自变元共用同一个宽度。
    winx : Σ ℚ (λ p → (0ℚ ≤ p)
                   × (embedℚ p ≤ℝ x × x ≤ℝ embedℚ (p + hh)))
    winx = rat-window-nonNeg x 0≤x hh 0<hh

    winy : Σ ℚ (λ p → (0ℚ ≤ p)
                   × (embedℚ p ≤ℝ y × y ≤ℝ embedℚ (p + hh)))
    winy = rat-window-nonNeg y 0≤y hh 0<hh

    a : ℚ
    a = proj₁ winx

    0≤a : 0ℚ ≤ a
    0≤a = proj₁ (proj₂ winx)

    a≤x : embedℚ a ≤ℝ x
    a≤x = proj₁ (proj₂ (proj₂ winx))

    x≤ah : x ≤ℝ embedℚ (a + hh)
    x≤ah = proj₂ (proj₂ (proj₂ winx))

    b : ℚ
    b = proj₁ winy

    0≤b : 0ℚ ≤ b
    0≤b = proj₁ (proj₂ winy)

    b≤y : embedℚ b ≤ℝ y
    b≤y = proj₁ (proj₂ (proj₂ winy))

    y≤bh : y ≤ℝ embedℚ (b + hh)
    y≤bh = proj₂ (proj₂ (proj₂ winy))

    q : ℚ
    q = a + b

    0≤q : 0ℚ ≤ q
    0≤q = qadd-nonNeg a b 0≤a 0≤b

    w : ℚ
    w = hh + hh

    0≤w : 0ℚ ≤ w
    0≤w = qadd-nonNeg hh hh 0≤hh 0≤hh

    0≤qw : 0ℚ ≤ q + w
    0≤qw = qadd-nonNeg q w 0≤q 0≤w

    -- The endpoints of the pair window stay inside the bounded point.
    --
    -- 并窗的端点落在受界的点之内。
    a1<U₀ : a + 1ℚ < U₀
    a1<U₀ = embed-plus-one-lt a U₀ x a≤x x1<U₀

    b1<V₀ : b + 1ℚ < V₀
    b1<V₀ = embed-plus-one-lt b V₀ y b≤y y1<V₀

    qw≤U : q + w ≤ U
    qw≤U = qbelow a b hh U₀ V₀ hh≤1 (<⇒≤ a1<U₀) (<⇒≤ b1<V₀)

    bndq : (j : ℕ) → expPartial (q + w) j ≤ B
    bndq = window-bound (q + w) U 0≤qw qw≤U B bndU

    -- The point at the upper rational end of the second window.
    --
    -- 第二个窗的有理上端处的那个点。
    0≤bh : 0ℚ ≤ b + hh
    0≤bh = qadd-nonNeg b hh 0≤b 0≤hh

    X1 : RealI
    X1 = x +ℝ embedℚ (b + hh)

    0≤X1 : 0ℝ ≤ℝ X1
    0≤X1 = 0≤shift x 0≤x (b + hh) 0≤bh

    wpl1 : embedℚ q ≤ℝ X1
    wpl1 = window-low a b x (embedℚ (b + hh)) a≤x
             (embedℚ-≤ b (b + hh) (le-add-right b hh 0≤hh))

    wqu1 : X1 ≤ℝ embedℚ (q + w)
    wqu1 = window-high a b hh x (embedℚ (b + hh)) x≤ah
             (≈⇒≤ℝ (≈ℝ-refl {embedℚ (b + hh)}))

    wypl : embedℚ q ≤ℝ x +ℝ y
    wypl = window-low a b x y a≤x b≤y

    wyqu : x +ℝ y ≤ℝ embedℚ (q + w)
    wyqu = window-high a b hh x y x≤ah y≤bh

    -- The tolerance supplied by the closeness statement.
    --
    -- 邻近关系给出的容差。
    d : ℚ
    d = w * (1ℚ + B) + hh

    d≤e : d ≤ e
    d≤e = ≤-trans (≤-reflexive (qbudget hh B)) (<⇒≤ shr)

    cX1 : Close d (expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y)) (expℝ X1 0≤X1)
    cX1 = expℝ-close-window q w 0≤q 0≤w B bndq hh 0<hh
            (x +ℝ y) X1 (0≤add x y 0≤x 0≤y) 0≤X1 wypl wyqu wpl1 wqu1

    -- Closing the argument chain.
    --
    -- 收束论证链。
    Y2 : RealI
    Y2 = expℝ (embedℚ (b + hh)) (embed-nonNeg (b + hh) 0≤bh)

    Y≤Y2 : Y ≤ℝ Y2
    Y≤Y2 = expℝ-mono y (embedℚ (b + hh)) 0≤y
             (embed-nonNeg (b + hh) 0≤bh) y≤bh

    XY2 : RealI
    XY2 = X *ℝ Y2

    M1 : Y *ℝ X ≤ℝ Y2 *ℝ X
    M1 = *ℝ-≤-mono Y Y2 X Y≤Y2 (expℝ-nonNeg x 0≤x)

    P1 : X *ℝ Y ≤ℝ XY2
    P1 = ≤ℝ-resp-≈ (≈ℝ-sym (*ℝ-comm X Y)) (≈ℝ-sym (*ℝ-comm X Y2)) M1

    P0 : XY2 ≤ℝ expℝ X1 0≤X1
    P0 = expℝ-add-shift-ge x 0≤x (b + hh) 0≤bh

    P2 : expℝ X1 0≤X1 ≤ℝ expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y) +ℝ embedℚ d
    P2 = close-above d (expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y))
           (expℝ X1 0≤X1) cX1

    P3 : expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y) +ℝ embedℚ d
       ≤ℝ expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y) +ℝ embedℚ e
    P3 = ≤ℝ-+-monoˡ {embedℚ d} {embedℚ e}
           {expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y)} (embedℚ-≤ d e d≤e)
  in
    beginℝ≤ X *ℝ Y
      ≤ℝ⟨ P1 ⟩
    XY2
      ≤ℝ⟨ P0 ⟩
    expℝ X1 0≤X1
      ≤ℝ⟨ P2 ⟩
    expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y) +ℝ embedℚ d
      ≤ℝ⟨ P3 ⟩
    expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y) +ℝ embedℚ e
      ≤ℝ∎

-- The upper half of the addition law.
--
-- 加法律的上界半支。
expℝ-add-real-ge :
    (x : RealI) (0≤x : 0ℝ ≤ℝ x) (y : RealI) (0≤y : 0ℝ ≤ℝ y)
  → expℝ x 0≤x *ℝ expℝ y 0≤y
    ≤ℝ expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y)
expℝ-add-real-ge x 0≤x y 0≤y =
  ≤ℝ-of-slack (expℝ x 0≤x *ℝ expℝ y 0≤y)
    (expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y))
    (λ e 0<e → expℝ-add-real-ge-of-tol x 0≤x y 0≤y e 0<e)

------------------------------------------------------------------------
-- The addition law
--
-- 加法律

expℝ-add-real :
    (x : RealI) (0≤x : 0ℝ ≤ℝ x) (y : RealI) (0≤y : 0ℝ ≤ℝ y)
  → expℝ (x +ℝ y) (0≤add x y 0≤x 0≤y) ≈ℝ expℝ x 0≤x *ℝ expℝ y 0≤y
expℝ-add-real x 0≤x y 0≤y =
  ≤ℝ-antisym (expℝ-add-real-le x 0≤x y 0≤y)
    (expℝ-add-real-ge x 0≤x y 0≤y)
