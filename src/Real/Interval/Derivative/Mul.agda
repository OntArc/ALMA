------------------------------------------------------------------------
-- The product rule for right derivatives
--
-- 右导数的乘积律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Mul where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _*_; _<_; _≤_)
open import Data.Rational.Properties using
  (≤-trans; <-≤-trans; <⇒≤; ≤-refl; *-monoˡ-≤-nonNeg)
open import Data.Rational.Base using (nonNegative)

open import Real using (ε; 0<ε)
open import Real.Archimedean using (rat-shrink; le-add-right)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-assoc; +ℝ-comm)
open import Real.Interval.Derivative.Precision using (k4; E4; E0; p16)
open import Real.Interval.Derivative.Domain using (DerivAtʳ-dom)
open import Real.Interval.Derivative.Bounds using
  (≈⇒≤-l; rat-above; scale-cap; rat-min)
open import Real.Interval.Derivative.Band using (InBand; nonNeg-add; band-weaken)
open import Real.Interval.Derivative.Product using (prod-res; res-recover)
open import Real.Interval.Derivative.ProductBand using (prod-band; mul-le-l)
open import Real.Interval.Derivative.Local using (le-add-c)
open import Real.Interval.Embed using (embedℚ-*)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul using (_*ℝ_; le-addˡ)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-comm; *ℝ-assoc; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using (*ℝ-≤-mono; *ℝ-nonNeg; +ℝ-cong; ≈-neg)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-refl; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-<trans; <-≤ℝ-trans)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤; embedℚ-reflect)

------------------------------------------------------------------------
-- Rational caps and order helpers
--
-- 有理封顶与序关系辅助

-- A positive rational strictly above a nonnegative real.
--
-- 非负实数之上的正有理数。
pos-above :
  (c : RealI) → 0ℝ ≤ℝ c → Σ ℚ (λ C → (0ℚ < C) × (c <ℝ embedℚ C))
pos-above c 0≤c =
  let
    r : Σ ℚ (λ C → c <ℝ embedℚ C)
    r = rat-above c
  in proj₁ r , embedℚ-reflect 0ℚ (proj₁ r) (≤ℝ-<trans 0≤c (proj₂ r))
     , proj₂ r

-- Adding a nonnegative quantity on the right.
--
-- 在右侧加上非负量。
le-add-ℝʳ : (x y : RealI) → 0ℝ ≤ℝ y → x ≤ℝ x +ℝ y
le-add-ℝʳ = le-add-c

-- Adding a nonnegative quantity on the left.
--
-- 在左侧加上非负量。
le-add-ℝˡ : (x y : RealI) → 0ℝ ≤ℝ x → y ≤ℝ x +ℝ y
le-add-ℝˡ x y 0≤x =
  ≤ℝ-resp-≈ {x = y} {x' = y} {y = y +ℝ x} {y' = x +ℝ y}
    ≈ℝ-refl (+ℝ-comm y x) (le-add-c y x 0≤x)

-- Monotonicity of addition in both summands.
--
-- 加法在两个加项上的单调性。
add-mono2 :
  (a b a' b' : RealI) → a ≤ℝ a' → b ≤ℝ b' → a +ℝ b ≤ℝ a' +ℝ b'
add-mono2 a b a' b' a≤a' b≤b' =
  ≤ℝ-trans (≤ℝ-+-mono {x = a} {y = a'} {z = b} a≤a')
            (≤ℝ-+-monoˡ {x = b} {y = b'} {z = a'} b≤b')

-- Six copies of a nonnegative value stay below sixteen copies.
--
-- 非负量的六份不超过十六份。
six-le-sixteen :
  (a : RealI) → 0ℝ ≤ℝ a →
  (a +ℝ (a +ℝ a)) ≤ℝ ((a +ℝ a) +ℝ (a +ℝ a))
six-le-sixteen a 0≤a =
  ≤ℝ-+-mono {x = a} {y = a +ℝ a} {z = a +ℝ a} (le-add-ℝʳ a a 0≤a)

-- Congruence for subtraction.
--
-- 减法的同余。
sub-cong :
  (p p' q q' : RealI) → p ≈ℝ p' → q ≈ℝ q' → p -ℝ q ≈ℝ p' -ℝ q'
sub-cong p p' q q' p≈ q≈ = +ℝ-cong p≈ (≈-neg q≈)

-- Replacing the value inside a band without moving its radius.
--
-- 在不改动半径的前提下替换带内的值。
band-pre : (u u' U : RealI) → u ≈ℝ u' → InBand u U → InBand u' U
band-pre u u' U u≈ (u≤U , lower) =
  ≤ℝ-resp-≈ u≈ ≈ℝ-refl u≤U , ≤ℝ-resp-≈ ≈ℝ-refl u≈ lower

-- Six copies of the squared-increment budget stay under the top precision
--
-- 平方增量预算的六份不超过顶层精度
mul-pad :
  (k : ℕ) (h : RealI) → 0ℝ ≤ℝ h →
  (((E4 k *ℝ h) +ℝ (E4 k *ℝ h)) +ℝ (((E4 k *ℝ h) +ℝ (E4 k *ℝ h)) +ℝ ((E4 k *ℝ h) +ℝ (E4 k *ℝ h)))) ≤ℝ E0 k *ℝ h
mul-pad k h 0≤h =
  let
    d1 : ((E4 k *ℝ h) +ℝ (E4 k *ℝ h)) ≈ℝ (E4 k +ℝ E4 k) *ℝ h
    d1 = ≈ℝ-sym (*ℝ-distribʳ-+ h (E4 k) (E4 k))

    e3 : ((E4 k +ℝ E4 k) *ℝ h +ℝ (E4 k +ℝ E4 k) *ℝ h) ≈ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) *ℝ h
    e3 = ≈ℝ-sym (*ℝ-distribʳ-+ h (E4 k +ℝ E4 k) (E4 k +ℝ E4 k))

    bte : (((E4 k *ℝ h) +ℝ (E4 k *ℝ h)) +ℝ (((E4 k *ℝ h) +ℝ (E4 k *ℝ h)) +ℝ ((E4 k *ℝ h) +ℝ (E4 k *ℝ h)))) ≈ℝ ((E4 k +ℝ E4 k) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) *ℝ h
    bte =
      ≈ℝ-trans (+ℝ-cong d1 (+ℝ-cong d1 d1))
        (≈ℝ-trans (+ℝ-cong ≈ℝ-refl e3)
          (≈ℝ-sym (*ℝ-distribʳ-+ h (E4 k +ℝ E4 k) ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)))))

    step3 : ((E4 k +ℝ E4 k) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) ≤ℝ (((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)))
    step3 = ≤ℝ-+-mono {x = (E4 k +ℝ E4 k)} {y = ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))} {z = ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))} (le-add-ℝʳ (E4 k +ℝ E4 k) (E4 k +ℝ E4 k) (nonNeg-add (E4 k) (E4 k) (embed-nonNeg (ε (k4 k)) (<⇒≤ (0<ε (k4 k)))) (embed-nonNeg (ε (k4 k)) (<⇒≤ (0<ε (k4 k))))))

    step4 : (((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) ≤ℝ ((((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) +ℝ (((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))))
    step4 = le-add-ℝʳ (((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) (((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) (nonNeg-add ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) (nonNeg-add (E4 k +ℝ E4 k) (E4 k +ℝ E4 k) (nonNeg-add (E4 k) (E4 k) (embed-nonNeg (ε (k4 k)) (<⇒≤ (0<ε (k4 k)))) (embed-nonNeg (ε (k4 k)) (<⇒≤ (0<ε (k4 k))))) (nonNeg-add (E4 k) (E4 k) (embed-nonNeg (ε (k4 k)) (<⇒≤ (0<ε (k4 k)))) (embed-nonNeg (ε (k4 k)) (<⇒≤ (0<ε (k4 k)))))) (nonNeg-add (E4 k +ℝ E4 k) (E4 k +ℝ E4 k) (nonNeg-add (E4 k) (E4 k) (embed-nonNeg (ε (k4 k)) (<⇒≤ (0<ε (k4 k)))) (embed-nonNeg (ε (k4 k)) (<⇒≤ (0<ε (k4 k))))) (nonNeg-add (E4 k) (E4 k) (embed-nonNeg (ε (k4 k)) (<⇒≤ (0<ε (k4 k)))) (embed-nonNeg (ε (k4 k)) (<⇒≤ (0<ε (k4 k)))))))

    six16 : ((E4 k +ℝ E4 k) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) ≤ℝ ((((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) +ℝ (((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))))
    six16 = ≤ℝ-trans step3 step4

    mon16 : ((E4 k +ℝ E4 k) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) *ℝ h ≤ℝ ((((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) +ℝ (((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)))) *ℝ h
    mon16 = *ℝ-≤-mono ((E4 k +ℝ E4 k) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) ((((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) +ℝ (((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)))) h six16 0≤h

    p16h : ((((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) +ℝ (((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)))) *ℝ h ≈ℝ E0 k *ℝ h
    p16h = *ℝ-cong (p16 k) ≈ℝ-refl
  in
    ≤ℝ-trans (≈⇒≤-l (((E4 k *ℝ h) +ℝ (E4 k *ℝ h)) +ℝ (((E4 k *ℝ h) +ℝ (E4 k *ℝ h)) +ℝ ((E4 k *ℝ h) +ℝ (E4 k *ℝ h)))) (((E4 k +ℝ E4 k) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) *ℝ h) bte)
      (≤ℝ-trans mon16 (≈⇒≤-l (((((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k))) +ℝ (((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)) +ℝ ((E4 k +ℝ E4 k) +ℝ (E4 k +ℝ E4 k)))) *ℝ h) (E0 k *ℝ h) p16h))

-- A coefficient bounded by the aggregate coefficient keeps its squared term
-- inside one top-level budget
--
-- 受聚合系数封顶的系数，其平方项落在同一顶层预算之内。
cap-sq :
  (c c4 e4 h : RealI) (jh : ℕ) →
  0ℝ ≤ℝ c → c ≤ℝ c4 → 0ℝ ≤ℝ h →
  h ≤ℝ embedℚ (ε jh) → c4 *ℝ embedℚ (ε jh) ≤ℝ e4 →
  c *ℝ (h *ℝ h) ≤ℝ e4 *ℝ h
cap-sq c c4 e4 h jh 0≤c c≤c4 0≤h h≤jh agcap =
  ≤ℝ-trans (≈⇒≤-l (c *ℝ (h *ℝ h)) ((c *ℝ h) *ℝ h)
              (≈ℝ-sym (*ℝ-assoc c h h)))
    (*ℝ-≤-mono (c *ℝ h) e4 h
      (≤ℝ-trans (mul-le-l c h (embedℚ (ε jh)) h≤jh 0≤c)
        (≤ℝ-trans (*ℝ-≤-mono c c4 (embedℚ (ε jh)) c≤c4
                     (embed-nonNeg (ε jh) (<⇒≤ (0<ε jh))))
          agcap))
      0≤h)

-- Six capped coefficients add up to the threefold double budget
--
-- 六项各自封顶的系数，其合计落在三组双份预算之内。
mul-bt-weaken :
  (u v c d e f e4 h : RealI) →
  0ℝ ≤ℝ h → u ≤ℝ e4 → v ≤ℝ e4 →
  c *ℝ (h *ℝ h) ≤ℝ e4 *ℝ h → d *ℝ (h *ℝ h) ≤ℝ e4 *ℝ h →
  e *ℝ (h *ℝ h) ≤ℝ e4 *ℝ h → f *ℝ (h *ℝ h) ≤ℝ e4 *ℝ h →
  ((u *ℝ h +ℝ v *ℝ h)
     +ℝ ((c *ℝ (h *ℝ h) +ℝ d *ℝ (h *ℝ h))
         +ℝ (e *ℝ (h *ℝ h) +ℝ f *ℝ (h *ℝ h))))
  ≤ℝ ((e4 *ℝ h +ℝ e4 *ℝ h)
        +ℝ ((e4 *ℝ h +ℝ e4 *ℝ h) +ℝ (e4 *ℝ h +ℝ e4 *ℝ h)))
mul-bt-weaken u v c d e f e4 h 0≤h u≤e4 v≤e4 c≤e4 d≤e4 e≤e4 f≤e4 =
  let
    p1 : u *ℝ h ≤ℝ e4 *ℝ h
    p1 = *ℝ-≤-mono u e4 h u≤e4 0≤h

    p2 : v *ℝ h ≤ℝ e4 *ℝ h
    p2 = *ℝ-≤-mono v e4 h v≤e4 0≤h

    w12 : (u *ℝ h +ℝ v *ℝ h) ≤ℝ (e4 *ℝ h +ℝ e4 *ℝ h)
    w12 = add-mono2 (u *ℝ h) (v *ℝ h) (e4 *ℝ h) (e4 *ℝ h) p1 p2

    w34 : (c *ℝ (h *ℝ h) +ℝ d *ℝ (h *ℝ h)) ≤ℝ (e4 *ℝ h +ℝ e4 *ℝ h)
    w34 = add-mono2 (c *ℝ (h *ℝ h)) (d *ℝ (h *ℝ h))
            (e4 *ℝ h) (e4 *ℝ h) c≤e4 d≤e4

    w56 : (e *ℝ (h *ℝ h) +ℝ f *ℝ (h *ℝ h)) ≤ℝ (e4 *ℝ h +ℝ e4 *ℝ h)
    w56 = add-mono2 (e *ℝ (h *ℝ h)) (f *ℝ (h *ℝ h))
            (e4 *ℝ h) (e4 *ℝ h) e≤e4 f≤e4

    w3 : ((c *ℝ (h *ℝ h) +ℝ d *ℝ (h *ℝ h))
            +ℝ (e *ℝ (h *ℝ h) +ℝ f *ℝ (h *ℝ h)))
           ≤ℝ ((e4 *ℝ h +ℝ e4 *ℝ h) +ℝ (e4 *ℝ h +ℝ e4 *ℝ h))
    w3 = add-mono2 (c *ℝ (h *ℝ h) +ℝ d *ℝ (h *ℝ h))
           (e *ℝ (h *ℝ h) +ℝ f *ℝ (h *ℝ h))
           (e4 *ℝ h +ℝ e4 *ℝ h) (e4 *ℝ h +ℝ e4 *ℝ h) w34 w56
  in add-mono2 (u *ℝ h +ℝ v *ℝ h)
       ((c *ℝ (h *ℝ h) +ℝ d *ℝ (h *ℝ h))
          +ℝ (e *ℝ (h *ℝ h) +ℝ f *ℝ (h *ℝ h)))
       (e4 *ℝ h +ℝ e4 *ℝ h)
       ((e4 *ℝ h +ℝ e4 *ℝ h) +ℝ (e4 *ℝ h +ℝ e4 *ℝ h)) w12 w3

-- The residual equals the six-term decomposition once both increments are plain
--
-- 两个增量均为字面残差时，残差等于六项分解式。
mul-residual≈ :
  (A B X Y l m h ef eg : RealI) →
  ef ≈ℝ (A -ℝ X) -ℝ (l *ℝ h) →
  eg ≈ℝ (B -ℝ Y) -ℝ (m *ℝ h) →
  ((A *ℝ B -ℝ X *ℝ Y) -ℝ ((X *ℝ m +ℝ Y *ℝ l) *ℝ h))
  ≈ℝ ((X *ℝ eg +ℝ ef *ℝ Y)
      +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
          +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg)))
mul-residual≈ A B X Y l m h ef eg ef≈ eg≈ =
  let
    lh : RealI
    lh = l *ℝ h

    mh : RealI
    mh = m *ℝ h

    A≈ : A ≈ℝ X +ℝ (lh +ℝ ef)
    A≈ = res-recover A X lh ef ef≈

    B≈ : B ≈ℝ Y +ℝ (mh +ℝ eg)
    B≈ = res-recover B Y mh eg eg≈

    big≈ : A *ℝ B ≈ℝ (X +ℝ (lh +ℝ ef)) *ℝ (Y +ℝ (mh +ℝ eg))
    big≈ = ≈ℝ-trans (*ℝ-cong A≈ ≈ℝ-refl) (*ℝ-cong ≈ℝ-refl B≈)

    f1 : (A *ℝ B -ℝ X *ℝ Y)
           ≈ℝ ((X +ℝ (lh +ℝ ef)) *ℝ (Y +ℝ (mh +ℝ eg)) -ℝ X *ℝ Y)
    f1 = sub-cong (A *ℝ B)
           ((X +ℝ (lh +ℝ ef)) *ℝ (Y +ℝ (mh +ℝ eg))) (X *ℝ Y) (X *ℝ Y)
           big≈ ≈ℝ-refl

    f2 : ((A *ℝ B -ℝ X *ℝ Y) -ℝ ((X *ℝ m +ℝ Y *ℝ l) *ℝ h))
           ≈ℝ (((X +ℝ (lh +ℝ ef)) *ℝ (Y +ℝ (mh +ℝ eg)) -ℝ X *ℝ Y)
               -ℝ ((X *ℝ m +ℝ Y *ℝ l) *ℝ h))
    f2 = sub-cong (A *ℝ B -ℝ X *ℝ Y)
           ((X +ℝ (lh +ℝ ef)) *ℝ (Y +ℝ (mh +ℝ eg)) -ℝ X *ℝ Y)
           ((X *ℝ m +ℝ Y *ℝ l) *ℝ h) ((X *ℝ m +ℝ Y *ℝ l) *ℝ h)
           f1 ≈ℝ-refl
  in ≈ℝ-trans f2 (prod-res X Y l m h ef eg)

-- A cross term capped through its rational majorant
--
-- 交叉项经其有理上界封顶。
mul-cross-cap :
  (j : ℕ) (Yb : RealI) (cy : ℚ) (kk : ℕ) →
  Yb ≤ℝ embedℚ cy → (ε j * cy) ≤ ε kk →
  embedℚ (ε j) *ℝ Yb ≤ℝ embedℚ (ε kk)
mul-cross-cap j Yb cy kk Yb≤cy εjcy≤ =
  ≤ℝ-trans
    (mul-le-l (embedℚ (ε j)) Yb (embedℚ cy) Yb≤cy
      (embed-nonNeg (ε j) (<⇒≤ (0<ε j))))
    (≤ℝ-trans
      (≈⇒≤-l (embedℚ (ε j) *ℝ embedℚ cy) (embedℚ (ε j * cy))
        (≈ℝ-sym (embedℚ-* (ε j) cy)))
      (embedℚ-≤ (ε j * cy) (ε kk) εjcy≤))

-- The same cap with the rational factor on the right
--
-- 有理因子移到右侧的同一封顶。
mul-cross-capˡ :
  (j : ℕ) (Xb : RealI) (cx : ℚ) (kk : ℕ) →
  Xb ≤ℝ embedℚ cx → (ε j * cx) ≤ ε kk →
  Xb *ℝ embedℚ (ε j) ≤ℝ embedℚ (ε kk)
mul-cross-capˡ j Xb cx kk Xb≤cx εjcx≤ =
  ≤ℝ-trans
    (≈⇒≤-l (Xb *ℝ embedℚ (ε j)) (embedℚ (ε j) *ℝ Xb)
      (≈ℝ-sym (*ℝ-comm (embedℚ (ε j)) Xb)))
    (mul-cross-cap j Xb cx kk Xb≤cx εjcx≤)

-- The certificate step for the product rule, with every outer value passed
-- as a variable so that no local definition unfolds during checking
--
-- 乘积律的证书步，外部量一律以变量传入，检查时不会展开任何局部定义。
mul-step :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l m : RealI)
  (0<l : 0ℝ <ℝ l) (0<m : 0ℝ <ℝ m)
  (k : ℕ) (j : ℕ)
  (Xb Yb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (0≤Yb : 0ℝ ≤ℝ Yb)
  (bx : InBand (f x 0≤x) Xb) (by : InBand (g x 0≤x) Yb)
  (d : ℚ) (0<d : 0ℚ < d)
  (df : DerivAtʳ-dom f x 0≤x l) (dg : DerivAtʳ-dom g x 0≤x m)
  (d≤df : d ≤ proj₁ (df j)) (d≤dg : d ≤ proj₁ (dg j))
  (jh : ℕ) (d≤jh : d ≤ ε jh)
  (cx cy : ℚ) (Yb<cy : Yb <ℝ embedℚ cy) (Xb<cx : Xb <ℝ embedℚ cx)
  (εjcy≤ : (ε j * cy) ≤ ε (k4 k)) (εjcx≤ : (ε j * cx) ≤ ε (k4 k))
  (agcap : (((l *ℝ m) +ℝ (l *ℝ embedℚ (ε j))) +ℝ ((embedℚ (ε j) *ℝ m) +ℝ (embedℚ (ε j) *ℝ embedℚ (ε j)))) *ℝ embedℚ (ε jh) ≤ℝ E4 k) →
  (h : RealI) (0<h : 0ℝ <ℝ h) (h<dd : h <ℝ embedℚ d)
  (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
  InBand (((f (x +ℝ h) 0≤x+h *ℝ g (x +ℝ h) 0≤x+h)
              -ℝ f x 0≤x *ℝ g x 0≤x)
            -ℝ ((f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l) *ℝ h))
          (E0 k *ℝ h)
mul-step f g x 0≤x l m 0<l 0<m k j Xb Yb 0≤Xb 0≤Yb bx by d 0<d df dg
         d≤df d≤dg jh d≤jh cx cy Yb<cy Xb<cx εjcy≤ εjcx≤
         agcap
         h 0<h h<dd 0≤x+h =
  let
    el : RealI
    el = embedℚ (ε j)

    0≤el : 0ℝ ≤ℝ el
    0≤el = embed-nonNeg (ε j) (<⇒≤ (0<ε j))

    0≤lm : 0ℝ ≤ℝ (l *ℝ m)
    0≤lm = *ℝ-nonNeg l m (<⇒≤ℝ 0<l) (<⇒≤ℝ 0<m)

    0≤lE : 0ℝ ≤ℝ (l *ℝ el)
    0≤lE = *ℝ-nonNeg l el (<⇒≤ℝ 0<l) 0≤el

    0≤eM : 0ℝ ≤ℝ (el *ℝ m)
    0≤eM = *ℝ-nonNeg el m 0≤el (<⇒≤ℝ 0<m)

    0≤ee : 0ℝ ≤ℝ (el *ℝ el)
    0≤ee = *ℝ-nonNeg el el 0≤el 0≤el

    0≤me : 0ℝ ≤ℝ (el *ℝ m +ℝ el *ℝ el)
    0≤me = nonNeg-add (el *ℝ m) (el *ℝ el) 0≤eM 0≤ee

    0≤ml : 0ℝ ≤ℝ (l *ℝ m +ℝ l *ℝ el)
    0≤ml = nonNeg-add (l *ℝ m) (l *ℝ el) 0≤lm 0≤lE

    c4l : RealI
    c4l = (l *ℝ m +ℝ l *ℝ el) +ℝ (el *ℝ m +ℝ el *ℝ el)

    lm≤c4 : (l *ℝ m) ≤ℝ c4l
    lm≤c4 = ≤ℝ-trans (le-add-ℝʳ (l *ℝ m) (l *ℝ el) 0≤lE)
              (le-add-ℝʳ (l *ℝ m +ℝ l *ℝ el) (el *ℝ m +ℝ el *ℝ el) 0≤me)

    lE≤c4 : (l *ℝ el) ≤ℝ c4l
    lE≤c4 = ≤ℝ-trans (le-add-ℝˡ (l *ℝ m) (l *ℝ el) 0≤lm)
              (le-add-ℝʳ (l *ℝ m +ℝ l *ℝ el) (el *ℝ m +ℝ el *ℝ el) 0≤me)

    eM≤c4 : (el *ℝ m) ≤ℝ c4l
    eM≤c4 = ≤ℝ-trans (le-add-ℝʳ (el *ℝ m) (el *ℝ el) 0≤ee)
              (le-add-ℝˡ (l *ℝ m +ℝ l *ℝ el) (el *ℝ m +ℝ el *ℝ el) 0≤ml)

    ee≤c4 : (el *ℝ el) ≤ℝ c4l
    ee≤c4 = ≤ℝ-trans (le-add-ℝˡ (el *ℝ m) (el *ℝ el) 0≤eM)
              (le-add-ℝˡ (l *ℝ m +ℝ l *ℝ el) (el *ℝ m +ℝ el *ℝ el) 0≤ml)

    e4 : RealI
    e4 = E4 k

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

    0≤h' : 0ℝ ≤ℝ h
    0≤h' = <⇒≤ℝ 0<h

    h<df : h <ℝ embedℚ (proj₁ (df j))
    h<df = <-≤ℝ-trans h<dd (embedℚ-≤ d (proj₁ (df j)) d≤df)

    h<dg' : h <ℝ embedℚ (proj₁ (dg j))
    h<dg' = <-≤ℝ-trans h<dd (embedℚ-≤ d (proj₁ (dg j)) d≤dg)

    h≤jh : h ≤ℝ embedℚ (ε jh)
    h≤jh = <⇒≤ℝ (<-≤ℝ-trans h<dd (embedℚ-≤ d (ε jh) d≤jh))

    bef = dsf h 0<h h<df 0≤x+h

    beg = dsg h 0<h h<dg' 0≤x+h

    cap-lm : ((l *ℝ m) *ℝ (h *ℝ h)) ≤ℝ e4 *ℝ h
    cap-lm = cap-sq (l *ℝ m) c4l
               e4 h jh 0≤lm lm≤c4 0≤h' h≤jh agcap

    cap-lE : ((l *ℝ el) *ℝ (h *ℝ h)) ≤ℝ e4 *ℝ h
    cap-lE = cap-sq (l *ℝ el) c4l
               e4 h jh 0≤lE lE≤c4 0≤h' h≤jh agcap

    cap-eM : ((el *ℝ m) *ℝ (h *ℝ h)) ≤ℝ e4 *ℝ h
    cap-eM = cap-sq (el *ℝ m) c4l
               e4 h jh 0≤eM eM≤c4 0≤h' h≤jh agcap

    cap-ee : ((el *ℝ el) *ℝ (h *ℝ h)) ≤ℝ e4 *ℝ h
    cap-ee = cap-sq (el *ℝ el) c4l
               e4 h jh 0≤ee ee≤c4 0≤h' h≤jh agcap

    cap-y : el *ℝ Yb ≤ℝ e4
    cap-y = mul-cross-cap j Yb cy (k4 k) (<⇒≤ℝ Yb<cy) εjcy≤

    cap-x : Xb *ℝ el ≤ℝ e4
    cap-x = mul-cross-capˡ j Xb cx (k4 k) (<⇒≤ℝ Xb<cx) εjcx≤

    sx : RealI
    sx = (f x 0≤x *ℝ eg +ℝ ef *ℝ g x 0≤x)
           +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ h) *ℝ eg)
               +ℝ ((ef *ℝ m) *ℝ h +ℝ ef *ℝ eg))

    bt : RealI
    bt = ((Xb *ℝ el) *ℝ h +ℝ (el *ℝ Yb) *ℝ h)
           +ℝ (((l *ℝ m) *ℝ (h *ℝ h) +ℝ (l *ℝ el) *ℝ (h *ℝ h))
               +ℝ ((el *ℝ m) *ℝ (h *ℝ h) +ℝ (el *ℝ el) *ℝ (h *ℝ h)))

    six : InBand sx bt
    six = prod-band (f x 0≤x) (g x 0≤x) Xb Yb l m h ef eg el el
            (<⇒≤ℝ 0<l) (<⇒≤ℝ 0<m) 0≤Xb 0≤Yb 0≤h' 0≤el 0≤el bx by
            bef beg

    sum2 : RealI
    sum2 = e4 *ℝ h +ℝ e4 *ℝ h

    bt' : RealI
    bt' = sum2 +ℝ (sum2 +ℝ sum2)

    b-weaken : bt ≤ℝ bt'
    b-weaken = mul-bt-weaken (Xb *ℝ el) (el *ℝ Yb) (l *ℝ m) (l *ℝ el)
                 (el *ℝ m) (el *ℝ el) e4 h
                 0≤h' cap-x cap-y cap-lm cap-lE cap-eM cap-ee

    b-fund : bt' ≤ℝ E0 k *ℝ h
    b-fund = mul-pad k h 0≤h'

    b-all : bt ≤ℝ E0 k *ℝ h
    b-all = ≤ℝ-trans b-weaken b-fund

    sixw : InBand sx (E0 k *ℝ h)
    sixw = band-weaken sx bt (E0 k *ℝ h) b-all six

    rres : R ≈ℝ sx
    rres = mul-residual≈ A B (f x 0≤x) (g x 0≤x) l m h ef eg ≈ℝ-refl ≈ℝ-refl

    rib : InBand R (E0 k *ℝ h)
    rib = band-pre sx R (E0 k *ℝ h) (≈ℝ-sym rres) sixw
  in rib

-- The radius of the product rule: the two increment radii and the level
-- radius are combined into one positive rational
--
-- 乘积律的半径：两个增量半径与层级半径合成一个正有理数。
mul-radius :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l m : RealI)
  (df : DerivAtʳ-dom f x 0≤x l) (dg : DerivAtʳ-dom g x 0≤x m)
  (j jh : ℕ) →
  Σ ℚ (λ d → (0ℚ < d) × (d ≤ proj₁ (df j))
              × (d ≤ proj₁ (dg j)) × (d ≤ ε jh))
mul-radius f g x 0≤x l m df dg j jh =
  let

    dΣf : Σ ℚ (λ d → (0ℚ < d) ×
      ∀ h (0<h : 0ℝ <ℝ h) (h<d : h <ℝ embedℚ d)
        (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
          ( ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) ≤ℝ embedℚ (ε j) *ℝ h )
          × ( (0ℝ -ℝ (embedℚ (ε j) *ℝ h)) ≤ℝ
              ((f (x +ℝ h) 0≤x+h -ℝ f x 0≤x) -ℝ (l *ℝ h)) ))
    dΣf = df j

    d_f : ℚ
    d_f = proj₁ dΣf

    0<d_f : 0ℚ < d_f
    0<d_f = proj₁ (proj₂ dΣf)

    dΣg : Σ ℚ (λ d → (0ℚ < d) ×
      ∀ h (0<h : 0ℝ <ℝ h) (h<d : h <ℝ embedℚ d)
        (0≤x+h : 0ℝ ≤ℝ x +ℝ h) →
          ( ((g (x +ℝ h) 0≤x+h -ℝ g x 0≤x) -ℝ (m *ℝ h)) ≤ℝ embedℚ (ε j) *ℝ h )
          × ( (0ℝ -ℝ (embedℚ (ε j) *ℝ h)) ≤ℝ
              ((g (x +ℝ h) 0≤x+h -ℝ g x 0≤x) -ℝ (m *ℝ h)) ))
    dΣg = dg j

    d_g : ℚ
    d_g = proj₁ dΣg

    0<d_g : 0ℚ < d_g
    0<d_g = proj₁ (proj₂ dΣg)

    m1 : Σ ℚ (λ d → ((0ℚ < d) × (d ≤ d_f)) × (d ≤ d_g))
    m1 = rat-min d_f d_g 0<d_f 0<d_g

    d1 : ℚ
    d1 = proj₁ m1

    0<d1 : 0ℚ < d1
    0<d1 = proj₁ (proj₁ (proj₂ m1))

    d1≤df : d1 ≤ d_f
    d1≤df = proj₂ (proj₁ (proj₂ m1))

    d1≤dg : d1 ≤ d_g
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

    d≤df : d ≤ d_f
    d≤df = ≤-trans d≤d1 d1≤df

    d≤dg : d ≤ d_g
    d≤dg = ≤-trans d≤d1 d1≤dg
  in d , 0<d , d≤df , d≤dg , d≤jh

-- The crossed bounds of the two factors and the shrinking level that caps
-- both cross terms
--
-- 两个因子的交叉上界，以及同时封住两个交叉项的收缩层级。
mul-tight :
  (Xb Yb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (0≤Yb : 0ℝ ≤ℝ Yb) (k : ℕ) →
  Σ ℕ (λ j → Σ ℚ (λ cx → Σ ℚ (λ cy →
    (Xb <ℝ embedℚ cx) × (Yb <ℝ embedℚ cy)
    × ((ε j * cx) ≤ ε (k4 k)) × ((ε j * cy) ≤ ε (k4 k)))))
mul-tight Xb Yb 0≤Xb 0≤Yb k =
  let
    cxb = pos-above Xb 0≤Xb

    cx : ℚ
    cx = proj₁ cxb

    0<cx : 0ℚ < cx
    0<cx = proj₁ (proj₂ cxb)

    Xb<cx : Xb <ℝ embedℚ cx
    Xb<cx = proj₂ (proj₂ cxb)

    cyb = pos-above Yb 0≤Yb

    cy : ℚ
    cy = proj₁ cyb

    0≤cy : 0ℚ ≤ cy
    0≤cy = <⇒≤ (proj₁ (proj₂ cyb))

    Yb<cy : Yb <ℝ embedℚ cy
    Yb<cy = proj₂ (proj₂ cyb)

    cs : ℚ
    cs = cx + cy

    0<cs : 0ℚ < cs
    0<cs = <-≤-trans 0<cx (le-add-right cx cy 0≤cy)

    0≤cs : 0ℚ ≤ cs
    0≤cs = <⇒≤ 0<cs

    cx≤cs : cx ≤ cs
    cx≤cs = le-add-right cx cy 0≤cy

    cy≤cs : cy ≤ cs
    cy≤cs = le-addˡ {x = cy} {y = cx} {z = cy} (≤-refl {cy}) (<⇒≤ 0<cx)

    shr = rat-shrink cs 0≤cs (ε (k4 k)) (0<ε (k4 k))

    j : ℕ
    j = proj₁ shr

    shr-le : ε j * cs < ε (k4 k)
    shr-le = proj₂ shr

    0≤εj : 0ℚ ≤ ε j
    0≤εj = <⇒≤ (0<ε j)

    εjcx≤ : ε j * cx ≤ ε (k4 k)
    εjcx≤ = ≤-trans (*-monoˡ-≤-nonNeg (ε j) {{nonNegative 0≤εj}} cx≤cs)
                (<⇒≤ shr-le)

    εjcy≤ : ε j * cy ≤ ε (k4 k)
    εjcy≤ = ≤-trans (*-monoˡ-≤-nonNeg (ε j) {{nonNegative 0≤εj}} cy≤cs)
                (<⇒≤ shr-le)
  in j , cx , cy , Xb<cx , Yb<cy , εjcx≤ , εjcy≤

-- The aggregate coefficient of the six terms together with the level radius
-- that absorbs it
--
-- 六项聚合系数连同吸收它的层级半径。
mul-cap :
  (l m : RealI) (0<l : 0ℝ <ℝ l) (0<m : 0ℝ <ℝ m) (j k : ℕ) →
  Σ ℕ (λ jh →
    (((l *ℝ m +ℝ l *ℝ embedℚ (ε j))
      +ℝ (embedℚ (ε j) *ℝ m +ℝ embedℚ (ε j) *ℝ embedℚ (ε j))))
      *ℝ embedℚ (ε jh) ≤ℝ E4 k)
mul-cap l m 0<l 0<m j k =
  let
    el : RealI
    el = embedℚ (ε j)

    0≤el : 0ℝ ≤ℝ el
    0≤el = embed-nonNeg (ε j) (<⇒≤ (0<ε j))

    c4 : RealI
    c4 = ((l *ℝ m +ℝ l *ℝ el) +ℝ (el *ℝ m +ℝ el *ℝ el))

    0≤me : 0ℝ ≤ℝ (el *ℝ m +ℝ el *ℝ el)
    0≤me = nonNeg-add (el *ℝ m) (el *ℝ el)
             (*ℝ-nonNeg el m 0≤el (<⇒≤ℝ 0<m))
             (*ℝ-nonNeg el el 0≤el 0≤el)

    0≤ml : 0ℝ ≤ℝ (l *ℝ m +ℝ l *ℝ el)
    0≤ml = nonNeg-add (l *ℝ m) (l *ℝ el)
             (*ℝ-nonNeg l m (<⇒≤ℝ 0<l) (<⇒≤ℝ 0<m))
             (*ℝ-nonNeg l el (<⇒≤ℝ 0<l) 0≤el)

    0≤c4 : 0ℝ ≤ℝ c4
    0≤c4 = nonNeg-add (l *ℝ m +ℝ l *ℝ el) (el *ℝ m +ℝ el *ℝ el) 0≤ml 0≤me

    ag = pos-above c4 0≤c4

    ca : ℚ
    ca = proj₁ ag

    0<ca : 0ℚ < ca
    0<ca = proj₁ (proj₂ ag)

    c4<ca : c4 <ℝ embedℚ ca
    c4<ca = proj₂ (proj₂ ag)

    scl : Σ ℕ (λ jh → c4 *ℝ embedℚ (ε jh) ≤ℝ E4 k)
    scl = scale-cap c4 (k4 k) ca 0<ca (<⇒≤ℝ c4<ca)

    jh : ℕ
    jh = proj₁ scl

    agcap : c4 *ℝ embedℚ (ε jh) ≤ℝ E4 k
    agcap = proj₂ scl
  in jh , agcap

------------------------------------------------------------------------
-- The product rule
--
-- 乘积律

-- The product of two differentiable functions is differentiable, and the
-- slope is the sum of the two crossed products
-- The certificate spends the same level on every one of the six terms, pads
-- the six copies to sixteen with `p16`, and pays for the squared increments
-- by requiring the increment radius to sit under the level that absorbs the
-- aggregate coefficient
--
-- 两个可微函数之积可微，斜率是两个交叉乘积之和。
-- 证书在残差六项上花同一层精度，用 `p16` 把六份补到十六份，并通过要求增量
-- 半径落在吸收聚合系数的那一层之下来支付平方增量。
deriv-mul-mono :
  (f : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (g : (y : RealI) → 0ℝ ≤ℝ y → RealI)
  (x : RealI) (0≤x : 0ℝ ≤ℝ x) (l m : RealI)
  (0<l : 0ℝ <ℝ l) (0<m : 0ℝ <ℝ m)
  (Xb Yb : RealI) (0≤Xb : 0ℝ ≤ℝ Xb) (0≤Yb : 0ℝ ≤ℝ Yb)
  (bx : InBand (f x 0≤x) Xb) (by : InBand (g x 0≤x) Yb)
  (dg : DerivAtʳ-dom g x 0≤x m) (df : DerivAtʳ-dom f x 0≤x l) →
  DerivAtʳ-dom (λ y p → f y p *ℝ g y p) x 0≤x
    (f x 0≤x *ℝ m +ℝ g x 0≤x *ℝ l)
deriv-mul-mono f g x 0≤x l m 0<l 0<m Xb Yb 0≤Xb 0≤Yb bx by dg df k =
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

    εjcx≤ : ε j * cx ≤ ε (k4 k)
    εjcx≤ = proj₁ (proj₂ (proj₂ rs))

    εjcy≤ : ε j * cy ≤ ε (k4 k)
    εjcy≤ = proj₂ (proj₂ (proj₂ rs))

    el : RealI
    el = embedℚ (ε j)

    cs4 = mul-cap l m 0<l 0<m j k

    jh : ℕ
    jh = proj₁ cs4

    agcap : ((l *ℝ m +ℝ l *ℝ el) +ℝ (el *ℝ m +ℝ el *ℝ el))
              *ℝ embedℚ (ε jh) ≤ℝ E4 k
    agcap = proj₂ cs4

    rad = mul-radius f g x 0≤x l m df dg j jh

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

    step = mul-step f g x 0≤x l m 0<l 0<m k j Xb Yb 0≤Xb 0≤Yb bx by d 0<d df dg
             d≤df d≤dg jh d≤jh cx cy Yb<cy Xb<cx εjcy≤ εjcx≤
             agcap
  in d , 0<d , step
