------------------------------------------------------------------------
-- Reciprocal of a regular limit: the level-wise gap
--
-- 正则极限的倒数：逐层间隙
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.RegTendstoRecip where

open import Data.Nat using (ℕ; zero; suc; s≤s; _∸_; _^_; _⊔_)
  renaming (_≤_ to _≤ℕ_; _+_ to _+ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; positive; _<_; _≤_; _+_; _-_; _*_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; <-trans; ≤-<-trans; <-≤-trans; +-mono-<; +-mono-≤-<; +-mono-≤
  ; <⇒≤; +-identityˡ; *-distribˡ-+; *-identityʳ; *-zeroʳ; *-monoʳ-<-pos)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; sym; trans; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0<1)
open import Real using (ε; half; embed; embed-mono-<; 0<embed; 0<ε)
open import Real.Archimedean using (ε-archimedean; rat-shrink; le-add-right)
open import Real.IntervalEquiv using (width)
open import Real.Interval using (RealI; δ)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Budget using (double; eight; eight-form; budget-8)
open import Real.Interval.Continuity using (Close)
open import Real.Interval.ContinuityRecipAt using (recip-close-at)
open import Real.Interval.Kit using
  (abs-swap; halveQ; two-half; 0<half; strict-recip)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (δ-dec)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RegularRep using (reg; i; i≥self)
open import Real.Interval.RegTendsto using
  (RegTendsto; RegTendsto-widen; ε-suc≤; ε-suc-strict; width-i<)
open import Real.Interval.RegClose using (close-reg; close-of-reg)
open import Real.Interval.Reasoning using
  (begin≤_; _≤⟨_⟩_; _≈⟨_⟩_; _≤∎; _≤⟨_⟩<[_]; _<⟨_⟩≈[_])

------------------------------------------------------------------------
-- Tolerances and levels
--
-- 容差与层级

-- The tolerance decreases with the level.
--
-- 容差关于层号单调下降。
ε-shift : ∀ i k → ε (k +ℕ i) ≤ ε i
ε-shift i zero = ≤-refl
ε-shift i (suc k) = ≤-trans (ε-suc≤ (k +ℕ i)) (ε-shift i k)

ε-mono : ∀ {i j : ℕ} → i ≤ℕ j → ε j ≤ ε i
ε-mono {i} {j} i≤j =
  subst (λ z → ε z ≤ ε i)
        (trans (ℕP.+-comm (j ∸ i) i) (ℕP.m+[n∸m]≡n i≤j))
        (ε-shift i (j ∸ i))

-- Powers of two outgrow their exponents.
--
-- 二的幂超过其指数。
pow-step : ∀ k → 2 ^ suc k ≡ 2 ^ k +ℕ 2 ^ k
pow-step k = cong (2 ^ k +ℕ_) (ℕP.+-identityʳ (2 ^ k))

1≤pow : ∀ k → 1 ≤ℕ 2 ^ k
1≤pow zero = ℕP.≤-refl
1≤pow (suc k) =
  ℕP.≤-trans (1≤pow k) (ℕP.m≤m+n (2 ^ k) (2 ^ k +ℕ 0))

pow-≤ : ∀ n → suc n ≤ℕ 2 ^ n
pow-≤ zero = ℕP.≤-refl
pow-≤ (suc k) =
  subst (λ z → suc (suc k) ≤ℕ z) (sym (pow-step k))
        (ℕP.≤-trans (s≤s (pow-≤ k))
                    (ℕP.+-mono-≤ (1≤pow k) ℕP.≤-refl))

-- The dyadic step at the next level lies below the harmonic step.
--
-- 下一层的二进步长低于调和步长。
δ[suc]<ε : ∀ j → δ (suc j) < ε j
δ[suc]<ε j =
  strict-recip (embed (suc j)) (embed (2 ^ suc (suc j))) (0<embed j)
    (embed-mono-< (ℕP.≤-trans (pow-≤ (suc j))
                               (ℕP.m≤m+n (2 ^ suc j) (2 ^ suc j +ℕ 0))))

------------------------------------------------------------------------
-- Eight copies of a tolerance
--
-- 容差的八份

c8 : ℚ
c8 = eight 1ℚ

-- Doubling commutes with multiplication.
--
-- 加倍与乘法交换。
mul-double : (x y : ℚ) → x * double y ≡ double (x * y)
mul-double x y = *-distribˡ-+ x y y

-- A factor distributes over the eight-fold constant.
--
-- 因子可穿过八份常数。
mul-eight : (x : ℚ) → x * c8 ≡ eight x
mul-eight x =
  begin
    x * c8
  ≡⟨ mul-double x (double (double 1ℚ)) ⟩
    double (x * double (double 1ℚ))
  ≡⟨ cong double (mul-double x (double 1ℚ)) ⟩
    double (double (x * double 1ℚ))
  ≡⟨ cong (λ z → double (double z)) (mul-double x 1ℚ) ⟩
    double (double (double (x * 1ℚ)))
  ≡⟨ cong (λ z → double (double (double z))) (*-identityʳ x) ⟩
    eight x
  ∎

------------------------------------------------------------------------
-- Addition preserves order and nonnegativity
--
-- 加法保序并保持非负

nonNeg-add : {a b : ℚ} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
nonNeg-add {a} {b} 0≤a 0≤b =
  subst (λ z → z ≤ a + b) (sym (+-identityˡ 0ℚ)) (+-mono-≤ 0≤a 0≤b)

pos-add : {a b : ℚ} → 0ℚ < a → 0ℚ < b → 0ℚ < a + b
pos-add {a} {b} 0<a 0<b =
  subst (λ z → z < a + b) (sym (+-identityˡ 0ℚ)) (+-mono-< 0<a 0<b)

------------------------------------------------------------------------
-- Monotonicity and nonnegativity of doubling
--
-- 加倍的保序与非负性

double-mono : {a b : ℚ} → a ≤ b → double a ≤ double b
double-mono p = +-mono-≤ p p

eight-mono : {a b : ℚ} → a ≤ b → eight a ≤ eight b
eight-mono p = double-mono (double-mono (double-mono p))

double-nonNeg : {x : ℚ} → 0ℚ ≤ x → 0ℚ ≤ double x
double-nonNeg p = nonNeg-add p p

eight-nonNeg : {x : ℚ} → 0ℚ ≤ x → 0ℚ ≤ eight x
eight-nonNeg p = double-nonNeg (double-nonNeg (double-nonNeg p))

-- A tolerance is bounded by its eight copies.
--
-- 容差不超过其八份。
le-eight : (x : ℚ) → 0ℚ ≤ x → x ≤ eight x
le-eight x 0≤x =
  begin≤
    x
  ≤⟨ le-add-right x x 0≤x ⟩
    double x
  ≤⟨ double-mono (le-add-right x x 0≤x) ⟩
    double (double x)
  ≤⟨ double-mono (double-mono (le-add-right x x 0≤x)) ⟩
    double (double (double x))
  ≤∎

0<c8 : 0ℚ < c8
0<c8 = pos-add (pos-add (pos-add 0<1 0<1) (pos-add 0<1 0<1))
               (pos-add (pos-add 0<1 0<1) (pos-add 0<1 0<1))

------------------------------------------------------------------------
-- The arithmetic cores
--
-- 算术核心

-- Four copies per side regroup to the same shape.
--
-- 两侧各四份重排为同一形状。
four-shape : (e : ℚ) →
  (e + (e + (e + e))) + (e + (e + (e + e)))
    ≡ ((e + e) + (e + e)) + ((e + e) + (e + e))
four-shape e = solve 1 (λ e → (e :+ (e :+ (e :+ e))) :+ (e :+ (e :+ (e :+ e)))
                              := ((e :+ e) :+ (e :+ e)) :+ ((e :+ e) :+ (e :+ e)))
                       refl e

-- Moving one copy out of the left nest.
--
-- 把一份移出左嵌套。
gap-4 : (e k : ℚ) →
  e + ((e + (k + e)) + e) ≡ (e + (e + (e + e))) + k
gap-4 e k =
  solve 2 (λ e k → e :+ ((e :+ (k :+ e)) :+ e)
                 := (e :+ (e :+ (e :+ e))) :+ k)
          refl e k

------------------------------------------------------------------------
-- The budget and the reciprocal gap
--
-- 预算与倒数间隙

-- Four copies lie below eight.
--
-- 四份低于八份。
four≤eight : (e : ℚ) → 0ℚ ≤ e → (e + (e + (e + e))) ≤ eight e
four≤eight e 0≤e =
  subst (λ z → (e + (e + (e + e))) ≤ z)
        (trans (four-shape e) (sym (eight-form e)))
        (le-add-right (e + (e + (e + e))) (e + (e + (e + e)))
                      (nonNeg-add 0≤e (nonNeg-add 0≤e (nonNeg-add 0≤e 0≤e))))

-- A tolerance can be shrunk below any positive budget in eight copies.
--
-- 八份容差可以压到任意正预算之下。
eight-from : (t : ℚ) → 0ℚ < t → Σ ℕ (λ j → ε j * c8 < t) →
  Σ ℕ (λ j → eight (ε j) < t)
eight-from t 0<t (j , h) = j , subst (λ z → z < t) (mul-eight (ε j)) h

-- Producing the shrinking index from the eight-fold constant.
--
-- 由八份常数给出收缩指标。
eight-shrink : (t : ℚ) → 0ℚ < t → Σ ℕ (λ j → eight (ε j) < t)
eight-shrink t 0<t = eight-from t 0<t (rat-shrink c8 (<⇒≤ 0<c8) t 0<t)

-- A level-wise gap for the pointwise reciprocal, from the modulus of
-- continuity at the limit and closeness at a single index.
--
-- 由极限处的连续模数与单点接近极限，得逐点倒数的逐层间隙。
recip-gap :
  (f : ℕ → RealI) (0<f : ∀ n → 0ℝ <ℝ f n) (L : RealI) (0<L : 0ℝ <ℝ L)
  (k : ℕ) (d₀ : ℚ) (0<d₀ : 0ℚ < d₀) (t : ℕ) →
  (∀ x' → (0<x' : 0ℝ <ℝ x') →
     Close d₀ L x' → Close (ε k) (recipℝ L 0<L) (recipℝ x' 0<x')) →
  (n : ℕ) → Close d₀ L (f n) →
  ∣ reg (recipℝ (f n) (0<f n)) t - reg (recipℝ L 0<L) t ∣ <
      ε (suc t) + ((ε (suc t) + (ε k + ε (suc t))) + ε (suc t))
recip-gap f 0<f L 0<L k d₀ 0<d₀ t H n cl =
  subst (λ z → z < ε (suc t) + ((ε (suc t) + (ε k + ε (suc t))) + ε (suc t)))
        (abs-swap (reg (recipℝ L 0<L) t) (reg (recipℝ (f n) (0<f n)) t))
        (close-reg (ε k) (recipℝ L 0<L) (recipℝ (f n) (0<f n)) t
          (H (f n) (0<f n) cl))

------------------------------------------------------------------------
-- The reciprocal law
--
-- 倒数律

-- A single-level modulus for the reciprocal, with the Archimedean level
-- passed as a variable so that it does not unfold inside the proof.
--
-- 倒数在单层上的模数，阿基米德层号以变量传入，使其在证明内不展开。
recip-core :
  (f : ℕ → RealI) (0<f : ∀ n → 0ℝ <ℝ f n)
  (L : RealI) (0<L : 0ℝ <ℝ L) →
  RegTendsto f L → (d : ℚ) → 0ℚ < d → (kk : ℕ) → ε kk < halveQ d →
  (d₀ : ℚ) → 0ℚ < d₀ →
  (∀ x' → (0<x' : 0ℝ <ℝ x') →
     Close d₀ L x' → Close (ε kk) (recipℝ L 0<L) (recipℝ x' 0<x')) →
  Σ ℕ (λ t → (ε t < d) × Σ ℕ (λ N → ∀ n → N ≤ℕ n →
    ∣ reg (recipℝ (f n) (0<f n)) t - reg (recipℝ L 0<L) t ∣ < d))
recip-core f 0<f L 0<L rt d 0<d kk εkk<d₂ d₀ 0<d₀ H = t , εt<d , N , final
  where
  d₂ : ℚ
  d₂ = halveQ d

  0<d₂ : 0ℚ < d₂
  0<d₂ = subst (λ z → z < d * half) (*-zeroʳ d)
               (*-monoʳ-<-pos d {{positive 0<d}} 0<half)

  εkk<d₂' : ε kk < d₂
  εkk<d₂' = εkk<d₂

  j₀ : ℕ
  j₀ = proj₁ (eight-shrink d₀ 0<d₀)

  h₀ : eight (ε j₀) < d₀
  h₀ = proj₂ (eight-shrink d₀ 0<d₀)

  j₁ : ℕ
  j₁ = proj₁ (eight-shrink d₂ 0<d₂)

  h₁ : eight (ε j₁) < d₂
  h₁ = proj₂ (eight-shrink d₂ 0<d₂)

  j : ℕ
  j = j₀ ⊔ j₁

  εj≤j₀ : ε j ≤ ε j₀
  εj≤j₀ = ε-mono (ℕP.m≤m⊔n j₀ j₁)

  εj≤j₁ : ε j ≤ ε j₁
  εj≤j₁ = ε-mono (ℕP.m≤n⊔m j₀ j₁)

  eight<d₀ : eight (ε j) < d₀
  eight<d₀ = ≤-<-trans (eight-mono εj≤j₀) h₀

  eight<d₂ : eight (ε j) < d₂
  eight<d₂ = ≤-<-trans (eight-mono εj≤j₁) h₁

  e : ℚ
  e = ε j

  0<e : 0ℚ < e
  0<e = 0<ε j

  d₂≤d : d₂ ≤ d
  d₂≤d = subst (λ z → d₂ ≤ z) (two-half d)
               (le-add-right d₂ d₂ (<⇒≤ 0<d₂))

  eight<d : eight e < d
  eight<d = <-≤-trans eight<d₂ d₂≤d

  εj<d : e < d
  εj<d = ≤-<-trans (le-eight e (<⇒≤ 0<e)) eight<d

  t : ℕ
  t = suc j

  εt<d : ε t < d
  εt<d = ≤-<-trans (ε-suc≤ j) εj<d

  εt<e : ε t < e
  εt<e = ε-suc-strict j

  εsst<e : ε (suc t) < e
  εsst<e = ≤-<-trans (ε-suc≤ t) (ε-suc-strict j)

  εss≤e : ε (suc t) ≤ e
  εss≤e = ≤-trans (ε-suc≤ t) (ε-suc≤ j)

  widen : Σ ℕ (λ N → ∀ n → N ≤ℕ n → ∣ reg (f n) t - reg L t ∣ < e + (e + e))
  widen = RegTendsto-widen rt e 0<e t εt<e

  N : ℕ
  N = proj₁ widen

  final : ∀ n → N ≤ℕ n →
    ∣ reg (recipℝ (f n) (0<f n)) t - reg (recipℝ L 0<L) t ∣ < d
  final n N≤n =
    ∣ reg (recipℝ (f n) (0<f n)) t - reg (recipℝ L 0<L) t ∣
      ≤⟨ pre ⟩<[ step3 ]
    where
    gapn : ∣ reg (f n) t - reg L t ∣ < e + (e + e)
    gapn = proj₂ widen n N≤n

    gapL : ∣ reg L t - reg (f n) t ∣ < e + (e + e)
    gapL = subst (λ z → z < e + (e + e))
                 (abs-swap (reg (f n) t) (reg L t)) gapn

    wx : width (f n) (i (f n) t) < e
    wx = width-i< (f n) t e εsst<e

    wL : width L (i L t) < e
    wL = width-i< L t e εsst<e

    t≤⊔ : t ≤ℕ i L t ⊔ i (f n) t
    t≤⊔ = ℕP.≤-trans (i≥self L t) (ℕP.m≤m⊔n (i L t) (i (f n) t))

    δ<e : δ (i L t ⊔ i (f n) t) < e
    δ<e = ≤-<-trans (δ-dec t (i L t ⊔ i (f n) t) t≤⊔) (δ[suc]<ε j)

    budget : ((width (f n) (i (f n) t)
               + ((width (f n) (i (f n) t) + (e + (e + e)))
                  + width L (i L t)))
              + width L (i L t)) + δ (i L t ⊔ i (f n) t) < d₀
    budget = <-trans
               (budget-8 (width L (i L t)) (width (f n) (i (f n) t)) e
                         (δ (i L t ⊔ i (f n) t)) 0<e wL wx δ<e)
               eight<d₀

    step1 : ε (suc t) + ((ε (suc t) + (ε kk + ε (suc t))) + ε (suc t))
              ≤ e + ((e + (ε kk + e)) + e)
    step1 = +-mono-≤ εss≤e
              (+-mono-≤ (+-mono-≤ εss≤e (+-mono-≤ (≤-refl {x = ε kk}) εss≤e)) εss≤e)

    step3 : (e + (e + (e + e))) + ε kk < d
    step3 = subst (λ z → (e + (e + (e + e))) + ε kk < z)
                  (two-half d)
                  (≤-<-trans (+-mono-≤ (four≤eight e (<⇒≤ 0<e)) ≤-refl)
                             (+-mono-< eight<d₂ εkk<d₂'))

    pre : ∣ reg (recipℝ (f n) (0<f n)) t - reg (recipℝ L 0<L) t ∣ ≤
            (e + (e + (e + e))) + ε kk
    pre =
      begin≤
        ∣ reg (recipℝ (f n) (0<f n)) t - reg (recipℝ L 0<L) t ∣
      ≤⟨ <⇒≤ (recip-gap f 0<f L 0<L kk d₀ 0<d₀ t H n
                (close-of-reg d₀ (e + (e + e)) L (f n) t gapL budget)) ⟩
        ε (suc t) + ((ε (suc t) + (ε kk + ε (suc t))) + ε (suc t))
      ≤⟨ step1 ⟩
        e + ((e + (ε kk + e)) + e)
      ≈⟨ gap-4 e (ε kk) ⟩
        (e + (e + (e + e))) + ε kk
      ≤∎

-- The reciprocal law.
--
-- 倒数律。
RegTendsto-recip :
  (f : ℕ → RealI) (0<f : ∀ n → 0ℝ <ℝ f n)
  (L : RealI) (0<L : 0ℝ <ℝ L) →
  RegTendsto f L →
  RegTendsto (λ n → recipℝ (f n) (0<f n)) (recipℝ L 0<L)
RegTendsto-recip f 0<f L 0<L rt d 0<d =
  recip-core f 0<f L 0<L rt d 0<d k εk<d₂ d₀ 0<d₀ H
  where
  d₂ : ℚ
  d₂ = halveQ d

  0<d₂ : 0ℚ < d₂
  0<d₂ = subst (λ z → z < d * half) (*-zeroʳ d)
               (*-monoʳ-<-pos d {{positive 0<d}} 0<half)

  k : ℕ
  k = proj₁ (ε-archimedean d₂ 0<d₂)

  εk<d₂ : ε k < halveQ d
  εk<d₂ = proj₂ (ε-archimedean d₂ 0<d₂)

  cd : Σ ℚ (λ c → (0ℚ < c) ×
         (∀ x' → (0<x' : 0ℝ <ℝ x') →
            Close c L x' → Close (ε k) (recipℝ L 0<L) (recipℝ x' 0<x')))
  cd = recip-close-at L 0<L k

  d₀ : ℚ
  d₀ = proj₁ cd

  0<d₀ : 0ℚ < d₀
  0<d₀ = proj₁ (proj₂ cd)

  H : ∀ x' → (0<x' : 0ℝ <ℝ x') →
      Close d₀ L x' → Close (ε k) (recipℝ L 0<L) (recipℝ x' 0<x')
  H = proj₂ (proj₂ cd)
