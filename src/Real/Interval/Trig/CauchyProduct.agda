------------------------------------------------------------------------
-- Products of Cauchy sequences: uniform bounds and product
--
-- 柯西序列乘积：一致界与乘积
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CauchyProduct where

open import Data.Nat using (suc; s≤s; zero; ℕ)
  renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_; _⊔_ to _⊔N_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m)
  renaming (≤-refl to ≤ℕ-refl; ≤-total to ≤ℕ-total; ≤-trans to ≤ℕ-trans)
open import Data.Product using (_,_; _×_; proj₁; proj₂; Σ)
open import Data.Rational using
  (-_; 0ℚ; 1ℚ; _*_; _+_; _-_; _<_; _≤_; _⊔_; ℚ; ∣_∣)
open import Data.Rational.Base
open import Data.Rational.Properties
open import Data.Sum using (inj₁; inj₂)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality

open import Base.RationalRing using (0≤1; neg-sub)
open import Real using (0<ε; CauchySeq; _s≈_; _≈_; half; ε)
open CauchySeq renaming (f to seq-f; μ to seq-μ; cauchy to seq-cauchy)
open import Real.Archimedean using (le-add-right; ε-archimedean)
open import Real.ConvergenceLaws using (/-cancel; abs-max; abs-max-upper)
open import Real.Interval.Kit using (0<half; B+1-pos; abs-lt-two; two-half)
open import Real.Interval.Mul using (cancelʳ; split-prod)
open import Real.Interval.Rational using (r≤|r|)

------------------------------------------------------------------------
-- The bound
--
-- 界

-- Every Cauchy sequence has a nonnegative uniform bound on its moduli.
--
-- 每个柯西序列的模都有一个非负一致界。
cauchy-bound : (x : CauchySeq) → Σ ℚ (λ B → 0ℚ ≤ B × (∀ n → ∣ seq-f x n ∣ ≤ B))
cauchy-bound x =
  B , 0≤B , bound
  where
  N : ℕ
  N = seq-μ x 0

  tail : ℚ
  tail = ∣ seq-f x N ∣ + ε 0

  pre : ℚ
  pre = abs-max (suc N) (seq-f x)

  B : ℚ
  B = tail ⊔ pre

  0≤tail : 0ℚ ≤ tail
  0≤tail = +-mono-≤ (0≤∣p∣ (seq-f x N)) (<⇒≤ (0<ε 0))

  0≤B : 0ℚ ≤ B
  0≤B = ≤-trans 0≤tail (p≤p⊔q tail pre)

  tail-≤ : ∀ n → N ≤ℕ n → ∣ seq-f x n ∣ ≤ B
  tail-≤ n N≤n =
    let
      h : ∣ seq-f x n - seq-f x N ∣ < ε 0
      h = seq-cauchy x 0 n N N≤n (≤ℕ-refl {N})
      id : seq-f x n ≡ seq-f x N + (seq-f x n - seq-f x N)
      id = trans (sym (cancelʳ (seq-f x n) (seq-f x N)))
                 (+-comm (seq-f x n - seq-f x N) (seq-f x N))
      tri : ∣ seq-f x n ∣ ≤ ∣ seq-f x N ∣ + ∣ seq-f x n - seq-f x N ∣
      tri = ≤-trans (≤-reflexive (cong ∣_∣ id))
              (∣p+q∣≤∣p∣+∣q∣ (seq-f x N) (seq-f x n - seq-f x N))
      step : ∣ seq-f x N ∣ + ∣ seq-f x n - seq-f x N ∣ < tail
      step = +-mono-≤-< (≤-refl {∣ seq-f x N ∣}) h
    in ≤-trans (<⇒≤ (≤-<-trans tri step)) (p≤p⊔q tail pre)

  pre-≤ : ∀ n → n <ℕ suc N → ∣ seq-f x n ∣ ≤ B
  pre-≤ n n<sN =
    ≤-trans (abs-max-upper (suc N) (seq-f x) n n<sN) (p≤q⊔p tail pre)

  bound : ∀ n → ∣ seq-f x n ∣ ≤ B
  bound n = case ≤ℕ-total N n of λ
    { (inj₁ N≤n) → tail-≤ n N≤n
    ; (inj₂ n≤N) → pre-≤ n (s≤s n≤N)
    }

------------------------------------------------------------------------
-- Modulus arithmetic
--
-- 模数算术

-- A positive uniform bound for both sequences.
--
-- 两个序列的一个正一致界。
mul-B : CauchySeq → CauchySeq → ℚ
mul-B x y = (proj₁ (cauchy-bound x) + 1ℚ) + (proj₁ (cauchy-bound y) + 1ℚ)

-- The common bound is positive.
--
-- 公共界为正。
mul-B-pos : (x y : CauchySeq) → Positive (mul-B x y)
mul-B-pos x y =
  let
    0<Bx1 = positive⁻¹ (proj₁ (cauchy-bound x) + 1ℚ)
      ⦃ B+1-pos (proj₁ (cauchy-bound x)) (proj₁ (proj₂ (cauchy-bound x))) ⦄
    0<By1 = positive⁻¹ (proj₁ (cauchy-bound y) + 1ℚ)
      ⦃ B+1-pos (proj₁ (cauchy-bound y)) (proj₁ (proj₂ (cauchy-bound y))) ⦄
    0<B = <-respˡ-≡ (sym (+-identityˡ 0ℚ)) (+-mono-< 0<Bx1 0<By1)
  in positive 0<B

-- The target tolerance assigned to each summand.
--
-- 分配给每个加项的目标容差。
mul-target : (x y : CauchySeq) (k : ℕ) → ℚ
mul-target x y k =
  let
    B = mul-B x y
    B-pos = mul-B-pos x y
    B-nz = pos⇒nonZero B {{B-pos}}
    s = ε k * half
  in s * (1/_ B ⦃ B-nz ⦄)

-- The target tolerance is positive.
--
-- 目标容差为正。
mul-target-pos : (x y : CauchySeq) (k : ℕ) → 0ℚ < mul-target x y k
mul-target-pos x y k =
  let
    B = mul-B x y
    B-pos = mul-B-pos x y
    B-nz = pos⇒nonZero B {{B-pos}}
    s = ε k * half
    0<s = positive⁻¹ s
      ⦃ pos*pos⇒pos (ε k) ⦃ positive (0<ε k) ⦄ half ⦃ positive 0<half ⦄ ⦄
  in positive⁻¹ (s * (1/_ B ⦃ B-nz ⦄))
       ⦃ pos*pos⇒pos s ⦃ positive 0<s ⦄ (1/_ B ⦃ B-nz ⦄)
            ⦃ 1/pos⇒pos B ⦃ B-pos ⦄ ⦄ ⦄

-- A precision level small enough for both summands.
--
-- 对两个加项都足够小的精度层。
mul-level : (x y : CauchySeq) (k : ℕ) → ℕ
mul-level x y k = proj₁ (ε-archimedean (mul-target x y k) (mul-target-pos x y k))

-- The common modulus of the product.
--
-- 乘积的公共模数。
mul-mod : (x y : CauchySeq) (k : ℕ) → ℕ
mul-mod x y k =
  seq-μ x (mul-level x y k) ⊔N seq-μ y (mul-level x y k)

------------------------------------------------------------------------
-- The product sequence
--
-- 乘积序列

-- Pointwise product of two Cauchy sequences is a Cauchy sequence.
--
-- 两个柯西序列的逐点乘积是柯西序列。
mul-law : (x y : CauchySeq) (k : ℕ) (n m : ℕ) →
  mul-mod x y k ≤ℕ n → mul-mod x y k ≤ℕ m →
  ∣ seq-f x n * seq-f y n - seq-f x m * seq-f y m ∣ < ε k
mul-law x y k n m n≥ m≥ =
  let
    Bx , 0≤Bx , bx = cauchy-bound x
    By , 0≤By , by = cauchy-bound y
    B = (Bx + 1ℚ) + (By + 1ℚ)
    B-pos : Positive B
    B-pos = mul-B-pos x y
    B-nz : NonZero B
    B-nz = pos⇒nonZero B {{B-pos}}

    q = mul-level x y k
    q< : ε q < mul-target x y k
    q< = proj₂ (ε-archimedean (mul-target x y k) (mul-target-pos x y k))

    fx< : ∣ seq-f x n - seq-f x m ∣ < ε q
    fx< = seq-cauchy x q n m
            (≤ℕ-trans (m≤m⊔n (seq-μ x q) (seq-μ y q)) n≥)
            (≤ℕ-trans (m≤m⊔n (seq-μ x q) (seq-μ y q)) m≥)
    fy< : ∣ seq-f y n - seq-f y m ∣ < ε q
    fy< = seq-cauchy y q n m
            (≤ℕ-trans (m≤n⊔m (seq-μ x q) (seq-μ y q)) n≥)
            (≤ℕ-trans (m≤n⊔m (seq-μ x q) (seq-μ y q)) m≥)

    Bx≤Bx1 : Bx ≤ Bx + 1ℚ
    Bx≤Bx1 = ≤-trans (≤-reflexive (sym (+-identityʳ Bx)))
                     (+-mono-≤ (≤-refl {Bx}) 0≤1)
    By≤By1 : By ≤ By + 1ℚ
    By≤By1 = ≤-trans (≤-reflexive (sym (+-identityʳ By)))
                     (+-mono-≤ (≤-refl {By}) 0≤1)

    0≤Bx1 : 0ℚ ≤ Bx + 1ℚ
    0≤Bx1 = <⇒≤ (positive⁻¹ (Bx + 1ℚ) ⦃ B+1-pos Bx 0≤Bx ⦄)
    0≤By1 : 0ℚ ≤ By + 1ℚ
    0≤By1 = <⇒≤ (positive⁻¹ (By + 1ℚ) ⦃ B+1-pos By 0≤By ⦄)

    x1≤B : Bx + 1ℚ ≤ B
    x1≤B = ≤-trans (≤-reflexive (sym (+-identityʳ (Bx + 1ℚ))))
                     (+-mono-≤ (≤-refl {Bx + 1ℚ}) 0≤By1)
    y1≤B : By + 1ℚ ≤ B
    y1≤B = ≤-trans (≤-reflexive (sym (+-identityˡ (By + 1ℚ))))
                     (+-mono-≤ 0≤Bx1 (≤-refl {By + 1ℚ}))

    Bx≤B : Bx ≤ B
    Bx≤B = ≤-trans Bx≤Bx1 x1≤B
    By≤B : By ≤ B
    By≤B = ≤-trans By≤By1 y1≤B

    Bxn : ∣ seq-f x n ∣ ≤ B
    Bxn = ≤-trans (bx n) Bx≤B
    Bym : ∣ seq-f y m ∣ ≤ B
    Bym = ≤-trans (by m) By≤B

    eq : ∣ seq-f x n * seq-f y n - seq-f x m * seq-f y m ∣
       ≡ ∣ seq-f x n * (seq-f y n - seq-f y m)
         + (seq-f x n - seq-f x m) * seq-f y m ∣
    eq = cong ∣_∣ (split-prod (seq-f x n) (seq-f x m)
                              (seq-f y n) (seq-f y m))

    tri≤ : ∣ seq-f x n * (seq-f y n - seq-f y m)
             + (seq-f x n - seq-f x m) * seq-f y m ∣
         ≤ ∣ seq-f x n * (seq-f y n - seq-f y m) ∣
         + ∣ (seq-f x n - seq-f x m) * seq-f y m ∣
    tri≤ = ∣p+q∣≤∣p∣+∣q∣
             (seq-f x n * (seq-f y n - seq-f y m))
             ((seq-f x n - seq-f x m) * seq-f y m)

    e1 : ∣ seq-f x n * (seq-f y n - seq-f y m) ∣
       ≡ ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y m ∣
    e1 = ∣p*q∣≡∣p∣*∣q∣ (seq-f x n) (seq-f y n - seq-f y m)
    e2 : ∣ (seq-f x n - seq-f x m) * seq-f y m ∣
       ≡ ∣ seq-f x n - seq-f x m ∣ * ∣ seq-f y m ∣
    e2 = ∣p*q∣≡∣p∣*∣q∣ (seq-f x n - seq-f x m) (seq-f y m)

    t1≤ : ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y m ∣
        ≤ B * ∣ seq-f y n - seq-f y m ∣
    t1≤ = *-monoʳ-≤-nonNeg ∣ seq-f y n - seq-f y m ∣
            ⦃ nonNegative (0≤∣p∣ (seq-f y n - seq-f y m)) ⦄ Bxn
    t1< : B * ∣ seq-f y n - seq-f y m ∣ < B * ε q
    t1< = *-monoʳ-<-pos B ⦃ B-pos ⦄ fy<
    t1 : ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y m ∣ < B * ε q
    t1 = ≤-<-trans t1≤ t1<

    t2≤ : ∣ seq-f x n - seq-f x m ∣ * ∣ seq-f y m ∣
        ≤ ∣ seq-f x n - seq-f x m ∣ * B
    t2≤ = *-monoˡ-≤-nonNeg ∣ seq-f x n - seq-f x m ∣
            ⦃ nonNegative (0≤∣p∣ (seq-f x n - seq-f x m)) ⦄ Bym
    t2< : ∣ seq-f x n - seq-f x m ∣ * B < ε q * B
    t2< = *-monoˡ-<-pos B ⦃ B-pos ⦄ fx<
    t2 : ∣ seq-f x n - seq-f x m ∣ * ∣ seq-f y m ∣ < ε q * B
    t2 = ≤-<-trans t2≤ t2<

    sum< : ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y m ∣
             + ∣ seq-f x n - seq-f x m ∣ * ∣ seq-f y m ∣
         < B * ε q + ε q * B
    sum< = +-mono-< t1 t2

    Bt : B * ε q < B * mul-target x y k
    Bt = *-monoʳ-<-pos B ⦃ B-pos ⦄ q<

    c1 : B * ε q < ε k * half
    c1 = <-respʳ-≡ (/-cancel B (ε k * half) ⦃ B-pos ⦄ ⦃ B-nz ⦄) Bt

    c2 : ε q * B < ε k * half
    c2 = <-respˡ-≡ (sym (*-comm (ε q) B)) c1

    sumB : B * ε q + ε q * B < (ε k * half) + (ε k * half)
    sumB = +-mono-< c1 c2

    sumε : B * ε q + ε q * B < ε k
    sumε = <-respʳ-≡ (two-half (ε k)) sumB

    step1a : ∣ seq-f x n * seq-f y n - seq-f x m * seq-f y m ∣
           ≤ ∣ seq-f x n * (seq-f y n - seq-f y m)
               + (seq-f x n - seq-f x m) * seq-f y m ∣
    step1a = ≤-reflexive eq
    step1b : ∣ seq-f x n * (seq-f y n - seq-f y m)
               + (seq-f x n - seq-f x m) * seq-f y m ∣
           ≤ ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y m ∣
             + ∣ seq-f x n - seq-f x m ∣ * ∣ seq-f y m ∣
    step1b = ≤-trans tri≤ (≤-reflexive (cong₂ _+_ e1 e2))
    step1 = ≤-trans step1a step1b

    sumε2 : ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y m ∣
              + ∣ seq-f x n - seq-f x m ∣ * ∣ seq-f y m ∣ < ε k
    sumε2 = ≤-<-trans (<⇒≤ sum<) sumε

    final : ∣ seq-f x n * seq-f y n - seq-f x m * seq-f y m ∣ < ε k
    final = ≤-<-trans step1 sumε2
  in final

-- Pointwise product as a Cauchy sequence.
--
-- 作为柯西序列的逐点乘积。
mulSeq : CauchySeq → CauchySeq → CauchySeq
mulSeq x y = record
  { f = λ n → seq-f x n * seq-f y n
  ; μ = mul-mod x y
  ; cauchy = mul-law x y
  }

------------------------------------------------------------------------
-- Pointwise congruence
--
-- 逐点同余

-- Pointwise equal Cauchy sequences have equivalent pointwise products.
--
-- 逐点相等的柯西序列其逐点乘积等价。
mulSeq-cong-eq : (x x' y y' : CauchySeq)
  (hx : ∀ n → seq-f x n ≡ seq-f x' n)
  (hy : ∀ n → seq-f y n ≡ seq-f y' n)
  → mulSeq x y ≈ mulSeq x' y'
mulSeq-cong-eq x x' y y' hx hy k =
  zero , λ n _ →
    let
      e1 : seq-f x n * seq-f y n + (- (seq-f x' n * seq-f y' n)) ≡ 0ℚ
      e1 = trans
        (cong (λ z → seq-f x n * seq-f y n + (- z))
              (sym (cong₂ _*_ (hx n) (hy n))))
        (+-inverseʳ (seq-f x n * seq-f y n))
      e2 : seq-f x' n * seq-f y' n + (- (seq-f x n * seq-f y n)) ≡ 0ℚ
      e2 = trans
        (cong (λ z → seq-f x' n * seq-f y' n + (- z))
              (cong₂ _*_ (hx n) (hy n)))
        (+-inverseʳ (seq-f x' n * seq-f y' n))
    in ≤-<-trans (≤-reflexive e1) (0<ε k)
     , ≤-<-trans (≤-reflexive e2) (0<ε k)

------------------------------------------------------------------------
-- Absolute closeness from the symmetric relation
--
-- 由对称接近得到绝对接近

-- Two one-sided bounds at a level give the absolute bound.
--
-- 同层的两个单向界给出绝对界。
abs-of-s≈ : (p q : ℚ) (k : ℕ) → _s≈_ p q k → ∣ p - q ∣ < ε k
abs-of-s≈ p q k (h1 , h2) =
  abs-lt-two (p - q) (ε k) h1
    (≤-<-trans (≤-reflexive (neg-sub p q)) h2)

------------------------------------------------------------------------
-- Product congruence
--
-- 乘积同余

-- Equivalent Cauchy sequences have equivalent pointwise products.
--
-- 等价的柯西序列其逐点乘积等价。
mulSeq-cong : {x x' y y' : CauchySeq}
  (hx : x ≈ x') (hy : y ≈ y')
  → mulSeq x y ≈ mulSeq x' y'
mulSeq-cong {x} {x'} {y} {y'} hx hy k = N , body
  where
    q = mul-level x y' k
    q< : ε q < mul-target x y' k
    q< = proj₂ (ε-archimedean (mul-target x y' k) (mul-target-pos x y' k))

    bxΣ = cauchy-bound x
    Bx = proj₁ bxΣ
    0≤Bx = proj₁ (proj₂ bxΣ)
    bx = proj₂ (proj₂ bxΣ)

    byΣ = cauchy-bound y'
    By = proj₁ byΣ
    0≤By = proj₁ (proj₂ byΣ)
    by = proj₂ (proj₂ byΣ)

    B = mul-B x y'
    B-pos : Positive B
    B-pos = mul-B-pos x y'
    B-nz : NonZero B
    B-nz = pos⇒nonZero B ⦃ B-pos ⦄

    Bx1 = Bx + 1ℚ
    By1 = By + 1ℚ

    Bx≤Bx1 : Bx ≤ Bx1
    Bx≤Bx1 = le-add-right Bx 1ℚ 0≤1
    By≤By1 : By ≤ By1
    By≤By1 = le-add-right By 1ℚ 0≤1

    0≤Bx1 : 0ℚ ≤ Bx1
    0≤Bx1 = <⇒≤ (positive⁻¹ Bx1 ⦃ B+1-pos Bx 0≤Bx ⦄)
    0≤By1 : 0ℚ ≤ By1
    0≤By1 = <⇒≤ (positive⁻¹ By1 ⦃ B+1-pos By 0≤By ⦄)

    Bx1≤B : Bx1 ≤ B
    Bx1≤B = le-add-right Bx1 By1 0≤By1
    By1≤B : By1 ≤ B
    By1≤B = ≤-trans (le-add-right By1 Bx1 0≤Bx1)
                     (≤-reflexive (+-comm By1 Bx1))

    Bx≤B : Bx ≤ B
    Bx≤B = ≤-trans Bx≤Bx1 Bx1≤B
    By≤B : By ≤ B
    By≤B = ≤-trans By≤By1 By1≤B

    hxq = hx q
    N1 = proj₁ hxq
    w1 = proj₂ hxq

    hyq = hy q
    N2 = proj₁ hyq
    w2 = proj₂ hyq
    N = N1 ⊔N N2
    body : ∀ n → N ≤ℕ n
      → _s≈_ (seq-f x n * seq-f y n) (seq-f x' n * seq-f y' n) k
    body n n≥N =
      let
        n≥N1 = ≤ℕ-trans (m≤m⊔n N1 N2) n≥N
        n≥N2 = ≤ℕ-trans (m≤n⊔m N1 N2) n≥N
        dx : ∣ seq-f x n - seq-f x' n ∣ < ε q
        dx = abs-of-s≈ (seq-f x n) (seq-f x' n) q (w1 n n≥N1)
        dy : ∣ seq-f y n - seq-f y' n ∣ < ε q
        dy = abs-of-s≈ (seq-f y n) (seq-f y' n) q (w2 n n≥N2)
  
        Bxn : ∣ seq-f x n ∣ ≤ B
        Bxn = ≤-trans (bx n) Bx≤B
        Byn : ∣ seq-f y' n ∣ ≤ B
        Byn = ≤-trans (by n) By≤B
  
        eq : seq-f x n * seq-f y n - seq-f x' n * seq-f y' n
           ≡ seq-f x n * (seq-f y n - seq-f y' n)
             + (seq-f x n - seq-f x' n) * seq-f y' n
        eq = split-prod (seq-f x n) (seq-f x' n) (seq-f y n) (seq-f y' n)
  
        tri≤ : ∣ seq-f x n * (seq-f y n - seq-f y' n)
                 + (seq-f x n - seq-f x' n) * seq-f y' n ∣
             ≤ ∣ seq-f x n * (seq-f y n - seq-f y' n) ∣
               + ∣ (seq-f x n - seq-f x' n) * seq-f y' n ∣
        tri≤ = ∣p+q∣≤∣p∣+∣q∣
                 (seq-f x n * (seq-f y n - seq-f y' n))
                 ((seq-f x n - seq-f x' n) * seq-f y' n)
  
        e1 : ∣ seq-f x n * (seq-f y n - seq-f y' n) ∣
           ≡ ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y' n ∣
        e1 = ∣p*q∣≡∣p∣*∣q∣ (seq-f x n) (seq-f y n - seq-f y' n)
        e2 : ∣ (seq-f x n - seq-f x' n) * seq-f y' n ∣
           ≡ ∣ seq-f x n - seq-f x' n ∣ * ∣ seq-f y' n ∣
        e2 = ∣p*q∣≡∣p∣*∣q∣ (seq-f x n - seq-f x' n) (seq-f y' n)
  
        t1≤ : ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y' n ∣
            ≤ B * ∣ seq-f y n - seq-f y' n ∣
        t1≤ = *-monoʳ-≤-nonNeg ∣ seq-f y n - seq-f y' n ∣
                ⦃ nonNegative (0≤∣p∣ (seq-f y n - seq-f y' n)) ⦄ Bxn
        t1< : B * ∣ seq-f y n - seq-f y' n ∣ < B * ε q
        t1< = *-monoʳ-<-pos B ⦃ B-pos ⦄ dy
        t1 : ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y' n ∣ < B * ε q
        t1 = ≤-<-trans t1≤ t1<
  
        t2≤ : ∣ seq-f x n - seq-f x' n ∣ * ∣ seq-f y' n ∣
            ≤ ∣ seq-f x n - seq-f x' n ∣ * B
        t2≤ = *-monoˡ-≤-nonNeg ∣ seq-f x n - seq-f x' n ∣
                ⦃ nonNegative (0≤∣p∣ (seq-f x n - seq-f x' n)) ⦄ Byn
        t2< : ∣ seq-f x n - seq-f x' n ∣ * B < ε q * B
        t2< = *-monoˡ-<-pos B ⦃ B-pos ⦄ dx
        t2 : ∣ seq-f x n - seq-f x' n ∣ * ∣ seq-f y' n ∣ < ε q * B
        t2 = ≤-<-trans t2≤ t2<
  
        sum< : ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y' n ∣
                 + ∣ seq-f x n - seq-f x' n ∣ * ∣ seq-f y' n ∣
             < B * ε q + ε q * B
        sum< = +-mono-< t1 t2
  
        Bt : B * ε q < B * mul-target x y' k
        Bt = *-monoʳ-<-pos B ⦃ B-pos ⦄ q<
  
        c1 : B * ε q < ε k * half
        c1 = <-respʳ-≡ (/-cancel B (ε k * half) ⦃ B-pos ⦄ ⦃ B-nz ⦄) Bt
  
        c2 : ε q * B < ε k * half
        c2 = <-respˡ-≡ (sym (*-comm (ε q) B)) c1
  
        sumB : B * ε q + ε q * B < (ε k * half) + (ε k * half)
        sumB = +-mono-< c1 c2
  
        sumε : B * ε q + ε q * B < ε k
        sumε = <-respʳ-≡ (two-half (ε k)) sumB
  
        step1a : ∣ seq-f x n * seq-f y n - seq-f x' n * seq-f y' n ∣
               ≤ ∣ seq-f x n * (seq-f y n - seq-f y' n)
                   + (seq-f x n - seq-f x' n) * seq-f y' n ∣
        step1a = ≤-reflexive (cong ∣_∣ eq)
  
        step1b : ∣ seq-f x n * (seq-f y n - seq-f y' n)
                   + (seq-f x n - seq-f x' n) * seq-f y' n ∣
               ≤ ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y' n ∣
                 + ∣ seq-f x n - seq-f x' n ∣ * ∣ seq-f y' n ∣
        step1b = ≤-trans tri≤ (≤-reflexive (cong₂ _+_ e1 e2))
  
        step1 : ∣ seq-f x n * seq-f y n - seq-f x' n * seq-f y' n ∣
              ≤ ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y' n ∣
                + ∣ seq-f x n - seq-f x' n ∣ * ∣ seq-f y' n ∣
        step1 = ≤-trans step1a step1b
  
        sumε2 : ∣ seq-f x n ∣ * ∣ seq-f y n - seq-f y' n ∣
                  + ∣ seq-f x n - seq-f x' n ∣ * ∣ seq-f y' n ∣ < ε k
        sumε2 = ≤-<-trans (<⇒≤ sum<) sumε
  
        diff : ℚ
        diff = seq-f x n * seq-f y n - seq-f x' n * seq-f y' n
  
        absfinal : ∣ diff ∣ < ε k
        absfinal = ≤-<-trans step1 sumε2
  
        final1 : diff < ε k
        final1 = ≤-<-trans (r≤|r| diff) absfinal
  
        negabs : ∣ - diff ∣ ≤ ∣ diff ∣
        negabs = ≤-reflexive (∣-p∣≡∣p∣ diff)
  
        negabs< : ∣ - diff ∣ < ε k
        negabs< = ≤-<-trans negabs absfinal
  
        negfinal : (- diff) < ε k
        negfinal = ≤-<-trans (r≤|r| (- diff)) negabs<
  
        final2 : seq-f x' n * seq-f y' n - seq-f x n * seq-f y n < ε k
        final2 = <-respˡ-≡ (neg-sub (seq-f x n * seq-f y n)
                                      (seq-f x' n * seq-f y' n)) negfinal
      in final1 , final2
