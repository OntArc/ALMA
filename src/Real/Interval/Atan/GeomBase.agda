------------------------------------------------------------------------
-- Geometric machinery for powers below one: gap, tail, remainder
--
-- 小于一的幂的几何机器：间隙、尾部、余项
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.GeomBase where

open import Data.Nat using (ℕ; zero; suc) renaming (_≤_ to _≤ℕ_)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; ∣_∣; positive; nonNegative)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; ≤-<-trans; <-≤-trans; <⇒≤; +-mono-≤; +-monoʳ-≤
  ; +-monoʳ-<; *-monoˡ-≤-nonNeg; *-monoˡ-<-pos; *-cancelʳ-<-nonNeg; *-assoc
  ; *-comm; *-identityˡ; *-identityʳ; *-zeroˡ; +-assoc; +-comm; +-identityʳ
  ; +-identityˡ; +-inverseʳ; +-inverseˡ; positive⁻¹; pos*pos⇒pos
  ; ∣p*q∣≡∣p∣*∣q∣; 0≤p⇒∣p∣≡p)
open import Data.Rational.Solver
open +-*-Solver using (solve; _:+_; _:*_; _:-_; _:=_; con)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1)
open import Real using (embed; ε; 0<ε; 0<embed; 0≤embed; embed-mono-≤)
open import Real.Archimedean using (ε-archimedean; ε-den)
open import Real.Interval.Atan.Core using
  (qpow; qpow-zero; qpow-suc; qpow-nonNeg; sign; sign-abs; altSum)
open import Real.Interval.Atan.SlopeGeom using (sign-mul-qpow; atanGeom)
open import Real.Interval.Kit using (embed-suc-eq; sub≤self; *-mono-≤-nonNeg)
open import Real.Interval.Node using (mul-nonNeg)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)

------------------------------------------------------------------------
-- Successor embedding
--
-- 后继嵌入

-- The successor embedding is the unit plus the predecessor embedding,
-- which lets the induction step rewrite its exponent without a case
-- split on parity.
--
-- 后继嵌入等于单位加上前驱嵌入，归纳步因此不必按奇偶分情形。
embed-suc-one : (n : ℕ) → embed (suc n) ≡ 1ℚ + embed n
embed-suc-one zero    = sym (+-identityʳ 1ℚ)
embed-suc-one (suc m) = trans (embed-suc-eq m) (+-comm (embed (suc m)) 1ℚ)

------------------------------------------------------------------------
-- One gap step
--
-- 间隙递推的一步

-- Replacing the base by its upper bound `1 - s` costs exactly the term
-- `- (1 + c) * s * s`, which is non-positive because `c` and `s` are.
--
-- 把底数换成其上界 `1 - s` 恰好多付 `- (1 + c) * s * s`，而 `c`、`s` 非负使该项非正。
gap-step : (s c : ℚ) → 0ℚ ≤ s → 0ℚ ≤ c
         → (1ℚ - s) * (1ℚ + (1ℚ + c) * s) ≤ 1ℚ + c * s
gap-step s c 0≤s 0≤c =
  ≤-trans (≤-reflexive algebra)
          (sub≤self (1ℚ + c * s) ((1ℚ + c) * (s * s)) sq-nn)
  where
  algebra : (1ℚ - s) * (1ℚ + (1ℚ + c) * s)
          ≡ (1ℚ + c * s) - (1ℚ + c) * (s * s)
  algebra = solve 2 (λ x y → ((con 1ℚ :- x) :* (con 1ℚ :+ (con 1ℚ :+ y) :* x))
                       := ((con 1ℚ :+ y :* x)
                             :- ((con 1ℚ :+ y) :* (x :* x)))) refl s c

  0≤1+c : 0ℚ ≤ 1ℚ + c
  0≤1+c = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ))) (+-mono-≤ 0≤1 0≤c)

  sq-nn : 0ℚ ≤ (1ℚ + c) * (s * s)
  sq-nn = mul-nonNeg 0≤1+c (mul-nonNeg 0≤s 0≤s)

------------------------------------------------------------------------
-- Gap accumulation
--
-- 间隙累积

-- Below one, the n-th power times the linear gap `1 + n * s` stays
-- within the unit, so the power itself is at most the reciprocal of
-- that gap.
--
-- 底数小于一时，第 n 次幂乘以线性间隙 `1 + n * s` 仍不超过一，
-- 故幂本身不超过该间隙的倒数。
qpow-gap : (r s : ℚ) → 0ℚ ≤ r → 0ℚ ≤ s → r + s ≤ 1ℚ → (n : ℕ)
         → qpow r n * (1ℚ + embed n * s) ≤ 1ℚ
qpow-gap r s 0≤r 0≤s r+s≤1 zero =
  begin≤
    qpow r zero * (1ℚ + embed zero * s)
  ≈⟨ cong (λ z → z * (1ℚ + embed zero * s)) (qpow-zero r) ⟩
    1ℚ * (1ℚ + embed zero * s)
  ≈⟨ cong (λ z → 1ℚ * (1ℚ + z)) (*-zeroˡ s) ⟩
    1ℚ * (1ℚ + 0ℚ)
  ≈⟨ *-identityˡ (1ℚ + 0ℚ) ⟩
    1ℚ + 0ℚ
  ≈⟨ +-identityʳ 1ℚ ⟩
    1ℚ
  ≤∎
qpow-gap r s 0≤r 0≤s r+s≤1 (suc n) =
  begin≤
    qpow r (suc n) * (1ℚ + embed (suc n) * s)
  ≈⟨ cong₂ (λ a b → a * (1ℚ + b * s)) (qpow-suc r n) (embed-suc-one n) ⟩
    (qpow r n * r) * (1ℚ + (1ℚ + embed n) * s)
  ≈⟨ *-assoc (qpow r n) r (1ℚ + (1ℚ + embed n) * s) ⟩
    qpow r n * (r * (1ℚ + (1ℚ + embed n) * s))
  ≤⟨ *-monoˡ-≤-nonNeg (qpow r n) {{nonNegative (qpow-nonNeg r 0≤r n)}} base-step ⟩
    qpow r n * (1ℚ + embed n * s)
  ≤⟨ qpow-gap r s 0≤r 0≤s r+s≤1 n ⟩
    1ℚ
  ≤∎
  where
  E : ℚ
  E = 1ℚ + (1ℚ + embed n) * s

  0≤1+en : 0ℚ ≤ 1ℚ + embed n
  0≤1+en = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
                   (+-mono-≤ 0≤1 (0≤embed n))

  0≤E : 0ℚ ≤ E
  0≤E = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
                (+-mono-≤ 0≤1 (mul-nonNeg 0≤1+en 0≤s))

  shift : (r + s) + (- s) ≡ r
  shift = begin
    (r + s) + (- s)  ≡⟨ +-assoc r s (- s) ⟩
    r + (s + (- s))  ≡⟨ cong (r +_) (+-inverseʳ s) ⟩
    r + 0ℚ           ≡⟨ +-identityʳ r ⟩
    r                ∎

  shifted : (r + s) + (- s) ≤ 1ℚ - s
  shifted = +-mono-≤ r+s≤1 (≤-refl { - s })

  r≤1-s : r ≤ 1ℚ - s
  r≤1-s = ≤-trans (≤-reflexive (sym shift)) shifted

  base-step : r * E ≤ 1ℚ + embed n * s
  base-step =
    ≤-trans (*-mono-≤-nonNeg {a = r} {a' = 1ℚ - s} {b = E} {b' = E}
               0≤r r≤1-s 0≤E (≤-refl {E}))
            (gap-step s (embed n) 0≤s (0≤embed n))

------------------------------------------------------------------------
-- The gap factor beats any precision
--
-- 间隙因子压过任意精度

-- Given the archimedean comparison `ε m < ε k * s`, every level at
-- least `suc m` keeps the scaled gap above one.
--
-- 由阿基米德比较 `ε m < ε k * s`，不小于 `suc m` 的每一层都把缩放间隙抬到一以上。
one<eps-gap : (s : ℚ) (0≤s : 0ℚ ≤ s) (k m n : ℕ) (εm<εks : ε m < ε k * s)
              (N≤n : suc m ≤ℕ n) → 1ℚ < ε k * (1ℚ + embed n * s)
one<eps-gap s 0≤s k m n εm<εks N≤n = <-≤-trans step1 step2
  where
  0≤εk : 0ℚ ≤ ε k
  0≤εk = <⇒≤ (0<ε k)

  h1 : 1ℚ < (ε k * s) * embed (suc m)
  h1 = ≤-<-trans (≤-reflexive (sym (ε-den m)))
                 (*-monoˡ-<-pos (embed (suc m)) {{positive (0<embed m)}}
                   εm<εks)

  s-mono : s * embed (suc m) ≤ s * embed n
  s-mono = *-monoˡ-≤-nonNeg s {{nonNegative 0≤s}} (embed-mono-≤ N≤n)

  h2 : (ε k * s) * embed (suc m) ≤ ε k * (embed n * s)
  h2 = begin≤
    (ε k * s) * embed (suc m)
      ≈⟨ *-assoc (ε k) s (embed (suc m)) ⟩
    ε k * (s * embed (suc m))
      ≤⟨ *-monoˡ-≤-nonNeg (ε k) {{nonNegative 0≤εk}} s-mono ⟩
    ε k * (s * embed n)
      ≈⟨ cong (ε k *_) (*-comm s (embed n)) ⟩
    ε k * (embed n * s)
      ≤∎

  step1 : 1ℚ < ε k * (embed n * s)
  step1 = <-≤-trans h1 h2

  en-gap : embed n * s ≤ 1ℚ + embed n * s
  en-gap = begin≤
    embed n * s
      ≈⟨ sym (+-identityʳ (embed n * s)) ⟩
    embed n * s + 0ℚ
      ≤⟨ +-monoʳ-≤ (embed n * s) 0≤1 ⟩
    embed n * s + 1ℚ
      ≈⟨ +-comm (embed n * s) 1ℚ ⟩
    1ℚ + embed n * s
      ≤∎

  step2 : ε k * (embed n * s) ≤ ε k * (1ℚ + embed n * s)
  step2 = *-monoˡ-≤-nonNeg (ε k) {{nonNegative 0≤εk}} en-gap

------------------------------------------------------------------------
-- The tail modulus
--
-- 尾部模数

-- With a base strictly below one, every power eventually falls under
-- the demanded precision, and the modulus is read off the archimedean
-- level of the scaled gap.
--
-- 底数严格小于一时，每一幂终将落在所要求的精度之下，模数由缩放间隙的阿基米德层给出。
qpow-sq-tail : (q : ℚ) (0≤q : 0ℚ ≤ q) (q<1 : q < 1ℚ) (k : ℕ)
             → Σ ℕ (λ N → ∀ n → N ≤ℕ n → qpow (q * q) n < ε k)
qpow-sq-tail q 0≤q q<1 k = suc m , tail
  where
  r : ℚ
  r = q * q

  s : ℚ
  s = 1ℚ - r

  0≤r : 0ℚ ≤ r
  0≤r = mul-nonNeg 0≤q 0≤q

  r≤q : r ≤ q
  r≤q = ≤-trans (*-mono-≤-nonNeg {a = q} {a' = q} {b = q} {b' = 1ℚ}
                    0≤q (≤-refl {q}) 0≤q (<⇒≤ q<1))
                 (≤-reflexive (*-identityʳ q))

  r<1 : r < 1ℚ
  r<1 = ≤-<-trans r≤q q<1

  step-a : (- r) + r < (- r) + 1ℚ
  step-a = +-monoʳ-< (- r) r<1

  step-b : 0ℚ < (- r) + 1ℚ
  step-b = ≤-<-trans (≤-reflexive (sym (+-inverseˡ r))) step-a

  0<s : 0ℚ < s
  0<s = <-≤-trans step-b (≤-reflexive (+-comm (- r) 1ℚ))

  0≤s : 0ℚ ≤ s
  0≤s = <⇒≤ 0<s

  rs≡1 : r + s ≡ 1ℚ
  rs≡1 = solve 1 (λ x → x :+ (con 1ℚ :- x) := con 1ℚ) refl r

  r+s≤1 : r + s ≤ 1ℚ
  r+s≤1 = ≤-reflexive rs≡1

  gap : (n : ℕ) → qpow r n * (1ℚ + embed n * s) ≤ 1ℚ
  gap = qpow-gap r s 0≤r 0≤s r+s≤1

  0<εks : 0ℚ < ε k * s
  0<εks = positive⁻¹ (ε k * s)
            {{pos*pos⇒pos (ε k) {{positive (0<ε k)}} s {{positive 0<s}}}}

  picked : Σ ℕ (λ j → ε j < ε k * s)
  picked = ε-archimedean (ε k * s) 0<εks

  m : ℕ
  m = proj₁ picked

  εm<εks : ε m < ε k * s
  εm<εks = proj₂ picked

  0≤1ens : (n : ℕ) → 0ℚ ≤ 1ℚ + embed n * s
  0≤1ens n = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
                     (+-mono-≤ 0≤1 (mul-nonNeg (0≤embed n) 0≤s))

  tail : ∀ n → suc m ≤ℕ n → qpow r n < ε k
  tail n N≤n =
    *-cancelʳ-<-nonNeg (1ℚ + embed n * s) {{nonNegative (0≤1ens n)}}
      (≤-<-trans (gap n) (one<eps-gap s 0≤s k m n εm<εks N≤n))

------------------------------------------------------------------------
-- The absolute value of the alternating power
--
-- 交替幂的绝对值

-- The sign is absorbed into the power, so the absolute value of the
-- alternating power is the plain power.
--
-- 符号已被幂吸收，故交替幂的绝对值就是朴素幂。
qpow-neg-abs : (r : ℚ) (0≤r : 0ℚ ≤ r) (n : ℕ) → ∣ qpow (- r) n ∣ ≡ qpow r n
qpow-neg-abs r 0≤r n = begin
  ∣ qpow (- r) n ∣
    ≡⟨ cong ∣_∣ (sym (sign-mul-qpow r n)) ⟩
  ∣ sign n * qpow r n ∣
    ≡⟨ ∣p*q∣≡∣p∣*∣q∣ (sign n) (qpow r n) ⟩
  ∣ sign n ∣ * ∣ qpow r n ∣
    ≡⟨ cong₂ _*_ (sign-abs n) (0≤p⇒∣p∣≡p (qpow-nonNeg r 0≤r n)) ⟩
  1ℚ * qpow r n
    ≡⟨ *-identityˡ (qpow r n) ⟩
  qpow r n
  ∎

------------------------------------------------------------------------
-- The remainder modulus
--
-- 余项模数

-- The cross-multiplied remainder of the slope series is exactly the
-- alternating power, so the geometric tail modulus transfers to the
-- series itself.
--
-- 斜率级数的交叉相乘余项恰为交替幂，故几何尾模数直接转给级数本身。
atanGeom-tail : (q : ℚ) (0≤q : 0ℚ ≤ q) (q<1 : q < 1ℚ) (k : ℕ)
              → Σ ℕ (λ N → ∀ n → N ≤ℕ n
                  → ∣ 1ℚ - (1ℚ + q * q) * altSum (λ j → qpow (q * q) j) n ∣ < ε k)
atanGeom-tail q 0≤q q<1 k = N , tail
  where
  0≤r : 0ℚ ≤ q * q
  0≤r = mul-nonNeg 0≤q 0≤q

  picked : Σ ℕ (λ N → ∀ n → N ≤ℕ n → qpow (q * q) n < ε k)
  picked = qpow-sq-tail q 0≤q q<1 k

  N : ℕ
  N = proj₁ picked

  eq : (n : ℕ)
     → 1ℚ - (1ℚ + q * q) * altSum (λ j → qpow (q * q) j) n ≡ qpow (- (q * q)) n
  eq n = begin
    1ℚ - (1ℚ + q * q) * altSum (λ j → qpow (q * q) j) n
      ≡⟨ cong (λ z → 1ℚ - z) (atanGeom q n) ⟩
    1ℚ - (1ℚ + - (qpow (- (q * q)) n))
      ≡⟨ solve 1 (λ a → (con 1ℚ :- (con 1ℚ :- a)) := a) refl
           (qpow (- (q * q)) n) ⟩
    qpow (- (q * q)) n
      ∎

  tail : ∀ n → N ≤ℕ n
       → ∣ 1ℚ - (1ℚ + q * q) * altSum (λ j → qpow (q * q) j) n ∣ < ε k
  tail n N≤n =
    ≤-<-trans (≤-reflexive (trans (cong ∣_∣ (eq n)) (qpow-neg-abs (q * q) 0≤r n)))
              (proj₂ picked n N≤n)
