------------------------------------------------------------------------
-- Centre gap of an interval product
--
-- 区间乘积的中心间隙
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Mul.Limit where

open import Data.Nat using (ℕ; suc; _⊔_; s≤s; z≤n)
  renaming (_≤_ to _≤ℕ_; _*_ to _ℕ*_)
import Data.Nat.Properties as ℕP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _<_; _≤_; ∣_∣; Positive; NonZero)
open import Data.Rational.Base using (1/_; _÷_; nonNegative; positive)
  renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; <⇒≤; <-trans; <-≤-trans; ≤-<-trans; +-mono-≤
  ; +-mono-<; +-assoc; +-comm; +-identityˡ; +-identityʳ; +-inverseʳ; +-inverseˡ
  ; *-comm; *-assoc; *-zeroʳ; *-identityʳ; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg
  ; *-monoˡ-<-pos; *-monoʳ-<-pos; ∣p+q∣≤∣p∣+∣q∣; ∣p*q∣≡∣p∣*∣q∣; 0≤∣p∣
  ; pos⇒nonZero)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; cong; cong₂; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive; telescope; 0≤1)
open import Real using (ε; 0<ε; ε-half; half; embed; embed-mono-<; 0<embed)
open import Real.IntervalEquiv using
  (2m; l; u; centre; width; centre-l; centre-u; l-mono; u-mono; recipPow2)
open import Real.Interval using (RealI)
open import Real.Interval.Kit using
  (recipPow2-bound; pick; strict-recip; 0≤half; *-mono-≤-nonNeg; pos-lt-double)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Core using (term1; centre-mag)
open import Real.Interval.Mul.Near using (abs-both)
open import Real.Interval.Mul.Cong using (cross-lemma)
open import Real.Interval.Node using (0≤width-n)
open import Real.Interval.OrderLe using (sub-mono)
open import Real.Interval.OrderLaws using
  (width-below; width-dec; u≤c+w; centre-width≤l)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)

------------------------------------------------------------------------
-- Subtraction arithmetic
--
-- 减法的算术

-- Subtracting the subtrahend from a difference leaves the negation.
--
-- 差再减去减数，留下其反向数。
sub-self-neg : (c w : ℚ) → (c - w) - c ≡ neg w
sub-self-neg c w =
  begin
    (c - w) - c
  ≡⟨⟩
    (c + neg w) + neg c
  ≡⟨ +-assoc c (neg w) (neg c) ⟩
    c + (neg w + neg c)
  ≡⟨ cong (c +_) (+-comm (neg w) (neg c)) ⟩
    c + (neg c + neg w)
  ≡⟨ sym (+-assoc c (neg c) (neg w)) ⟩
    (c + neg c) + neg w
  ≡⟨ cong (_+ neg w) (+-inverseʳ c) ⟩
    0ℚ + neg w
  ≡⟨ +-identityˡ (neg w) ⟩
    neg w
  ∎

-- A sum minus its first summand recovers the second.
--
-- 和减去其第一加数，复原第二加数。
add-sub-self : (c w : ℚ) → (c + w) - c ≡ w
add-sub-self c w =
  begin
    (c + w) - c
  ≡⟨⟩
    (c + w) + neg c
  ≡⟨ +-assoc c w (neg c) ⟩
    c + (w + neg c)
  ≡⟨ cong (c +_) (+-comm w (neg c)) ⟩
    c + (neg c + w)
  ≡⟨ sym (+-assoc c (neg c) w) ⟩
    (c + neg c) + w
  ≡⟨ cong (_+ w) (+-inverseʳ c) ⟩
    0ℚ + w
  ≡⟨ +-identityˡ w ⟩
    w
  ∎

------------------------------------------------------------------------
-- Adjacent centres differ by at most the width
--
-- 相邻两层的中心之差不超过宽度

-- A centre at a deeper level stays within one width of the shallower
-- centre.
--
-- 较深一层的中心与较浅一层的中心之差不超一层宽度。
centre-diff≤width : (r : RealI) (n : ℕ) →
  ∣ centre r (2 ℕ* n) - centre r n ∣ ≤ width r n
centre-diff≤width r n =
  abs-both (centre r 2n - centre r n) (width r n) low high
  where
  2n : ℕ
  2n = 2 ℕ* n

  n≤2n : n ≤ℕ 2n
  n≤2n = subst (λ z → n ≤ℕ z) (sym (2m n)) (ℕP.m≤m+n n n)

  cnw≤c2 : centre r n - width r n ≤ centre r 2n
  cnw≤c2 =
    begin≤
      centre r n - width r n
        ≤⟨ centre-width≤l r n ⟩
      l r n
        ≤⟨ l-mono r {n = n} {m = 2n} n≤2n ⟩
      l r 2n
        ≤⟨ centre-l r 2n ⟩
      centre r 2n
    ≤∎

  low : neg (width r n) ≤ centre r 2n - centre r n
  low =
    ≤-trans (≤-reflexive (sym (sub-self-neg (centre r n) (width r n))))
      (sub-mono {a = centre r n - width r n} {a' = centre r 2n}
                {b = centre r n} {b' = centre r n}
                cnw≤c2 (≤-refl {centre r n}))

  c2≤un : centre r 2n ≤ u r n
  c2≤un = ≤-trans (centre-u r 2n) (u-mono r {n = n} {m = 2n} n≤2n)

  high : centre r 2n - centre r n ≤ width r n
  high =
    ≤-trans
      (sub-mono {a = centre r 2n} {a' = centre r n + width r n}
                {b = centre r n} {b' = centre r n}
                (≤-trans c2≤un (u≤c+w r n)) (≤-refl {centre r n}))
      (≤-reflexive (add-sub-self (centre r n) (width r n)))

------------------------------------------------------------------------
-- Products of shifted centres
--
-- 移位中心的乘积

-- The product of shifted centres differs from the product of centres by
-- two cross terms, each controlled by a width and a centre bound.
--
-- 移位中心的乘积与中心之积的差，由两段交叉项界住，
-- 每段受一个宽度与一个中心界控制。
prod-shift : (x y : RealI) (n : ℕ) (Mx My : ℚ) →
  (∀ m → ∣ centre x m ∣ ≤ Mx) → (∀ m → ∣ centre y m ∣ ≤ My) →
  ∣ centre x (2 ℕ* n) * centre y (2 ℕ* n) - centre x n * centre y n ∣
    ≤ Mx * width y n + My * width x n
prod-shift x y n Mx My hx hy =
  ≤-trans (cross-lemma cx2 cy2 cx cy)
          (+-mono-≤
            (*-mono-≤-nonNeg (0≤∣p∣ cx2) (hx 2n) (0≤∣p∣ (cy2 - cy))
                             (centre-diff≤width y n))
            (*-mono-≤-nonNeg (0≤∣p∣ cy) (hy n) (0≤∣p∣ (cx2 - cx))
                             (centre-diff≤width x n)))
  where
  2n : ℕ
  2n = 2 ℕ* n

  cx2 cy2 cx cy : ℚ
  cx2 = centre x 2n
  cy2 = centre y 2n
  cx = centre x n
  cy = centre y n

------------------------------------------------------------------------
-- Three small pieces below one tolerance
--
-- 三份小量低于同一容差

-- Three pieces each below `ε L`, with `L = 4k+3`, sum below `ε k`.
--
-- 三份各低于 ε L（L = 4k+3）的小量，其和低于 ε k。
-- Two pieces each below a double half-level sum below the level.
--
-- 两份各低于双半层容差的小量，其和低于该层容差。
eps-add-below : (a b : ℚ) (k : ℕ) →
  a < ε (suc (2 ℕ* k)) → b < ε (suc (2 ℕ* k)) → a + b < ε k
eps-add-below a b k l1 l2 = subst (λ z → a + b < z) (ε-half k) (+-mono-< l1 l2)

-- The double half-level sits strictly below the half-level.
--
-- 双半层容差严格低于半层容差。
eps-chunk< : (k : ℕ) →
  ε (suc (2 ℕ* suc (2 ℕ* k))) < ε (suc (2 ℕ* k))
eps-chunk< k =
  subst (λ z → ε (suc (2 ℕ* suc (2 ℕ* k))) < z) (ε-half (suc (2 ℕ* k)))
    (pos-lt-double _ (0<ε (suc (2 ℕ* suc (2 ℕ* k)))))

-- Three pieces each below `ε L`, with `L = 2*(2k+1)+1`, sum below `ε k`.
--
-- 三份各低于 ε L（L = 2*(2k+1)+1）的小量，其和低于 ε k。
sum3-below : (x1 x2 x3 : ℚ) (k : ℕ) →
  x1 < ε (suc (2 ℕ* suc (2 ℕ* k))) →
  x2 < ε (suc (2 ℕ* suc (2 ℕ* k))) →
  x3 < ε (suc (2 ℕ* suc (2 ℕ* k))) →
  x1 + (x2 + x3) < ε k
sum3-below x1 x2 x3 k l1 l2 l3 = hfin
  where
  l1' : x1 < ε (suc (2 ℕ* k))
  l1' = <-trans l1 (eps-chunk< k)

  h2 : x2 + x3 < ε (suc (2 ℕ* k))
  h2 = eps-add-below x2 x3 (suc (2 ℕ* k)) l2 l3

  hfin : x1 + (x2 + x3) < ε k
  hfin = eps-add-below x1 (x2 + x3) k l1' h2

------------------------------------------------------------------------
-- A sixth of a tolerance stays below the tolerance
--
-- 容差的六分之一低于该容差

-- Dividing by six strictly decreases a positive rational.
--
-- 除以六严格减小正有理数。
div6-below : (a : ℚ) → 0ℚ < a → a ÷ embed 6 < a
div6-below a 0<a =
  subst (λ z → a * inv6 < z) (*-identityʳ a)
    (*-monoʳ-<-pos a {{positive 0<a}} inv6<1)
  where
  nz6 : NonZero (embed 6)
  nz6 = pos⇒nonZero (embed 6) {{positive (0<embed 5)}}

  inv6 : ℚ
  inv6 = 1/_ (embed 6) {{nz6}}

  inv6<1 : inv6 < 1ℚ
  inv6<1 = strict-recip (embed 1) (embed 6) (0<embed 0)
             (embed-mono-< (s≤s (s≤s z≤n)))

------------------------------------------------------------------------
-- Centre gap of the product
--
-- 乘积的中心间隙

-- A product of interval reals differs from the product of its centres by
-- an arbitrarily small centre gap.
--
-- 区间实数之积与其中心之积的差，可以任意小。
centre-product-gap : (x y : RealI) (k : ℕ) →
  Σ ℕ (λ N → ∀ n → N ≤ℕ n →
    ∣ centre (x *ℝ y) n - centre x n * centre y n ∣ < ε k)
centre-product-gap x y k = N , step
  where
  mul-nonNeg : (a b : ℚ) → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul-nonNeg a b 0≤a 0≤b =
    ≤-trans (≤-reflexive (sym (*-zeroʳ a)))
            (*-monoˡ-≤-nonNeg a {{nonNegative 0≤a}} 0≤b)

  Mx : ℚ
  Mx = proj₁ (centre-mag x)
  Mx-nn : 0ℚ ≤ Mx
  Mx-nn = proj₁ (proj₂ (centre-mag x))
  hx-mag : ∀ m → ∣ centre x m ∣ ≤ Mx
  hx-mag = proj₂ (proj₂ (centre-mag x))

  My : ℚ
  My = proj₁ (centre-mag y)
  My-nn : 0ℚ ≤ My
  My-nn = proj₁ (proj₂ (centre-mag y))
  hy-mag : ∀ m → ∣ centre y m ∣ ≤ My
  hy-mag = proj₂ (proj₂ (centre-mag y))

  C : ℚ
  C = width x 0 * width y 0 * half

  0≤wxy : 0ℚ ≤ width x 0 * width y 0
  0≤wxy = mul-nonNeg (width x 0) (width y 0) (0≤width-n x 0) (0≤width-n y 0)

  0≤C : 0ℚ ≤ C
  0≤C = mul-nonNeg (width x 0 * width y 0) half 0≤wxy 0≤half

  L : ℕ
  L = suc (2 ℕ* suc (2 ℕ* k))

  w1 : Σ ℕ (λ N → ∀ n → N ≤ℕ n → C * recipPow2 n < ε L)
  w1 = recipPow2-bound C 0≤C L
  N1 : ℕ
  N1 = proj₁ w1
  h1-b : ∀ n → N1 ≤ℕ n → C * recipPow2 n < ε L
  h1-b = proj₂ w1

  mm1 : ℕ
  mm1 = proj₁ (pick Mx Mx-nn L)
  hm1 : ε mm1 * (Mx + 1ℚ) ≤ (ε L) ÷ embed 6
  hm1 = proj₂ (pick Mx Mx-nn L)

  mm2 : ℕ
  mm2 = proj₁ (pick My My-nn L)
  hm2 : ε mm2 * (My + 1ℚ) ≤ (ε L) ÷ embed 6
  hm2 = proj₂ (pick My My-nn L)

  wyb : Σ ℕ (λ m → width y m < ε mm1)
  wyb = width-below y (ε mm1) (0<ε mm1)
  Nwy : ℕ
  Nwy = proj₁ wyb
  hwy : width y Nwy < ε mm1
  hwy = proj₂ wyb

  wxb : Σ ℕ (λ m → width x m < ε mm2)
  wxb = width-below x (ε mm2) (0<ε mm2)
  Nwx : ℕ
  Nwx = proj₁ wxb
  hwx : width x Nwx < ε mm2
  hwx = proj₂ wxb

  N : ℕ
  N = (N1 ⊔ Nwy) ⊔ Nwx

  N1≤N : N1 ≤ℕ N
  N1≤N = ℕP.≤-trans (ℕP.m≤m⊔n N1 Nwy) (ℕP.m≤m⊔n (N1 ⊔ Nwy) Nwx)

  Nwy≤N : Nwy ≤ℕ N
  Nwy≤N = ℕP.≤-trans (ℕP.m≤n⊔m N1 Nwy) (ℕP.m≤m⊔n (N1 ⊔ Nwy) Nwx)

  Nwx≤N : Nwx ≤ℕ N
  Nwx≤N = ℕP.m≤n⊔m (N1 ⊔ Nwy) Nwx

  Mx≤Mxp : Mx ≤ Mx + 1ℚ
  Mx≤Mxp = ≤-trans (≤-reflexive (sym (+-identityʳ Mx)))
                    (+-mono-≤ (≤-refl {Mx}) 0≤1)

  My≤Myp : My ≤ My + 1ℚ
  My≤Myp = ≤-trans (≤-reflexive (sym (+-identityʳ My)))
                    (+-mono-≤ (≤-refl {My}) 0≤1)

  step : ∀ n → N ≤ℕ n →
    ∣ centre (x *ℝ y) n - centre x n * centre y n ∣ < ε k
  step n N≤n =
    ≤-<-trans total
      (sum3-below ∣ d1 ∣ (Mx * wy) (My * wx) k c1 c2 c3)
    where
    nn : ℕ
    nn = 2 ℕ* n

    cxy Q1 Q d1 : ℚ
    cxy = centre (x *ℝ y) n
    Q1 = centre x nn * centre y nn
    Q = centre x n * centre y n
    d1 = cxy - Q1

    wy wx : ℚ
    wy = width y n
    wx = width x n

    N1≤n : N1 ≤ℕ n
    N1≤n = ℕP.≤-trans N1≤N N≤n

    Nwy≤n : Nwy ≤ℕ n
    Nwy≤n = ℕP.≤-trans Nwy≤N N≤n

    Nwx≤n : Nwx ≤ℕ n
    Nwx≤n = ℕP.≤-trans Nwx≤N N≤n

    wy≤t : wy ≤ ε mm1
    wy≤t = ≤-trans (width-dec y {n = Nwy} {m = n} Nwy≤n) (<⇒≤ hwy)

    wx≤t : wx ≤ ε mm2
    wx≤t = ≤-trans (width-dec x {n = Nwx} {m = n} Nwx≤n) (<⇒≤ hwx)

    c1 : ∣ d1 ∣ < ε L
    c1 = ≤-<-trans (term1 x y n) (h1-b n N1≤n)

    c2 : Mx * wy < ε L
    c2 =
      ≤-<-trans
        (begin≤
          Mx * wy
            ≤⟨ *-monoˡ-≤-nonNeg Mx {{nonNegative Mx-nn}} wy≤t ⟩
          Mx * ε mm1
            ≤⟨ *-monoʳ-≤-nonNeg (ε mm1) {{nonNegative (<⇒≤ (0<ε mm1))}} Mx≤Mxp ⟩
          (Mx + 1ℚ) * ε mm1
            ≤⟨ ≤-reflexive (*-comm (Mx + 1ℚ) (ε mm1)) ⟩
          ε mm1 * (Mx + 1ℚ)
            ≤⟨ hm1 ⟩
          (ε L) ÷ embed 6
        ≤∎)
        (div6-below (ε L) (0<ε L))

    c3 : My * wx < ε L
    c3 =
      ≤-<-trans
        (begin≤
          My * wx
            ≤⟨ *-monoˡ-≤-nonNeg My {{nonNegative My-nn}} wx≤t ⟩
          My * ε mm2
            ≤⟨ *-monoʳ-≤-nonNeg (ε mm2) {{nonNegative (<⇒≤ (0<ε mm2))}} My≤Myp ⟩
          (My + 1ℚ) * ε mm2
            ≤⟨ ≤-reflexive (*-comm (My + 1ℚ) (ε mm2)) ⟩
          ε mm2 * (My + 1ℚ)
            ≤⟨ hm2 ⟩
          (ε L) ÷ embed 6
        ≤∎)
        (div6-below (ε L) (0<ε L))

    D≡ : cxy - Q ≡ d1 + (Q1 - Q)
    D≡ = sym (telescope cxy Q1 Q)

    absQ1Q : ∣ Q1 - Q ∣ ≤ Mx * wy + My * wx
    absQ1Q = prod-shift x y n Mx My hx-mag hy-mag

    total : ∣ cxy - Q ∣ ≤ ∣ d1 ∣ + (Mx * wy + My * wx)
    total =
      subst (λ z → ∣ z ∣ ≤ ∣ d1 ∣ + (Mx * wy + My * wx)) (sym D≡)
        (≤-trans (∣p+q∣≤∣p∣+∣q∣ d1 (Q1 - Q))
                 (+-mono-≤ (≤-refl {∣ d1 ∣}) absQ1Q))
