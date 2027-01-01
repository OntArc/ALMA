------------------------------------------------------------------------
-- Explicit moduli of the shifted product gap
--
-- 移位乘积间隙的显式模数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaGapMod where

open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s; _+_; _∸_; _≤_; _⊔_)
  renaming (_*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ∣_∣; _*_; _-_; -_; _<_; _÷_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using
  (≤-trans; ≤-refl; ≤-reflexive; ≤-total; 0≤∣p∣; +-mono-≤; *-assoc; *-zeroˡ
  ; *-zeroʳ; ≤-<-trans; <⇒≤; 0≤p⇒∣p∣≡p; ∣p-q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣
  ; ∣p+q∣≤∣p∣+∣q∣; <-respˡ-≡; *-comm; ∣p*q∣≡∣p∣*∣q∣; +-assoc
  ; +-identityʳ; *-identityˡ; *-identityʳ; +-identityˡ; +-inverseˡ; +-inverseʳ
  ; *-distribˡ-+; neg-distrib-+; neg-distribʳ-*)
  renaming (+-comm to +-commℚ)
open import Data.Sum using (inj₁; inj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1; telescope)
open import Real using (embed; 2ℚ; half; 0<embed; ε; 0<ε; module CauchySeq)
open import Real.Archimedean using (ε-archimedean)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.Bounded using (m≤m+nℚ)
open import Real.Interval.Exp.Core using (term)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; 0≤half; 0≤recipPow2; pick; recipPow2-bound)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Core using (term1)
open import Real.Interval.Mul.Limit using
  (div6-below; eps-add-below; prod-shift; sum3-below)
open import Real.Interval.Node using (0≤width-n)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≈⟨_⟩_; _≤⟨_⟩_; _≤⟨_⟩<[_]; _≤⟨_⟩≤⟨_⟩<[_]; _≤∎)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Trig.CosAdd using (cos-up-below)
open import Real.Interval.Trig.CosWideAddWide using (addGap; addGap-eq; right≤1)
open import Real.Interval.Trig.DiaConst
open import Real.Interval.Trig.DiaTail
open import Real.Interval.Trig.Limit using (ε-level)
open import Real.Interval.Trig.Order using (cosqW)
open import Real.Interval.Trig.SinUpWide using (sin-up-below-wide; sin-up-wide-le; two-cos-lt-eps)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.Interval.Trig.SumSquare using (up-term)
open import Real.Interval.Trig.Term using (cosAbs; cosIdx; sinAbs)
open import Real.IntervalEquiv using (centre; recipPow2; width; width-n)

------------------------------------------------------------------------
-- An explicit modulus for the shifted product gap
--
-- 移位乘积间隙的显式模数

-- On the half-wide window the shifted product gap is exactly the difference
-- of two upper triangles, so one explicit index, read off the halved level
-- for the cosine triangle and off the doubled level for the doubled cosine
-- of the sum, carries it below any level.
--
-- 在半宽窗口上，移位乘积间隙恰为两条上三角之差，故一个显式下标即可把它压到任
-- 一层级之下：余弦上三角读在半层，和余弦两倍读在双层。
addGap-mod : ℕ → ℕ
addGap-mod k =
  proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) J)
    ⊔ proj₁ (recipPow2-bound 2ℚ 0≤2ℚ (suc (2 *ℕ J)))
  where
  J : ℕ
  J = suc (2 *ℕ k)

-- Past the explicit index the shifted product gap is below the level.
--
-- 过了显式下标，移位乘积间隙落在层级之下。
addGap-below :
  (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ)
  (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ)
  (0≤qr : 0ℚ ≤ℚ q +ℚ r) (qr≤2 : q +ℚ r ≤ℚ 2ℚ) (k m : ℕ)
  → addGap-mod k ≤ m
  → ∣ addGap q r (suc m) ∣ < ε k
addGap-below q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 k m N≤m =
  begin< (∣ addGap q r (suc m) ∣)
    ≤⟨ ≤-reflexive (cong ∣_∣ (addGap-eq q r (suc m))) ⟩≤⟨
      ∣p-q∣≤∣p∣+∣q∣ (up-term (cosAbs q) (cosAbs r) (suc (suc m)))
        (up-term (sinAbs q) (sinAbs r) (suc m)) ⟩<[
    eps-add-below
      ∣ up-term (cosAbs q) (cosAbs r) (suc (suc m)) ∣
      ∣ up-term (sinAbs q) (sinAbs r) (suc m) ∣ k
      (cos-up-below q r 0≤q 0≤r r≤1 0≤qr qr≤2 J (suc (suc m))
        (NP.≤-trans N₁≤ (NP.≤-trans N≤m m≤ssm)))
      (≤-<-trans (sin-up-wide-le q r 0≤q q≤2 0≤r r≤1 m)
        (two-cos-lt-eps q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 J m
          (NP.≤-trans N₂≤ N≤m))) ]
  where
  J : ℕ
  J = suc (2 *ℕ k)

  N₁ N₂ : ℕ
  N₁ = proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) J)
  N₂ = proj₁ (recipPow2-bound 2ℚ 0≤2ℚ (suc (2 *ℕ J)))

  N₁≤ : N₁ ≤ addGap-mod k
  N₁≤ = NP.m≤m⊔n N₁ N₂

  N₂≤ : N₂ ≤ addGap-mod k
  N₂≤ = NP.m≤n⊔m N₁ N₂

  m≤ssm : m ≤ suc (suc m)
  m≤ssm = NP.≤-trans (NP.n≤1+n m) (NP.n≤1+n (suc m))

-- The shifted product gap is symmetric in its two arguments.
--
-- 移位乘积间隙对两个自变量对称。
addGap-comm : (q r : ℚ) (n : ℕ) → addGap q r n ≡ addGap r q n
addGap-comm q r n =
  trans
    (cong (λ z → (altSum (cosAbs q) (suc (suc n)) * altSum (cosAbs r) (suc (suc n)) - z)
            - altSum (sinAbs q) (suc n) * altSum (sinAbs r) (suc n))
      (altSum-cong (cosAbs (q +ℚ r)) (cosAbs (r +ℚ q))
        (λ k → cong (λ z → term z (cosIdx k)) (+-commℚ q r)) (suc (suc n))))
    (cong₂ (λ a b → (a - altSum (cosAbs (r +ℚ q)) (suc (suc n))) - b)
      (*-comm (altSum (cosAbs q) (suc (suc n))) (altSum (cosAbs r) (suc (suc n))))
      (*-comm (altSum (sinAbs q) (suc n)) (altSum (sinAbs r) (suc n))))

-- On the whole width-two window the shifted product gap is below the level
-- past the same explicit index: whichever of the two arguments is at most
-- one, the gap is read as the other one first, and the half-wide bound
-- applies; the two halves meet at the split of the total order.
--
-- 在整个宽度二窗口上，移位乘积间隙过了同一个显式下标即落在层级之下：两个自变
-- 量中总有一个不超过一，把间隙按另一个在前来读，半宽界即适用；两半在总序的分
-- 叉处相接。
addGap-below-wide :
  (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ)
  (0≤r : 0ℚ ≤ℚ r) (r≤2 : r ≤ℚ 2ℚ)
  (0≤qr : 0ℚ ≤ℚ q +ℚ r) (qr≤2 : q +ℚ r ≤ℚ 2ℚ) (k m : ℕ)
  → addGap-mod k ≤ m
  → ∣ addGap q r (suc m) ∣ < ε k
addGap-below-wide q r 0≤q q≤2 0≤r r≤2 0≤qr qr≤2 k m N≤m =
  case ≤-total q 1ℚ of λ
    { (inj₁ q≤1) →
        <-respˡ-≡ (sym (cong ∣_∣ (addGap-comm q r (suc m))))
          (addGap-below r q 0≤r r≤2 0≤q q≤1 0≤rq rq≤2 k m N≤m)
    ; (inj₂ 1≤q) →
        addGap-below q r 0≤q q≤2 0≤r (right≤1 q r 1≤q qr≤2) 0≤qr qr≤2 k m N≤m
    }
  where
  0≤rq : 0ℚ ≤ℚ r +ℚ q
  0≤rq = ≤-trans 0≤qr (≤-reflexive (+-commℚ q r))

  rq≤2 : r +ℚ q ≤ℚ 2ℚ
  rq≤2 = ≤-trans (≤-reflexive (sym (+-commℚ q r))) qr≤2

-- An explicit width modulus: a bound on the level-zero width alone fixes a
-- level past which every dyadic width is under any given tolerance.
--
-- 显式的宽度模数：只由零层宽度的一个界，就给出一个层，使此后各层的二进宽度都
-- 低于任意给定的容差。
width-below-mag :
  (x : RealI) (W : ℚ) (W-nn : 0ℚ ≤ℚ W) (x0≤W : width x 0 ≤ℚ W)
  (b : ℚ) (0<b : 0ℚ < b)
  → Σ ℕ (λ N → ∀ n → N ≤ n → width x n < b)
width-below-mag x W W-nn x0≤W b 0<b = N , step
  where
  eW = ε-archimedean b 0<b

  k : ℕ
  k = proj₁ eW

  εk<b : ε k < b
  εk<b = proj₂ eW

  w = recipPow2-bound W W-nn k

  N : ℕ
  N = proj₁ w

  w' : ∀ n → N ≤ n → W * recipPow2 n < ε k
  w' = proj₂ w

  bound-n : ∀ n → width x n ≤ℚ W * recipPow2 n
  bound-n n =
    begin≤ width x n
      ≤⟨ width-n x n ⟩
      width x 0 * recipPow2 n
      ≤⟨ *-mono-≤-nonNeg {a = width x 0} {a' = W} {b = recipPow2 n}
           {b' = recipPow2 n}
           (0≤width-n x 0) x0≤W (0≤recipPow2 n) ≤-refl ⟩
      W * recipPow2 n
    ≤∎

  step : ∀ n → N ≤ n → width x n < b
  step n N≤n =
    _≤⟨_⟩≤⟨_⟩<[_] (width x n)
      (bound-n n)
      (<⇒≤ (w' n N≤n))
      εk<b

-- The product gap with an explicit modulus: bounds on the two level-zero
-- widths and on the two centre magnitudes alone fix a level past which the
-- gap is below any given tolerance, so the modulus never mentions the two
-- carriers themselves.
--
-- 显式模数的乘积间隙：只由两个零层宽度的界与两个中心幅值的界，就给出一个层，
-- 此后间隙低于任意给定的容差，故模数里不出现两个载体本身。
centre-product-gap-const :
  (x y : RealI) (Wx Wy Mx My : ℚ)
  → 0ℚ ≤ℚ Wx → 0ℚ ≤ℚ Wy → 0ℚ ≤ℚ Mx → 0ℚ ≤ℚ My
  → width x 0 ≤ℚ Wx → width y 0 ≤ℚ Wy
  → (∀ m → ∣ centre x m ∣ ≤ℚ Mx) → (∀ m → ∣ centre y m ∣ ≤ℚ My)
  → (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (x *ℝ y) n - centre x n * centre y n ∣ < ε k)
centre-product-gap-const x y Wx Wy Mx My Wx-nn Wy-nn Mx-nn My-nn
  x0≤Wx y0≤Wy hx-mag hy-mag k = N , step
  where
  mul-nonNeg : (a b : ℚ) → 0ℚ ≤ℚ a → 0ℚ ≤ℚ b → 0ℚ ≤ℚ a * b
  mul-nonNeg a b 0≤a 0≤b =
    ≤-trans (≤-reflexive (sym (*-zeroʳ a)))
      (*-mono-≤-nonNeg {a = a} {a' = a} {b = 0ℚ} {b' = b}
        0≤a (≤-refl {a}) (≤-refl {0ℚ}) 0≤b)

  Cw : ℚ
  Cw = Wx * Wy * half

  0≤ww : 0ℚ ≤ℚ width x 0 * width y 0
  0≤ww = mul-nonNeg (width x 0) (width y 0) (0≤width-n x 0) (0≤width-n y 0)

  0≤Cw : 0ℚ ≤ℚ Cw
  0≤Cw = mul-nonNeg (Wx * Wy) half (mul-nonNeg Wx Wy Wx-nn Wy-nn) 0≤half

  L : ℕ
  L = ε-level k

  w1 = recipPow2-bound Cw 0≤Cw L

  N1 : ℕ
  N1 = proj₁ w1

  h1-b : ∀ n → N1 ≤ n → Cw * recipPow2 n < ε L
  h1-b = proj₂ w1

  p1 = pick Mx Mx-nn L

  mm1 : ℕ
  mm1 = proj₁ p1

  hm1 : ε mm1 * (Mx +ℚ 1ℚ) ≤ℚ (ε L) ÷ embed 6
  hm1 = proj₂ p1

  p2 = pick My My-nn L

  mm2 : ℕ
  mm2 = proj₁ p2

  hm2 : ε mm2 * (My +ℚ 1ℚ) ≤ℚ (ε L) ÷ embed 6
  hm2 = proj₂ p2

  wyb = width-below-mag y Wy Wy-nn y0≤Wy (ε mm1) (0<ε mm1)

  Nwy : ℕ
  Nwy = proj₁ wyb

  hwy : ∀ n → Nwy ≤ n → width y n < ε mm1
  hwy = proj₂ wyb

  wxb = width-below-mag x Wx Wx-nn x0≤Wx (ε mm2) (0<ε mm2)

  Nwx : ℕ
  Nwx = proj₁ wxb

  hwx : ∀ n → Nwx ≤ n → width x n < ε mm2
  hwx = proj₂ wxb

  N : ℕ
  N = (N1 ⊔ Nwy) ⊔ Nwx

  N1≤N : N1 ≤ N
  N1≤N = NP.≤-trans (NP.m≤m⊔n N1 Nwy) (NP.m≤m⊔n (N1 ⊔ Nwy) Nwx)

  Nwy≤N : Nwy ≤ N
  Nwy≤N = NP.≤-trans (NP.m≤n⊔m N1 Nwy) (NP.m≤m⊔n (N1 ⊔ Nwy) Nwx)

  Nwx≤N : Nwx ≤ N
  Nwx≤N = NP.m≤n⊔m (N1 ⊔ Nwy) Nwx

  Mx≤Mxp : Mx ≤ℚ Mx +ℚ 1ℚ
  Mx≤Mxp = ≤-trans (≤-reflexive (sym (+-identityʳ Mx)))
    (+-mono-≤ (≤-refl {Mx}) 0≤1)

  My≤Myp : My ≤ℚ My +ℚ 1ℚ
  My≤Myp = ≤-trans (≤-reflexive (sym (+-identityʳ My)))
    (+-mono-≤ (≤-refl {My}) 0≤1)

  ww-mono : width x 0 * width y 0 ≤ℚ Wx * Wy
  ww-mono = *-mono-≤-nonNeg {a = width x 0} {a' = Wx} {b = width y 0}
    {b' = Wy} (0≤width-n x 0) x0≤Wx (0≤width-n y 0) y0≤Wy

  half-mono : width x 0 * width y 0 * half ≤ℚ Cw
  half-mono = *-mono-≤-nonNeg {a = width x 0 * width y 0} {a' = Wx * Wy}
    {b = half} {b' = half} 0≤ww ww-mono 0≤half ≤-refl

  term1-mono : ∀ n
    → (width x 0 * width y 0 * half) * recipPow2 n ≤ℚ Cw * recipPow2 n
  term1-mono n = *-mono-≤-nonNeg
    {a = width x 0 * width y 0 * half} {a' = Cw}
    {b = recipPow2 n} {b' = recipPow2 n}
    (mul-nonNeg (width x 0 * width y 0) half 0≤ww 0≤half)
    half-mono (0≤recipPow2 n) ≤-refl

  step : ∀ n → N ≤ n
    → ∣ centre (x *ℝ y) n - centre x n * centre y n ∣ < ε k
  step n N≤n =
    ≤-<-trans total (sum3-below ∣ d1 ∣ (Mx * wy) (My * wx) k c1 c2 c3)
    where
    nn : ℕ
    nn = 2 *ℕ n

    cxy Q1 Q d1 : ℚ
    cxy = centre (x *ℝ y) n
    Q1 = centre x nn * centre y nn
    Q = centre x n * centre y n
    d1 = cxy - Q1

    wy wx : ℚ
    wy = width y n
    wx = width x n

    wy-nn : 0ℚ ≤ℚ wy
    wy-nn = 0≤width-n y n

    wx-nn : 0ℚ ≤ℚ wx
    wx-nn = 0≤width-n x n

    wy≤t : wy ≤ℚ ε mm1
    wy≤t = <⇒≤ (hwy n (NP.≤-trans Nwy≤N N≤n))

    wx≤t : wx ≤ℚ ε mm2
    wx≤t = <⇒≤ (hwx n (NP.≤-trans Nwx≤N N≤n))

    c1 : ∣ d1 ∣ < ε L
    c1 = _≤⟨_⟩≤⟨_⟩<[_] ∣ d1 ∣
      (term1 x y n)
      (term1-mono n)
      (h1-b n (NP.≤-trans N1≤N N≤n))

    c2-gap : Mx * wy ≤ℚ ε mm1 * (Mx +ℚ 1ℚ)
    c2-gap =
      begin≤ Mx * wy
        ≤⟨ *-mono-≤-nonNeg Mx-nn Mx≤Mxp wy-nn wy≤t ⟩
        (Mx +ℚ 1ℚ) * ε mm1
        ≈⟨ *-comm (Mx +ℚ 1ℚ) (ε mm1) ⟩
        ε mm1 * (Mx +ℚ 1ℚ)
      ≤∎

    small1 : ε mm1 * (Mx +ℚ 1ℚ) < ε L
    small1 = ≤-<-trans hm1 (div6-below (ε L) (0<ε L))

    c2 : Mx * wy < ε L
    c2 = _≤⟨_⟩<[_] (Mx * wy) c2-gap small1

    c3-gap : My * wx ≤ℚ ε mm2 * (My +ℚ 1ℚ)
    c3-gap =
      begin≤ My * wx
        ≤⟨ *-mono-≤-nonNeg My-nn My≤Myp wx-nn wx≤t ⟩
        (My +ℚ 1ℚ) * ε mm2
        ≈⟨ *-comm (My +ℚ 1ℚ) (ε mm2) ⟩
        ε mm2 * (My +ℚ 1ℚ)
      ≤∎

    small2 : ε mm2 * (My +ℚ 1ℚ) < ε L
    small2 = ≤-<-trans hm2 (div6-below (ε L) (0<ε L))

    c3 : My * wx < ε L
    c3 = _≤⟨_⟩<[_] (My * wx) c3-gap small2

    D≡ : cxy - Q ≡ d1 +ℚ (Q1 - Q)
    D≡ = sym (telescope cxy Q1 Q)

    absQ1Q : ∣ Q1 - Q ∣ ≤ℚ Mx * wy +ℚ My * wx
    absQ1Q = prod-shift x y n Mx My hx-mag hy-mag

    total : ∣ cxy - Q ∣ ≤ℚ ∣ d1 ∣ +ℚ (Mx * wy +ℚ My * wx)
    total =
      begin≤ ∣ cxy - Q ∣
        ≈⟨ cong ∣_∣ D≡ ⟩
        ∣ d1 +ℚ (Q1 - Q) ∣
        ≤⟨ ∣p+q∣≤∣p∣+∣q∣ d1 (Q1 - Q) ⟩
        ∣ d1 ∣ +ℚ ∣ Q1 - Q ∣
        ≤⟨ +-mono-≤ (≤-refl {∣ d1 ∣}) absQ1Q ⟩
        ∣ d1 ∣ +ℚ (Mx * wy +ℚ My * wx)
      ≤∎

-- The cosine gap of a wide product carries a modulus that depends on the
-- tolerance alone: both factor widths at level zero are one and both
-- factor magnitudes are the constant eight.
--
-- 宽域乘积的余弦间隙携带只依赖容差的模数：两个因子的零层宽度都是一，两个
-- 因子的幅值都是常数八。
cosqW-gap-const :
  (p : ℚ) (0≤p : 0ℚ ≤ℚ p) (p≤2 : p ≤ℚ 2ℚ)
  (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosqW p 0≤p p≤2 *ℝ cosqW h 0≤h h≤2) n
          - centre (cosqW p 0≤p p≤2) n * centre (cosqW h 0≤h h≤2) n ∣
        < ε k)
cosqW-gap-const p 0≤p p≤2 h 0≤h h≤2 k =
  centre-product-gap-const (cosqW p 0≤p p≤2) (cosqW h 0≤h h≤2)
    1ℚ 1ℚ C8 C8 0≤1 0≤1 0≤C8 0≤C8
    (cosqW-width0 p 0≤p p≤2) (cosqW-width0 h 0≤h h≤2)
    (cosqW-centre-abs-bounded p 0≤p p≤2)
    (cosqW-centre-abs-bounded h 0≤h h≤2) k
  where
  C8 : ℚ
  C8 = 2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ

  0≤C8 : 0ℚ ≤ℚ C8
  0≤C8 = ≤-trans 0≤twice-two
    (m≤m+nℚ (2ℚ * 2ℚ) (2ℚ * 2ℚ) 0≤twice-two)

-- The sine gap of a wide product carries the same tolerance-only modulus.
--
-- 宽域乘积的正弦间隙携带同样的只依赖容差的模数。
sinqW-gap-const :
  (p : ℚ) (0≤p : 0ℚ ≤ℚ p) (p≤2 : p ≤ℚ 2ℚ)
  (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (sinqW p 0≤p p≤2 *ℝ sinqW h 0≤h h≤2) n
          - centre (sinqW p 0≤p p≤2) n * centre (sinqW h 0≤h h≤2) n ∣
        < ε k)
sinqW-gap-const p 0≤p p≤2 h 0≤h h≤2 k =
  centre-product-gap-const (sinqW p 0≤p p≤2) (sinqW h 0≤h h≤2)
    1ℚ 1ℚ C8 C8 0≤1 0≤1 0≤C8 0≤C8
    (sinqW-width0 p 0≤p p≤2) (sinqW-width0 h 0≤h h≤2)
    (sinqW-centre-abs-bounded p 0≤p p≤2)
    (sinqW-centre-abs-bounded h 0≤h h≤2) k
  where
  C8 : ℚ
  C8 = 2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ

  0≤C8 : 0ℚ ≤ℚ C8
  0≤C8 = ≤-trans 0≤twice-two
    (m≤m+nℚ (2ℚ * 2ℚ) (2ℚ * 2ℚ) 0≤twice-two)

------------------------------------------------------------------------
-- The rational gap at an explicit modulus
--
-- 显式模数的有理间隙

-- The shifted product gap falls below any tolerance from a level that
-- depends on the tolerance alone: the two upper triangles are each held
-- by the level-only wide-window bounds, and the two pieces fold by the
-- exact two-half budget.
--
-- 移位乘积间隙自一个只依赖容差的层起落在任意容差之下：两个上三角各由宽窗口
-- 的只依赖层级的界压住，两份小量由精确的两半预算折层。
addGap-below-mod :
  (q r : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ)
  (0≤r : 0ℚ ≤ℚ r) (r≤1 : r ≤ℚ 1ℚ)
  (0≤qr : 0ℚ ≤ℚ q +ℚ r) (qr≤2 : q +ℚ r ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n → ∣ addGap q r (suc n) ∣ < ε k)
addGap-below-mod q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 k = N , step
  where
  Kb : ℕ
  Kb = suc (2 *ℕ k)

  Nc Ns : ℕ
  Nc = proj₁ (recipPow2-bound 2ℚ 0≤2ℚ Kb)
  Ns = proj₁ (recipPow2-bound 2ℚ 0≤2ℚ (suc (2 *ℕ Kb)))

  N : ℕ
  N = Nc ⊔ Ns

  Nc≤ : Nc ≤ N
  Nc≤ = NP.m≤m⊔n Nc Ns

  Ns≤ : Ns ≤ N
  Ns≤ = NP.m≤n⊔m Nc Ns

  n≤ssn : ∀ n → n ≤ suc (suc n)
  n≤ssn n = NP.m≤n⇒m≤1+n (NP.m≤n⇒m≤1+n (NP.≤-refl {n}))

  Upc Ups : ℕ → ℚ
  Upc n = up-term (cosAbs q) (cosAbs r) (suc (suc n))
  Ups n = up-term (sinAbs q) (sinAbs r) (suc n)

  h₁ : ∀ n → N ≤ n → ∣ Upc n ∣ < ε Kb
  h₁ n N≤n =
    cos-up-below q r 0≤q 0≤r r≤1 0≤qr qr≤2 Kb (suc (suc n))
      (NP.≤-trans (NP.≤-trans Nc≤ N≤n) (n≤ssn n))

  h₂ : ∀ n → N ≤ n → ∣ Ups n ∣ < ε Kb
  h₂ n N≤n =
    sin-up-below-wide q r 0≤q q≤2 0≤r r≤1 0≤qr qr≤2 Kb n
      (NP.≤-trans Ns≤ N≤n)

  step : ∀ n → N ≤ n → ∣ addGap q r (suc n) ∣ < ε k
  step n N≤n =
    _≤⟨_⟩≤⟨_⟩<[_] (∣ addGap q r (suc n) ∣)
      (≤-reflexive (cong ∣_∣ (addGap-eq q r (suc n))))
      (∣p-q∣≤∣p∣+∣q∣ (Upc n) (Ups n))
      (eps-add-below (∣ Upc n ∣) (∣ Ups n ∣) k (h₁ n N≤n) (h₂ n N≤n))
