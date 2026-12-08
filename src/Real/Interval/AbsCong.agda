------------------------------------------------------------------------
-- Congruence of the interval absolute value
--
-- 区间绝对值的同余
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.AbsCong where

open import Data.Nat using (ℕ; suc)
  renaming (_+_ to _+ℕ_; _*_ to _*ℕ_; _≤_ to _≤ℕ_; _⊔_ to _⊔ℕ_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; m≤m+n)
  renaming (≤-trans to ≤ℕ-trans)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (nonNegative)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; _<_; ∣_∣)
  renaming (-_ to neg)
open import Data.Rational.Properties using
  (∣p+q∣≤∣p∣+∣q∣; ∣p∣≡p∨∣p∣≡-p; neg-antimono-≤; ≤-trans; ≤-refl
  ; ≤-reflexive; ≤-<-trans; <⇒≤; +-mono-≤; +-mono-<; +-assoc; +-comm
  ; +-identityˡ; +-identityʳ; +-inverseˡ; *-distribʳ-+; *-monoˡ-≤-nonNeg)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive)
open import Real using (ε; ε-half)
open import Real.IntervalEquiv using
  (centre; width; width-n; recipPow2; node; l; u)
open import Real.Interval using (RealI)
open import Real.Interval.Abs using (∣_∣ℝ; absLo; absHi)
open import Real.Interval.AbsTriangle using (abs-centre-≤; centre-abs-node)
open import Real.Interval.ContinuityMul using (le-shift-sub)
open import Real.Interval.ContinuityClose using (abs-from)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using
  (halveQ; abs-swap; recipPow2-≤; recipPow2-bound)
open import Real.Interval.Node using (0≤width-n)
open import Real.Interval.Rational using (negsub; diff-chain)

------------------------------------------------------------------------
-- Three-term triangle inequality
--
-- 三项三角不等式

-- The distance of the ends is bounded by the two intermediate distances
--
-- 首尾距离被两个中间距离界住
abs-three : (a b c : ℚ) → ∣ a - c ∣ ≤ ∣ a - b ∣ + ∣ b - c ∣
abs-three a b c =
  subst (λ z → ∣ z ∣ ≤ ∣ a - b ∣ + ∣ b - c ∣)
        (diff-chain a b c)
        (∣p+q∣≤∣p∣+∣q∣ (a - b) (b - c))

------------------------------------------------------------------------
-- Reverse triangle inequality for absolute values
--
-- 绝对值的反向三角不等式

-- Cancelling a subtracted summand
--
-- 消去被减项
sub-add-cancel : (p q : ℚ) → (p - q) + q ≡ p
sub-add-cancel p q =
  begin
    (p - q) + q
  ≡⟨ refl ⟩
    (p + neg q) + q
  ≡⟨ +-assoc p (neg q) q ⟩
    p + (neg q + q)
  ≡⟨ cong (p +_) (+-inverseˡ q) ⟩
    p + 0ℚ
  ≡⟨ +-identityʳ p ⟩
    p
  ∎

-- The difference of absolute values is bounded by the absolute value of
-- the difference
--
-- 绝对值的差被差的绝对值界住
abs-abs-diff : (p q : ℚ) → ∣ ∣ p ∣ - ∣ q ∣ ∣ ≤ ∣ p - q ∣
abs-abs-diff p q =
  let d = ∣ p - q ∣
      h1 : ∣ p ∣ ≤ d + ∣ q ∣
      h1 =
        subst (λ z → ∣ z ∣ ≤ d + ∣ q ∣)
              (sub-add-cancel p q)
              (∣p+q∣≤∣p∣+∣q∣ (p - q) q)
      h2 : ∣ q ∣ ≤ d + ∣ p ∣
      h2 =
        subst (λ z → ∣ q ∣ ≤ z + ∣ p ∣)
              (abs-swap q p)
              (subst (λ z → ∣ z ∣ ≤ ∣ q - p ∣ + ∣ p ∣)
                     (sub-add-cancel q p)
                     (∣p+q∣≤∣p∣+∣q∣ (q - p) p))
      h2' : ∣ q ∣ ≤ ∣ p ∣ + d
      h2' = subst (λ z → ∣ q ∣ ≤ z) (+-comm d ∣ p ∣) h2
      x : ℚ
      x = ∣ p ∣ - ∣ q ∣
      hx1 : x ≤ d
      hx1 = le-shift-sub ∣ p ∣ ∣ q ∣ d
              (subst (λ z → ∣ p ∣ ≤ z) (+-comm d ∣ q ∣) h1)
      hx2 : neg x ≤ d
      hx2 = subst (λ z → z ≤ d) (sym (negsub ∣ p ∣ ∣ q ∣))
              (le-shift-sub ∣ q ∣ ∣ p ∣ d h2')
      hx0 : neg d ≤ x
      hx0 = subst (λ z → neg d ≤ z) (neg-involutive x) (neg-antimono-≤ hx2)
  in abs-from x d hx0 hx1

------------------------------------------------------------------------
-- Lipschitz estimate on centres
--
-- 中心层的 Lipschitz 估计

-- The absolute value of a rational interval moves its centre by at most
-- the two widths plus the movement of the underlying centres
--
-- 有理区间的绝对值对中心的移动，不超过两个宽度与底层中心移动之和
abs-centre-lip : (p q r s : ℚ) → p ≤ q → r ≤ s →
  ∣ halveQ (absLo p q + absHi p q) - halveQ (absLo r s + absHi r s) ∣ ≤
  (q - p) + (∣ halveQ (p + q) - halveQ (r + s) ∣ + (s - r))
abs-centre-lip p q r s p≤q r≤s =
  let A = halveQ (absLo p q + absHi p q)
      B = halveQ (absLo r s + absHi r s)
      Cp = halveQ (p + q)
      Cq = halveQ (r + s)
      b1 : ∣ A - ∣ Cp ∣ ∣ ≤ q - p
      b1 = abs-centre-≤ p q p≤q
      b2 : ∣ B - ∣ Cq ∣ ∣ ≤ s - r
      b2 = abs-centre-≤ r s r≤s
      b2' : ∣ ∣ Cq ∣ - B ∣ ≤ s - r
      b2' = subst (λ z → z ≤ s - r) (abs-swap B ∣ Cq ∣) b2
      t1 : ∣ A - B ∣ ≤ ∣ A - ∣ Cp ∣ ∣ + ∣ ∣ Cp ∣ - B ∣
      t1 = abs-three A ∣ Cp ∣ B
      t2 : ∣ ∣ Cp ∣ - B ∣ ≤ ∣ ∣ Cp ∣ - ∣ Cq ∣ ∣ + ∣ ∣ Cq ∣ - B ∣
      t2 = abs-three ∣ Cp ∣ ∣ Cq ∣ B
      t3 : ∣ ∣ Cp ∣ - ∣ Cq ∣ ∣ ≤ ∣ Cp - Cq ∣
      t3 = abs-abs-diff Cp Cq
      mid : ∣ ∣ Cp ∣ - B ∣ ≤ ∣ Cp - Cq ∣ + (s - r)
      mid = ≤-trans t2 (+-mono-≤ t3 b2')
  in ≤-trans t1 (+-mono-≤ b1 mid)

------------------------------------------------------------------------
-- Layer estimate for the absolute value
--
-- 绝对值的层估计

-- The n-th centre of the absolute value is controlled by the 2n-th layer
-- of the argument
--
-- 绝对值的第 n 层中心，由自变量的第 2n 层控制
abs-centre-layer : (x y : RealI) (n : ℕ) →
  ∣ halveQ (absLo (l x (n +ℕ n)) (u x (n +ℕ n)) +
            absHi (l x (n +ℕ n)) (u x (n +ℕ n)))
  - halveQ (absLo (l y (n +ℕ n)) (u y (n +ℕ n)) +
            absHi (l y (n +ℕ n)) (u y (n +ℕ n))) ∣ ≤
  width x (n +ℕ n) +
  (∣ centre x (n +ℕ n) - centre y (n +ℕ n) ∣ + width y (n +ℕ n))
abs-centre-layer x y n =
  abs-centre-lip (l x (n +ℕ n)) (u x (n +ℕ n))
                 (l y (n +ℕ n)) (u y (n +ℕ n))
                 (<⇒≤ (RealI.lo (node x (n +ℕ n))))
                 (<⇒≤ (RealI.lo (node y (n +ℕ n))))

------------------------------------------------------------------------
-- Congruence
--
-- 同余

-- Equivalent reals have equivalent absolute values
--
-- 相等的实数其绝对值相等
abs-cong : (x y : RealI) → x ≈ℝ y → ∣ x ∣ℝ ≈ℝ ∣ y ∣ℝ
abs-cong x y x≈y k =
  let j = suc (2 *ℕ k)
      Nc = proj₁ (x≈y j)
      cbd = proj₂ (x≈y j)
      w0x = width x 0
      w0y = width y 0
      0≤sum : 0ℚ ≤ (w0x + w0y)
      0≤sum = +-mono-≤ (0≤width-n x 0) (0≤width-n y 0)
      Nw = proj₁ (recipPow2-bound (w0x + w0y) 0≤sum j)
      wbd = proj₂ (recipPow2-bound (w0x + w0y) 0≤sum j)
      N = Nc ⊔ℕ Nw
      perm : ∀ (a b c : ℚ) → (a + b) + c ≡ a + (c + b)
      perm a b c =
        begin
          (a + b) + c
        ≡⟨ +-assoc a b c ⟩
          a + (b + c)
        ≡⟨ cong (a +_) (+-comm b c) ⟩
          a + (c + b)
        ∎
  in N , λ n N≤n →
    let Nc≤n = ≤ℕ-trans (m≤m⊔n Nc Nw) N≤n
        Nw≤n = ≤ℕ-trans (m≤n⊔m Nc Nw) N≤n
        c≤2n : Nc ≤ℕ n +ℕ n
        c≤2n = ≤ℕ-trans Nc≤n (m≤m+n n n)
        clt : ∣ centre x (n +ℕ n) - centre y (n +ℕ n) ∣ < ε j
        clt = cbd (n +ℕ n) c≤2n
        wx : width x (n +ℕ n) ≤ w0x * recipPow2 n
        wx = ≤-trans (width-n x (n +ℕ n))
               (*-monoˡ-≤-nonNeg w0x {{nonNegative (0≤width-n x 0)}}
                 (recipPow2-≤ n))
        wy : width y (n +ℕ n) ≤ w0y * recipPow2 n
        wy = ≤-trans (width-n y (n +ℕ n))
               (*-monoˡ-≤-nonNeg w0y {{nonNegative (0≤width-n y 0)}}
                 (recipPow2-≤ n))
        wsum : width x (n +ℕ n) + width y (n +ℕ n) ≤ (w0x + w0y) * recipPow2 n
        wsum = ≤-trans (+-mono-≤ wx wy)
                 (≤-reflexive (sym (*-distribʳ-+ (recipPow2 n) w0x w0y)))
        wlt : (w0x + w0y) * recipPow2 n < ε j
        wlt = wbd n Nw≤n
        step0 : (width x (n +ℕ n) + width y (n +ℕ n)) +
                ∣ centre x (n +ℕ n) - centre y (n +ℕ n) ∣ < ε j + ε j
        step0 = +-mono-< (≤-<-trans wsum wlt) clt
        step : width x (n +ℕ n) +
               (∣ centre x (n +ℕ n) - centre y (n +ℕ n) ∣ + width y (n +ℕ n))
               < ε j + ε j
        step = subst (λ z → z < ε j + ε j)
                     (perm (width x (n +ℕ n)) (width y (n +ℕ n))
                           (∣ centre x (n +ℕ n) - centre y (n +ℕ n) ∣))
                     step0
        Ax = halveQ (absLo (l x (n +ℕ n)) (u x (n +ℕ n)) +
                    absHi (l x (n +ℕ n)) (u x (n +ℕ n)))
        B = width x (n +ℕ n) +
            (∣ centre x (n +ℕ n) - centre y (n +ℕ n) ∣ + width y (n +ℕ n))
        step1 : ∣ Ax - centre ∣ y ∣ℝ n ∣ ≤ B
        step1 = subst (λ w → ∣ Ax - w ∣ ≤ B)
                      (sym (centre-abs-node y n))
                      (abs-centre-layer x y n)
        layer : ∣ centre ∣ x ∣ℝ n - centre ∣ y ∣ℝ n ∣ ≤ B
        layer = subst (λ z → ∣ z - centre ∣ y ∣ℝ n ∣ ≤ B)
                      (sym (centre-abs-node x n))
                      step1
    in subst (λ z → ∣ centre ∣ x ∣ℝ n - centre ∣ y ∣ℝ n ∣ < z)
             (ε-half k)
             (≤-<-trans layer step)
