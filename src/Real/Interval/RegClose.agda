------------------------------------------------------------------------
-- Gaps between the centres of close intervals
--
-- 接近区间之间的中心间隙
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.RegClose where

open import Data.Nat using (ℕ; suc; _⊔_) renaming (_≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _≤_; _<_; _+_; _-_; ∣_∣)
open import Data.Rational.Base using () renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; ≤-<-trans; <⇒≤; +-mono-≤; +-mono-<; +-mono-≤-<
  ; +-comm; +-mono-<-≤; ∣p∣≡p∨∣p∣≡-p; 0≤∣p∣; +-assoc; +-identityʳ
  ; +-identityˡ; +-inverseˡ; +-inverseʳ; neg-antimono-≤)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive; lt-sub; lt-shift)
open import Real using (ε)
open import Real.IntervalEquiv using (centre; width; l; u; centre-u; centre-diff)
open import Real.Interval using (RealI; δ; embedℚ)
open import Real.Interval.Arith using (_-ℝ_; _+ℝ_)
open import Real.Interval.Continuity using (Close)
open import Real.Interval.ContinuityMul using
  (le-shift-sub; u-sub-emb; l-add-emb; sub-left-≤; sub-right-≤)
open import Real.Interval.ContinuityClose using
  (abs-from; abs-diff-bounds; close-endpoint-bounds)
open import Real.Interval.Kit using (abs-swap; tri-diff)
open import Real.Interval.Node using (0≤width-n)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLaws using (u≤c+w; width-dec; centre-width≤l)
open import Real.Interval.Rational using (negsub; r≤|r|)
open import Real.Interval.RegularRep using (reg; i; width-i)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)

------------------------------------------------------------------------
-- Centre gap from endpoint gap
--
-- 由端点间隙得中心间隙

-- The upper endpoint gap controls the gap of the centres once the two
-- widths are added back.
--
-- 上端点间隙加上两份宽度即控制中心间隙。
centre-gap :
  (e : ℚ) (x y : RealI) (k : ℕ) →
  ∣ u x k - u y k ∣ ≤ e →
  ∣ centre x k - centre y k ∣ ≤ width x k + (e + width y k)
centre-gap e x y k u-gap =
  abs-from (centre x k - centre y k) C lo hi
  where
  C = width x k + (e + width y k)

  u-gap-up : u x k ≤ u y k + e
  u-gap-up =
    proj₂ (abs-diff-bounds (u y k) (u x k) e
      (subst (λ z → z ≤ e) (abs-swap (u x k) (u y k)) u-gap))

  u-gap-down : u y k ≤ u x k + e
  u-gap-down =
    proj₂ (abs-diff-bounds (u x k) (u y k) e u-gap)

  cx≤ : centre x k ≤ centre y k + (width y k + e)
  cx≤ = begin≤
      centre x k
        ≤⟨ centre-u x k ⟩
      u x k
        ≤⟨ u-gap-up ⟩
      u y k + e
        ≤⟨ +-mono-≤ (u≤c+w y k) (≤-refl {x = e}) ⟩
      (centre y k + width y k) + e
        ≤⟨ ≤-reflexive (+-assoc (centre y k) (width y k) e) ⟩
      centre y k + (width y k + e)
      ≤∎

  cy≤ : centre y k ≤ centre x k + (width x k + e)
  cy≤ = begin≤
      centre y k
        ≤⟨ centre-u y k ⟩
      u y k
        ≤⟨ u-gap-down ⟩
      u x k + e
        ≤⟨ +-mono-≤ (u≤c+w x k) (≤-refl {x = e}) ⟩
      (centre x k + width x k) + e
        ≤⟨ ≤-reflexive (+-assoc (centre x k) (width x k) e) ⟩
      centre x k + (width x k + e)
      ≤∎

  hi : centre x k - centre y k ≤ C
  hi = begin≤
      centre x k - centre y k
        ≤⟨ le-shift-sub (centre x k) (centre y k) (width y k + e) cx≤ ⟩
      width y k + e
        ≈⟨ +-comm (width y k) e ⟩
      e + width y k
        ≈⟨ sym (+-identityˡ (e + width y k)) ⟩
      0ℚ + (e + width y k)
        ≤⟨ +-mono-≤ (0≤width-n x k) (≤-refl {x = e + width y k}) ⟩
      C
      ≤∎

  cy-cx≤ : centre y k - centre x k ≤ C
  cy-cx≤ = begin≤
      centre y k - centre x k
        ≤⟨ le-shift-sub (centre y k) (centre x k) (width x k + e) cy≤ ⟩
      width x k + e
        ≈⟨ cong (width x k +_) (sym (+-identityʳ e)) ⟩
      width x k + (e + 0ℚ)
        ≤⟨ +-mono-≤ (≤-refl {x = width x k})
              (+-mono-≤ (≤-refl {x = e}) (0≤width-n y k)) ⟩
      C
      ≤∎

  lo : neg C ≤ centre x k - centre y k
  lo = subst (λ z → neg C ≤ z) (negsub (centre y k) (centre x k))
         (neg-antimono-≤ cy-cx≤)

------------------------------------------------------------------------
-- Reg gap from a close pair
--
-- 由接近的一对实数得正则值间隙

-- The same estimate from the endpoint witness alone.
--
-- 仅由端点见证得到的同一估计。
close-reg-of :
  (e : ℚ) (x y : RealI) (t : ℕ) →
  Σ ℕ (λ m → ∀ k → m ≤ℕ k →
    ∣ l x k - l y k ∣ ≤ e × ∣ u x k - u y k ∣ ≤ e) →
  ∣ reg x t - reg y t ∣ <
    ε (suc t) + ((ε (suc t) + (e + ε (suc t))) + ε (suc t))
close-reg-of e x y t eb = ≤-<-trans S≤ strict
  where
  E = ε (suc t)
  m₀ = proj₁ eb
  k = m₀ ⊔ i x t ⊔ i y t

  p = ∣ reg x t - centre x k ∣
  q = ∣ centre x k - centre y k ∣
  r = ∣ centre y k - reg y t ∣


  m≤k = ℕP.≤-trans (ℕP.m≤m⊔n m₀ (i x t))
          (ℕP.m≤m⊔n (m₀ ⊔ i x t) (i y t))

  ixt≤k = ℕP.≤-trans (ℕP.m≤n⊔m m₀ (i x t))
            (ℕP.m≤m⊔n (m₀ ⊔ i x t) (i y t))

  iyt≤k = ℕP.m≤n⊔m (m₀ ⊔ i x t) (i y t)

  ugap : ∣ u x k - u y k ∣ ≤ e
  ugap = proj₂ (proj₂ eb k m≤k)

  wx≤E : width x k ≤ E
  wx≤E = ≤-trans (width-dec x ixt≤k) (<⇒≤ (width-i x t))

  wy≤E : width y k ≤ E
  wy≤E = ≤-trans (width-dec y iyt≤k) (<⇒≤ (width-i y t))

  C≤ : ∣ centre x k - centre y k ∣ ≤ E + (e + E)
  C≤ = begin≤
      ∣ centre x k - centre y k ∣
        ≤⟨ centre-gap e x y k ugap ⟩
      width x k + (e + width y k)
        ≤⟨ +-mono-≤ wx≤E (+-mono-≤ (≤-refl {x = e}) wy≤E) ⟩
      E + (e + E)
      ≤∎

  p<E : p < E
  p<E = ≤-<-trans (centre-diff x (i x t) (i x t) k ℕP.≤-refl ixt≤k) (width-i x t)

  r<E : r < E
  r<E = ≤-<-trans
          (subst (λ z → z ≤ width y (i y t))
            (abs-swap (centre y (i y t)) (centre y k))
            (centre-diff y (i y t) (i y t) k ℕP.≤-refl iyt≤k))
          (width-i y t)

  qr< : q + r < (E + (e + E)) + E
  qr< = ≤-<-trans (+-mono-≤ C≤ (≤-refl {x = r}))
          (+-mono-≤-< (≤-refl {x = E + (e + E)}) r<E)

  S≤ : ∣ reg x t - reg y t ∣ ≤ p + (q + r)
  S≤ = ≤-trans (tri-diff (reg x t) (centre x k) (reg y t))
         (+-mono-≤ (≤-refl {x = p})
           (tri-diff (centre x k) (centre y k) (reg y t)))

  strict : p + (q + r) < E + ((E + (e + E)) + E)
  strict = +-mono-< p<E qr<

-- The regular values at level t differ by a bound that is linear in the
-- close radius and in the layer tolerance.
--
-- 第 t 层的正则值之差由接近半径与层容差线性控制。
close-reg :
  (e : ℚ) (x y : RealI) (t : ℕ) → Close e x y →
  ∣ reg x t - reg y t ∣ <
    ε (suc t) + ((ε (suc t) + (e + ε (suc t))) + ε (suc t))
close-reg e x y t h = close-reg-of e x y t (close-endpoint-bounds e x y h)

------------------------------------------------------------------------
-- Centre gap from a reg gap
--
-- 由正则值间隙得中心间隙

-- A gap of the regular values at level t bounds the gap of the centres
-- at the joint level.
--
-- 第 t 层的正则值间隙控制合流层的中心间隙。
cen-gap :
  (e : ℚ) (x y : RealI) (t : ℕ) →
  ∣ reg x t - reg y t ∣ < e →
  centre x (i x t ⊔ i y t) - centre y (i x t ⊔ i y t)
    ≤ (width y (i y t) + e) + width x (i x t)
cen-gap e x y t gap = le-shift-sub (centre x n) (centre y n) C upper
  where
  n = i x t ⊔ i y t
  wx = width x (i x t)
  wy = width y (i y t)
  C = (wy + e) + wx

  ixt≤n : i x t ≤ℕ n
  ixt≤n = ℕP.m≤m⊔n (i x t) (i y t)

  iyt≤n : i y t ≤ℕ n
  iyt≤n = ℕP.m≤n⊔m (i x t) (i y t)

  xg : ∣ centre x n - centre x (i x t) ∣ ≤ wx
  xg = centre-diff x (i x t) n (i x t) ixt≤n ℕP.≤-refl

  yg : ∣ centre y n - centre y (i y t) ∣ ≤ wy
  yg = centre-diff y (i y t) n (i y t) iyt≤n ℕP.≤-refl

  x≤ : centre x n ≤ centre x (i x t) + wx
  x≤ = proj₂ (abs-diff-bounds (centre x (i x t)) (centre x n) wx
         (subst (λ z → z ≤ wx)
                (abs-swap (centre x n) (centre x (i x t))) xg))

  y≤ : centre y (i y t) ≤ centre y n + wy
  y≤ = proj₂ (abs-diff-bounds (centre y n) (centre y (i y t)) wy yg)

  shift : (a b : ℚ) → (a - b) + b ≡ a
  shift a b = begin
    (a - b) + b
      ≡⟨ +-assoc a (neg b) b ⟩
    a + (neg b + b)
      ≡⟨ cong (a +_) (+-inverseˡ b) ⟩
    a + 0ℚ
      ≡⟨ +-identityʳ a ⟩
    a
    ∎

  regx : reg x t ≡ centre x (i x t)
  regx = refl

  regy : reg y t ≡ centre y (i y t)
  regy = refl

  gap+ : (reg x t - reg y t) + centre y (i y t) < e + centre y (i y t)
  gap+ = +-mono-<-≤ (≤-<-trans (r≤|r| (reg x t - reg y t)) gap)
           (≤-refl {x = centre y (i y t)})

  g1 : (reg x t - centre y (i y t)) + centre y (i y t)
         < e + centre y (i y t)
  g1 = subst (λ z → (reg x t - z) + centre y (i y t) < e + centre y (i y t))
             (sym regy) gap+

  g2 : (centre x (i x t) - centre y (i y t)) + centre y (i y t)
         < e + centre y (i y t)
  g2 = subst (λ z → (z - centre y (i y t)) + centre y (i y t)
                      < e + centre y (i y t)) (sym regx) g1

  g3 : centre x (i x t) < e + centre y (i y t)
  g3 = subst (λ z → z < e + centre y (i y t))
             (shift (centre x (i x t)) (centre y (i y t))) g2

  gt< : centre x (i x t) < centre y (i y t) + e
  gt< = subst (λ z → centre x (i x t) < z)
          (sym (+-comm (centre y (i y t)) e)) g3

  gt : centre x (i x t) ≤ centre y (i y t) + e
  gt = <⇒≤ gt<

  upper : centre x n ≤ centre y n + C
  upper =
    begin≤
      centre x n
        ≤⟨ x≤ ⟩
      centre x (i x t) + wx
        ≤⟨ +-mono-≤ gt (≤-refl {x = wx}) ⟩
      (centre y (i y t) + e) + wx
        ≤⟨ +-mono-≤ (+-mono-≤ y≤ (≤-refl {x = e})) (≤-refl {x = wx}) ⟩
      ((centre y n + wy) + e) + wx
        ≤⟨ ≤-reflexive (trans (cong (_+ wx) (+-assoc (centre y n) wy e))
                              (+-assoc (centre y n) (wy + e) wx)) ⟩
      centre y n + C
    ≤∎

------------------------------------------------------------------------
-- Rearranging sums
--
-- 和的重排

-- Swapping the two end summands around a middle one.
--
-- 交换中间项两侧的两个端项。
swap-ends : (a b e : ℚ) → (a + e) + b ≡ (b + e) + a
swap-ends a b e = begin
    (a + e) + b
      ≡⟨ +-assoc a e b ⟩
    a + (e + b)
      ≡⟨ cong (a +_) (+-comm e b) ⟩
    a + (b + e)
      ≡⟨ sym (+-assoc a b e) ⟩
    (a + b) + e
      ≡⟨ cong (_+ e) (+-comm a b) ⟩
    (b + a) + e
      ≡⟨ +-assoc b a e ⟩
    b + (a + e)
      ≡⟨ cong (b +_) (+-comm a e) ⟩
    b + (e + a)
      ≡⟨ sym (+-assoc b e a) ⟩
    (b + e) + a
    ∎

-- Shifting a subtraction past a summand.
--
-- 减法可以穿过一个加项。
sub-shift : (a b e : ℚ) → (a + b) - e ≡ a - e + b
sub-shift a b e = begin
    (a + b) - e
      ≡⟨ +-assoc a b (neg e) ⟩
    a + (b + neg e)
      ≡⟨ cong (a +_) (+-comm b (neg e)) ⟩
    a + (neg e + b)
      ≡⟨ sym (+-assoc a (neg e) b) ⟩
    a - e + b
    ∎

-- Reassociating a fourfold sum around a fresh summand.
--
-- 把四项和围绕新增项重新结合。
assoc-shift : (a b c f g : ℚ) → (((a + b) + c) + f) + g ≡ a + (((b + c) + f) + g)
assoc-shift a b c f g = begin
    (((a + b) + c) + f) + g
      ≡⟨ +-assoc ((a + b) + c) f g ⟩
    ((a + b) + c) + (f + g)
      ≡⟨ +-assoc (a + b) c (f + g) ⟩
    (a + b) + (c + (f + g))
      ≡⟨ cong ((a + b) +_) (sym (+-assoc c f g)) ⟩
    (a + b) + ((c + f) + g)
      ≡⟨ +-assoc a b ((c + f) + g) ⟩
    a + (b + ((c + f) + g))
      ≡⟨ cong (a +_)
            (trans (sym (+-assoc b (c + f) g))
                   (cong (_+ g) (sym (+-assoc b c f)))) ⟩
    a + (((b + c) + f) + g)
    ∎

------------------------------------------------------------------------
-- First component of the close relation from a reg gap
--
-- 由正则值间隙得接近关系的第一分量

-- A reg gap bounds the difference of the representatives from above.
--
-- 正则值间隙从上方控制两个代表的差。
close-of-reg-left :
  (d e : ℚ) (x y : RealI) (t : ℕ) →
  ∣ reg x t - reg y t ∣ < e →
  ((width y (i y t) + ((width y (i y t) + e) + width x (i x t)))
    + width x (i x t)) + δ (i x t ⊔ i y t) < d →
  x -ℝ embedℚ d <ℝ y
close-of-reg-left d e x y t gap H = n , goal
  where
  n = i x t ⊔ i y t
  wx = width x (i x t)
  wy = width y (i y t)
  C = (wy + e) + wx
  wxn = width x n
  wyn = width y n
  B = (wyn + C + wxn) + δ n

  ixt≤n : i x t ≤ℕ n
  ixt≤n = ℕP.m≤m⊔n (i x t) (i y t)

  iyt≤n : i y t ≤ℕ n
  iyt≤n = ℕP.m≤n⊔m (i x t) (i y t)

  wxn≤ : wxn ≤ wx
  wxn≤ = width-dec x ixt≤n

  wyn≤ : wyn ≤ wy
  wyn≤ = width-dec y iyt≤n

  cy≤ : centre y n ≤ l y n + wyn
  cy≤ = sub-right-≤ (centre y n) wyn (l y n) (centre-width≤l y n)

  ux≤ : u x n + δ n ≤ l y n + ((wyn + C + wxn) + δ n)
  ux≤ =
    begin≤
      u x n + δ n
        ≤⟨ +-mono-≤ (u≤c+w x n) (≤-refl {x = δ n}) ⟩
      (centre x n + wxn) + δ n
        ≤⟨ +-mono-≤
              (+-mono-≤ (sub-left-≤ (centre x n) (centre y n) C (cen-gap e x y t gap))
                        (≤-refl {x = wxn}))
              (≤-refl {x = δ n}) ⟩
      ((centre y n + C) + wxn) + δ n
        ≤⟨ +-mono-≤
              (+-mono-≤ (+-mono-≤ cy≤ (≤-refl {x = C})) (≤-refl {x = wxn}))
              (≤-refl {x = δ n}) ⟩
      (((l y n + wyn) + C) + wxn) + δ n
        ≤⟨ ≤-reflexive (assoc-shift (l y n) wyn C wxn (δ n)) ⟩
      l y n + ((wyn + C + wxn) + δ n)
    ≤∎

  B≤ : B ≤ (wy + C + wx) + δ n
  B≤ = +-mono-≤ (+-mono-≤ (+-mono-≤ wyn≤ (≤-refl {x = C})) wxn≤)
          (≤-refl {x = δ n})

  lt : u x n + δ n < l y n + d
  lt = ≤-<-trans ux≤
         (+-mono-≤-< (≤-refl {x = l y n}) (≤-<-trans B≤ H))

  goal : u (x -ℝ embedℚ d) n < l y n
  goal = subst (λ z → z < l y n) (sym (u-sub-emb x d n))
           (lt-sub (u x n + δ n) (l y n) d lt)

------------------------------------------------------------------------
-- Second component of the close relation from a reg gap
--
-- 由正则值间隙得接近关系的第二分量

-- A reg gap bounds the difference of the representatives from below.
--
-- 正则值间隙从下方控制两个代表的差。
close-of-reg-right :
  (d e : ℚ) (x y : RealI) (t : ℕ) →
  ∣ reg x t - reg y t ∣ < e →
  ((width y (i y t) + ((width y (i y t) + e) + width x (i x t)))
    + width x (i x t)) + δ (i x t ⊔ i y t) < d →
  y <ℝ x +ℝ embedℚ d
close-of-reg-right d e x y t gap H = n , goal
  where
  n = i x t ⊔ i y t
  wx = width x (i x t)
  wy = width y (i y t)
  C = (wy + e) + wx
  wxn = width x n
  wyn = width y n

  ixt≤n : i x t ≤ℕ n
  ixt≤n = ℕP.m≤m⊔n (i x t) (i y t)

  iyt≤n : i y t ≤ℕ n
  iyt≤n = ℕP.m≤n⊔m (i x t) (i y t)

  wxn≤ : wxn ≤ wx
  wxn≤ = width-dec x ixt≤n

  wyn≤ : wyn ≤ wy
  wyn≤ = width-dec y iyt≤n

  gap' : ∣ reg y t - reg x t ∣ < e
  gap' = subst (λ z → z < e) (abs-swap (reg x t) (reg y t)) gap

  gapC : centre y n - centre x n ≤ C
  gapC = subst (λ z → centre y n - centre x n ≤ z) (swap-ends wx wy e)
           (subst (λ k → centre y k - centre x k ≤ (wx + e) + wy)
                  (sym (ℕP.⊔-comm (i x t) (i y t)))
                  (cen-gap e y x t gap'))

  cx≤ : centre x n ≤ l x n + wxn
  cx≤ = sub-right-≤ (centre x n) wxn (l x n) (centre-width≤l x n)

  uy≤ : u y n + δ n ≤ l x n + ((wxn + C + wyn) + δ n)
  uy≤ =
    begin≤
      u y n + δ n
        ≤⟨ +-mono-≤ (u≤c+w y n) (≤-refl {x = δ n}) ⟩
      (centre y n + wyn) + δ n
        ≤⟨ +-mono-≤
              (+-mono-≤ (sub-left-≤ (centre y n) (centre x n) C gapC)
                        (≤-refl {x = wyn}))
              (≤-refl {x = δ n}) ⟩
      ((centre x n + C) + wyn) + δ n
        ≤⟨ +-mono-≤
              (+-mono-≤ (+-mono-≤ cx≤ (≤-refl {x = C})) (≤-refl {x = wyn}))
              (≤-refl {x = δ n}) ⟩
      (((l x n + wxn) + C) + wyn) + δ n
        ≤⟨ ≤-reflexive (assoc-shift (l x n) wxn C wyn (δ n)) ⟩
      l x n + ((wxn + C + wyn) + δ n)
    ≤∎

  B≤ : ((wyn + C) + wxn) + δ n ≤ ((wy + C) + wx) + δ n
  B≤ = +-mono-≤ (+-mono-≤ (+-mono-≤ wyn≤ (≤-refl {x = C})) wxn≤)
          (≤-refl {x = δ n})

  B'≤ : ((wxn + C) + wyn) + δ n ≤ ((wy + C) + wx) + δ n
  B'≤ = subst (λ z → z + δ n ≤ ((wy + C) + wx) + δ n)
          (sym (swap-ends wxn wyn C)) B≤

  lt' : u y n + δ n < l x n + d
  lt' = ≤-<-trans uy≤
          (+-mono-≤-< (≤-refl {x = l x n}) (≤-<-trans B'≤ H))

  goal : u y n < l (x +ℝ embedℚ d) n
  goal = subst (λ z → u y n < z) (sym (l-add-emb x d n))
           (subst (λ z → u y n < z) (sub-shift (l x n) d (δ n))
             (lt-shift (u y n) (l x n + d) (δ n) lt'))

------------------------------------------------------------------------
-- The close relation from a reg gap
--
-- 由正则值间隙得接近关系

-- Register closeness bounds the interval ends through the widths.
--
-- 寄存器接近通过宽度界住区间端。
close-of-reg :
  (d e : ℚ) (x y : RealI) (t : ℕ) →
  ∣ reg x t - reg y t ∣ < e →
  ((width y (i y t) + ((width y (i y t) + e) + width x (i x t)))
    + width x (i x t)) + δ (i x t ⊔ i y t) < d →
  Close d x y
close-of-reg d e x y t gap H =
  close-of-reg-left d e x y t gap H , close-of-reg-right d e x y t gap H
