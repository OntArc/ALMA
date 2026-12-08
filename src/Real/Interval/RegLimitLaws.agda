------------------------------------------------------------------------
-- Limit laws on regular representatives
--
-- 正则代表上的极限运算律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.RegLimitLaws where

open import Data.Nat using (ℕ; zero; suc; _⊔_; _≥_) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m)
  renaming (≤-refl to ≤ℕ-refl; ≤-trans to ≤ℕ-trans)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; -_; _-_; _+_; _<_; _≤_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-mono-<; +-mono-≤; +-monoʳ-<;≤-<-trans
  ; <-trans; +-comm; +-assoc; <⇒≤; +-identityʳ; 0≤p⇒∣p∣≡p; +-inverseʳ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Base.RationalRing using (neg-involutive)
open import Real using (ε; 0<ε)
open import Real.IntervalEquiv using (centre; width; l; u; centre-diff)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (negℝ; _-ℝ_)
open import Real.Interval.Budget using (0<halveQ)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using (abs-swap; tri-diff; two-half; halveQ)
open import Real.Interval.Node using (centre-neg)
open import Real.Interval.RegularRep using (reg; i; width-i; reg-reg)
open import Real.Interval.RegTendsto using
  (RegTendsto; RegTendsto-add; ε-suc≤; eighth; 0<eighth; eighth<d
  ; four-eighth<; halveQ-lt; layer; layer-bound)

-- Negating both sides preserves the absolute difference.
--
-- 两侧同时取负不改变差的绝对值。
abs-neg-step : ∀ {a b : ℚ} → ∣ (- a) - (- b) ∣ ≡ ∣ (- a) + b ∣
abs-neg-step {a} {b} =
  cong ∣_∣ (cong (λ y → (- a) + y) (neg-involutive b))

-- The remaining half of the cancellation.
--
-- 消去的余下一半。
abs-neg-tail : ∀ {a b : ℚ} → ∣ (- a) + b ∣ ≡ ∣ a - b ∣
abs-neg-tail {a} {b} =
  trans (cong ∣_∣ (+-comm (- a) b)) (abs-swap b a)

-- Composing the two halves of the cancellation.
--
-- 把消去的两半合成。
abs-neg' : ∀ {a b : ℚ} → ∣ (- a) - (- b) ∣ ≡ ∣ a - b ∣
abs-neg' {a} {b} =
  trans (abs-neg-step {a = a} {b = b}) (abs-neg-tail {a = a} {b = b})

-- The regular value of a negated real differs from the negation of the
-- regular value by two successor tolerances: the two centre levels are
-- harmonised at their join.
--
-- 取负实数的正则值与正则值取负相差两个后继容差：两个中心层在并处调和。
module NegRegLocal (x : RealI) (t : ℕ) where

  m : ℕ
  m = i (negℝ x) t

  ixt : ℕ
  ixt = i x t

  M : ℕ
  M = m ⊔ ixt

  ixt≤M : ixt ≤ℕ M
  ixt≤M = m≤n⊔m m ixt

  m≤M : m ≤ℕ M
  m≤M = m≤m⊔n m ixt

  left< : ∣ centre x ixt - centre x M ∣ < ε (suc t)
  left< = ≤-<-trans (centre-diff x ixt ixt M ≤ℕ-refl ixt≤M) (width-i x t)

  same : ∣ centre x M - centre x m ∣ ≡
         ∣ centre (negℝ x) M - centre (negℝ x) m ∣
  same = trans (sym (abs-neg' {a = centre x M} {b = centre x m}))
          (cong ∣_∣ (cong₂ (λ a b → a - b)
            (sym (centre-neg x M)) (sym (centre-neg x m))))

  right≤ : ∣ centre (negℝ x) M - centre (negℝ x) m ∣ ≤ width (negℝ x) m
  right≤ =
    ≤-trans
      (≤-reflexive (abs-swap (centre (negℝ x) M) (centre (negℝ x) m)))
      (centre-diff (negℝ x) m m M ≤ℕ-refl m≤M)

  right≤w : ∣ centre x M - centre x m ∣ ≤ width (negℝ x) m
  right≤w = ≤-trans (≤-reflexive same) right≤

  right< : ∣ centre x M - centre x m ∣ < ε (suc t)
  right< = ≤-<-trans right≤w (width-i (negℝ x) t)

  pair< : ∣ centre x ixt - centre x m ∣ < ε (suc t) + ε (suc t)
  pair< = ≤-<-trans (tri-diff (centre x ixt) (centre x M) (centre x m))
            (+-mono-< left< right<)

  first< : ∣ centre (negℝ x) m - centre (negℝ x) M ∣ < ε (suc t)
  first< =
    ≤-<-trans (centre-diff (negℝ x) m m M ≤ℕ-refl m≤M) (width-i (negℝ x) t)

  second-eq-step :
    ∣ centre (negℝ x) M - (- centre x ixt) ∣ ≡
      ∣ centre x M - centre x ixt ∣
  second-eq-step =
    trans (cong ∣_∣ (cong₂ (λ a b → a - b) (centre-neg x M) refl))
          (abs-neg' {a = centre x M} {b = centre x ixt})

  second-eq : ∣ centre (negℝ x) M - (- centre x ixt) ∣ ≡
              ∣ centre x ixt - centre x M ∣
  second-eq =
    trans second-eq-step (abs-swap (centre x M) (centre x ixt))

  second≤w : ∣ centre (negℝ x) M - (- centre x ixt) ∣ ≤ width x ixt
  second≤w =
    ≤-trans (≤-reflexive second-eq)
      (centre-diff x ixt ixt M ≤ℕ-refl ixt≤M)

  second< : ∣ centre (negℝ x) M - (- centre x ixt) ∣ < ε (suc t)
  second< = ≤-<-trans second≤w (width-i x t)

  neg-reg-local :
    ∣ centre (negℝ x) m - (- centre x ixt) ∣ < ε (suc t) + ε (suc t)
  neg-reg-local =
    ≤-<-trans
      (tri-diff (centre (negℝ x) m) (centre (negℝ x) M) (- centre x ixt))
      (+-mono-< first< second<)

-- The exported form of the local harmonisation bound.
--
-- 局部调和界的导出形式。
neg-reg : (x : RealI) (t : ℕ) →
  ∣ reg (negℝ x) t - (- (reg x t)) ∣ < ε (suc t) + ε (suc t)
neg-reg x t = NegRegLocal.neg-reg-local x t

------------------------------------------------------------------------
-- Negation law
--
-- 取负律

-- The eighth is below one half.
--
-- 八分之一低于二分之一。
eighth<halves : (d : ℚ) → 0ℚ < d → eighth d < halveQ d
eighth<halves d 0<d =
  <-trans (halveQ-lt (halveQ (halveQ d)) (0<halveQ (0<halveQ 0<d)))
          (halveQ-lt (halveQ d) (0<halveQ 0<d))

-- The five-eighths shape gathers into one half plus one eighth.
--
-- 五个八分之一的形状归并为二分之一加一个八分之一。
five-ab : (d : ℚ) →
  (eighth d + eighth d) + (eighth d + (eighth d + eighth d))
    ≡ halveQ (halveQ d) + (eighth d + halveQ (halveQ d))
five-ab d =
  cong₂ _+_ (two-half (halveQ (halveQ d)))
    (cong (eighth d +_) (two-half (halveQ (halveQ d))))

-- The tail of the gathering: swap the last two eighths and reassociate.
--
-- 归并的尾段：交换末尾两个八分之一并重新结合。
five-c1 : (d : ℚ) →
  halveQ (halveQ d) + (eighth d + halveQ (halveQ d))
    ≡ (halveQ (halveQ d) + halveQ (halveQ d)) + eighth d
five-c1 d =
  trans (cong (halveQ (halveQ d) +_)
          (+-comm (eighth d) (halveQ (halveQ d))))
    (sym (+-assoc (halveQ (halveQ d)) (halveQ (halveQ d)) (eighth d)))

-- The doubled quarter collapses to the half.
--
-- 加倍的四分之一归并为二分之一。
five-c2 : (d : ℚ) →
  (halveQ (halveQ d) + halveQ (halveQ d)) + eighth d ≡ halveQ d + eighth d
five-c2 d = cong (_+ eighth d) (two-half (halveQ d))

-- Composing the two regroupings.
--
-- 两次重排的合成。
five-c : (d : ℚ) →
  halveQ (halveQ d) + (eighth d + halveQ (halveQ d))
    ≡ halveQ d + eighth d
five-c d = trans (five-c1 d) (five-c2 d)

-- Composing to the five-eighths shape.
--
-- 合成五个八分之一的形式。
five-shape : (d : ℚ) →
  (eighth d + eighth d) + (eighth d + (eighth d + eighth d))
    ≡ halveQ d + eighth d
five-shape d = trans (five-ab d) (five-c d)

-- Five eighths of a tolerance still lie below it.
--
-- 容差的五个八分之一之和仍低于容差。
five-eighth< : (d : ℚ) → 0ℚ < d →
  (eighth d + eighth d) + (eighth d + (eighth d + eighth d)) < d
five-eighth< d 0<d =
  subst (λ z → z < d) (sym (five-shape d))
    (subst (λ z → halveQ d + eighth d < z) (two-half d)
      (+-monoʳ-< (halveQ d) (eighth<halves d 0<d)))

-- Negation turns a regular-convergent sequence into one converging to
-- the negated limit: both tails are paid two successor tolerances and
-- the middle term one eighth.
--
-- 取负把正则收敛序列变成收敛到取负极限的序列：两端各付两个后继容差，
-- 中间项付一个八分之一。
module RegNegLocal (f : ℕ → RealI) (L : RealI) (c : RegTendsto f L)
  (d : ℚ) (0<d : 0ℚ < d) where

  e : ℚ
  e = eighth d

  0<e : 0ℚ < e
  0<e = 0<eighth d 0<d

  t : ℕ
  t = proj₁ (c e 0<e)

  εt<e : ε t < e
  εt<e = proj₁ (proj₂ (c e 0<e))

  N : ℕ
  N = proj₁ (proj₂ (proj₂ (c e 0<e)))

  tail< : ∀ n → n ≥ N → ∣ reg (f n) t - reg L t ∣ < e
  tail< = proj₂ (proj₂ (proj₂ (c e 0<e)))

  a : ℕ → ℚ
  a n = reg (negℝ (f n)) t

  b : ℕ → ℚ
  b n = - reg (f n) t

  c' : ℚ
  c' = - reg L t

  d' : ℚ
  d' = reg (negℝ L) t

  two-ε< : ε (suc t) + ε (suc t) < e + e
  two-ε< =
    +-mono-< (≤-<-trans (ε-suc≤ t) εt<e)
             (≤-<-trans (ε-suc≤ t) εt<e)

  mid< : ∀ n → n ≥ N → ∣ b n - c' ∣ < e
  mid< n n≥N =
    subst (λ z → z < e)
      (sym (abs-neg' {a = reg (f n) t} {b = reg L t}))
      (tail< n n≥N)

  neg-L< : ∣ c' - d' ∣ < ε (suc t) + ε (suc t)
  neg-L< =
    subst (λ z → z < ε (suc t) + ε (suc t))
      (abs-swap d' c') (neg-reg L t)

  h< : ∀ n → n ≥ N →
    ∣ a n - d' ∣ < (e + e) + (e + (e + e))
  h≤ : ∀ n → n ≥ N →
    ∣ a n - d' ∣ ≤ ∣ a n - b n ∣ + (∣ b n - c' ∣ + ∣ c' - d' ∣)
  h≤ n n≥N =
    ≤-trans (tri-diff (a n) (b n) d')
      (+-mono-≤ (≤-refl {x = ∣ a n - b n ∣}) (tri-diff (b n) c' d'))

  hmid : ∀ n → n ≥ N →
    ∣ a n - d' ∣ <
      (ε (suc t) + ε (suc t)) + (e + (ε (suc t) + ε (suc t)))
  hmid n n≥N =
    ≤-<-trans (h≤ n n≥N)
      (+-mono-< (neg-reg (f n) t) (+-mono-< (mid< n n≥N) neg-L<))

  h< n n≥N =
    <-trans (hmid n n≥N)
      (+-mono-< two-ε< (+-monoʳ-< e two-ε<))

  step : ∀ n → n ≥ N → ∣ a n - d' ∣ < d
  step n n≥N = <-trans (h< n n≥N) (five-eighth< d 0<d)

  result : Σ ℕ (λ t' → (ε t' < d) ×
    Σ ℕ (λ N' → ∀ n → n ≥ N' →
      ∣ reg (negℝ (f n)) t' - reg (negℝ L) t' ∣ < d))
  result = t , <-trans εt<e (eighth<d d 0<d) , N , step

-- Regular convergence is stable under negation.
--
-- 正则收敛在取负下稳定。
RegTendsto-neg : {f : ℕ → RealI} {L : RealI} →
  RegTendsto f L → RegTendsto (λ n → negℝ (f n)) (negℝ L)
RegTendsto-neg c d 0<d = RegNegLocal.result _ _ c d 0<d

-- Subtraction is addition of the negation: the tail bound of the difference
-- is the tail bound of the sum, and the limit is definitionally `L -ℝ M`.
--
-- 减法取为加否定：差的尾部界就是和的尾部界，极限在定义上即 `L -ℝ M`。
RegTendsto-sub : {f g : ℕ → RealI} {L M : RealI} →
  RegTendsto f L → RegTendsto g M →
  RegTendsto (λ n → f n -ℝ g n) (L -ℝ M)
RegTendsto-sub cf cg = RegTendsto-add cf (RegTendsto-neg cg)

------------------------------------------------------------------------
-- Uniqueness law
--
-- 唯一律

-- Six copies of one sixteenth stay below the tolerance: three eighths
-- are paid by four eighths.
--
-- 六个十六分之一仍低于容差：三个八分之一由四个八分之一支付。
module SixSixteenth (k : ℚ) (0<k : 0ℚ < k) where

  e : ℚ
  e = eighth k

  0<e : 0ℚ < e
  0<e = 0<eighth k 0<k

  d : ℚ
  d = halveQ e

  two : d + d ≡ e
  two = two-half e

  gather : ((d + d) + (d + d)) + (d + d) ≡ (e + e) + e
  gather = cong₂ _+_ (cong₂ _+_ two two) two

  thin : (e + e) + e < (e + e) + (e + e)
  thin =
    subst (λ z → ((e + e) + e) < z) (+-assoc (e + e) e e)
      (subst (λ z → z < ((e + e) + e) + e)
        (+-identityʳ ((e + e) + e))
        (+-monoʳ-< ((e + e) + e) 0<e))

  step : ((d + d) + (d + d)) + (d + d) < e + (e + (e + e))
  step =
    subst (λ z → z < e + (e + (e + e))) (sym gather)
      (subst (λ z → (e + e) + e < z) (+-assoc e e (e + e)) thin)

  result : ((d + d) + (d + d)) + (d + d) < k
  result = <-trans step (four-eighth< k 0<k)

-- Two regular-convergent sequences share at most one limit up to
-- equivalence: the two ends are paid one sixteenth each, the four
-- regular bridges another four, and six sixteenths stay below the
-- tolerance.
--
-- 两个正则收敛序列的极限至多相差一个等价：两端各付一个十六分之一，
-- 四条正则桥再付四个，六个十六分之一仍低于容差。
module RegUniqLocal (f : ℕ → RealI) (L L' : RealI)
  (c : RegTendsto f L) (c' : RegTendsto f L') (k : ℕ) where

  ek : ℚ
  ek = ε k

  0<ek : 0ℚ < ek
  0<ek = 0<ε k

  d : ℚ
  d = halveQ (eighth ek)

  0<d : 0ℚ < d
  0<d = 0<halveQ (0<eighth ek 0<ek)

  inner₁ : Σ ℕ (λ t → (ε t < d) ×
    Σ ℕ (λ N → ∀ n → n ≥ N → ∣ reg (f n) t - reg L t ∣ < d))
  inner₁ = c d 0<d

  t₁ : ℕ
  t₁ = proj₁ inner₁

  εt₁<d : ε t₁ < d
  εt₁<d = proj₁ (proj₂ inner₁)

  N₁ : ℕ
  N₁ = proj₁ (proj₂ (proj₂ inner₁))

  b₁ : ∀ n → n ≥ N₁ → ∣ reg (f n) t₁ - reg L t₁ ∣ < d
  b₁ = proj₂ (proj₂ (proj₂ inner₁))

  inner₂ : Σ ℕ (λ t → (ε t < d) ×
    Σ ℕ (λ N → ∀ n → n ≥ N → ∣ reg (f n) t - reg L' t ∣ < d))
  inner₂ = c' d 0<d

  t₂ : ℕ
  t₂ = proj₁ inner₂

  εt₂<d : ε t₂ < d
  εt₂<d = proj₁ (proj₂ inner₂)

  N₂ : ℕ
  N₂ = proj₁ (proj₂ (proj₂ inner₂))

  b₂ : ∀ n → n ≥ N₂ → ∣ reg (f n) t₂ - reg L' t₂ ∣ < d
  b₂ = proj₂ (proj₂ (proj₂ inner₂))

  T : ℕ
  T = t₁ ⊔ t₂

  t₁≤T : t₁ ≤ℕ T
  t₁≤T = m≤m⊔n t₁ t₂

  t₂≤T : t₂ ≤ℕ T
  t₂≤T = m≤n⊔m t₁ t₂

  A : ℕ
  A = N₁ ⊔ N₂

  B : ℕ
  B = A ⊔ i L t₁

  N : ℕ
  N = B ⊔ i L' t₂

  N₁≤A : N₁ ≤ℕ A
  N₁≤A = m≤m⊔n N₁ N₂

  N₂≤A : N₂ ≤ℕ A
  N₂≤A = m≤n⊔m N₁ N₂

  A≤B : A ≤ℕ B
  A≤B = m≤m⊔n A (i L t₁)

  iLt₁≤B : i L t₁ ≤ℕ B
  iLt₁≤B = m≤n⊔m A (i L t₁)

  B≤N : B ≤ℕ N
  B≤N = m≤m⊔n B (i L' t₂)

  iL't₂≤N : i L' t₂ ≤ℕ N
  iL't₂≤N = m≤n⊔m B (i L' t₂)

  N₁≤B : N₁ ≤ℕ B
  N₁≤B = ≤ℕ-trans N₁≤A A≤B

  N₂≤B : N₂ ≤ℕ B
  N₂≤B = ≤ℕ-trans N₂≤A A≤B

  N₁≤N : N₁ ≤ℕ N
  N₁≤N = ≤ℕ-trans N₁≤B B≤N

  N₂≤N : N₂ ≤ℕ N
  N₂≤N = ≤ℕ-trans N₂≤B B≤N

  iLt₁≤N : i L t₁ ≤ℕ N
  iLt₁≤N = ≤ℕ-trans iLt₁≤B B≤N

  εt₁<dk : ε (suc t₁) < d
  εt₁<dk = ≤-<-trans (ε-suc≤ t₁) εt₁<d

  εt₂<dk : ε (suc t₂) < d
  εt₂<dk = ≤-<-trans (ε-suc≤ t₂) εt₂<d

  small₁a : ∀ n → i L t₁ ≤ℕ n → ∣ centre L n - reg L t₁ ∣ < ε (suc t₁)
  small₁a n iLt₁≤n =
    ≤-<-trans (centre-diff L (i L t₁) n (i L t₁) iLt₁≤n ≤ℕ-refl)
      (width-i L t₁)

  small₁ : ∀ n → i L t₁ ≤ℕ n → ∣ centre L n - reg L t₁ ∣ < d
  small₁ n iLt₁≤n = <-trans (small₁a n iLt₁≤n) εt₁<dk

  small₆w : ∀ n → i L' t₂ ≤ℕ n →
    ∣ reg L' t₂ - centre L' n ∣ ≤ width L' (i L' t₂)
  small₆w n iL't₂≤n =
    ≤-trans (≤-reflexive (sym (abs-swap (centre L' n) (reg L' t₂))))
      (centre-diff L' (i L' t₂) n (i L' t₂) iL't₂≤n ≤ℕ-refl)

  small₆a : ∀ n → i L' t₂ ≤ℕ n → ∣ reg L' t₂ - centre L' n ∣ < ε (suc t₂)
  small₆a n iL't₂≤n = ≤-<-trans (small₆w n iL't₂≤n) (width-i L' t₂)

  small₆ : ∀ n → i L' t₂ ≤ℕ n → ∣ reg L' t₂ - centre L' n ∣ < d
  small₆ n iL't₂≤n = <-trans (small₆a n iL't₂≤n) εt₂<dk

  small₃a : ∀ n → ∣ reg (f n) t₁ - reg (f n) T ∣ < ε (suc t₁)
  small₃a n = reg-reg (f n) t₁ t₁ T ≤ℕ-refl t₁≤T

  small₃ : ∀ n → ∣ reg (f n) t₁ - reg (f n) T ∣ < d
  small₃ n = <-trans (small₃a n) εt₁<dk

  small₄a : ∀ n → ∣ reg (f n) T - reg (f n) t₂ ∣ < ε (suc t₂)
  small₄a n =
    ≤-<-trans
      (≤-reflexive (abs-swap (reg (f n) T) (reg (f n) t₂)))
      (reg-reg (f n) t₂ t₂ T ≤ℕ-refl t₂≤T)

  small₄ : ∀ n → ∣ reg (f n) T - reg (f n) t₂ ∣ < d
  small₄ n = <-trans (small₄a n) εt₂<dk

  X1 : ∀ n → n ≥ N → ∣ centre L n - reg (f n) t₁ ∣ ≤ d + d
  X1 n n≥N =
    ≤-trans
      (tri-diff (centre L n) (reg L t₁) (reg (f n) t₁))
      (+-mono-≤ (<⇒≤ (small₁ n (≤ℕ-trans iLt₁≤N n≥N)))
                (≤-trans
                  (≤-reflexive (abs-swap (reg L t₁) (reg (f n) t₁)))
                  (<⇒≤ (b₁ n (≤ℕ-trans N₁≤N n≥N)))))

  X2 : ∀ n → ∣ reg (f n) t₁ - reg (f n) t₂ ∣ ≤ d + d
  X2 n =
    ≤-trans
      (tri-diff (reg (f n) t₁) (reg (f n) T) (reg (f n) t₂))
      (+-mono-≤ (<⇒≤ (small₃ n)) (<⇒≤ (small₄ n)))

  X3 : ∀ n → n ≥ N → ∣ reg (f n) t₂ - centre L' n ∣ ≤ d + d
  X3 n n≥N =
    ≤-trans
      (tri-diff (reg (f n) t₂) (reg L' t₂) (centre L' n))
      (+-mono-≤ (<⇒≤ (b₂ n (≤ℕ-trans N₂≤N n≥N)))
                (<⇒≤ (small₆ n (≤ℕ-trans iL't₂≤N n≥N))))

  Y1 : ∀ n → n ≥ N →
    ∣ centre L n - reg (f n) t₂ ∣ ≤ (d + d) + (d + d)
  Y1 n n≥N =
    ≤-trans
      (tri-diff (centre L n) (reg (f n) t₁) (reg (f n) t₂))
      (+-mono-≤ (X1 n n≥N) (X2 n))

  tail-sum : ∀ n → n ≥ N →
    ∣ centre L n - reg (f n) t₂ ∣ + ∣ reg (f n) t₂ - centre L' n ∣
      ≤ ((d + d) + (d + d)) + (d + d)
  tail-sum n n≥N = +-mono-≤ (Y1 n n≥N) (X3 n n≥N)

  combine : ∀ n → n ≥ N →
    ∣ centre L n - centre L' n ∣ ≤ ((d + d) + (d + d)) + (d + d)
  combine n n≥N =
    ≤-trans
      (tri-diff (centre L n) (reg (f n) t₂) (centre L' n))
      (tail-sum n n≥N)

  step : ∀ n → n ≥ N → ∣ centre L n - centre L' n ∣ < ε k
  step n n≥N = ≤-<-trans (combine n n≥N) (SixSixteenth.result ek 0<ek)

-- Regular convergence has a unique limit up to equivalence.
--
-- 正则收敛的极限在等价意义下唯一。
RegTendsto-unique : {f : ℕ → RealI} {L L' : RealI} →
  RegTendsto f L → RegTendsto f L' → L ≈ℝ L'
RegTendsto-unique {f} {L} {L'} c c' k =
  RegUniqLocal.N f L L' c c' k , RegUniqLocal.step f L L' c c' k

------------------------------------------------------------------------
-- Constant law
--
-- 常序列律

-- A constant sequence converges to its own value: the paired level works
-- for every index and the regular gap is exactly zero.
--
-- 常序列收敛到其自身：配对层对每个指标都适用，正则间隙恰为零。
RegTendsto-const : (c : RealI) → RegTendsto (λ _ → c) c
RegTendsto-const c d 0<d =
  layer d 0<d
    , (layer-bound d 0<d
      , zero
      , (λ n _ →
          subst (λ z → z < d)
            (sym (trans
              (cong ∣_∣ (+-inverseʳ (reg c (layer d 0<d))))
              (0≤p⇒∣p∣≡p {0ℚ} ≤-refl)))
            0<d))
