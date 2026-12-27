------------------------------------------------------------------------
-- Convergence read on regular representatives; other laws in `RegLimitLaws`
--
-- 正则代表上的收敛，其余定律在 `RegLimitLaws`
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.RegTendsto where

open import Data.Nat using (ℕ; zero; suc; _⊔_; _≥_; s≤s; z≤n)
  renaming (_≤_ to _≤ℕ_; _<_ to _<ℕ_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; n≤1+n; ≤-total)
  renaming (≤-trans to ≤ℕ-trans; ≤-refl to ≤ℕ-refl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _-_; _<_; _≤_; _+_; _*_; ∣_∣)
open import Data.Rational.Base using (positive)
open import Data.Rational.Properties using
  (≤-refl; +-identityʳ; +-mono-<; +-mono-≤; +-assoc; +-comm; <-trans; ≤-<-trans
  ; <⇒≤; *-identityʳ; *-monoʳ-<-pos; +-mono-<-≤; pos*pos⇒pos; positive⁻¹
  ; ∣p+q∣≤∣p∣+∣q∣)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; trans; subst)

open import Real using (ε; half; embed; embed-mono-≤; embed-mono-<; 0<embed)
open import Real.Archimedean using (ε-archimedean)
open import Real.IntervalEquiv using (centre; centre-diff; width)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (_+ℝ_)
open import Real.Interval.Budget using (0<halveQ)
open import Real.Interval.Complete using (CauchyR)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using
  (halveQ; two-half; half<1; tri-diff; recip-antitone; abs-swap; add-right
  ; strict-recip; pos-lt-double; 0<half)
open import Real.Interval.Node using (centre-add)
open import Real.Interval.Rational using (sub-add; diff-chain)
open import Real.Interval.RegularRep using (reg; i; width-i; reg-reg)

-- The regular level paired with a tolerance: a depth whose own `ε` is
-- already below the tolerance, so the level-dependent width of any
-- representative is absorbed before the tolerance is spent.
--
-- 与容差配对的正则层：该层自身的 `ε` 已低于容差，故代表的层相关宽度
-- 在容差用尽之前就被吸收。
layer : (d : ℚ) (0<d : 0ℚ < d) → ℕ
layer d 0<d = proj₁ (ε-archimedean d 0<d)

-- The paired level meets the tolerance.
--
-- 所配的层满足容差。
layer-bound : (d : ℚ) (0<d : 0ℚ < d) → ε (layer d 0<d) < d
layer-bound d 0<d = proj₂ (ε-archimedean d 0<d)

-- Convergence is read on regular representatives at the paired level:
-- past some index, every regular value stays within the tolerance of
-- the limit's regular value. Quantifying the tolerance removes the fixed
-- `ε k`, so the regular width is spent inside the tolerance.
--
-- 收敛在配对层上读正则代表：自某指标起，每个正则值都落在极限正则值的
-- 容差之内。量词化容差去掉了固定的 `ε k`，正则宽度因此在容差之内被花掉。
RegTendsto : (ℕ → RealI) → RealI → Set
RegTendsto f L =
  ∀ (d : ℚ) (0<d : 0ℚ < d) →
    Σ ℕ (λ t → (ε t < d) ×
      Σ ℕ (λ N → ∀ n → n ≥ N → ∣ reg (f n) t - reg L t ∣ < d))

-- Halving a positive rational strictly decreases it.
--
-- 正有理数取半严格变小。
halveQ-lt : (x : ℚ) → 0ℚ < x → halveQ x < x
halveQ-lt x 0<x =
  subst (λ z → x * half < z) (*-identityʳ x)
    (*-monoʳ-<-pos x {{positive 0<x}} half<1)

-- Three successive halvings, the tolerance margin used by the
-- representative-invariance argument.
--
-- 三次连续取半：代表不变性论证所用的容差余量。
eighth : ℚ → ℚ
eighth d = halveQ (halveQ (halveQ d))

-- The eighth of a positive tolerance is positive.
--
-- 正容差的八分之一为正。
0<eighth : (d : ℚ) → 0ℚ < d → 0ℚ < eighth d
0<eighth d 0<d = 0<halveQ (0<halveQ (0<halveQ 0<d))

-- Two successive halvings of a positive tolerance stay below it.
--
-- 正容差连续取半两次仍小于自身。
halveQ²<d : (d : ℚ) → 0ℚ < d → halveQ (halveQ d) < d
halveQ²<d d 0<d =
  <-trans (halveQ-lt (halveQ d) (0<halveQ 0<d)) (halveQ-lt d 0<d)

-- The eighth of a positive tolerance stays below it.
--
-- 正容差的八分之一小于自身。
eighth<d : (d : ℚ) → 0ℚ < d → eighth d < d
eighth<d d 0<d =
  <-trans (halveQ-lt (halveQ (halveQ d)) (0<halveQ (0<halveQ 0<d)))
          (halveQ²<d d 0<d)

-- The reassociation behind the four-eighths bound.
--
-- 四个八分之一之界背后的重新结合。
four-reassoc : (d : ℚ) →
  halveQ (halveQ d) + (halveQ (halveQ d) + (halveQ (halveQ d) + halveQ (halveQ d)))
    ≡ (halveQ (halveQ d) + halveQ (halveQ d)) + (halveQ (halveQ d) + halveQ (halveQ d))
four-reassoc d = sym (+-assoc (halveQ (halveQ d)) (halveQ (halveQ d))
                              (halveQ (halveQ d) + halveQ (halveQ d)))

-- Four copies of the halved tolerance add back to the tolerance.
--
-- 半容差的四份相加回到原容差。
four-double : (d : ℚ) →
  (halveQ (halveQ d) + halveQ (halveQ d)) + (halveQ (halveQ d) + halveQ (halveQ d))
    ≡ d
four-double d =
  trans (cong₂ _+_ (two-half (halveQ d)) (two-half (halveQ d))) (two-half d)

-- The eighth sits below the quarter.
--
-- 八分之一低于四分之一。
eighth<k : (d : ℚ) → 0ℚ < d → eighth d < halveQ (halveQ d)
eighth<k d 0<d = halveQ-lt (halveQ (halveQ d)) (0<halveQ (0<halveQ 0<d))

-- Four eighths of a tolerance still lie below it: the three bridge
-- terms plus the tail term are paid from the same eighths.
--
-- 容差的四个八分之一之和仍低于容差：三项桥加上尾项由同一批八分之一
-- 支付。
four-eighth< : (d : ℚ) → 0ℚ < d →
  eighth d + (eighth d + (eighth d + eighth d)) < d
four-eighth< d 0<d =
  subst (λ z → eighth d + (eighth d + (eighth d + eighth d)) < z)
    (trans (four-reassoc d) (four-double d))
    (+-mono-< (eighth<k d 0<d)
      (+-mono-< (eighth<k d 0<d)
        (+-mono-< (eighth<k d 0<d) (eighth<k d 0<d))))

-- Successor tolerances are no larger than the preceding ones.
--
-- 后继容差不大于前一层的容差。
ε-suc≤ : ∀ t → ε (suc t) ≤ ε t
ε-suc≤ t = recip-antitone (0<embed t) (embed-mono-≤ (n≤1+n (suc t)))

-- A successor tolerance stays below any budget the tolerance itself lies
-- below.
--
-- 后继容差低于该容差自身所低于的任何预算。
ε-suc< : (t : ℕ) (e : ℚ) → ε t < e → ε (suc t) < e
ε-suc< t e εt<e = ≤-<-trans (ε-suc≤ t) εt<e

-- One precision step is strictly below the previous one.
--
-- 精度序列的下一步严格低于上一步。
ε-suc-strict : (t : ℕ) → ε (suc t) < ε t
ε-suc-strict t =
  strict-recip (embed (suc t)) (embed (suc (suc t))) (0<embed t)
    (embed-mono-< {m = suc t} {n = suc (suc t)} ≤ℕ-refl)

-- The far half of the bridge: a centre gap plus one width.
--
-- 桥的远半段：一个中心间隙加一份宽度。
bridge-right : (L L' : RealI) (t m : ℕ) →
  i L' t ≤ℕ m →
  ∣ centre L m - centre L' m ∣ < ε (suc t) →
  ∣ centre L m - reg L' t ∣ < ε (suc t) + ε (suc t)
bridge-right L L' t m iL'm gap =
  ≤-<-trans (tri-diff (centre L m) (centre L' m) (reg L' t))
    (+-mono-< gap
      (≤-<-trans (centre-diff L' (i L' t) m (i L' t) iL'm ≤ℕ-refl)
                 (width-i L' t)))

-- The regular values of two equivalent reals differ by three successor
-- tolerances: two widths at the paired level plus one centre gap.
--
-- 两个等价实数的正则值相差三个后继容差：配对层上的两份宽度加一个中心
-- 间隙。
bridge : (L L' : RealI) (t m : ℕ) →
  i L t ≤ℕ m → i L' t ≤ℕ m →
  ∣ centre L m - centre L' m ∣ < ε (suc t) →
  ∣ reg L t - reg L' t ∣ < ε (suc t) + (ε (suc t) + ε (suc t))
bridge L L' t m iLm iL'm gap =
  ≤-<-trans (tri-diff (reg L t) (centre L m) (reg L' t))
    (+-mono-<
      (≤-<-trans (centre-diff L (i L t) (i L t) m ≤ℕ-refl iLm) (width-i L t))
      (bridge-right L L' t m iL'm gap))

-- Two terms under their budgets add up under the sum of the budgets.
--
-- 两项各自低于预算时，其和低于预算之和。
step-shift : (x y z e : ℚ) →
  ∣ x - y ∣ < e → ∣ y - z ∣ < e + (e + e) →
  ∣ x - z ∣ < e + (e + (e + e))
step-shift x y z e x<e y<e =
  ≤-<-trans (tri-diff x y z) (+-mono-< x<e y<e)

-- Invariance of the notion under equivalent limits: replacing the limit
-- by an equivalent real keeps convergence, because the two regular
-- values differ by three successor tolerances while the tail term is
-- paid from an eighth.
--
-- 该概念在等价极限下不变：把极限换成等价实数仍收敛，因为两个正则值
-- 相差三个后继容差，而尾项由一个八分之一支付。
module RegTendsto-≈-local
  (f : ℕ → RealI) (L L' : RealI) (L≈L' : L ≈ℝ L')
  (c : RegTendsto f L) (d : ℚ) (0<d : 0ℚ < d) where

  e : ℚ
  e = eighth d

  0<e : 0ℚ < e
  0<e = 0<eighth d 0<d

  inner : Σ ℕ (λ t → (ε t < e) ×
    Σ ℕ (λ N → ∀ n → n ≥ N → ∣ reg (f n) t - reg L t ∣ < e))
  inner = c e 0<e

  t : ℕ
  t = proj₁ inner

  εt<e : ε t < e
  εt<e = proj₁ (proj₂ inner)

  N : ℕ
  N = proj₁ (proj₂ (proj₂ inner))

  f-bound : ∀ n → n ≥ N → ∣ reg (f n) t - reg L t ∣ < e
  f-bound = proj₂ (proj₂ (proj₂ inner))

  eqAt : Σ ℕ (λ N₀ → ∀ n → n ≥ N₀ → ∣ centre L n - centre L' n ∣ < ε (suc t))
  eqAt = L≈L' (suc t)

  N₀ : ℕ
  N₀ = proj₁ eqAt

  eq-bound : ∀ n → n ≥ N₀ → ∣ centre L n - centre L' n ∣ < ε (suc t)
  eq-bound = proj₂ eqAt

  m : ℕ
  m = N₀ ⊔ i L t ⊔ i L' t

  N₀≤m : N₀ ≤ℕ m
  N₀≤m = ≤ℕ-trans (m≤m⊔n N₀ (i L t)) (m≤m⊔n (N₀ ⊔ i L t) (i L' t))

  iLm : i L t ≤ℕ m
  iLm = ≤ℕ-trans (m≤n⊔m N₀ (i L t)) (m≤m⊔n (N₀ ⊔ i L t) (i L' t))

  iL'm : i L' t ≤ℕ m
  iL'm = m≤n⊔m (N₀ ⊔ i L t) (i L' t)

  gap : ∣ centre L m - centre L' m ∣ < ε (suc t)
  gap = eq-bound m N₀≤m

  bridge< : ∣ reg L t - reg L' t ∣ < ε (suc t) + (ε (suc t) + ε (suc t))
  bridge< = bridge L L' t m iLm iL'm gap

  εsuc<e : ε (suc t) < e
  εsuc<e = ε-suc< t e εt<e

  bridge<e : ∣ reg L t - reg L' t ∣ < e + (e + e)
  bridge<e = <-trans bridge< (+-mono-< εsuc<e (+-mono-< εsuc<e εsuc<e))

  step : ∀ n → n ≥ N → ∣ reg (f n) t - reg L' t ∣ < d
  step n n≥N =
    <-trans
      (step-shift (reg (f n) t) (reg L t) (reg L' t) e
        (f-bound n n≥N) bridge<e)
      (four-eighth< d 0<d)
  result : Σ ℕ (λ t → (ε t < d) ×
    Σ ℕ (λ N → ∀ n → n ≥ N → ∣ reg (f n) t - reg L' t ∣ < d))
  result = t , <-trans εt<e (eighth<d d 0<d) , N , step

-- Convergence is invariant under replacing the limit by an equivalent
-- real.
--
-- 收敛性在把极限换成等价实数时不变。
RegTendsto-≈ : {f : ℕ → RealI} {L L' : RealI} →
  L ≈ℝ L' → RegTendsto f L → RegTendsto f L'
RegTendsto-≈ {f} {L} {L'} L≈L' c d 0<d =
  RegTendsto-≈-local.result f L L' L≈L' c d 0<d

------------------------------------------------------------------------
-- Widening the regular level
--
-- 放宽正则层

-- Two regular values of the same real at different levels differ by one
-- successor tolerance at the lower level.
--
-- 同一实数在两个不同层上的正则值相差低层的一个后继容差。
reg-close : (r : RealI) (k a : ℕ) → k ≤ℕ a →
  ∣ reg r a - reg r k ∣ < ε (suc k)
reg-close r k a k≤a = reg-reg r k a k k≤a ≤ℕ-refl

-- The width at a regular level stays below any budget already paid by the
-- successor tolerance.
--
-- 正则层上的宽度低于任何已由后继容差支付的预算。
width-i< : (r : RealI) (t : ℕ) (e : ℚ) → ε (suc t) < e → width r (i r t) < e
width-i< r t e εsuc<e = <-trans (width-i r t) εsuc<e

-- The same gap, with the comparison level chosen by the caller: whichever
-- of the two levels is lower pays a tolerance that the caller already
-- knows to lie below the budget.
--
-- 同一个差距，比较层由调用方决定：两层中较低的那个付出调用方已知低于
-- 预算的容差。
reg-shift< : (r : RealI) (t t₀ : ℕ) (e : ℚ) →
  ε t < e → ε t₀ < e → ∣ reg r t - reg r t₀ ∣ < e
reg-shift< r t t₀ e εt<e εt₀<e with ≤-total t₀ t
... | inj₁ t₀≤t =
  <-trans (reg-reg r t₀ t t₀ t₀≤t ≤ℕ-refl) (ε-suc< t₀ e εt₀<e)
... | inj₂ t≤t₀ =
  <-trans (reg-reg r t t t₀ ≤ℕ-refl t≤t₀) (ε-suc< t e εt<e)

-- The tail of a convergent family is free at any level whose own tolerance
-- is already below the budget: paying two additional tolerances recovers
-- the level chosen by the caller.
--
-- 收敛族的尾部在任意层上都是自由的，只要该层自身的容差已低于预算：
-- 多付两个容差就能把层换成调用方指定的那一层。
RegTendsto-widen : {f : ℕ → RealI} {L : RealI} → RegTendsto f L →
  (e : ℚ) → 0ℚ < e → (t : ℕ) → ε t < e →
  Σ ℕ (λ N → ∀ n → n ≥ N →
    ∣ reg (f n) t - reg L t ∣ < e + (e + e))
RegTendsto-widen {f} {L} c e 0<e t εt<e =
  N₀ , step
  where
  inner = c e 0<e
  t₀ = proj₁ inner
  εt₀<e = proj₁ (proj₂ inner)
  N₀ = proj₁ (proj₂ (proj₂ inner))
  tail = proj₂ (proj₂ (proj₂ inner))

  first<e : ∀ n → ∣ reg (f n) t - reg (f n) t₀ ∣ < e
  first<e n = reg-shift< (f n) t t₀ e εt<e εt₀<e

  last<e : ∣ reg L t₀ - reg L t ∣ < e
  last<e = subst (λ z → z < e) (abs-swap (reg L t) (reg L t₀))
                 (reg-shift< L t t₀ e εt<e εt₀<e)

  middle< : ∀ n → n ≥ N₀ → ∣ reg (f n) t₀ - reg L t ∣ < e + e
  middle< n n≥N₀ =
    ≤-<-trans (tri-diff (reg (f n) t₀) (reg L t₀) (reg L t))
      (+-mono-< (tail n n≥N₀) last<e)

  step : ∀ n → n ≥ N₀ →
    ∣ reg (f n) t - reg L t ∣ < e + (e + e)
  step n n≥N₀ =
    ≤-<-trans (tri-diff (reg (f n) t) (reg (f n) t₀) (reg L t))
      (+-mono-< (first<e n) (middle< n n≥N₀))

-- The absolute difference of two sums is bounded by the two summand
-- differences.
--
-- 两个和之差的绝对值受两项各自之差控制。
sup-le : (ρ σ τ υ : ℚ) →
  ∣ (ρ + σ) - (τ + υ) ∣ ≤ ∣ ρ - τ ∣ + ∣ σ - υ ∣
sup-le ρ σ τ υ =
  subst (λ z → ∣ z ∣ ≤ ∣ ρ - τ ∣ + ∣ σ - υ ∣)
    (sym (sub-add ρ σ τ υ))
    (add-right {a = ρ - τ} {b = σ - υ} ≤-refl ≤-refl)

-- A positive tolerance is no larger than its double.
--
-- 正容差不超过它的两倍。
e≤2e : (e : ℚ) → 0ℚ < e → e ≤ e + e
e≤2e e 0<e =
  subst (λ z → z ≤ e + e) (+-identityʳ e)
    (+-mono-≤ (≤-refl {e}) (<⇒≤ 0<e))

------------------------------------------------------------------------
-- Subsequences
--
-- 子序列

-- A strictly increasing reindexing never moves an index down.
--
-- 严格增的重编号不会把下标变低。
φ≥id : (φ : ℕ → ℕ) → (∀ n → φ n <ℕ φ (suc n)) → ∀ n → n ≤ℕ φ n
φ≥id φ mono zero    = z≤n
φ≥id φ mono (suc n) =
  ≤ℕ-trans (s≤s (φ≥id φ mono n)) (mono n)

-- The tail witness pulled back along a strictly increasing reindexing.
--
-- 沿严格增重编号拉回的尾部见证。
subseq-witness : (f : ℕ → RealI) (L : RealI) (d : ℚ) →
  Σ ℕ (λ t → ε t < d × Σ ℕ (λ N → ∀ n → n ≥ N →
    ∣ reg (f n) t - reg L t ∣ < d)) →
  (φ : ℕ → ℕ) → (∀ n → φ n <ℕ φ (suc n)) →
  Σ ℕ (λ t → ε t < d × Σ ℕ (λ N → ∀ n → n ≥ N →
    ∣ reg (f (φ n)) t - reg L t ∣ < d))
subseq-witness f L d (t , εt<d , N , tail) φ mono =
  t , εt<d , N , (λ m m≥N → tail (φ m) (≤ℕ-trans m≥N (φ≥id φ mono m)))

-- Convergence survives a strictly increasing reindexing: the tail witness is
-- pulled back along the reindexing, and a monotone reindexing never lands
-- below the index it started from.
--
-- 收敛在严格增的重编号下保持：尾部见证沿重编号拉回，而单调重编号不会落
-- 到出发下标之下。
RegTendsto-subseq : {f : ℕ → RealI} {L : RealI} → RegTendsto f L →
  (φ : ℕ → ℕ) → (∀ n → φ n <ℕ φ (suc n)) →
  RegTendsto (λ n → f (φ n)) L
RegTendsto-subseq {f} {L} c φ mono d 0<d =
  subseq-witness f L d (c d 0<d) φ mono

------------------------------------------------------------------------
-- Addition
--
-- 加法

-- The tail bound of a sum, assembled from the two summand bounds at a common
-- level. The budget `X` is a parameter so that the four-fold sum appears once
-- in the statement rather than being rebuilt inside the proof.
--
-- 和序列的尾部界，由两个加项在同一层上的界装配而成。预算 `X` 作为形参，
-- 于是四份之和在陈述里只出现一次，不必在证明体内重建。
RegTendsto-add-step :
  (f g : ℕ → RealI) (L M : RealI) (t : ℕ) (e X : ℚ) →
  0ℚ < e → ε t < e → X ≡ (e + e) + (e + e) →
  RegTendsto f L → RegTendsto g M →
  Σ ℕ (λ N → ∀ n → n ≥ N →
    ∣ reg (f n +ℝ g n) t - reg (L +ℝ M) t ∣ < X + ((X + X) + X))
RegTendsto-add-step f g L M t e X 0<e εt<e X≡ee cf cg = NF ⊔ NG , step
  where
  ee = e + e
  εsuc<e = ≤-<-trans (ε-suc≤ t) εt<e

  3e<ee : e + ee < ee + ee
  3e<ee = +-mono-<-≤ (pos-lt-double e 0<e) (≤-refl {ee})

  3e<X : e + ee < X
  3e<X = subst (λ z → e + ee < z) (sym X≡ee) 3e<ee

  3e<X' : ee + e < X
  3e<X' = subst (λ z → z < X) (+-comm e ee) 3e<X

  cF = RegTendsto-widen cf e 0<e t εt<e
  cG = RegTendsto-widen cg e 0<e t εt<e
  NF = proj₁ cF
  NG = proj₁ cG
  tailF = proj₂ cF
  tailG = proj₂ cG
  NF≤N = m≤m⊔n NF NG
  NG≤N = m≤n⊔m NF NG

  A : ℕ → ℚ
  A n = reg (f n +ℝ g n) t
  P : ℕ → ℚ
  P n = reg (f n) t + reg (g n) t
  B : ℚ
  B = reg (L +ℝ M) t
  Q : ℚ
  Q = reg L t + reg M t

  j₁ : ℕ → ℕ
  j₁ n = i (f n +ℝ g n) t ⊔ i (f n) t ⊔ i (g n) t
  j₂ : ℕ
  j₂ = i (L +ℝ M) t ⊔ i L t ⊔ i M t

  iA≤j₁ : ∀ n → i (f n +ℝ g n) t ≤ℕ j₁ n
  iA≤j₁ n =
    ≤ℕ-trans (m≤m⊔n (i (f n +ℝ g n) t) (i (f n) t))
             (m≤m⊔n (i (f n +ℝ g n) t ⊔ i (f n) t) (i (g n) t))

  iF≤j₁ : ∀ n → i (f n) t ≤ℕ j₁ n
  iF≤j₁ n =
    ≤ℕ-trans (m≤n⊔m (i (f n +ℝ g n) t) (i (f n) t))
             (m≤m⊔n (i (f n +ℝ g n) t ⊔ i (f n) t) (i (g n) t))

  iG≤j₁ : ∀ n → i (g n) t ≤ℕ j₁ n
  iG≤j₁ n = m≤n⊔m (i (f n +ℝ g n) t ⊔ i (f n) t) (i (g n) t)

  iB≤j₂ : i (L +ℝ M) t ≤ℕ j₂
  iB≤j₂ =
    ≤ℕ-trans (m≤m⊔n (i (L +ℝ M) t) (i L t))
             (m≤m⊔n (i (L +ℝ M) t ⊔ i L t) (i M t))

  iL≤j₂ : i L t ≤ℕ j₂
  iL≤j₂ =
    ≤ℕ-trans (m≤n⊔m (i (L +ℝ M) t) (i L t))
             (m≤m⊔n (i (L +ℝ M) t ⊔ i L t) (i M t))

  iM≤j₂ : i M t ≤ℕ j₂
  iM≤j₂ = m≤n⊔m (i (L +ℝ M) t ⊔ i L t) (i M t)

  A-gap : ∀ n → ∣ A n - centre (f n +ℝ g n) (j₁ n) ∣ < e
  A-gap n =
    ≤-<-trans (centre-diff (f n +ℝ g n) (i (f n +ℝ g n) t)
                  (i (f n +ℝ g n) t) (j₁ n) ≤ℕ-refl (iA≤j₁ n))
               (width-i< (f n +ℝ g n) t e εsuc<e)

  f-gap : ∀ n → ∣ centre (f n) (j₁ n) - reg (f n) t ∣ < e
  f-gap n =
    subst (λ z → z < e) (sym (abs-swap (centre (f n) (j₁ n)) (reg (f n) t)))
      (≤-<-trans (centre-diff (f n) (i (f n) t) (i (f n) t) (j₁ n)
                    ≤ℕ-refl (iF≤j₁ n))
                 (width-i< (f n) t e εsuc<e))

  g-gap : ∀ n → ∣ centre (g n) (j₁ n) - reg (g n) t ∣ < e
  g-gap n =
    subst (λ z → z < e) (sym (abs-swap (centre (g n) (j₁ n)) (reg (g n) t)))
      (≤-<-trans (centre-diff (g n) (i (g n) t) (i (g n) t) (j₁ n)
                    ≤ℕ-refl (iG≤j₁ n))
                 (width-i< (g n) t e εsuc<e))

  C-P : ∀ n → ∣ centre (f n +ℝ g n) (j₁ n) - P n ∣ < ee
  C-P n =
    subst (λ z → ∣ z - P n ∣ < ee) (sym (centre-add (f n) (g n) (j₁ n)))
      (≤-<-trans (sup-le (centre (f n) (j₁ n)) (centre (g n) (j₁ n))
                          (reg (f n) t) (reg (g n) t))
        (+-mono-< (f-gap n) (g-gap n)))

  AP-mid : ∀ n → ∣ A n - P n ∣ < e + ee
  AP-mid n =
    ≤-<-trans (tri-diff (A n) (centre (f n +ℝ g n) (j₁ n)) (P n))
      (+-mono-< (A-gap n) (C-P n))

  AP<X : ∀ n → ∣ A n - P n ∣ < X
  AP<X n = <-trans (AP-mid n) 3e<X

  PQ-mid : ∀ n → n ≥ NF ⊔ NG → ∣ P n - Q ∣ < (e + ee) + (e + ee)
  PQ-mid n n≥N =
    ≤-<-trans (sup-le (reg (f n) t) (reg (g n) t) (reg L t) (reg M t))
      (+-mono-< (tailF n (≤ℕ-trans NF≤N n≥N))
                (tailG n (≤ℕ-trans NG≤N n≥N)))

  PQ<XX : ∀ n → n ≥ NF ⊔ NG → ∣ P n - Q ∣ < X + X
  PQ<XX n n≥N = <-trans (PQ-mid n n≥N) (+-mono-< 3e<X 3e<X)

  L-gap : ∣ centre L j₂ - reg L t ∣ < e
  L-gap =
    subst (λ z → z < e) (sym (abs-swap (centre L j₂) (reg L t)))
      (≤-<-trans (centre-diff L (i L t) (i L t) j₂ ≤ℕ-refl iL≤j₂)
                 (width-i< L t e εsuc<e))

  M-gap : ∣ centre M j₂ - reg M t ∣ < e
  M-gap =
    subst (λ z → z < e) (sym (abs-swap (centre M j₂) (reg M t)))
      (≤-<-trans (centre-diff M (i M t) (i M t) j₂ ≤ℕ-refl iM≤j₂)
                 (width-i< M t e εsuc<e))

  Q-C : ∣ Q - centre (L +ℝ M) j₂ ∣ < ee
  Q-C =
    subst (λ z → ∣ Q - z ∣ < ee) (sym (centre-add L M j₂))
      (subst (λ z → z < ee) (sym (abs-swap Q (centre L j₂ + centre M j₂)))
        (≤-<-trans (sup-le (centre L j₂) (centre M j₂) (reg L t) (reg M t))
          (+-mono-< L-gap M-gap)))

  B-gap : ∣ centre (L +ℝ M) j₂ - B ∣ < e
  B-gap =
    subst (λ z → z < e)
      (sym (abs-swap (centre (L +ℝ M) j₂) (centre (L +ℝ M) (i (L +ℝ M) t))))
      (≤-<-trans (centre-diff (L +ℝ M) (i (L +ℝ M) t)
                    (i (L +ℝ M) t) j₂ ≤ℕ-refl iB≤j₂)
                 (width-i< (L +ℝ M) t e εsuc<e))

  QB-mid : ∣ Q - B ∣ < ee + e
  QB-mid =
    ≤-<-trans (tri-diff Q (centre (L +ℝ M) j₂) B)
      (+-mono-< Q-C B-gap)

  QB<X : ∣ Q - B ∣ < X
  QB<X = <-trans QB-mid 3e<X'

  P-B : ∀ n → n ≥ NF ⊔ NG → ∣ P n - B ∣ < (X + X) + X
  P-B n n≥N =
    ≤-<-trans (tri-diff (P n) Q B)
      (+-mono-< (PQ<XX n n≥N) QB<X)

  A-B : ∀ n → n ≥ NF ⊔ NG → ∣ A n - B ∣ < X + ((X + X) + X)
  A-B n n≥N =
    ≤-<-trans (tri-diff (A n) (P n) B)
      (+-mono-< (AP<X n) (P-B n n≥N))

  step : ∀ n → n ≥ NF ⊔ NG →
    ∣ reg (f n +ℝ g n) t - reg (L +ℝ M) t ∣ < X + ((X + X) + X)
  step n n≥N = A-B n n≥N

-- Addition of convergent families, read on regular representatives.
--
-- 收敛族的加法，按正则代表读出。
RegTendsto-add : {f g : ℕ → RealI} {L M : RealI} →
  RegTendsto f L → RegTendsto g M →
  RegTendsto (λ n → f n +ℝ g n) (L +ℝ M)
RegTendsto-add {f} {g} {L} {M} cf cg d 0<d = t , εt<d , N , step
  where
  q = halveQ (halveQ d)
  0<q = 0<halveQ (0<halveQ 0<d)
  q<d = halveQ²<d d 0<d

  e = eighth q
  0<e = 0<eighth q 0<q
  e<q = <-trans (eighth<k q 0<q) (halveQ²<d q 0<q)
  e<d = <-trans e<q q<d

  arch = ε-archimedean e 0<e
  t = proj₁ arch
  εt<e = proj₂ arch
  εt<d = <-trans εt<e e<d

  X = (e + e) + (e + e)

  ee≡ : e + e ≡ halveQ (halveQ q)
  ee≡ = two-half (halveQ (halveQ q))

  X≡hq : X ≡ halveQ q
  X≡hq = trans (cong₂ _+_ ee≡ ee≡) (two-half (halveQ q))

  X2≡q : X + X ≡ q
  X2≡q = trans (cong₂ _+_ X≡hq X≡hq) (two-half q)

  X4≡h : (X + X) + (X + X) ≡ halveQ d
  X4≡h = trans (cong₂ _+_ X2≡q X2≡q) (two-half (halveQ d))

  W≡Y : X + ((X + X) + X) ≡ (X + (X + X)) + X
  W≡Y = sym (+-assoc X (X + X) X)

  Y≡Z : (X + (X + X)) + X ≡ ((X + X) + X) + X
  Y≡Z = cong (_+ X) (sym (+-assoc X X X))

  Z≡X4 : ((X + X) + X) + X ≡ (X + X) + (X + X)
  Z≡X4 = +-assoc (X + X) X X

  W≡X4 : X + ((X + X) + X) ≡ (X + X) + (X + X)
  W≡X4 = subst (λ z → X + ((X + X) + X) ≡ z) Z≡X4 (trans W≡Y Y≡Z)

  W≡hq : X + ((X + X) + X) ≡ halveQ d
  W≡hq = trans W≡X4 X4≡h

  W<d : X + ((X + X) + X) < d
  W<d = subst (λ z → z < d) (sym W≡hq) (halveQ-lt d 0<d)

  c = RegTendsto-add-step f g L M t e X 0<e εt<e refl cf cg
  N = proj₁ c
  tail = proj₂ c

  step : ∀ n → n ≥ N →
    ∣ reg (f n +ℝ g n) t - reg (L +ℝ M) t ∣ < d
  step n n≥N = <-trans (tail n n≥N) W<d

------------------------------------------------------------------------
-- The Cauchy property carried by convergence
--
-- 收敛所携带的柯西性质

-- Convergence at regular levels already carries the Cauchy property: the two
-- tail values are compared through the limit at one level, and two tolerances
-- of `d * half` are absorbed by `d`.
--
-- 正则层上的收敛已经携带柯西性质：两个尾值经由同一层上的极限比较，
-- 两个 d * half 的容差被 d 吸收。
CauchyR-of-RegTendsto : {f : ℕ → RealI} {L : RealI} → RegTendsto f L → CauchyR f
CauchyR-of-RegTendsto {f} {L} rt d 0<d =
  let 0<e : 0ℚ < d * half
      0<e = positive⁻¹ (d * half)
              {{pos*pos⇒pos d {{positive 0<d}} half {{positive 0<half}}}}
      t = proj₁ (rt (d * half) 0<e)
      εt<e = proj₁ (proj₂ (rt (d * half) 0<e))
      N = proj₁ (proj₂ (proj₂ (rt (d * half) 0<e)))
      h = proj₂ (proj₂ (proj₂ (rt (d * half) 0<e)))
      εt<d : ε t < d
      εt<d = <-trans εt<e (halveQ-lt d 0<d)
  in t , εt<d , N , λ n m n≥N m≥N →
    let p = reg (f n) t
        q = reg L t
        r = reg (f m) t
        h1 : ∣ p - q ∣ < d * half
        h1 = h n n≥N
        h2 : ∣ r - q ∣ < d * half
        h2 = h m m≥N
        h2' : ∣ q - r ∣ < d * half
        h2' = subst (λ z → z < d * half) (abs-swap r q) h2
        tri : ∣ p - r ∣ ≤ ∣ p - q ∣ + ∣ q - r ∣
        tri = subst (λ z → ∣ z ∣ ≤ ∣ p - q ∣ + ∣ q - r ∣)
                    (diff-chain p q r)
                    (∣p+q∣≤∣p∣+∣q∣ (p - q) (q - r))
        lt = +-mono-< h1 h2'
    in subst (λ z → ∣ p - r ∣ < z) (two-half d) (≤-<-trans tri lt)
