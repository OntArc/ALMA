------------------------------------------------------------------------
-- Multiplication of convergent families on regular representatives
--
-- 正则代表上收敛族的乘法
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.RegTendstoMul where

open import Data.Nat using (ℕ; zero; suc; _⊔_; _≥_)
  renaming (_≤_ to _≤ℕ_; _*_ to _ℕ*_; _+_ to _ℕ+_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; m≤m+n)
  renaming (≤-trans to ≤ℕ-trans; ≤-refl to ≤ℕ-refl; +-identityʳ to ℕ+-≡-identityʳ)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _-_; _<_; _≤_; _+_; _*_; _÷_; ∣_∣)
open import Data.Rational.Base using (nonNegative)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; ≤-<-trans; <-trans; <⇒≤; *-comm; *-identityˡ
  ; *-identityʳ; *-zeroˡ; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; ∣p+q∣≤∣p∣+∣q∣
  ; ∣p*q∣≡∣p∣*∣q∣; +-mono-≤; 0≤∣p∣; +-comm; +-identityʳ; +-assoc; *-assoc
  ; *-distribʳ-+)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; trans; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1; sub-zero)
open import Real using (ε; embed; 0<ε)
open import Real.Archimedean using (ε-≤-1; le-add-right; rat-shrink)
open import Real.IntervalEquiv using (centre; centre-diff; width)
open import Real.Interval using (RealI)
open import Real.Interval.Kit using (tri-diff; abs-swap)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Core using (centre-*ℝ≤; centre-mag; telesc2)
open import Real.Interval.Node using (0≤width-n; mul-nonNeg)
open import Real.Interval.OrderLaws using (width-dec; ÷2≤)
open import Real.Interval.Rational using (0≤sum)
open import Real.Interval.RegularRep using (reg; i)
open import Real.Interval.RegLimitLaws using (RegTendsto-const)
open import Real.Interval.RegTendsto using
  (RegTendsto; RegTendsto-widen; width-i<; ε-suc<; ε-suc-strict)
open import Real.Interval.Reasoning

-- Splitting the difference of products.
--
-- 乘积之差的拆分。
prod-diff-lhs : ∀ a a' b b' → ∣ a * b - a' * b' ∣ ≤ (∣ b * (a - a') ∣ + ∣ a' * (b - b') ∣)
prod-diff-lhs a a' b b' =
  ≤-trans (≤-reflexive (cong ∣_∣ (telesc2 a a' b b')))
          (∣p+q∣≤∣p∣+∣q∣ (b * (a - a')) (a' * (b - b')))

-- The same split with the absolute values pulled out.
--
-- 同一拆分，把绝对值提到乘积之外。
prod-diff-raw : ∀ a a' b b' → ∣ a * b - a' * b' ∣ ≤ (∣ b ∣ * ∣ a - a' ∣ + ∣ a' ∣ * ∣ b - b' ∣)
prod-diff-raw a a' b b' =
  ≤-trans (prod-diff-lhs a a' b b')
    (+-mono-≤ (≤-reflexive (∣p*q∣≡∣p∣*∣q∣ b (a - a')))
              (≤-reflexive (∣p*q∣≡∣p∣*∣q∣ a' (b - b'))))

-- Regular representatives are bounded.
--
-- 正则代表有界。
reg-mag : (r : RealI) → Σ ℚ (λ B → 0ℚ ≤ B × (∀ t → ∣ reg r t ∣ ≤ B))
reg-mag r =
  proj₁ (centre-mag r) , proj₁ (proj₂ (centre-mag r))
  , (λ t → proj₂ (proj₂ (centre-mag r)) (i r t))

-- Two bounded factors bound their product.
--
-- 两个有界因子给出乘积之界。
prod-bound : (wf wg e : ℚ) → 0ℚ ≤ wg → wf ≤ e → wg ≤ e → 0ℚ ≤ e → wf * wg ≤ e * e
prod-bound wf wg e 0≤wg wf≤e wg≤e 0≤e =
  ≤-trans (*-monoʳ-≤-nonNeg wg {{nonNegative 0≤wg}} wf≤e)
          (*-monoˡ-≤-nonNeg e {{nonNegative 0≤e}} wg≤e)

-- A square of a factor below one stays below the factor.
--
-- 小于一的因子的平方仍低于该因子。
sq≤ : (e : ℚ) → 0ℚ ≤ e → e ≤ 1ℚ → e * e ≤ e
sq≤ e 0≤e e≤1 =
  ≤-trans (*-monoˡ-≤-nonNeg e {{nonNegative 0≤e}} e≤1)
          (≤-reflexive (*-identityʳ e))

-- The product of two small factors is small.
--
-- 两个小因子之积仍小。
prod-sq≤ : (wf wg e : ℚ) → 0ℚ ≤ wg → wf ≤ e → wg ≤ e → 0ℚ ≤ e → e ≤ 1ℚ → wf * wg ≤ e
prod-sq≤ wf wg e 0≤wg wf≤e wg≤e 0≤e e≤1 =
  ≤-trans (prod-bound wf wg e 0≤wg wf≤e wg≤e 0≤e) (sq≤ e 0≤e e≤1)

-- Half the product of two small factors is small.
--
-- 两个小因子之积的一半仍小。
wid-prod≤ : (wf wg e : ℚ) → 0ℚ ≤ wf → 0ℚ ≤ wg →
  wf < e → wg < e → e ≤ 1ℚ → (wf * wg) ÷ embed 2 ≤ e
wid-prod≤ wf wg e 0≤wf 0≤wg wf<e wg<e e≤1 =
  ≤-trans (÷2≤ (wf * wg) (mul-nonNeg 0≤wf 0≤wg))
          (prod-sq≤ wf wg e 0≤wg (<⇒≤ wf<e) (<⇒≤ wg<e)
                    (<⇒≤ (≤-<-trans 0≤wf wf<e)) e≤1)

-- Adding a difference recovers the bound of the larger term.
--
-- 加上一个差可以还原较大项的绝对值。
mag-add : (p q : ℚ) → ∣ p ∣ ≤ ∣ p - q ∣ + ∣ q ∣
mag-add p q =
  subst (λ z → ∣ p ∣ ≤ z)
    (cong (∣ p - q ∣ +_)
      (cong (λ z → ∣ z ∣) {x = q - 0ℚ} {y = q} (sub-zero q)))
    (subst (λ z → z ≤ ∣ p - q ∣ + ∣ q - 0ℚ ∣)
      (cong (λ z → ∣ z ∣) {x = p - 0ℚ} {y = p} (sub-zero p))
      (tri-diff p q 0ℚ))

-- Multiplying two bounded magnitudes keeps the bound.
--
-- 两个有界绝对值相乘仍有界。
prod-mono : (a b c d : ℚ) → 0ℚ ≤ b → 0ℚ ≤ c →
  a ≤ c → b ≤ d → a * b ≤ c * d
prod-mono a b c d 0≤b 0≤c a≤c b≤d =
  ≤-trans (*-monoʳ-≤-nonNeg b {{nonNegative 0≤b}} a≤c)
          (*-monoˡ-≤-nonNeg c {{nonNegative 0≤c}} b≤d)

------------------------------------------------------------------------
-- Chaining the triangle inequality to three through seven terms
--
-- 把三角不等式串到三至七项

-- The triangle inequality for three intermediate points.
--
-- 三个中间点的三角不等式。
tri3 : ∀ a b c d → ∣ a - d ∣ ≤ (∣ a - b ∣ + (∣ b - c ∣ + ∣ c - d ∣))
tri3 a b c d =
  ≤-trans (tri-diff a b d) (+-mono-≤ (≤-refl {∣ a - b ∣}) (tri-diff b c d))

-- The triangle inequality for four intermediate points.
--
-- 四个中间点的三角不等式。
tri4 : ∀ a b c d f → ∣ a - f ∣ ≤ (∣ a - b ∣ + (∣ b - c ∣ + (∣ c - d ∣ + ∣ d - f ∣)))
tri4 a b c d f =
  ≤-trans (tri-diff a b f) (+-mono-≤ (≤-refl {∣ a - b ∣}) (tri3 b c d f))

-- The triangle inequality for five intermediate points.
--
-- 五个中间点的三角不等式。
tri5 : ∀ a b c d f g →
  ∣ a - g ∣ ≤ (∣ a - b ∣ + (∣ b - c ∣ + (∣ c - d ∣ + (∣ d - f ∣ + ∣ f - g ∣))))
tri5 a b c d f g =
  ≤-trans (tri-diff a b g) (+-mono-≤ (≤-refl {∣ a - b ∣}) (tri4 b c d f g))

-- The triangle inequality for six intermediate points.
--
-- 六个中间点的三角不等式。
tri6 : ∀ a b c d f g h →
  ∣ a - h ∣ ≤ (∣ a - b ∣ + (∣ b - c ∣ + (∣ c - d ∣ + (∣ d - f ∣ + (∣ f - g ∣ + ∣ g - h ∣)))))
tri6 a b c d f g h =
  ≤-trans (tri-diff a b h) (+-mono-≤ (≤-refl {∣ a - b ∣}) (tri5 b c d f g h))

-- The triangle inequality for seven intermediate points.
--
-- 七个中间点的三角不等式。
tri7 : ∀ a b c d f g h i →
  ∣ a - i ∣ ≤ (∣ a - b ∣ + (∣ b - c ∣ + (∣ c - d ∣ + (∣ d - f ∣ + (∣ f - g ∣ + (∣ g - h ∣ + ∣ h - i ∣))))))
tri7 a b c d f g h i =
  ≤-trans (tri-diff a b i) (+-mono-≤ (≤-refl {∣ a - b ∣}) (tri6 b c d f g h i))

------------------------------------------------------------------------
-- Seven terms individually below a budget stay below the repeated budget
--
-- 七项各自低于同一预算，其和低于该预算的重复和

-- Two terms each bounded by X sum to at most X plus X.
--
-- 两个各由 X 界住的项之和至多 X 加 X。
sum2 : (a b X : ℚ) → a ≤ X → b ≤ X → a + b ≤ X + X
sum2 a b X a≤ b≤ = +-mono-≤ a≤ b≤

-- Three terms each bounded by X sum to at most three copies of X.
--
-- 三个各由 X 界住的项之和至多三份 X。
sum3 : (a b c X : ℚ) → a ≤ X → b ≤ X → c ≤ X → a + (b + c) ≤ X + (X + X)
sum3 a b c X a≤ b≤ c≤ = +-mono-≤ a≤ (sum2 b c X b≤ c≤)

-- Four terms each bounded by X sum to at most four copies of X.
--
-- 四个各由 X 界住的项之和至多四份 X。
sum4 : (a b c d X : ℚ) → a ≤ X → b ≤ X → c ≤ X → d ≤ X →
  a + (b + (c + d)) ≤ X + (X + (X + X))
sum4 a b c d X a≤ b≤ c≤ d≤ = +-mono-≤ a≤ (sum3 b c d X b≤ c≤ d≤)

-- Five terms each bounded by X sum to at most five copies of X.
--
-- 五个各由 X 界住的项之和至多五份 X。
sum5 : (a b c d f X : ℚ) → a ≤ X → b ≤ X → c ≤ X → d ≤ X → f ≤ X →
  a + (b + (c + (d + f))) ≤ X + (X + (X + (X + X)))
sum5 a b c d f X a≤ b≤ c≤ d≤ f≤ = +-mono-≤ a≤ (sum4 b c d f X b≤ c≤ d≤ f≤)

-- Six terms each bounded by X sum to at most six copies of X.
--
-- 六个各由 X 界住的项之和至多六份 X。
sum6 : (a b c d f g X : ℚ) → a ≤ X → b ≤ X → c ≤ X → d ≤ X → f ≤ X → g ≤ X →
  a + (b + (c + (d + (f + g)))) ≤ X + (X + (X + (X + (X + X))))
sum6 a b c d f g X a≤ b≤ c≤ d≤ f≤ g≤ = +-mono-≤ a≤ (sum5 b c d f g X b≤ c≤ d≤ f≤ g≤)

-- Seven terms each bounded by X sum to at most seven copies of X.
--
-- 七个各由 X 界住的项之和至多七份 X。
sum7 : (a b c d f g h X : ℚ) → a ≤ X → b ≤ X → c ≤ X → d ≤ X → f ≤ X → g ≤ X → h ≤ X →
  a + (b + (c + (d + (f + (g + h))))) ≤ X + (X + (X + (X + (X + (X + X)))))
sum7 a b c d f g h X a≤ b≤ c≤ d≤ f≤ g≤ h≤ =
  +-mono-≤ a≤ (sum6 b c d f g h X b≤ c≤ d≤ f≤ g≤ h≤)

-- The tail bound of a product, assembled from the two factor bounds at a
-- common level. The budget `X` collects every piece of the estimate, so
-- the seven-term sum appears once in the statement.
--
-- 乘积的尾部界，由两个因子在同一层上的界装配而成。预算 `X` 汇集估计的
-- 每一块，于是七项之和在陈述里只出现一次。
RegTendsto-mul-step :
  (f g : ℕ → RealI) (L M : RealI) (t : ℕ) (e bL bM X : ℚ) →
  0ℚ < e → e ≤ 1ℚ → ε t < e →
  0ℚ ≤ bL → 0ℚ ≤ bM →
  X ≡ (((bM + (e + ((e + e) + e))) + (bL + ((e + e) + e))) + 1ℚ) * ((e + e) + e) →
  (∀ s → ∣ reg L s ∣ ≤ bL) → (∀ s → ∣ reg M s ∣ ≤ bM) →
  RegTendsto f L → RegTendsto g M →
  Σ ℕ (λ N → ∀ n → n ≥ N →
    ∣ reg (f n *ℝ g n) t - reg (L *ℝ M) t ∣ ≤
      X + (X + (X + (X + (X + (X + X))))))
RegTendsto-mul-step f g L M t e bL bM X 0<e e≤1 εt<e 0≤bL 0≤bM X≡ bL-bound bM-bound cf cg =
  NF ⊔ NG , step
  where
  E = (e + e) + e
  W = e + E
  V = (bM + W) + (bL + E)
  0≤e = <⇒≤ 0<e
  0≤ee : 0ℚ ≤ e + e
  0≤ee = ≤-trans 0≤e (le-add-right e e 0≤e)
  0≤E : 0ℚ ≤ E
  0≤E = ≤-trans 0≤ee (le-add-right (e + e) e 0≤e)
  0≤W : 0ℚ ≤ W
  0≤W = ≤-trans 0≤e (le-add-right e E 0≤E)
  0≤bL+E : 0ℚ ≤ bL + E
  0≤bL+E = ≤-trans 0≤bL (le-add-right bL E 0≤E)
  0≤bM+W : 0ℚ ≤ bM + W
  0≤bM+W = ≤-trans 0≤bM (le-add-right bM W 0≤W)
  0≤V : 0ℚ ≤ V
  0≤V = ≤-trans 0≤bM+W (le-add-right (bM + W) (bL + E) 0≤bL+E)
  0≤V1 : 0ℚ ≤ V + 1ℚ
  0≤V1 = ≤-trans 0≤V (le-add-right V 1ℚ 0≤1)

  e≤E : e ≤ E
  e≤E = subst (λ z → e ≤ z) (sym (+-assoc e e e))
          (le-add-right e (e + e) 0≤ee)

  E≤W : E ≤ W
  E≤W = subst (λ z → E ≤ z) (+-comm E e) (le-add-right E e 0≤e)

  one≤ : 1ℚ ≤ V + 1ℚ
  one≤ = subst (λ z → 1ℚ ≤ z) (+-comm 1ℚ V) (le-add-right 1ℚ V 0≤V)

  e≤X : e ≤ X
  e≤X = subst (λ z → e ≤ z) (sym X≡)
    (≤-trans e≤E
      (subst (λ z → z ≤ (V + 1ℚ) * E) (*-identityˡ E)
        (prod-mono 1ℚ E (V + 1ℚ) E 0≤E 0≤V1 one≤ (≤-refl {E}))))

  V-E≤X : V * E ≤ X
  V-E≤X = subst (λ z → V * E ≤ z) (sym X≡)
    (prod-mono V E (V + 1ℚ) E 0≤E 0≤V1 (le-add-right V 1ℚ 0≤1) (≤-refl {E}))

  V-e≤X : V * e ≤ X
  V-e≤X = ≤-trans
    (prod-mono V e V E 0≤e 0≤V (≤-refl {V}) e≤E)
    V-E≤X

  two-e≤X : (bM + W) * e + (bL + E) * e ≤ X
  two-e≤X = subst (λ z → z ≤ X) (*-distribʳ-+ e (bM + W) (bL + E)) V-e≤X

  two-E≤X : (bM + W) * E + (bL + E) * E ≤ X
  two-E≤X = subst (λ z → z ≤ X) (*-distribʳ-+ E (bM + W) (bL + E)) V-E≤X

  εsuc<e : ε (suc t) < e
  εsuc<e = ε-suc< t e εt<e

  cF = RegTendsto-widen cf e 0<e t εt<e
  cG = RegTendsto-widen cg e 0<e t εt<e
  NF = proj₁ cF
  NG = proj₁ cG
  tailF = proj₂ cF
  tailG = proj₂ cG
  NF≤N = m≤m⊔n NF NG
  NG≤N = m≤n⊔m NF NG

  j₁ : ℕ → ℕ
  j₁ n = i (f n *ℝ g n) t ⊔ i (f n) t ⊔ i (g n) t
  j₂ : ℕ
  j₂ = i (L *ℝ M) t ⊔ i L t ⊔ i M t

  iA≤j₁ : ∀ n → i (f n *ℝ g n) t ≤ℕ j₁ n
  iA≤j₁ n =
    ≤ℕ-trans (m≤m⊔n (i (f n *ℝ g n) t) (i (f n) t))
             (m≤m⊔n (i (f n *ℝ g n) t ⊔ i (f n) t) (i (g n) t))

  iF≤j₁ : ∀ n → i (f n) t ≤ℕ j₁ n
  iF≤j₁ n =
    ≤ℕ-trans (m≤n⊔m (i (f n *ℝ g n) t) (i (f n) t))
             (m≤m⊔n (i (f n *ℝ g n) t ⊔ i (f n) t) (i (g n) t))

  iG≤j₁ : ∀ n → i (g n) t ≤ℕ j₁ n
  iG≤j₁ n = m≤n⊔m (i (f n *ℝ g n) t ⊔ i (f n) t) (i (g n) t)

  iB≤j₂ : i (L *ℝ M) t ≤ℕ j₂
  iB≤j₂ =
    ≤ℕ-trans (m≤m⊔n (i (L *ℝ M) t) (i L t))
             (m≤m⊔n (i (L *ℝ M) t ⊔ i L t) (i M t))

  iL≤j₂ : i L t ≤ℕ j₂
  iL≤j₂ =
    ≤ℕ-trans (m≤n⊔m (i (L *ℝ M) t) (i L t))
             (m≤m⊔n (i (L *ℝ M) t ⊔ i L t) (i M t))

  iM≤j₂ : i M t ≤ℕ j₂
  iM≤j₂ = m≤n⊔m (i (L *ℝ M) t ⊔ i L t) (i M t)

  two-eq : (k : ℕ) → 2 ℕ* k ≡ k ℕ+ k
  two-eq k = cong (k ℕ+_) (ℕ+-≡-identityʳ k)

  two-mono : (k : ℕ) → k ≤ℕ 2 ℕ* k
  two-mono k = subst (λ z → k ≤ℕ z) (sym (two-eq k)) (m≤m+n k k)

  iF≤2K : ∀ n → i (f n) t ≤ℕ 2 ℕ* j₁ n
  iF≤2K n = ≤ℕ-trans (iF≤j₁ n) (two-mono (j₁ n))

  iG≤2K : ∀ n → i (g n) t ≤ℕ 2 ℕ* j₁ n
  iG≤2K n = ≤ℕ-trans (iG≤j₁ n) (two-mono (j₁ n))

  iL≤2J : i L t ≤ℕ 2 ℕ* j₂
  iL≤2J = ≤ℕ-trans iL≤j₂ (two-mono j₂)

  iM≤2J : i M t ≤ℕ 2 ℕ* j₂
  iM≤2J = ≤ℕ-trans iM≤j₂ (two-mono j₂)

  wf<e : ∀ n → width (f n) (2 ℕ* j₁ n) < e
  wf<e n = ≤-<-trans (width-dec (f n) (iF≤2K n)) (width-i< (f n) t e εsuc<e)

  wg<e : ∀ n → width (g n) (2 ℕ* j₁ n) < e
  wg<e n = ≤-<-trans (width-dec (g n) (iG≤2K n)) (width-i< (g n) t e εsuc<e)

  A-gap : ∀ n → ∣ reg (f n *ℝ g n) t - centre (f n *ℝ g n) (j₁ n) ∣ < e
  A-gap n =
    subst (λ z → z < e) (sym (abs-swap (reg (f n *ℝ g n) t) (centre (f n *ℝ g n) (j₁ n))))
      (≤-<-trans (centre-diff (f n *ℝ g n) (i (f n *ℝ g n) t)
                    (j₁ n) (i (f n *ℝ g n) t) (iA≤j₁ n) ≤ℕ-refl)
                 (width-i< (f n *ℝ g n) t e εsuc<e))

  f-gap : ∀ n → ∣ centre (f n) (2 ℕ* j₁ n) - reg (f n) t ∣ < e
  f-gap n =
    ≤-<-trans (centre-diff (f n) (i (f n) t) (2 ℕ* j₁ n) (i (f n) t)
                 (iF≤2K n) ≤ℕ-refl)
              (width-i< (f n) t e εsuc<e)

  g-gap : ∀ n → ∣ centre (g n) (2 ℕ* j₁ n) - reg (g n) t ∣ < e
  g-gap n =
    ≤-<-trans (centre-diff (g n) (i (g n) t) (2 ℕ* j₁ n) (i (g n) t)
                 (iG≤2K n) ≤ℕ-refl)
              (width-i< (g n) t e εsuc<e)

  prod-gap : ∀ n →
    ∣ centre (f n *ℝ g n) (j₁ n) - centre (f n) (2 ℕ* j₁ n) * centre (g n) (2 ℕ* j₁ n) ∣ ≤ e
  prod-gap n =
    ≤-trans (centre-*ℝ≤ (f n) (g n) (j₁ n))
      (wid-prod≤ (width (f n) (2 ℕ* j₁ n)) (width (g n) (2 ℕ* j₁ n)) e
        (0≤width-n (f n) (2 ℕ* j₁ n)) (0≤width-n (g n) (2 ℕ* j₁ n))
        (wf<e n) (wg<e n) e≤1)

  tailF' : ∀ n → n ≥ NF ⊔ NG → ∣ reg (f n) t - reg L t ∣ < E
  tailF' n n≥N =
    subst (λ z → ∣ reg (f n) t - reg L t ∣ < z) (+-comm e (e + e))
      (tailF n (≤ℕ-trans NF≤N n≥N))

  tailG' : ∀ n → n ≥ NF ⊔ NG → ∣ reg (g n) t - reg M t ∣ < E
  tailG' n n≥N =
    subst (λ z → ∣ reg (g n) t - reg M t ∣ < z) (+-comm e (e + e))
      (tailG n (≤ℕ-trans NG≤N n≥N))

  reg-f-bound : ∀ n → n ≥ NF ⊔ NG → ∣ reg (f n) t ∣ ≤ bL + E
  reg-f-bound n n≥N = begin≤
      ∣ reg (f n) t ∣
        ≤⟨ mag-add (reg (f n) t) (reg L t) ⟩
      ∣ reg (f n) t - reg L t ∣ + ∣ reg L t ∣
        ≤⟨ +-mono-≤ (<⇒≤ (tailF' n n≥N)) (bL-bound t) ⟩
      E + bL
        ≈⟨ +-comm E bL ⟩
      bL + E
      ≤∎

  reg-g-bound : ∀ n → n ≥ NF ⊔ NG → ∣ reg (g n) t ∣ ≤ bM + E
  reg-g-bound n n≥N = begin≤
      ∣ reg (g n) t ∣
        ≤⟨ mag-add (reg (g n) t) (reg M t) ⟩
      ∣ reg (g n) t - reg M t ∣ + ∣ reg M t ∣
        ≤⟨ +-mono-≤ (<⇒≤ (tailG' n n≥N)) (bM-bound t) ⟩
      E + bM
        ≈⟨ +-comm E bM ⟩
      bM + E
      ≤∎

  cen-g-bound : ∀ n → n ≥ NF ⊔ NG → ∣ centre (g n) (2 ℕ* j₁ n) ∣ ≤ bM + W
  cen-g-bound n n≥N = begin≤
      ∣ centre (g n) (2 ℕ* j₁ n) ∣
        ≤⟨ mag-add (centre (g n) (2 ℕ* j₁ n)) (reg (g n) t) ⟩
      ∣ centre (g n) (2 ℕ* j₁ n) - reg (g n) t ∣ + ∣ reg (g n) t ∣
        ≤⟨ +-mono-≤ (<⇒≤ (g-gap n)) (reg-g-bound n n≥N) ⟩
      e + (bM + E)
        ≈⟨ sym (+-assoc e bM E) ⟩
      (e + bM) + E
        ≈⟨ cong (_+ E) (+-comm e bM) ⟩
      (bM + e) + E
        ≈⟨ +-assoc bM e E ⟩
      bM + W
      ≤∎

  P-gap : ∀ n → n ≥ NF ⊔ NG →
    ∣ centre (f n) (2 ℕ* j₁ n) * centre (g n) (2 ℕ* j₁ n)
      - reg (f n) t * reg (g n) t ∣ ≤ (bM + W) * e + (bL + E) * e
  P-gap n n≥N = begin≤
      ∣ centre (f n) (2 ℕ* j₁ n) * centre (g n) (2 ℕ* j₁ n)
        - reg (f n) t * reg (g n) t ∣
        ≤⟨ prod-diff-raw (centre (f n) (2 ℕ* j₁ n)) (reg (f n) t)
                          (centre (g n) (2 ℕ* j₁ n)) (reg (g n) t) ⟩
      ∣ centre (g n) (2 ℕ* j₁ n) ∣ * ∣ centre (f n) (2 ℕ* j₁ n) - reg (f n) t ∣
        + ∣ reg (f n) t ∣ * ∣ centre (g n) (2 ℕ* j₁ n) - reg (g n) t ∣
        ≤⟨ +-mono-≤
             (prod-mono ∣ centre (g n) (2 ℕ* j₁ n) ∣
                        ∣ centre (f n) (2 ℕ* j₁ n) - reg (f n) t ∣
                        (bM + W) e
                        (0≤∣p∣ _) (≤-trans 0≤bM (le-add-right bM W 0≤W))
                        (cen-g-bound n n≥N) (<⇒≤ (f-gap n)))
             (prod-mono ∣ reg (f n) t ∣
                        ∣ centre (g n) (2 ℕ* j₁ n) - reg (g n) t ∣
                        (bL + E) e
                        (0≤∣p∣ _) 0≤bL+E
                        (reg-f-bound n n≥N) (<⇒≤ (g-gap n))) ⟩
      (bM + W) * e + (bL + E) * e
      ≤∎

  PQ-gap : ∀ n → n ≥ NF ⊔ NG →
    ∣ reg (f n) t * reg (g n) t - reg L t * reg M t ∣
      ≤ (bM + W) * E + (bL + E) * E
  PQ-gap n n≥N = begin≤
      ∣ reg (f n) t * reg (g n) t - reg L t * reg M t ∣
        ≤⟨ prod-diff-raw (reg (f n) t) (reg L t) (reg (g n) t) (reg M t) ⟩
      ∣ reg (g n) t ∣ * ∣ reg (f n) t - reg L t ∣
        + ∣ reg L t ∣ * ∣ reg (g n) t - reg M t ∣
        ≤⟨ +-mono-≤
             (prod-mono ∣ reg (g n) t ∣ ∣ reg (f n) t - reg L t ∣ (bM + W) E
                        (0≤∣p∣ _) (≤-trans 0≤bM (le-add-right bM W 0≤W))
                        (≤-trans (reg-g-bound n n≥N) (+-mono-≤ (≤-refl {bM}) E≤W))
                        (<⇒≤ (tailF' n n≥N)))
             (prod-mono ∣ reg L t ∣ ∣ reg (g n) t - reg M t ∣ (bL + E) E
                        (0≤∣p∣ _) 0≤bL+E
                        (≤-trans (bL-bound t) (le-add-right bL E 0≤E))
                        (<⇒≤ (tailG' n n≥N))) ⟩
      (bM + W) * E + (bL + E) * E
      ≤∎

  L-gap : ∣ centre L (2 ℕ* j₂) - reg L t ∣ < e
  L-gap =
    ≤-<-trans (centre-diff L (i L t) (2 ℕ* j₂) (i L t) iL≤2J ≤ℕ-refl)
              (width-i< L t e εsuc<e)

  M-gap : ∣ centre M (2 ℕ* j₂) - reg M t ∣ < e
  M-gap =
    ≤-<-trans (centre-diff M (i M t) (2 ℕ* j₂) (i M t) iM≤2J ≤ℕ-refl)
              (width-i< M t e εsuc<e)

  cen-L-bound : ∣ centre L (2 ℕ* j₂) ∣ ≤ bL + e
  cen-L-bound = begin≤
      ∣ centre L (2 ℕ* j₂) ∣
        ≤⟨ mag-add (centre L (2 ℕ* j₂)) (reg L t) ⟩
      ∣ centre L (2 ℕ* j₂) - reg L t ∣ + ∣ reg L t ∣
        ≤⟨ +-mono-≤ (<⇒≤ L-gap) (bL-bound t) ⟩
      e + bL
        ≈⟨ +-comm e bL ⟩
      bL + e
      ≤∎

  L-gap' : ∣ reg L t - centre L (2 ℕ* j₂) ∣ < e
  L-gap' = subst (λ z → z < e) (sym (abs-swap (reg L t) (centre L (2 ℕ* j₂)))) L-gap

  M-gap' : ∣ reg M t - centre M (2 ℕ* j₂) ∣ < e
  M-gap' = subst (λ z → z < e) (sym (abs-swap (reg M t) (centre M (2 ℕ* j₂)))) M-gap

  Q-gap : ∣ reg L t * reg M t - centre L (2 ℕ* j₂) * centre M (2 ℕ* j₂) ∣
    ≤ (bM + W) * e + (bL + E) * e
  Q-gap = begin≤
      ∣ reg L t * reg M t - centre L (2 ℕ* j₂) * centre M (2 ℕ* j₂) ∣
        ≤⟨ prod-diff-raw (reg L t) (centre L (2 ℕ* j₂)) (reg M t) (centre M (2 ℕ* j₂)) ⟩
      ∣ reg M t ∣ * ∣ reg L t - centre L (2 ℕ* j₂) ∣
        + ∣ centre L (2 ℕ* j₂) ∣ * ∣ reg M t - centre M (2 ℕ* j₂) ∣
        ≤⟨ +-mono-≤
             (prod-mono ∣ reg M t ∣ ∣ reg L t - centre L (2 ℕ* j₂) ∣ (bM + W) e
                        (0≤∣p∣ _) (≤-trans 0≤bM (le-add-right bM W 0≤W))
                        (≤-trans (bM-bound t) (le-add-right bM W 0≤W)) (<⇒≤ L-gap'))
             (prod-mono ∣ centre L (2 ℕ* j₂) ∣ ∣ reg M t - centre M (2 ℕ* j₂) ∣ (bL + E) e
                        (0≤∣p∣ _) 0≤bL+E
                        (≤-trans cen-L-bound (+-mono-≤ (≤-refl {bL}) e≤E)) (<⇒≤ M-gap')) ⟩
      (bM + W) * e + (bL + E) * e
      ≤∎

  Z-gap : ∣ centre L (2 ℕ* j₂) * centre M (2 ℕ* j₂) - centre (L *ℝ M) j₂ ∣ ≤ e
  Z-gap =
    subst (λ z → z ≤ e) (sym (abs-swap (centre L (2 ℕ* j₂) * centre M (2 ℕ* j₂)) (centre (L *ℝ M) j₂)))
      (≤-trans (centre-*ℝ≤ L M j₂)
        (wid-prod≤ (width L (2 ℕ* j₂)) (width M (2 ℕ* j₂)) e
          (0≤width-n L (2 ℕ* j₂)) (0≤width-n M (2 ℕ* j₂))
          (≤-<-trans (width-dec L iL≤2J) (width-i< L t e εsuc<e))
          (≤-<-trans (width-dec M iM≤2J) (width-i< M t e εsuc<e)) e≤1))

  W-gap : ∣ centre (L *ℝ M) j₂ - reg (L *ℝ M) t ∣ < e
  W-gap =
    ≤-<-trans (centre-diff (L *ℝ M) (i (L *ℝ M) t) j₂ (i (L *ℝ M) t)
                 iB≤j₂ ≤ℕ-refl)
              (width-i< (L *ℝ M) t e εsuc<e)

  step : ∀ n → n ≥ NF ⊔ NG →
    ∣ reg (f n *ℝ g n) t - reg (L *ℝ M) t ∣
      ≤ X + (X + (X + (X + (X + (X + X)))))
  step n n≥N = begin≤
      ∣ reg (f n *ℝ g n) t - reg (L *ℝ M) t ∣
        ≤⟨ tri7 (reg (f n *ℝ g n) t) (centre (f n *ℝ g n) (j₁ n))
                (centre (f n) (2 ℕ* j₁ n) * centre (g n) (2 ℕ* j₁ n))
                (reg (f n) t * reg (g n) t) (reg L t * reg M t)
                (centre L (2 ℕ* j₂) * centre M (2 ℕ* j₂))
                (centre (L *ℝ M) j₂) (reg (L *ℝ M) t) ⟩
      ∣ reg (f n *ℝ g n) t - centre (f n *ℝ g n) (j₁ n) ∣
        + (∣ centre (f n *ℝ g n) (j₁ n)
               - centre (f n) (2 ℕ* j₁ n) * centre (g n) (2 ℕ* j₁ n) ∣
          + (∣ centre (f n) (2 ℕ* j₁ n) * centre (g n) (2 ℕ* j₁ n)
                 - reg (f n) t * reg (g n) t ∣
            + (∣ reg (f n) t * reg (g n) t - reg L t * reg M t ∣
              + (∣ reg L t * reg M t
                     - centre L (2 ℕ* j₂) * centre M (2 ℕ* j₂) ∣
                + (∣ centre L (2 ℕ* j₂) * centre M (2 ℕ* j₂)
                       - centre (L *ℝ M) j₂ ∣
                  + ∣ centre (L *ℝ M) j₂ - reg (L *ℝ M) t ∣)))))
        ≤⟨ sum7 _ _ _ _ _ _ _ X
             (≤-trans (<⇒≤ (A-gap n)) e≤X)
             (≤-trans (prod-gap n) e≤X)
             (≤-trans (P-gap n n≥N) two-e≤X)
             (≤-trans (PQ-gap n n≥N) two-E≤X)
             (≤-trans Q-gap two-e≤X)
             (≤-trans Z-gap e≤X)
             (≤-trans (<⇒≤ W-gap) e≤X) ⟩
      X + (X + (X + (X + (X + (X + X)))))
      ≤∎

------------------------------------------------------------------------
-- Small constants
--
-- 小常数

-- Three is at least one.
--
-- 三至少为一。
1≤3ℚ : 1ℚ ≤ 1ℚ + (1ℚ + 1ℚ)
1≤3ℚ = le-add-right 1ℚ (1ℚ + 1ℚ) (0≤sum 1ℚ 1ℚ 0≤1 0≤1)

-- Three is nonnegative.
--
-- 三非负。
0≤3ℚ : 0ℚ ≤ 1ℚ + (1ℚ + 1ℚ)
0≤3ℚ = ≤-trans 0≤1 1≤3ℚ

-- Three times a rational is a product.
--
-- 有理数的三倍写成乘积。
3e-eq : (e : ℚ) → (e + e) + e ≡ ((1ℚ + 1ℚ) + 1ℚ) * e
3e-eq e = sym (begin
  ((1ℚ + 1ℚ) + 1ℚ) * e
    ≡⟨ *-distribʳ-+ e (1ℚ + 1ℚ) 1ℚ ⟩
  (1ℚ + 1ℚ) * e + 1ℚ * e
    ≡⟨ cong₂ _+_ (*-distribʳ-+ e 1ℚ 1ℚ) refl ⟩
  (1ℚ * e + 1ℚ * e) + 1ℚ * e
    ≡⟨ cong₂ _+_ (cong₂ _+_ (*-identityˡ e) (*-identityˡ e)) (*-identityˡ e) ⟩
  (e + e) + e
  ∎)

------------------------------------------------------------------------
-- Folding repeated sums
--
-- 重复求和的折叠

-- The sum of n ones.
--
-- n 个一之和。
ones : ℕ → ℚ
ones zero = 0ℚ
ones (suc n) = 1ℚ + ones n

-- The sum of n copies of a rational, folded to the right.
--
-- 有理数的 n 份和，向右折叠。
fold : ℕ → ℚ → ℚ
fold zero y = 0ℚ
fold (suc zero) y = y
fold (suc (suc n)) y = y + fold (suc n) y

-- Multiplying the sum of n+1 ones by y gives n+1 folded copies.
--
-- 把 n+1 个一之和乘以 y 得到 n+1 份右折叠。
fold-eq : (n : ℕ) (y : ℚ) → ones (suc n) * y ≡ fold (suc n) y
fold-eq zero y = begin
  ones 1 * y
    ≡⟨ *-distribʳ-+ y 1ℚ (ones 0) ⟩
  1ℚ * y + ones 0 * y
    ≡⟨ cong₂ _+_ (*-identityˡ y) (*-zeroˡ y) ⟩
  y + 0ℚ
    ≡⟨ +-identityʳ y ⟩
  y
  ∎
fold-eq (suc n) y =
  trans (*-distribʳ-+ y 1ℚ (ones (suc n)))
    (cong₂ _+_ (*-identityˡ y) (fold-eq n y))

-- Seven folded copies are dominated by the product with the sum of seven ones.
--
-- 七份右折叠被与七个一之和的乘积控制。
seven-fold : (y : ℚ) → fold 7 y ≤ ones 7 * y
seven-fold y = ≤-reflexive (sym (fold-eq 6 y))

------------------------------------------------------------------------
-- The precision budget of the product
--
-- 乘积的精度预算

-- Three times a rational.
--
-- 有理数的三倍。
Eof : ℚ → ℚ
Eof e = (e + e) + e

-- The budget of the product estimate at precision e, given the two factor
-- bounds bL and bM.
--
-- 给定两个因子界 bL 与 bM，精度 e 处乘积估计的预算。
Xof : ℚ → ℚ → ℚ → ℚ
Xof bL bM e = (((bM + (e + Eof e)) + (bL + Eof e)) + 1ℚ) * Eof e

-- The sum of any number of ones is nonnegative.
--
-- 任意多个一之和非负。
0≤ones : (n : ℕ) → 0ℚ ≤ ones n
0≤ones zero = ≤-refl
0≤ones (suc n) = ≤-trans 0≤1 (le-add-right 1ℚ (ones n) (0≤ones n))

-- Three is nonnegative in left-associated form.
--
-- 左结合形式的三非负。
0≤Eof1 : 0ℚ ≤ Eof 1ℚ
0≤Eof1 = ≤-trans (0≤sum 1ℚ 1ℚ 0≤1 0≤1) (le-add-right (1ℚ + 1ℚ) 1ℚ 0≤1)

-- A nonnegative rational has a nonnegative double.
--
-- 非负有理数的二倍非负。
0≤double : (e : ℚ) → 0ℚ ≤ e → 0ℚ ≤ e + e
0≤double e 0≤e = ≤-trans 0≤e (le-add-right e e 0≤e)

-- Tripling a nonnegative rational stays nonnegative.
--
-- 非负有理数取三倍仍非负。
0≤Eof : (e : ℚ) → 0ℚ ≤ e → 0ℚ ≤ Eof e
0≤Eof e 0≤e = ≤-trans (0≤double e 0≤e) (le-add-right (e + e) e 0≤e)

-- Multiplying the triple of one by a rational below one stays below three.
--
-- 用三倍的一乘以小于一的有理数仍小于三。
Eof≤-mono : (e : ℚ) → 0ℚ ≤ e → e ≤ 1ℚ → ((1ℚ + 1ℚ) + 1ℚ) * e ≤ Eof 1ℚ
Eof≤-mono e 0≤e e≤1 =
  ≤-trans (*-monoˡ-≤-nonNeg ((1ℚ + 1ℚ) + 1ℚ) {{nonNegative 0≤Eof1}} e≤1)
          (≤-reflexive (*-identityʳ ((1ℚ + 1ℚ) + 1ℚ)))

-- Tripling a rational below one stays below three.
--
-- 小于一的有理数取三倍仍小于三。
Eof≤ : (e : ℚ) → 0ℚ ≤ e → e ≤ 1ℚ → Eof e ≤ Eof 1ℚ
Eof≤ e 0≤e e≤1 = ≤-trans (≤-reflexive (3e-eq e)) (Eof≤-mono e 0≤e e≤1)

------------------------------------------------------------------------
-- Nonnegativity of the unit-precision budget
--
-- 单位精度预算的非负性

0≤1E : 0ℚ ≤ 1ℚ + Eof 1ℚ
0≤1E = ≤-trans 0≤1 (le-add-right 1ℚ (Eof 1ℚ) 0≤Eof1)

0≤bM1E : (bM : ℚ) → 0ℚ ≤ bM → 0ℚ ≤ bM + (1ℚ + Eof 1ℚ)
0≤bM1E bM 0≤bM = ≤-trans 0≤bM (le-add-right bM (1ℚ + Eof 1ℚ) 0≤1E)

0≤bLE : (bL : ℚ) → 0ℚ ≤ bL → 0ℚ ≤ bL + Eof 1ℚ
0≤bLE bL 0≤bL = ≤-trans 0≤bL (le-add-right bL (Eof 1ℚ) 0≤Eof1)

0≤pre : (bL bM : ℚ) → 0ℚ ≤ bL → 0ℚ ≤ bM →
  0ℚ ≤ (bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)
0≤pre bL bM 0≤bL 0≤bM = ≤-trans (0≤bM1E bM 0≤bM)
  (le-add-right (bM + (1ℚ + Eof 1ℚ)) (bL + Eof 1ℚ) (0≤bLE bL 0≤bL))

0≤W1 : (bL bM : ℚ) → 0ℚ ≤ bL → 0ℚ ≤ bM →
  0ℚ ≤ ((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) + 1ℚ
0≤W1 bL bM 0≤bL 0≤bM =
  ≤-trans (0≤pre bL bM 0≤bL 0≤bM)
    (le-add-right ((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) 1ℚ 0≤1)

-- The budget at unit precision is nonnegative.
--
-- 单位精度下的预算非负。
0≤Xof1 : (bL bM : ℚ) → 0ℚ ≤ bL → 0ℚ ≤ bM → 0ℚ ≤ Xof bL bM 1ℚ
0≤Xof1 bL bM 0≤bL 0≤bM =
  mul-nonNeg
    (0≤W1 bL bM 0≤bL 0≤bM) 0≤Eof1

-- Addition is monotone in both arguments.
--
-- 加法对两个变元都单调。
add-mono : (p q r s : ℚ) → p ≤ r → q ≤ s → p + q ≤ r + s
add-mono p q r s = +-mono-≤ {p} {r} {q} {s}

-- The first step of the linear budget estimate.
--
-- 线性预算估计的第一步。
X-step1 : (bL bM e : ℚ) → 0ℚ ≤ bL → 0ℚ ≤ bM → 0ℚ ≤ e → e ≤ 1ℚ →
  (((bM + (e + Eof e)) + (bL + Eof e)) + 1ℚ) * Eof e ≤
  (((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) + 1ℚ) * Eof e
X-step1 bL bM e 0≤bL 0≤bM 0≤e e≤1 =
  *-monoʳ-≤-nonNeg (Eof e) {{nonNegative (0≤Eof e 0≤e)}}
    (add-mono ((bM + (e + Eof e)) + (bL + Eof e)) 1ℚ
              ((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) 1ℚ
      (add-mono (bM + (e + Eof e)) (bL + Eof e)
                (bM + (1ℚ + Eof 1ℚ)) (bL + Eof 1ℚ)
        (add-mono bM (e + Eof e) bM (1ℚ + Eof 1ℚ) ≤-refl
          (add-mono e (Eof e) 1ℚ (Eof 1ℚ) e≤1 (Eof≤ e 0≤e e≤1)))
        (add-mono bL (Eof e) bL (Eof 1ℚ) ≤-refl (Eof≤ e 0≤e e≤1)))
      ≤-refl)

-- The second step of the linear budget estimate.
--
-- 线性预算估计的第二步。
X-step2 : (bL bM e : ℚ) → 0ℚ ≤ bL → 0ℚ ≤ bM → 0ℚ ≤ e → e ≤ 1ℚ →
  (((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) + 1ℚ) * Eof e ≤
  (((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) + 1ℚ) * (Eof 1ℚ * e)
X-step2 bL bM e 0≤bL 0≤bM 0≤e e≤1 =
  prod-mono (((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) + 1ℚ) (Eof e)
            (((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) + 1ℚ) (Eof 1ℚ * e)
    (0≤Eof e 0≤e)
    (0≤W1 bL bM 0≤bL 0≤bM)
    ≤-refl
    (≤-reflexive (3e-eq e))

-- The third step of the linear budget estimate.
--
-- 线性预算估计的第三步。
X-step3 : (bL bM e : ℚ) →
  (((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) + 1ℚ) * (Eof 1ℚ * e) ≤
  ((((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) + 1ℚ) * Eof 1ℚ) * e
X-step3 bL bM e =
  ≤-reflexive (sym (*-assoc (((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) + 1ℚ) (Eof 1ℚ) e))

-- The second and third steps of the linear budget estimate, composed.
--
-- 线性预算估计的第二、三步的合成。
X-step23 : (bL bM e : ℚ) → 0ℚ ≤ bL → 0ℚ ≤ bM → 0ℚ ≤ e → e ≤ 1ℚ →
  (((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) + 1ℚ) * Eof e ≤
  ((((bM + (1ℚ + Eof 1ℚ)) + (bL + Eof 1ℚ)) + 1ℚ) * Eof 1ℚ) * e
X-step23 bL bM e 0≤bL 0≤bM 0≤e e≤1 =
  ≤-trans (X-step2 bL bM e 0≤bL 0≤bM 0≤e e≤1) (X-step3 bL bM e)

-- The budget grows at most linearly in the precision, with the unit
-- precision as the constant factor.
--
-- 预算对精度至多线性增长，常数因子取单位精度处的值。
X-le : (bL bM e : ℚ) → 0ℚ ≤ bL → 0ℚ ≤ bM → 0ℚ ≤ e → e ≤ 1ℚ →
  Xof bL bM e ≤ Xof bL bM 1ℚ * e
X-le bL bM e 0≤bL 0≤bM 0≤e e≤1 =
  ≤-trans (X-step1 bL bM e 0≤bL 0≤bM 0≤e e≤1)
    (X-step23 bL bM e 0≤bL 0≤bM 0≤e e≤1)

-- One is below the sevenfold unit budget increased by one.
--
-- 一低于七倍单位预算加一。
1≤sevenK : (bL bM : ℚ) → 0ℚ ≤ bL → 0ℚ ≤ bM →
  1ℚ ≤ ones 7 * Xof bL bM 1ℚ + 1ℚ
1≤sevenK bL bM 0≤bL 0≤bM =
  ≤-trans (le-add-right 1ℚ (ones 7 * Xof bL bM 1ℚ)
            (mul-nonNeg (0≤ones 7) (0≤Xof1 bL bM 0≤bL 0≤bM)))
          (≤-reflexive (+-comm 1ℚ (ones 7 * Xof bL bM 1ℚ)))

-- For every target distance there is a precision whose sevenfold budget
-- stays below it.
--
-- 对任意目标距离，存在一个精度使预算的七倍仍低于它。
K-nonNeg : (bL bM : ℚ) → 0ℚ ≤ bL → 0ℚ ≤ bM →
  0ℚ ≤ ones 7 * Xof bL bM 1ℚ + 1ℚ
K-nonNeg bL bM 0≤bL 0≤bM =
  ≤-trans (mul-nonNeg (0≤ones 7) (0≤Xof1 bL bM 0≤bL 0≤bM))
          (le-add-right (ones 7 * Xof bL bM 1ℚ) 1ℚ 0≤1)

ε≤εK : (bL bM : ℚ) (j : ℕ) → 0ℚ ≤ bL → 0ℚ ≤ bM →
  ε j ≤ ε j * (ones 7 * Xof bL bM 1ℚ + 1ℚ)
ε≤εK bL bM j 0≤bL 0≤bM =
  ≤-trans (≤-reflexive (sym (*-identityʳ (ε j))))
    (*-monoˡ-≤-nonNeg (ε j) {{nonNegative (<⇒≤ (0<ε j))}}
      (1≤sevenK bL bM 0≤bL 0≤bM))

X-ε≤εK : (bL bM : ℚ) (j : ℕ) → 0ℚ ≤ bL → 0ℚ ≤ bM →
  ones 7 * Xof bL bM (ε j) ≤ ε j * (ones 7 * Xof bL bM 1ℚ)
X-ε≤εK bL bM j 0≤bL 0≤bM =
  ≤-trans
    (*-monoˡ-≤-nonNeg (ones 7) {{nonNegative (0≤ones 7)}}
      (X-le bL bM (ε j) 0≤bL 0≤bM (<⇒≤ (0<ε j)) (ε-≤-1 j)))
    (≤-reflexive (trans (sym (*-assoc (ones 7) (Xof bL bM 1ℚ) (ε j)))
                        (*-comm (ones 7 * Xof bL bM 1ℚ) (ε j))))

εK≤εK1 : (bL bM : ℚ) (j : ℕ) →
  ε j * (ones 7 * Xof bL bM 1ℚ) ≤ ε j * (ones 7 * Xof bL bM 1ℚ + 1ℚ)
εK≤εK1 bL bM j =
  *-monoˡ-≤-nonNeg (ε j) {{nonNegative (<⇒≤ (0<ε j))}}
    (le-add-right (ones 7 * Xof bL bM 1ℚ) 1ℚ 0≤1)

-- The two-step bound on the budget factor.
--
-- 预算因子的两步界。
X-ε≤εK1 : (bL bM : ℚ) (j : ℕ) → 0ℚ ≤ bL → 0ℚ ≤ bM →
  ones 7 * Xof bL bM (ε j) ≤ ε j * (ones 7 * Xof bL bM 1ℚ + 1ℚ)
X-ε≤εK1 bL bM j 0≤bL 0≤bM =
  ≤-trans (X-ε≤εK bL bM j 0≤bL 0≤bM) (εK≤εK1 bL bM j)

-- The size bound pushed down to the tolerance itself.
--
-- 尺寸界下推到容差本身。
εj<d-of : (bL bM d : ℚ) (j : ℕ) → 0ℚ ≤ bL → 0ℚ ≤ bM →
  ε j * (ones 7 * Xof bL bM 1ℚ + 1ℚ) < d → ε j < d
εj<d-of bL bM d j 0≤bL 0≤bM shr' =
  ≤-<-trans (ε≤εK bL bM j 0≤bL 0≤bM) shr'

εsuc<d-of : (bL bM d : ℚ) (j : ℕ) → 0ℚ ≤ bL → 0ℚ ≤ bM →
  ε j * (ones 7 * Xof bL bM 1ℚ + 1ℚ) < d → ε (suc j) < d
εsuc<d-of bL bM d j 0≤bL 0≤bM shr' =
  <-trans (ε-suc-strict j) (εj<d-of bL bM d j 0≤bL 0≤bM shr')

-- Absorbing the shrinking tolerance into the repeated budget.
--
-- 把收缩容差吸收进重复预算。
bound-of : (bL bM d : ℚ) (j : ℕ) → 0ℚ ≤ bL → 0ℚ ≤ bM →
  ε j * (ones 7 * Xof bL bM 1ℚ + 1ℚ) < d →
  ones 7 * Xof bL bM (ε j) < d
bound-of bL bM d j 0≤bL 0≤bM shr' =
  ≤-<-trans (X-ε≤εK1 bL bM j 0≤bL 0≤bM) shr'

-- Upgrading the shrinking index with the three side conditions.
--
-- 把收缩指标升级为带三项副条件的形式。
mul-budget-at : (bL bM d : ℚ) (0≤bL : 0ℚ ≤ bL) (0≤bM : 0ℚ ≤ bM) →
  Σ ℕ (λ j → ε j * (ones 7 * Xof bL bM 1ℚ + 1ℚ) < d) →
  Σ ℕ (λ j → (0ℚ < ε j) × (ε j ≤ 1ℚ) × (ε (suc j) < d) ×
    (ones 7 * Xof bL bM (ε j) < d))
mul-budget-at bL bM d 0≤bL 0≤bM (j , shr') =
  j , 0<ε j , ε-≤-1 j
  , εsuc<d-of bL bM d j 0≤bL 0≤bM shr'
  , bound-of bL bM d j 0≤bL 0≤bM shr'

-- Drawing the index from the archimedean shrink and upgrading it.
--
-- 由阿基米德收缩给出指标并升级。
mul-budget : (bL bM d : ℚ) → 0ℚ ≤ bL → 0ℚ ≤ bM → 0ℚ < d →
  Σ ℕ (λ j → (0ℚ < ε j) × (ε j ≤ 1ℚ) × (ε (suc j) < d) ×
    (ones 7 * Xof bL bM (ε j) < d))
mul-budget bL bM d 0≤bL 0≤bM 0<d =
  mul-budget-at bL bM d 0≤bL 0≤bM
    (rat-shrink (ones 7 * Xof bL bM 1ℚ + 1ℚ) (K-nonNeg bL bM 0≤bL 0≤bM) d 0<d)

------------------------------------------------------------------------
-- Multiplication law
--
-- 乘法律

-- The seven-fold bound pushed under the size bound.
--
-- 七倍界在尺寸界之下。
fold7<d : (X d : ℚ) → ones 7 * X < d → fold 7 X < d
fold7<d X d bound = ≤-<-trans (seven-fold X) bound

-- The tail bound of the product, with the budget and its size hypotheses
-- passed in as parameters so that the budget is built only once.
--
-- 乘积的尾部界，预算及其大小假设以参数传入，从而预算只构造一次。
mul-tail-bound : (f g : ℕ → RealI) (L M : RealI) (t : ℕ) (d X : ℚ) →
  ones 7 * X < d →
  Σ ℕ (λ N → ∀ n → n ≥ N →
    ∣ reg (f n *ℝ g n) t - reg (L *ℝ M) t ∣ ≤ fold 7 X) →
  Σ ℕ (λ N → ∀ n → n ≥ N →
    ∣ reg (f n *ℝ g n) t - reg (L *ℝ M) t ∣ < d)
mul-tail-bound f g L M t d X bound (N , stepN) =
  N , (λ n n≥N → ≤-<-trans (stepN n n≥N) (fold7<d X d bound))

-- Turning the pointwise step bound into a tail bound.
--
-- 把逐点步界转成尾部界。
RegTendsto-mul-tail :
  (f g : ℕ → RealI) (L M : RealI) (t : ℕ) (d e bL bM X : ℚ) →
  0ℚ < e → e ≤ 1ℚ → ε t < e →
  0ℚ ≤ bL → 0ℚ ≤ bM →
  X ≡ (((bM + (e + ((e + e) + e))) + (bL + ((e + e) + e))) + 1ℚ) * ((e + e) + e) →
  (∀ s → ∣ reg L s ∣ ≤ bL) → (∀ s → ∣ reg M s ∣ ≤ bM) →
  ones 7 * X < d →
  RegTendsto f L → RegTendsto g M →
  Σ ℕ (λ N → ∀ n → n ≥ N →
    ∣ reg (f n *ℝ g n) t - reg (L *ℝ M) t ∣ < d)
RegTendsto-mul-tail f g L M t d e bL bM X 0<e e≤1 εt<e 0≤bL 0≤bM X≡ bL-bound bM-bound bound cf cg =
  mul-tail-bound f g L M t d X bound
    (RegTendsto-mul-step f g L M t e bL bM X 0<e e≤1 εt<e 0≤bL 0≤bM X≡
      bL-bound bM-bound cf cg)

-- Regular convergence is closed under pointwise multiplication.
--
-- 正则收敛对逐点乘法封闭。
mul-at :
  (f g : ℕ → RealI) (L M : RealI) → RegTendsto f L → RegTendsto g M →
  (d : ℚ) (bL : ℚ) (0≤bL : 0ℚ ≤ bL) (bL-bound : ∀ s → ∣ reg L s ∣ ≤ bL) →
  (bM : ℚ) (0≤bM : 0ℚ ≤ bM) (bM-bound : ∀ s → ∣ reg M s ∣ ≤ bM) →
  Σ ℕ (λ j → (0ℚ < ε j) × (ε j ≤ 1ℚ) × (ε (suc j) < d) ×
    (ones 7 * Xof bL bM (ε j) < d)) →
  Σ ℕ (λ t → ε t < d × Σ ℕ (λ N → ∀ n → n ≥ N →
    ∣ reg (f n *ℝ g n) t - reg (L *ℝ M) t ∣ < d))
mul-at f g L M cf cg d bL 0≤bL bL-bound bM 0≤bM bM-bound
  (j , 0<ej , εj≤1 , εsuc<d , bound) =
  suc j , εsuc<d
  , RegTendsto-mul-tail f g L M (suc j) d (ε j) bL bM (Xof bL bM (ε j))
      0<ej εj≤1 (ε-suc-strict j) 0≤bL 0≤bM refl bL-bound bM-bound bound cf cg

-- Feeding the magnitude bounds into the scaled argument.
--
-- 把模界喂给带尺度的论证。
mul-mag :
  (f g : ℕ → RealI) (L M : RealI) → RegTendsto f L → RegTendsto g M →
  (d : ℚ) → 0ℚ < d →
  Σ ℚ (λ B → 0ℚ ≤ B × (∀ s → ∣ reg L s ∣ ≤ B)) →
  Σ ℚ (λ B → 0ℚ ≤ B × (∀ s → ∣ reg M s ∣ ≤ B)) →
  Σ ℕ (λ t → ε t < d × Σ ℕ (λ N → ∀ n → n ≥ N →
    ∣ reg (f n *ℝ g n) t - reg (L *ℝ M) t ∣ < d))
mul-mag f g L M cf cg d 0<d (bL , 0≤bL , bL-bound) (bM , 0≤bM , bM-bound) =
  mul-at f g L M cf cg d bL 0≤bL bL-bound bM 0≤bM bM-bound
    (mul-budget bL bM d 0≤bL 0≤bM 0<d)

-- Regular convergence is closed under pointwise multiplication.
--
-- 正则收敛对逐点乘法封闭。
RegTendsto-mul :
  (f g : ℕ → RealI) (L M : RealI) →
  RegTendsto f L → RegTendsto g M →
  RegTendsto (λ n → f n *ℝ g n) (L *ℝ M)
RegTendsto-mul f g L M cf cg d 0<d =
  mul-mag f g L M cf cg d 0<d (reg-mag L) (reg-mag M)

------------------------------------------------------------------------
-- Constants and squares as instances of multiplication
--
-- 常因子与平方作为乘法的特例

-- Multiplication by a fixed real on the left preserves regular convergence,
-- since the constant sequence converges to that real.
--
-- 左侧乘以固定实数保持正则收敛，因为常序列收敛到该实数。
RegTendsto-const-mul : (c : RealI) {f : ℕ → RealI} {L : RealI} →
  RegTendsto f L → RegTendsto (λ n → c *ℝ f n) (c *ℝ L)
RegTendsto-const-mul c {f} {L} cf =
  RegTendsto-mul (λ _ → c) f c L (RegTendsto-const c) cf

-- The same on the right.
--
-- 右侧同样成立。
RegTendsto-mul-const : (c : RealI) {f : ℕ → RealI} {L : RealI} →
  RegTendsto f L → RegTendsto (λ n → f n *ℝ c) (L *ℝ c)
RegTendsto-mul-const c {f} {L} cf =
  RegTendsto-mul f (λ _ → c) L c cf (RegTendsto-const c)

-- The pointwise square of a convergent family converges to the square of its
-- limit.
--
-- 收敛族的逐点平方收敛到其极限的平方。
RegTendsto-square : {f : ℕ → RealI} {L : RealI} →
  RegTendsto f L → RegTendsto (λ n → f n *ℝ f n) (L *ℝ L)
RegTendsto-square {f} {L} cf = RegTendsto-mul f f L L cf cf
