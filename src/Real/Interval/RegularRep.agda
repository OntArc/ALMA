------------------------------------------------------------------------
-- Regular rational representatives of interval reals
--
-- 区间实数的正则有理代表
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.RegularRep where

open import Data.Empty using (⊥)
open import Data.Integer.Base using (+≤+; +<+)
open import Data.Nat using (ℕ; zero; suc; _⊔_; _^_; _∸_; s≤s; z≤n)
  renaming (_≤_ to _≤N_; _≥_ to _≥N_; _+_ to _+ℕ_; _*_ to _*ℕ_; _<_ to _<N_)
open import Data.Nat.Properties using
  (m≤m⊔n; m≤n⊔m; m+[n∸m]≡n; ^-monoʳ-≤; *-monoˡ-≤; m≤m+n; <-irrefl)
  renaming (≤-trans to ≤N-trans; ≤-refl to ≤N-refl; ≤-reflexive to ≤N-reflexive
  ; <-≤-trans to <N-≤-trans; +-comm to +-commℕ; *-identityˡ to *-identityˡℕ)
open import Data.Product using (proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _*_; _<_; _≤_; ∣_∣; _-_; positive)
open import Data.Rational.Base using (_÷_; *≤*; *<*)
open import Data.Rational.Properties using
  (<⇒≤; pos⇒nonNeg; *-monoʳ-≤-nonNeg; <-≤-trans)
open import Relation.Binary.PropositionalEquality using (sym; refl)

open import Real using (CauchySeq; ε; embed; embed-pos→≥1)
open CauchySeq using (μ)
open import Real.IntervalEquiv using
  (centre; width; width-n; recipPow2; bound-w; realI→cauchy; B<2^sucB
  ; frac-strict; 0<width; μx-dom)
open import Real.Interval using (RealI)
open import Real.Interval.Kit using (0<recipPow2)
open import Real.Interval.Reasoning using (begin≤_; begin<_; _≤∎; _≤⟨_⟩_; _≤⟨_⟩<_)

------------------------------------------------------------------------
-- The regular index
--
-- 正则下标

-- Folds the modulus of `realI→cauchy r` into a running maximum over
-- successor levels, so that `i r k` stays above the modulus at `suc k`.
--
-- 把 `realI→cauchy r` 的模数在后继层折叠为运行最大值，使 `i r k`
-- 不小于 `suc k` 处的模数。
i : RealI → ℕ → ℕ
i r zero    = μ (realI→cauchy r) (suc zero)
i r (suc t) = i r t ⊔ μ (realI→cauchy r) (suc (suc t))

i-mono : ∀ r k → i r k ≤N i r (suc k)
i-mono r k = m≤m⊔n (i r k) (μ (realI→cauchy r) (suc (suc k)))

i≥μ : ∀ r k → μ (realI→cauchy r) (suc k) ≤N i r k
i≥μ r zero    = ≤N-refl
i≥μ r (suc k) = m≤n⊔m (i r k) (μ (realI→cauchy r) (suc (suc k)))

i-step : ∀ r k d → i r k ≤N i r (d +ℕ k)
i-step r k zero    = ≤N-refl
i-step r k (suc d) = ≤N-trans (i-step r k d) (i-mono r (d +ℕ k))

i≤ : ∀ r k a → k ≤N a → i r k ≤N i r a
i≤ r k a le with i-step r k (a ∸ k)
... | ih rewrite +-commℕ (a ∸ k) k | m+[n∸m]≡n le = ih

μ-suc≤i : ∀ r k → μ (realI→cauchy r) (suc k) ≤N i r (suc k)
μ-suc≤i r k = ≤N-trans (i≥μ r k) (i-mono r k)

i≥self : ∀ r k → k ≤N i r k
i≥self r zero    = z≤n
i≥self r (suc k) = ≤N-trans (μx-dom r (suc k)) (μ-suc≤i r k)

------------------------------------------------------------------------
-- Regular rational representative
--
-- 正则有理代表

-- Evaluates the centre at the regular index.
--
-- 在正则下标处取中心值。
reg : RealI → ℕ → ℚ
reg r t = centre r (i r t)

------------------------------------------------------------------------
-- Width at the regular index
--
-- 正则下标处的宽度

width-i-M : (r : RealI) → ℕ
width-i-M r = proj₁ (bound-w (width r 0) (<⇒≤ (0<width r)))

width-i-M-bound : (r : RealI) → width r 0 ≤ embed (width-i-M r)
width-i-M-bound r = proj₂ (bound-w (width r 0) (<⇒≤ (0<width r)))

width-i-B : (r : RealI) (k : ℕ) →
  width-i-M r *ℕ suc (suc k) <N 2 ^ i r k
width-i-B r k =
  ≤N-trans (B<2^sucB (width-i-M r *ℕ suc (suc k)))
           (^-monoʳ-≤ 2 (i≥μ r k))

width-i-w≤ : (r : RealI) (k : ℕ) →
  width r (i r k) ≤ embed (width-i-M r) * recipPow2 (i r k)
width-i-w≤ r k =
  begin≤
    width r (i r k)
      ≤⟨ width-n r (i r k) ⟩
    width r 0 * recipPow2 (i r k)
      ≤⟨ *-monoʳ-≤-nonNeg
           (recipPow2 (i r k))
           {{pos⇒nonNeg (recipPow2 (i r k))
              {{positive (0<recipPow2 (i r k))}}}}
           (width-i-M-bound r) ⟩
    embed (width-i-M r) * recipPow2 (i r k)
  ≤∎

-- Bounds the width at the regular index by `frac-strict` at the folded
-- precision.
--
-- 在折叠精度处用 `frac-strict` 给出该宽度界。
width-i : ∀ r k → width r (i r k) < ε (suc k)
width-i r k =
  begin<
    width r (i r k)
      ≤⟨ width-i-w≤ r k ⟩<
    frac-strict (width-i-M r) (suc k) (i r k) (width-i-B r k)

------------------------------------------------------------------------
-- The numerator bound is not monotone in the width
--
-- 分子界对宽度不单调

-- `bound-w` returns the numerator of the normal form, and numerators are not
-- monotone in the rational order: `2 ÷ 101 ≤ 1 ÷ 50` while the numerators are
-- `2` and `1`. Monotonicity of `width-i-M` therefore does not follow from
-- monotonicity of the width.
--
-- `bound-w` 返回规范形的分子，而分子对有理序不单调：`2 ÷ 101 ≤ 1 ÷ 50`
-- 而分子为 `2` 与 `1`。`width-i-M` 的单调性因此不能由宽度的单调性推出。

bound-w-not-mono :
  ((w v : ℚ) (0<w : 0ℚ < w) (0<v : 0ℚ < v) → w ≤ v →
     proj₁ (bound-w w (<⇒≤ 0<w)) ≤N proj₁ (bound-w v (<⇒≤ 0<v))) → ⊥
bound-w-not-mono h =
  <-irrefl refl
    (<N-≤-trans (≤N-refl {suc 1})
      (h (embed 2 ÷ embed 101) (embed 1 ÷ embed 50)
        (*<* (+<+ (s≤s z≤n))) (*<* (+<+ (s≤s z≤n)))
        (*≤* (+≤+ (m≤m+n 100 1)))))

------------------------------------------------------------------------
-- Same-real regular values agree past any threshold
--
-- 同一实数的正则值在足够深处一致

reg-reg-ia : ∀ r k a → a ≥N k → i r a ≥N μ (realI→cauchy r) (suc k)
reg-reg-ia r k a a≥k = ≤N-trans (i≥μ r k) (i≤ r k a a≥k)

reg-reg-ib : ∀ r k b → b ≥N k → i r b ≥N μ (realI→cauchy r) (suc k)
reg-reg-ib r k b b≥k = ≤N-trans (i≥μ r k) (i≤ r k b b≥k)

reg-reg : ∀ r k a b → a ≥N k → b ≥N k →
  ∣ reg r a - reg r b ∣ < ε (suc k)
reg-reg r k a b a≥k b≥k =
  CauchySeq.cauchy (realI→cauchy r) (suc k) (i r a) (i r b)
    (reg-reg-ia r k a a≥k) (reg-reg-ib r k b b≥k)

------------------------------------------------------------------------
-- Fold index lower bound
--
-- 折叠下标下界

fold≥k+4 : ∀ r k → i r (suc k) ≥N suc (suc (suc (suc k)))
fold≥k+4 r k =
  ≤N-trans (s≤s prod) (i≥μ r (suc k))
  where
  w0 = width r 0
  M0 = proj₁ (bound-w w0 (<⇒≤ (0<width r)))
  w0≤M0 = proj₂ (bound-w w0 (<⇒≤ (0<width r)))
  M0≥1 : 1 ≤N M0
  M0≥1 = embed-pos→≥1 M0 (<-≤-trans (0<width r) w0≤M0)
  n3 = suc (suc (suc k))
  prod : n3 ≤N M0 *ℕ n3
  prod =
    ≤N-trans (≤N-reflexive (sym (*-identityˡℕ n3)))
             (*-monoˡ-≤ n3 M0≥1)
