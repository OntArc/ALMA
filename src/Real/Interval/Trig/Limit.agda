------------------------------------------------------------------------
-- Limits of alternating series
--
-- 交错级数的极限
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Limit where

open import Data.Nat using (ℕ; zero; suc; _⊔_; s≤s)
  renaming (_≤_ to _≤ℕ_; _<_ to _<ℕ_; _*_ to _*ℕ_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; n≤1+n; ^-monoʳ-≤)
  renaming (≤-trans to ≤-transℕ; ≤-<-trans to ≤-<-transℕ
  ; <-≤-trans to <-≤-transℕ)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _<_; _≤_; _+_; _-_; _*_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; ≤-<-trans; +-mono-<; +-mono-<-≤; +-monoʳ-<
  ; +-mono-≤; +-assoc; ∣p+q∣≤∣p∣+∣q∣; +-inverseʳ; 0≤p⇒∣p∣≡p)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂)

open import Base.RationalRing using (telescope)
open import Real using (ε; 0<ε; ε-half; embed; embed-suc-pos; embed-mono-<)
open import Real.Archimedean using (lt-add-right)
open import Real.CauchyToInterval using (K; M; μ≤M; centre-cauchy→realI)
open import Real.IntervalEquiv using (centre; n<2^n)
open import Real.Interval.Atan.Core using (altSum; sign)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Rational using (recip-lt-of-lt)
open import Real.Interval.Reasoning using (_≤⟨_⟩<[_]; _<⟨_⟩<[_]; _<⟨_⟩≈[_])
open import Real.Interval.Trig.Series using (altLimit; altSeq)

------------------------------------------------------------------------
-- Precision levels
--
-- 精度层

-- A strictly larger level carries a strictly smaller tolerance.
--
-- 层数严格更大时容差严格更小。
ε-lt-of-lt : (j m : ℕ) → j <ℕ m → ε m < ε j
ε-lt-of-lt j m j<m =
  recip-lt-of-lt (embed (suc j)) (embed (suc m))
    {{embed-suc-pos}} {{embed-suc-pos}}
    (embed-mono-< {suc j} {suc m} (s≤s j<m))

-- The level at which four copies make one tolerance of level k.
--
-- 四份容差恰好凑成第 k 层一份容差的层。
ε-level : ℕ → ℕ
ε-level k = suc (2 *ℕ suc (2 *ℕ k))

-- Four copies at ε-level k sum exactly to ε k.
--
-- ε-level k 处的四份容差求和恰为 ε k。
ε-quad : (k : ℕ)
       → (ε (ε-level k) + ε (ε-level k))
         + (ε (ε-level k) + ε (ε-level k)) ≡ ε k
ε-quad k =
  trans (cong₂ _+_ (ε-half (suc (2 *ℕ k))) (ε-half (suc (2 *ℕ k))))
        (ε-half k)

-- Three copies at ε-level k still lie below ε k.
--
-- ε-level k 处的三份容差仍在 ε k 之下。
ε-triple : (k : ℕ)
         → (ε (ε-level k) + ε (ε-level k)) + ε (ε-level k) < ε k
ε-triple k =
  _<⟨_⟩≈[_] ((ε (ε-level k) + ε (ε-level k)) + ε (ε-level k))
    (lt-add-right ((ε (ε-level k) + ε (ε-level k)) + ε (ε-level k))
                  (0<ε (ε-level k)))
    (trans (+-assoc (ε (ε-level k) + ε (ε-level k))
                    (ε (ε-level k)) (ε (ε-level k)))
           (ε-quad k))

------------------------------------------------------------------------
-- Centres of alternating-series limits
--
-- 交错级数极限的中心

-- The centre at a level is the sampled partial sum of the series.
--
-- 某一层的中心即级数在采样下标处的部分和。
centre-altLimit : (a : ℕ → ℚ) (μ : ℕ → ℕ)
  (p : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
       → ∣ altSum a n - altSum a m ∣ < ε k)
  (n : ℕ) → centre (altLimit a μ p) n ≡ altSum a (M (altSeq a μ p) n)
centre-altLimit a μ p n = centre-cauchy→realI (altSeq a μ p) n

------------------------------------------------------------------------
-- Splitting a difference at intermediate points
--
-- 在中间点处拆分差

-- A difference splits at one intermediate point.
--
-- 一个差在一个中间点处一分为二。
gap-mid : (a b c : ℚ) → ∣ a - b ∣ ≤ ∣ a - c ∣ + ∣ c - b ∣
gap-mid a b c =
  ≤-trans (≤-reflexive (sym (cong ∣_∣ (telescope a c b))))
          (∣p+q∣≤∣p∣+∣q∣ (a - c) (c - b))

-- A difference splits at two intermediate points.
--
-- 一个差在两个中间点处一分为三。
gap-three : (a b c d : ℚ)
          → ∣ a - b ∣ ≤ ∣ a - c ∣ + (∣ c - d ∣ + ∣ d - b ∣)
gap-three a b c d =
  ≤-trans (gap-mid a b c)
          (+-mono-≤ (≤-refl {∣ a - c ∣}) (gap-mid c b d))

-- The split bound turns into a strict bound from three strict bounds.
--
-- 三段严格的界合起来给出拆分的严格界。
gap-lt : (a b c d : ℚ) (eK ej : ℚ)
       → ∣ a - c ∣ < eK → ∣ c - d ∣ < ej → ∣ d - b ∣ < eK
       → ∣ a - b ∣ < eK + (ej + eK)
gap-lt a b c d eK ej b1 b2 b3 =
  ≤-<-trans (gap-three a b c d)
            (+-mono-< b1 (+-mono-< b2 b3))

------------------------------------------------------------------------
-- Budgeting three strict bounds below one tolerance
--
-- 把三条严格界压到一份容差之下

-- A smaller outer bound moves the two-step sum off the budget.
--
-- 更小的外侧界把两步之和推出原来的预算。
budget-mid : (eK ej : ℚ) → eK < ej → (eK + ej) + eK < (ej + ej) + ej
budget-mid eK ej eK<ej =
  _<⟨_⟩<[_] ((eK + ej) + eK)
    (+-mono-<-≤ (+-mono-<-≤ eK<ej (≤-refl {ej})) (≤-refl {eK}))
    (+-monoʳ-< (ej + ej) eK<ej)

-- The same budget read with the outer bound on the right.
--
-- 把外侧界写在右端的同一预算。
budget : (eK ej : ℚ) → eK < ej → eK + (ej + eK) < (ej + ej) + ej
budget eK ej eK<ej =
  ≤-<-trans (≤-reflexive (sym (+-assoc eK ej eK))) (budget-mid eK ej eK<ej)

------------------------------------------------------------------------
-- The sampled index passes the doubling index
--
-- 采样下标越过二的幂下标

-- Every index lies strictly below K at the same index.
--
-- 每个下标都严格小于同下标的 K。
n<K : (n : ℕ) → n <ℕ K n
n<K n = <-≤-transℕ (n<2^n n) (^-monoʳ-≤ 2 (≤-transℕ (n≤1+n n) (n≤1+n (suc n))))

------------------------------------------------------------------------
-- The common reference index
--
-- 共同的参照下标

-- The reference index passes both moduli and the closeness witness.
--
-- 参照下标同时越过两个模数与接近见证。
lim-P : (μ ν : ℕ → ℕ) (N0 n : ℕ) → ℕ
lim-P μ ν N0 n = (N0 ⊔ μ (K n)) ⊔ ν (K n)

-- The first modulus lies below the reference index.
--
-- 第一个模数落在参照下标之下。
lim-P-μ : (μ ν : ℕ → ℕ) (N0 n : ℕ) → μ (K n) ≤ℕ lim-P μ ν N0 n
lim-P-μ μ ν N0 n =
  ≤-transℕ (m≤n⊔m N0 (μ (K n))) (m≤m⊔n (N0 ⊔ μ (K n)) (ν (K n)))

-- The second modulus lies below the reference index.
--
-- 第二个模数落在参照下标之下。
lim-P-ν : (μ ν : ℕ → ℕ) (N0 n : ℕ) → ν (K n) ≤ℕ lim-P μ ν N0 n
lim-P-ν μ ν N0 n = m≤n⊔m (N0 ⊔ μ (K n)) (ν (K n))

-- The closeness witness lies below the reference index.
--
-- 接近见证落在参照下标之下。
lim-P-N0 : (μ ν : ℕ → ℕ) (N0 n : ℕ) → N0 ≤ℕ lim-P μ ν N0 n
lim-P-N0 μ ν N0 n =
  ≤-transℕ (m≤m⊔n N0 (μ (K n))) (m≤m⊔n (N0 ⊔ μ (K n)) (ν (K n)))

-- The doubling index of a large level lies above the level.
--
-- 足够大下标处的二的幂下标高于该层。
lim-j<K : (k N0 n : ℕ) → (N0 ⊔ ε-level k) ≤ℕ n → ε-level k <ℕ K n
lim-j<K k N0 n n≥ =
  ≤-<-transℕ (≤-transℕ (m≤n⊔m N0 (ε-level k)) n≥) (n<K n)

------------------------------------------------------------------------
-- The gap at the sampled centres
--
-- 采样中心处的间距

-- Three strict bounds at the sampled indices give the gap bound.
--
-- 采样下标处的三条严格界给出间距界。
lim-gap :
  (a b : ℕ → ℚ) (μ ν : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
       → ∣ altSum a n - altSum a m ∣ < ε k)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
       → ∣ altSum b n - altSum b m ∣ < ε k)
  (k n N0 : ℕ)
  (h0 : ∀ t → N0 ≤ℕ t → ∣ altSum a t - altSum b t ∣ < ε (ε-level k))
  (j<K : ε-level k <ℕ K n)
  → ∣ altSum a (M (altSeq a μ pa) n) - altSum b (M (altSeq b ν pb) n) ∣
    < ε (K n) + (ε (ε-level k) + ε (K n))
lim-gap a b μ ν pa pb k n N0 h0 j<K =
  gap-lt (altSum a (M (altSeq a μ pa) n))
         (altSum b (M (altSeq b ν pb) n))
         (altSum a (lim-P μ ν N0 n))
         (altSum b (lim-P μ ν N0 n))
         (ε (K n)) (ε (ε-level k))
         (pa (K n) (M (altSeq a μ pa) n) (lim-P μ ν N0 n)
             (μ≤M (altSeq a μ pa) n) (lim-P-μ μ ν N0 n))
         (h0 (lim-P μ ν N0 n) (lim-P-N0 μ ν N0 n))
         (pb (K n) (lim-P μ ν N0 n) (M (altSeq b ν pb) n)
             (lim-P-ν μ ν N0 n) (μ≤M (altSeq b ν pb) n))

-- The gap falls below three copies of the fine tolerance.
--
-- 间距落在三份细容差之下。
lim-small :
  (a b : ℕ → ℚ) (μ ν : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
       → ∣ altSum a n - altSum a m ∣ < ε k)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
       → ∣ altSum b n - altSum b m ∣ < ε k)
  (k n N0 : ℕ)
  (h0 : ∀ t → N0 ≤ℕ t → ∣ altSum a t - altSum b t ∣ < ε (ε-level k))
  (j<K : ε-level k <ℕ K n)
  → ∣ altSum a (M (altSeq a μ pa) n) - altSum b (M (altSeq b ν pb) n) ∣
    < (ε (ε-level k) + ε (ε-level k)) + ε (ε-level k)
lim-small a b μ ν pa pb k n N0 h0 j<K =
  _<⟨_⟩<[_] (∣ altSum a (M (altSeq a μ pa) n)
                - altSum b (M (altSeq b ν pb) n) ∣)
    (lim-gap a b μ ν pa pb k n N0 h0 j<K)
    (budget (ε (K n)) (ε (ε-level k))
            (ε-lt-of-lt (ε-level k) (K n) j<K))

-- The same gap falls below one tolerance of level k.
--
-- 同一间距落在第 k 层的一份容差之下。
lim-small-eps :
  (a b : ℕ → ℚ) (μ ν : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
       → ∣ altSum a n - altSum a m ∣ < ε k)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
       → ∣ altSum b n - altSum b m ∣ < ε k)
  (k n N0 : ℕ)
  (h0 : ∀ t → N0 ≤ℕ t → ∣ altSum a t - altSum b t ∣ < ε (ε-level k))
  (j<K : ε-level k <ℕ K n)
  → ∣ altSum a (M (altSeq a μ pa) n) - altSum b (M (altSeq b ν pb) n) ∣
    < ε k
lim-small-eps a b μ ν pa pb k n N0 h0 j<K =
  _<⟨_⟩<[_] (∣ altSum a (M (altSeq a μ pa) n)
                - altSum b (M (altSeq b ν pb) n) ∣)
    (lim-small a b μ ν pa pb k n N0 h0 j<K)
    (ε-triple k)

------------------------------------------------------------------------
-- The equality of two alternating-series limits
--
-- 两个交错级数极限的相等

-- The witness index of the closeness condition at a level.
--
-- 某一层接近条件的见证下标。
lim-witness : (k N0 : ℕ) → ℕ
lim-witness k N0 = N0 ⊔ ε-level k

-- The centres of two alternating-series limits are within one tolerance.
--
-- 两个交错级数极限的中心落在一份容差之内。
lim-step :
  (a b : ℕ → ℚ) (μ ν : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
       → ∣ altSum a n - altSum a m ∣ < ε k)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
       → ∣ altSum b n - altSum b m ∣ < ε k)
  (k N0 : ℕ)
  (h0 : ∀ t → N0 ≤ℕ t → ∣ altSum a t - altSum b t ∣ < ε (ε-level k))
  (n : ℕ) (n≥ : lim-witness k N0 ≤ℕ n)
  → ∣ centre (altLimit a μ pa) n - centre (altLimit b ν pb) n ∣ < ε k
lim-step a b μ ν pa pb k N0 h0 n n≥ =
  _≤⟨_⟩<[_] (∣ centre (altLimit a μ pa) n - centre (altLimit b ν pb) n ∣)
    (≤-reflexive (cong₂ (λ p q → ∣ p - q ∣)
      (centre-altLimit a μ pa n) (centre-altLimit b ν pb n)))
    (lim-small-eps a b μ ν pa pb k n N0 h0 (lim-j<K k N0 n n≥))

-- Pointwise closeness of the partial sums makes the limits equal.
--
-- 部分和逐点接近使两个极限相等。
altLimit-cong :
  (a b : ℕ → ℚ) (μ ν : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
       → ∣ altSum a n - altSum a m ∣ < ε k)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
       → ∣ altSum b n - altSum b m ∣ < ε k)
  (close : ∀ k → Σ ℕ (λ N → ∀ n → N ≤ℕ n
            → ∣ altSum a n - altSum b n ∣ < ε k))
  → altLimit a μ pa ≈ℝ altLimit b ν pb
altLimit-cong a b μ ν pa pb close k =
  lim-witness k (proj₁ (close (ε-level k))),
  lim-step a b μ ν pa pb k (proj₁ (close (ε-level k)))
    (proj₂ (close (ε-level k)))

------------------------------------------------------------------------
-- Equal terms at every index
--
-- 每个下标处被加项相等

-- Partial sums respect pointwise equality of the terms.
--
-- 部分和对被加项的逐点相等保持相等。
altSum-cong : (a b : ℕ → ℚ) (h : ∀ j → a j ≡ b j) (n : ℕ)
            → altSum a n ≡ altSum b n
altSum-cong a b h zero = refl
altSum-cong a b h (suc n) =
  cong₂ _+_ (altSum-cong a b h n) (cong (λ z → sign n * z) (h n))

-- The absolute value of a rational subtracted from itself is zero.
--
-- 有理数自减的绝对值是零。
abs-self-zero : (x : ℚ) → ∣ x - x ∣ ≡ 0ℚ
abs-self-zero x =
  trans (cong ∣_∣ (+-inverseʳ x)) (0≤p⇒∣p∣≡p (≤-refl {0ℚ}))

-- Equal terms make the sampled difference vanish at every index.
--
-- 被加项相等使每个下标处的采样差为零。
sum-diff-zero : (a b : ℕ → ℚ) (h : ∀ j → a j ≡ b j) (n : ℕ)
              → ∣ altSum a n - altSum b n ∣ ≡ 0ℚ
sum-diff-zero a b h n =
  trans (cong (λ z → ∣ z - altSum b n ∣) (altSum-cong a b h n))
        (abs-self-zero (altSum b n))

-- Pointwise equal terms meet the closeness premise at every level.
--
-- 逐点相等的被加项在每一层都满足接近前提。
close-of-eq : (a b : ℕ → ℚ) (h : ∀ j → a j ≡ b j) (k : ℕ)
            → Σ ℕ (λ N → ∀ n → N ≤ℕ n
              → ∣ altSum a n - altSum b n ∣ < ε k)
close-of-eq a b h k =
  zero , (λ n _ → ≤-<-trans (≤-reflexive (sum-diff-zero a b h n)) (0<ε k))

-- Pointwise equal terms give equal alternating-series limits.
--
-- 逐点相等的被加项给出相等的交错级数极限。
altLimit-cong-eq :
  (a b : ℕ → ℚ) (μ ν : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
       → ∣ altSum a n - altSum a m ∣ < ε k)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
       → ∣ altSum b n - altSum b m ∣ < ε k)
  (h : ∀ j → a j ≡ b j)
  → altLimit a μ pa ≈ℝ altLimit b ν pb
altLimit-cong-eq a b μ ν pa pb h =
  altLimit-cong a b μ ν pa pb (close-of-eq a b h)
