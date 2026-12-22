------------------------------------------------------------------------
-- Additivity of alternating-series limits
--
-- 交错级数极限的加法性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.AltLimitAdd where

open import Data.Nat using (ℕ; suc; _⊔_; _*_) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m)
  renaming (≤-trans to ≤-transℕ; ≤-<-trans to ≤-<-transℕ)
open import Data.Product using (_,_)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _≤_; _<_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; <⇒≤; ≤-<-trans; <-≤-trans; <-trans; +-mono-<
  ; +-mono-≤; +-monoʳ-<; +-identityˡ; +-inverseʳ; ∣p+q∣≤∣p∣+∣q∣
  ; 0≤p⇒∣p∣≡p; +-comm)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; trans)

open import Real using (ε; ε-half)
open import Real.CauchyToInterval using (K; M; μ≤M)
open import Real.Interval.Arith using (_+ℝ_)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym)
open import Real.Interval.Node using (centre-add)
open import Real.Interval.Rational using (sub-add)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Trig.CosAddPoint using (altSum-add)
open import Real.Interval.Trig.Limit using
  (ε-level; ε-lt-of-lt; ε-triple; n<K; centre-altLimit; gap-three
  ; altLimit-cong-eq)
open import Real.Interval.Trig.Series using (altLimit; altSeq)
open import Real.IntervalEquiv using (centre)

------------------------------------------------------------------------
-- The modulus of a sum of coefficients
--
-- 系数和所用的模数

-- The difference of the summed partial sums splits into two differences.
--
-- 系数和的部分随之差劈成两个差。
altAdd-diff : (a b : ℕ → ℚ) (n m : ℕ)
  → altSum (λ j → a j + b j) n - altSum (λ j → a j + b j) m
    ≡ (altSum a n - altSum a m) + (altSum b n - altSum b m)
altAdd-diff a b n m =
  trans (cong₂ (λ p q → p - q) (altSum-add a b n) (altSum-add a b m))
        (sub-add (altSum a n) (altSum b n) (altSum a m) (altSum b m))

-- The split difference obeys the triangle inequality.
--
-- 劈开后的差满足三角不等式。
altAdd-abs : (a b : ℕ → ℚ) (n m : ℕ)
  → ∣ altSum (λ j → a j + b j) n - altSum (λ j → a j + b j) m ∣
    ≤ ∣ altSum a n - altSum a m ∣ + ∣ altSum b n - altSum b m ∣
altAdd-abs a b n m =
  ≤-trans (≤-reflexive (cong ∣_∣ (altAdd-diff a b n m)))
          (∣p+q∣≤∣p∣+∣q∣ (altSum a n - altSum a m) (altSum b n - altSum b m))

-- Two strict bounds and the halving identity give one strict bound.
--
-- 两条严格界配合折半恒等式给出一条严格界。
altAdd-bound : (a b : ℕ → ℚ) (μ ν : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
      → ∣ altSum a n - altSum a m ∣ < ε k)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
      → ∣ altSum b n - altSum b m ∣ < ε k)
  (k n m : ℕ)
  → μ (suc (2 * k)) ⊔ ν (suc (2 * k)) ≤ℕ n
  → μ (suc (2 * k)) ⊔ ν (suc (2 * k)) ≤ℕ m
  → ∣ altSum a n - altSum a m ∣ + ∣ altSum b n - altSum b m ∣ < ε k
altAdd-bound a b μ ν pa pb k n m n≥ m≥ =
  let
    μk = μ (suc (2 * k))
    νk = ν (suc (2 * k))
    μk≤n = ≤-transℕ (m≤m⊔n μk νk) n≥
    μk≤m = ≤-transℕ (m≤m⊔n μk νk) m≥
    νk≤n = ≤-transℕ (m≤n⊔m μk νk) n≥
    νk≤m = ≤-transℕ (m≤n⊔m μk νk) m≥
  in <-≤-trans
       (+-mono-< (pa (suc (2 * k)) n m μk≤n μk≤m)
                 (pb (suc (2 * k)) n m νk≤n νk≤m))
       (≤-reflexive (ε-half k))

-- Both moduli shift by twice the level, and halving turns the two
-- precisions into one.
--
-- 两个模数都按层数的两倍错位，折半把两份精度并成一份。
altAdd-pair : (a b : ℕ → ℚ) (μ ν : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
      → ∣ altSum a n - altSum a m ∣ < ε k)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
      → ∣ altSum b n - altSum b m ∣ < ε k)
  (k n m : ℕ)
  → μ (suc (2 * k)) ⊔ ν (suc (2 * k)) ≤ℕ n
  → μ (suc (2 * k)) ⊔ ν (suc (2 * k)) ≤ℕ m
  → ∣ altSum (λ j → a j + b j) n - altSum (λ j → a j + b j) m ∣ < ε k
altAdd-pair a b μ ν pa pb k n m n≥ m≥ =
  ≤-<-trans (altAdd-abs a b n m)
    (altAdd-bound a b μ ν pa pb k n m n≥ m≥)

------------------------------------------------------------------------
-- A gap with an exactly equal intermediate value
--
-- 中间值精确相等的间距

-- Three pieces bound the gap, the middle piece vanishing exactly.
--
-- 三段界住间距，中间一段恰好消失。
add-gap : (u s t v e : ℚ)
  → ∣ u - s ∣ ≤ e + e → s ≡ t → ∣ t - v ∣ < e
  → ∣ u - v ∣ < (e + e) + e
add-gap u s t v e us st tv =
  let
    ze : ∣ s - t ∣ ≡ 0ℚ
    ze = trans
           (cong ∣_∣ (trans (cong₂ _-_ st refl) (+-inverseʳ t)))
           (0≤p⇒∣p∣≡p {0ℚ} (≤-refl {0ℚ}))
    ze-part : ∣ s - t ∣ + ∣ t - v ∣ ≡ ∣ t - v ∣
    ze-part = trans (cong₂ _+_ ze refl) (+-identityˡ ∣ t - v ∣)
    tv-shift : ∣ t - v ∣ < 0ℚ + e
    tv-shift = <-≤-trans tv (≤-reflexive (sym (+-identityˡ e)))
    second : ∣ s - t ∣ + ∣ t - v ∣ < 0ℚ + e
    second = ≤-<-trans (≤-reflexive ze-part) tv-shift
    mid : (e + e) + (∣ s - t ∣ + ∣ t - v ∣) < (e + e) + (0ℚ + e)
    mid = +-monoʳ-< (e + e) second
    chained : ∣ u - v ∣ ≤ (e + e) + (∣ s - t ∣ + ∣ t - v ∣)
    chained = ≤-trans (gap-three u v s t)
                (+-mono-≤ us (≤-refl {∣ s - t ∣ + ∣ t - v ∣}))
    last : (e + e) + (0ℚ + e) ≤ (e + e) + e
    last = ≤-reflexive (cong ((e + e) +_) (+-identityˡ e))
    chained-mid : ∣ u - v ∣ < (e + e) + (0ℚ + e)
    chained-mid = ≤-<-trans chained mid
  in <-≤-trans chained-mid last

------------------------------------------------------------------------
-- Three sampled precisions below one tolerance
--
-- 三份采样精度落在一份容差之下

-- Three copies of the sampled precision stay below the level tolerance.
--
-- 三份采样精度之和仍在该层容差之下。
three-eps : (k n : ℕ) → ε-level k ≤ℕ n
  → (ε (K n) + ε (K n)) + ε (K n) < ε k
three-eps k n lev≤n =
  ≤-<-trans
    (+-mono-≤ (+-mono-≤ e≤ e≤) e≤)
    (ε-triple k)
  where
  e≤ : ε (K n) ≤ ε (ε-level k)
  e≤ = <⇒≤ (ε-lt-of-lt (ε-level k) (K n) (≤-<-transℕ lev≤n (n<K n)))

------------------------------------------------------------------------
-- The additive law for alternating-series limits
--
-- 交错级数极限的加法律

-- The sum of two limits is the limit of the summed coefficients.
--
-- 两个极限之和等于系数和所成的极限。
altLimit-add : (a b : ℕ → ℚ) (μ ν : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
      → ∣ altSum a n - altSum a m ∣ < ε k)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
      → ∣ altSum b n - altSum b m ∣ < ε k)
  → altLimit a μ pa +ℝ altLimit b ν pb
    ≈ℝ altLimit (λ j → a j + b j)
              (λ j → μ (suc (2 * j)) ⊔ ν (suc (2 * j)))
              (altAdd-pair a b μ ν pa pb)
altLimit-add a b μ ν pa pb k =
  ε-level k , λ n lev≤n →
    let
      c = λ j → a j + b j
      μc = λ j → μ (suc (2 * j)) ⊔ ν (suc (2 * j))
      pc = altAdd-pair a b μ ν pa pb
      ea = altSeq a μ pa
      eb = altSeq b ν pb
      ec = altSeq c μc pc
      Ma = M ea n
      Mb = M eb n
      Mc = M ec n
      P = (Ma ⊔ Mb) ⊔ Mc
      e = ε (K n)
      μMa : μ (K n) ≤ℕ Ma
      μMa = μ≤M ea n
      νMb : ν (K n) ≤ℕ Mb
      νMb = μ≤M eb n
      μcMc : μc (K n) ≤ℕ Mc
      μcMc = μ≤M ec n
      Ma≤P : Ma ≤ℕ P
      Ma≤P = ≤-transℕ (m≤m⊔n Ma Mb) (m≤m⊔n (Ma ⊔ Mb) Mc)
      Mb≤P : Mb ≤ℕ P
      Mb≤P = ≤-transℕ (m≤n⊔m Ma Mb) (m≤m⊔n (Ma ⊔ Mb) Mc)
      Mc≤P : Mc ≤ℕ P
      Mc≤P = m≤n⊔m (Ma ⊔ Mb) Mc
      μP : μ (K n) ≤ℕ P
      μP = ≤-transℕ μMa Ma≤P
      νP : ν (K n) ≤ℕ P
      νP = ≤-transℕ νMb Mb≤P
      μcP : μc (K n) ≤ℕ P
      μcP = ≤-transℕ μcMc Mc≤P
      u = altSum a Ma + altSum b Mb
      s = altSum a P + altSum b P
      t = altSum c P
      v = altSum c Mc
      us-abs : ∣ u - s ∣ ≤ ∣ altSum a Ma - altSum a P ∣ + ∣ altSum b Mb - altSum b P ∣
      us-abs = ≤-trans
                (≤-reflexive (cong ∣_∣
                  (sub-add (altSum a Ma) (altSum b Mb) (altSum a P) (altSum b P))))
                (∣p+q∣≤∣p∣+∣q∣ (altSum a Ma - altSum a P) (altSum b Mb - altSum b P))
      us : ∣ u - s ∣ ≤ e + e
      us = ≤-trans us-abs
             (+-mono-≤ (<⇒≤ (pa (K n) Ma P μMa μP))
                       (<⇒≤ (pb (K n) Mb P νMb νP)))
      st : s ≡ t
      st = sym (altSum-add a b P)
      tv : ∣ t - v ∣ < e
      tv = pc (K n) P Mc μcP μcMc
      left-eq : centre (altLimit a μ pa +ℝ altLimit b ν pb) n ≡ u
      left-eq = trans
                  (centre-add (altLimit a μ pa) (altLimit b ν pb) n)
                  (cong₂ _+_ (centre-altLimit a μ pa n)
                             (centre-altLimit b ν pb n))
      right-eq : centre (altLimit c μc pc) n ≡ v
      right-eq = centre-altLimit c μc pc n
      gap-eq : ∣ centre (altLimit a μ pa +ℝ altLimit b ν pb) n
                 - centre (altLimit c μc pc) n ∣ ≡ ∣ u - v ∣
      gap-eq = cong₂ (λ p q → ∣ p - q ∣) left-eq right-eq
      core = add-gap u s t v e us st tv
      core-budget : ∣ u - v ∣ < ε k
      core-budget = <-trans core (three-eps k n lev≤n)
    in ≤-<-trans (≤-reflexive gap-eq) core-budget

------------------------------------------------------------------------
-- The two orders of the additive law coincide
--
-- 加法律的两种次序一致

-- Swapping the summands swaps the two sides of the additive law.
--
-- 交换加项即交换加法律的两端。
altLimit-add-comm : (a b : ℕ → ℚ) (μ ν : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
      → ∣ altSum a n - altSum a m ∣ < ε k)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
      → ∣ altSum b n - altSum b m ∣ < ε k)
  → altLimit a μ pa +ℝ altLimit b ν pb
    ≈ℝ altLimit b ν pb +ℝ altLimit a μ pa
altLimit-add-comm a b μ ν pa pb = beginℝ
  altLimit a μ pa +ℝ altLimit b ν pb
    ≈ℝ⟨ altLimit-add a b μ ν pa pb ⟩
  altLimit (λ j → a j + b j)
    (λ j → μ (suc (2 * j)) ⊔ ν (suc (2 * j)))
    (altAdd-pair a b μ ν pa pb)
    ≈ℝ⟨ altLimit-cong-eq (λ j → a j + b j) (λ j → b j + a j)
          (λ j → μ (suc (2 * j)) ⊔ ν (suc (2 * j)))
          (λ j → ν (suc (2 * j)) ⊔ μ (suc (2 * j)))
          (altAdd-pair a b μ ν pa pb)
          (altAdd-pair b a ν μ pb pa)
          (λ j → +-comm (a j) (b j)) ⟩
  altLimit (λ j → b j + a j)
    (λ j → ν (suc (2 * j)) ⊔ μ (suc (2 * j)))
    (altAdd-pair b a ν μ pb pa)
    ≈ℝ⟨ ≈ℝ-sym (altLimit-add b a ν μ pb pa) ⟩
  altLimit b ν pb +ℝ altLimit a μ pa
  ∎ℝ
