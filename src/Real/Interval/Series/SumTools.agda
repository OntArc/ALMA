------------------------------------------------------------------------
-- Finite sums and alternating-sum tools
--
-- 有限和与交错和工具
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Series.SumTools where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; _∸_)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; _<_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-<-trans; ≤-reflexive; +-mono-≤; +-identityˡ; +-assoc
  ; +-identityʳ; *-identityˡ; *-zeroʳ; *-distribʳ-+; *-distribˡ-+
  ; ∣p+q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣; <-irrefl; 0≤p⇒∣p∣≡p; <-respˡ-≡)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using
  (0≤1; neg-sub; sub-sum-swap; sub-add-split; neg-0; +interchange)
open import Real using (CauchySeq; ε; 0<ε; 2ℚ)
open import Real.IntervalEquiv using (recipPow2)
open import Real.Interval.Atan.Core using (altSum; altSum-tail; shift; sign)
open import Real.Interval.Bounded using (m≤m+nℚ)
open import Real.Interval.Kit using (0≤recipPow2; abs-self-diff)
open import Real.Interval.Rational using (suc∸1)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎; _≤⟨_⟩≈[_])
open import Real.Interval.Series.Bounds using (two-mul-add; two-nonNeg)
open import Real.Interval.Trig.SumSquare using (sign-mul-abs)
open import Real.Interval.WeakArith using (two-r-step)

------------------------------------------------------------------------
-- Finite prefix sums
--
-- 有限前缀和

-- The finite sum of a rational sequence up to a given index.
--
-- 有理数列到给定下标为止的有限和。
sumTo : (ℕ → ℚ) → ℕ → ℚ
sumTo f zero    = f zero
sumTo f (suc N) = sumTo f N + f (suc N)

-- Pointwise bounds upgrade to bounds of the finite sums.
--
-- 逐点界升级为有限和的界。
sumTo-mono : (f g : ℕ → ℚ) → ((i : ℕ) → f i ≤ g i)
           → (N : ℕ) → sumTo f N ≤ sumTo g N
sumTo-mono f g h zero = h zero
sumTo-mono f g h (suc N) =
  +-mono-≤ (sumTo-mono f g h N) (h (suc N))

-- A constant right factor factors out of the finite sum.
--
-- 固定的右因子可以从有限和里提出来。
sumTo-scale : (f : ℕ → ℚ) (c : ℚ) (N : ℕ)
            → sumTo (λ i → f i * c) N ≡ sumTo f N * c
sumTo-scale f c zero = refl
sumTo-scale f c (suc N) = begin
  sumTo (λ i → f i * c) (suc N)
    ≡⟨ cong (_+ (f (suc N) * c)) (sumTo-scale f c N) ⟩
  sumTo f N * c + f (suc N) * c
    ≡⟨ sym (*-distribʳ-+ c (sumTo f N) (f (suc N))) ⟩
  (sumTo f N + f (suc N)) * c
    ≡⟨⟩
  sumTo f (suc N) * c ∎

-- The absolute value of a finite sum is bounded by the sum of absolute values.
--
-- 有限和的绝对值不超过绝对值之和。
sumTo-abs : (f : ℕ → ℚ) (N : ℕ) → ∣ sumTo f N ∣ ≤ sumTo (λ i → ∣ f i ∣) N
sumTo-abs f zero = ≤-refl
sumTo-abs f (suc N) =
  ≤-trans (∣p+q∣≤∣p∣+∣q∣ (sumTo f N) (f (suc N)))
    (+-mono-≤ (sumTo-abs f N) (≤-refl {∣ f (suc N) ∣}))

-- A finite sum of nonnegative terms is nonnegative.
--
-- 非负项的有限和为非负。
sumTo-nonNeg : (f : ℕ → ℚ) → ((i : ℕ) → 0ℚ ≤ f i)
             → (N : ℕ) → 0ℚ ≤ sumTo f N
sumTo-nonNeg f h zero = h zero
sumTo-nonNeg f h (suc N) =
  ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
    (+-mono-≤ (sumTo-nonNeg f h N) (h (suc N)))

------------------------------------------------------------------------
-- Congruence and additivity of the finite sum
--
-- 有限和的同余与加法性

-- Pointwise equal summands have equal finite sums.
--
-- 逐点相等的被加项有相等的有限和。
sumTo-cong : (f g : ℕ → ℚ) → ((i : ℕ) → f i ≡ g i) → (N : ℕ)
           → sumTo f N ≡ sumTo g N
sumTo-cong f g h zero = h zero
sumTo-cong f g h (suc N) =
  cong₂ _+_ (sumTo-cong f g h N) (h (suc N))

-- The finite sum of a pointwise sum is the sum of the finite sums.
--
-- 逐点和的有限和等于有限和之和。
sumTo-add : (f g : ℕ → ℚ) (N : ℕ)
          → sumTo (λ i → f i + g i) N ≡ sumTo f N + sumTo g N
sumTo-add f g zero = refl
sumTo-add f g (suc N) = begin
  sumTo (λ i → f i + g i) (suc N)
    ≡⟨ cong (_+ (f (suc N) + g (suc N))) (sumTo-add f g N) ⟩
  (sumTo f N + sumTo g N) + (f (suc N) + g (suc N))
    ≡⟨ +interchange (sumTo f N) (sumTo g N) (f (suc N)) (g (suc N)) ⟩
  (sumTo f N + f (suc N)) + (sumTo g N + g (suc N))
    ≡⟨⟩
  sumTo f (suc N) + sumTo g (suc N) ∎

-- Peel the first summand: the sum over the successors follows the head term.
--
-- 剥出首项：后继之上的和式接在首项之后。
sumTo-head : (f : ℕ → ℚ) (M : ℕ)
           → sumTo f (suc M) ≡ f 0 + sumTo (λ k → f (suc k)) M
sumTo-head f zero = refl
sumTo-head f (suc M) = begin
  sumTo f (suc (suc M))
    ≡⟨ cong (_+ f (suc (suc M))) (sumTo-head f M) ⟩
  (f 0 + sumTo (λ k → f (suc k)) M) + f (suc (suc M))
    ≡⟨ +-assoc (f 0) (sumTo (λ k → f (suc k)) M) (f (suc (suc M))) ⟩
  f 0 + (sumTo (λ k → f (suc k)) M + f (suc (suc M)))
    ≡⟨ refl ⟩
  f 0 + sumTo (λ k → f (suc k)) (suc M)
  ∎

------------------------------------------------------------------------
-- Telescoping sums with an explicit starting offset
--
-- 带显式起始偏移的望远镜和

-- Sum of the first j terms starting at offset m, endpoints excluded.
--
-- 自偏移 m 起算的前 j 项之和，不含起点项。
sumFrom : (ℕ → ℚ) → ℕ → ℕ → ℚ
sumFrom f m zero    = 0ℚ
sumFrom f m (suc n) = sumFrom f m n + f (m +ℕ n)

-- A partial sum splits at any offset, the second part starting at m + i.
--
-- 部分和可在任意偏移处拆分，第二段自 m + i 起算。
sumFrom-split : (f : ℕ → ℚ) (m i j : ℕ)
  → sumFrom f m (i +ℕ j) ≡ sumFrom f m i + sumFrom f (m +ℕ i) j
sumFrom-split f m i zero =
  trans (cong (sumFrom f m) (NP.+-identityʳ i))
    (sym (+-identityʳ (sumFrom f m i)))
sumFrom-split f m i (suc j) =
  begin
    sumFrom f m (i +ℕ suc j)
      ≡⟨ cong (sumFrom f m) (NP.+-suc i j) ⟩
    sumFrom f m (suc (i +ℕ j))
      ≡⟨ refl ⟩
    sumFrom f m (i +ℕ j) + f (m +ℕ (i +ℕ j))
      ≡⟨ cong (_+ f (m +ℕ (i +ℕ j))) (sumFrom-split f m i j) ⟩
    (sumFrom f m i + sumFrom f (m +ℕ i) j) + f (m +ℕ (i +ℕ j))
      ≡⟨ cong (λ z → (sumFrom f m i + sumFrom f (m +ℕ i) j) + z)
           (cong f (sym (NP.+-assoc m i j))) ⟩
    (sumFrom f m i + sumFrom f (m +ℕ i) j) + f ((m +ℕ i) +ℕ j)
      ≡⟨ +-assoc (sumFrom f m i) (sumFrom f (m +ℕ i) j)
           (f ((m +ℕ i) +ℕ j)) ⟩
    sumFrom f m i + (sumFrom f (m +ℕ i) j + f ((m +ℕ i) +ℕ j))
      ≡⟨ refl ⟩
    sumFrom f m i + sumFrom f (m +ℕ i) (suc j)
  ∎

-- Non-negative summands give a non-negative partial sum.
--
-- 非负项的部分和非负。
sumFrom-nonNeg : (f : ℕ → ℚ) (m j : ℕ)
  → (∀ t → 0ℚ ≤ f (m +ℕ t)) → 0ℚ ≤ sumFrom f m j
sumFrom-nonNeg f m zero h = ≤-refl
sumFrom-nonNeg f m (suc j) h =
  ≤-trans (sumFrom-nonNeg f m j h)
    (m≤m+nℚ (sumFrom f m j) (f (m +ℕ j)) (h j))

-- The alternating sum splits into its prefix and a signed tail segment.
--
-- 交错和拆成前缀与带符号的尾段。
altSum-prefix : (a : ℕ → ℚ) (i j : ℕ)
  → altSum a (i +ℕ j)
    ≡ altSum a i + sumFrom (λ t → sign t * a t) i j
altSum-prefix a i zero =
  trans (cong (altSum a) (NP.+-identityʳ i))
    (sym (+-identityʳ (altSum a i)))
altSum-prefix a i (suc j) =
  begin
    altSum a (i +ℕ suc j)
      ≡⟨ cong (altSum a) (NP.+-suc i j) ⟩
    altSum a (suc (i +ℕ j))
      ≡⟨ refl ⟩
    altSum a (i +ℕ j) + sign (i +ℕ j) * a (i +ℕ j)
      ≡⟨ cong (_+ sign (i +ℕ j) * a (i +ℕ j)) (altSum-prefix a i j) ⟩
    (altSum a i + sumFrom (λ t → sign t * a t) i j)
      + sign (i +ℕ j) * a (i +ℕ j)
      ≡⟨ +-assoc (altSum a i) (sumFrom (λ t → sign t * a t) i j)
           (sign (i +ℕ j) * a (i +ℕ j)) ⟩
    altSum a i
      + (sumFrom (λ t → sign t * a t) i j + sign (i +ℕ j) * a (i +ℕ j))
      ≡⟨ refl ⟩
    altSum a i + sumFrom (λ t → sign t * a t) i (suc j)
  ∎

------------------------------------------------------------------------
-- Difference and absolute-value plumbing for shifted sums
--
-- 位移和的差与绝对值管道

-- Shifted sums respect a pointwise equality of the summands.
--
-- 位移和对被加项的逐点相等保持相等。
sumFrom-cong : (f g : ℕ → ℚ) (m j : ℕ)
  → (∀ t → f (m +ℕ t) ≡ g (m +ℕ t)) → sumFrom f m j ≡ sumFrom g m j
sumFrom-cong f g m zero h = refl
sumFrom-cong f g m (suc j) h =
  cong₂ _+_ (sumFrom-cong f g m j h) (h j)

-- Shifted sums respect a pointwise inequality of the summands.
--
-- 位移和对被加项的逐点不等式保持不等号。
sumFrom-mono : (f g : ℕ → ℚ) (m j : ℕ)
  → (∀ t → f (m +ℕ t) ≤ g (m +ℕ t)) → sumFrom f m j ≤ sumFrom g m j
sumFrom-mono f g m zero h = ≤-refl
sumFrom-mono f g m (suc j) h =
  +-mono-≤ (sumFrom-mono f g m j h) (h j)

-- The difference of two shifted sums is the shifted sum of the differences.
--
-- 两个位移和之差等于逐项差之和。
sumFrom-sub : (f g : ℕ → ℚ) (m j : ℕ)
  → sumFrom (λ t → f t - g t) m j ≡ sumFrom f m j - sumFrom g m j
sumFrom-sub f g m zero =
  sym (trans (cong (0ℚ +_) neg-0) (+-identityˡ 0ℚ))
sumFrom-sub f g m (suc j) =
  begin
    sumFrom (λ t → f t - g t) m (suc j)
      ≡⟨ cong₂ _+_ (sumFrom-sub f g m j) refl ⟩
    (sumFrom f m j - sumFrom g m j)
      + (f (m +ℕ j) - g (m +ℕ j))
      ≡⟨ sym (sub-add-split (sumFrom f m j) (sumFrom g m j)
              (f (m +ℕ j)) (g (m +ℕ j))) ⟩
    (sumFrom f m j + f (m +ℕ j)) - (sumFrom g m j + g (m +ℕ j))
      ≡⟨ refl ⟩
    sumFrom f m (suc j) - sumFrom g m (suc j)
  ∎

-- The alternating sum is the shifted sum of the signed terms.
--
-- 交错和等于带符号项的位移和。
altSum-as-sumFrom : (a : ℕ → ℚ) (d : ℕ)
  → altSum a d ≡ sumFrom (λ t → sign t * a t) 0 d
altSum-as-sumFrom a zero = refl
altSum-as-sumFrom a (suc d) =
  begin
    altSum a (suc d)
      ≡⟨ refl ⟩
    altSum a d + sign d * a d
      ≡⟨ cong (_+ sign d * a d) (altSum-as-sumFrom a d) ⟩
    sumFrom (λ t → sign t * a t) 0 d + sign d * a d
      ≡⟨ refl ⟩
    sumFrom (λ t → sign t * a t) 0 (suc d)
  ∎

-- A shifted sum is bounded in absolute value by the sum of absolute values.
--
-- 位移和的绝对值不超过绝对值之和。
sumFrom-abs-le : (f : ℕ → ℚ) (m j : ℕ)
  → ∣ sumFrom f m j ∣ ≤ sumFrom (λ t → ∣ f t ∣) m j
sumFrom-abs-le f m zero = ≤-reflexive (0≤p⇒∣p∣≡p {0ℚ} ≤-refl)
sumFrom-abs-le f m (suc j) =
  ≤-trans (∣p+q∣≤∣p∣+∣q∣ (sumFrom f m j) (f (m +ℕ j)))
    (+-mono-≤ (sumFrom-abs-le f m j) (≤-refl))

-- A shifted sum with at least one term is a zero-based sum over its indices.
--
-- 至少含一项的位移和等于其下标上的零基和。
sumFrom-suc-sumTo : (f : ℕ → ℚ) (m j : ℕ)
  → sumFrom f m (suc j) ≡ sumTo (λ i → f (m +ℕ i)) j
sumFrom-suc-sumTo f m zero =
  +-identityˡ (f (m +ℕ zero))
sumFrom-suc-sumTo f m (suc j) =
  begin
    sumFrom f m (suc (suc j))
      ≡⟨ refl ⟩
    sumFrom f m (suc j) + f (m +ℕ suc j)
      ≡⟨ cong (_+ f (m +ℕ suc j)) (sumFrom-suc-sumTo f m j) ⟩
    sumTo (λ i → f (m +ℕ i)) j + f (m +ℕ suc j)
      ≡⟨ refl ⟩
    sumTo (λ i → f (m +ℕ i)) (suc j)
  ∎

------------------------------------------------------------------------
-- Alternating sums under termwise closeness
--
-- 逐项接近下的交错和

-- Termwise closeness bounds the alternating sum of the differences by the
-- total of the absolute differences, not by a vanishing tail.
--
-- 逐项接近只把差序列的交错和压到绝对值总和之下，压不到趋于零的尾部。
altSum-diff-abs : (p q : ℕ → ℚ) (d : ℕ) → 1 ≤ℕ d
                → ∣ altSum (λ t → p t - q t) d ∣
                  ≤ sumTo (λ t → ∣ p t - q t ∣) (d ∸ 1)
altSum-diff-abs p q d 1≤d =
  begin≤
    ∣ altSum (λ t → p t - q t) d ∣
      ≈⟨ cong ∣_∣ (altSum-as-sumFrom (λ t → p t - q t) d) ⟩
    ∣ sumFrom (λ t → sign t * (p t - q t)) 0 d ∣
      ≤⟨ sumFrom-abs-le (λ t → sign t * (p t - q t)) 0 d ⟩
    sumFrom (λ t → ∣ sign t * (p t - q t) ∣) 0 d
      ≈⟨ sumFrom-cong (λ t → ∣ sign t * (p t - q t) ∣)
           (λ t → ∣ p t - q t ∣) 0 d (λ t → sign-mul-abs t (p t - q t)) ⟩
    sumFrom (λ t → ∣ p t - q t ∣) 0 d
      ≈⟨ cong (λ L → sumFrom (λ t → ∣ p t - q t ∣) 0 L) (sym (suc∸1 {d} 1≤d)) ⟩
    sumFrom (λ t → ∣ p t - q t ∣) 0 (suc (d ∸ 1))
      ≈⟨ sumFrom-suc-sumTo (λ t → ∣ p t - q t ∣) 0 (d ∸ 1) ⟩
    sumTo (λ t → ∣ p t - q t ∣) (d ∸ 1)
  ≤∎

------------------------------------------------------------------------
-- Shifting an alternating sum
--
-- 交错和的前缀尾部拆分

-- An alternating sum splits at any index below its length.
--
-- 交错和在任一不超过其长度的下标处拆分。
altSum-tail-shift : (a : ℕ → ℚ) (d m : ℕ) → m ≤ℕ d
                  → altSum a d ≡ altSum a m
                      + sumFrom (λ t → sign t * a t) m (d ∸ m)
altSum-tail-shift a d m m≤d =
  begin
    altSum a d
      ≡⟨ altSum-as-sumFrom a d ⟩
    sumFrom (λ t → sign t * a t) 0 d
      ≡⟨ cong (sumFrom (λ t → sign t * a t) 0)
           (sym (NP.m+[n∸m]≡n {m} {d} m≤d)) ⟩
    sumFrom (λ t → sign t * a t) 0 (m +ℕ (d ∸ m))
      ≡⟨ sumFrom-split (λ t → sign t * a t) 0 m (d ∸ m) ⟩
    sumFrom (λ t → sign t * a t) 0 m
      + sumFrom (λ t → sign t * a t) (0 +ℕ m) (d ∸ m)
      ≡⟨ cong₂ _+_ (sym (altSum-as-sumFrom a m)) refl ⟩
    altSum a m + sumFrom (λ t → sign t * a t) m (d ∸ m)
  ∎

-- The trailing part of a difference of alternating sums is bounded by the
-- sum of absolute terms.
--
-- 交错和之差的前缀部分被绝对值之和压住。
altSum-tail-abs : (a : ℕ → ℚ) (d m : ℕ) → m ≤ℕ d
                → ∣ altSum a d - altSum a m ∣
                  ≤ sumFrom (λ t → ∣ a t ∣) m (d ∸ m)
altSum-tail-abs a d m m≤d =
  begin≤
    ∣ altSum a d - altSum a m ∣
      ≈⟨ cong ∣_∣ (trans (cong (_- altSum a m) (altSum-tail-shift a d m m≤d))
           (sub-sum-swap (altSum a m)
             (sumFrom (λ t → sign t * a t) m (d ∸ m)))) ⟩
    ∣ sumFrom (λ t → sign t * a t) m (d ∸ m) ∣
      ≤⟨ sumFrom-abs-le (λ t → sign t * a t) m (d ∸ m) ⟩
    sumFrom (λ t → ∣ sign t * a t ∣) m (d ∸ m)
      ≈⟨ sumFrom-cong (λ t → ∣ sign t * a t ∣) (λ t → ∣ a t ∣) m (d ∸ m)
           (λ t → sign-mul-abs (m +ℕ t) (a (m +ℕ t))) ⟩
    sumFrom (λ t → ∣ a t ∣) m (d ∸ m)
  ≤∎

-- The same bound at an index written as a shift.
--
-- 位移写法下的同一条界。
altSum-tail-abs-at : (a : ℕ → ℚ) (m j : ℕ)
                   → ∣ altSum a (m +ℕ j) - altSum a m ∣
                     ≤ sumFrom (λ t → ∣ a t ∣) m j
altSum-tail-abs-at a m j =
  begin≤ ∣ altSum a (m +ℕ j) - altSum a m ∣
  ≤⟨ altSum-tail-abs a (m +ℕ j) m (NP.m≤m+n m j) ⟩
  sumFrom (λ t → ∣ a t ∣) m (m +ℕ j ∸ m)
  ≤⟨ ≤-refl ⟩≈[ cong (sumFrom (λ t → ∣ a t ∣) m) (NP.m+n∸m≡n m j) ]

-- With one term stripped the trailing bound becomes a zero-based sum.
--
-- 剥掉一项后尾部界化成零基和。
altSum-tail-abs-at-suc : (a : ℕ → ℚ) (m j : ℕ) → 1 ≤ℕ j
                       → ∣ altSum a (m +ℕ j) - altSum a m ∣
                         ≤ sumTo (λ i → ∣ a (m +ℕ i) ∣) (j ∸ 1)
altSum-tail-abs-at-suc a m j 1≤j =
  begin≤
    ∣ altSum a (m +ℕ j) - altSum a m ∣
      ≤⟨ altSum-tail-abs-at a m j ⟩
    sumFrom (λ t → ∣ a t ∣) m j
      ≈⟨ cong (λ L → sumFrom (λ t → ∣ a t ∣) m L) (sym (suc∸1 {j} 1≤j)) ⟩
    sumFrom (λ t → ∣ a t ∣) m (suc (j ∸ 1))
      ≈⟨ sumFrom-suc-sumTo (λ t → ∣ a t ∣) m (j ∸ 1) ⟩
    sumTo (λ i → ∣ a (m +ℕ i) ∣) (j ∸ 1)
  ≤∎

------------------------------------------------------------------------
-- Termwise decay is not enough
--
-- 逐项趋零不足以推出交错和趋零

-- A vanishing summand sequence whose shifted sum is zero everywhere.
--
-- 移位和处处为零的加项序列。
sumFrom-zero : (f : ℕ → ℚ) (m j : ℕ)
             → (∀ t → f (m +ℕ t) ≡ 0ℚ) → sumFrom f m j ≡ 0ℚ
sumFrom-zero f m zero h = refl
sumFrom-zero f m (suc j) h =
  trans (cong₂ _+_ (sumFrom-zero f m j h) (h j)) (+-identityʳ 0ℚ)

-- An alternating sum whose terms vanish beyond a prefix equals its prefix.
--
-- 前缀之后各项为零的交错和等于其前缀。
altSum-tail-zero : (a : ℕ → ℚ) (d m : ℕ) → m ≤ℕ d
                 → (∀ t → a (m +ℕ t) ≡ 0ℚ) → altSum a d ≡ altSum a m
altSum-tail-zero a d m m≤d h =
  begin
    altSum a d
      ≡⟨ altSum-tail-shift a d m m≤d ⟩
    altSum a m + sumFrom (λ t → sign t * a t) m (d ∸ m)
      ≡⟨ cong (altSum a m +_)
           (sumFrom-zero (λ t → sign t * a t) m (d ∸ m)
             (λ t → trans (cong (sign (m +ℕ t) *_) (h t))
               (*-zeroʳ (sign (m +ℕ t))))) ⟩
    altSum a m + 0ℚ
      ≡⟨ +-identityʳ (altSum a m) ⟩
    altSum a m
  ∎

-- The unit spike sequence: one at the origin and zero elsewhere.
--
-- 原点取一、其余取零的尖峰序列。
spike : ℕ → ℚ
spike zero    = 1ℚ
spike (suc _) = 0ℚ

-- Every non-empty partial sum of the spike is one.
--
-- 尖峰序列的每个非空部分和都等于一。
spike-altSum-one : (n : ℕ) → altSum spike (suc n) ≡ 1ℚ
spike-altSum-one zero =
  trans (cong (0ℚ +_) (*-identityˡ 1ℚ)) (+-identityˡ 1ℚ)
spike-altSum-one (suc n) =
  trans
    (cong₂ _+_ (spike-altSum-one n) (*-zeroʳ (sign (suc n))))
    (+-identityʳ 1ℚ)

-- The absolute partial sum of the spike is one.
--
-- 尖峰序列部分和的绝对值等于一。
spike-altSum-abs-one : (n : ℕ) → ∣ altSum spike (suc n) ∣ ≡ 1ℚ
spike-altSum-abs-one n =
  trans (cong ∣_∣ (spike-altSum-one n)) (0≤p⇒∣p∣≡p {1ℚ} 0≤1)

-- No modulus makes the spike's alternating sums fall below one.
--
-- 任何模数都不能把尖峰序列的交错和压到一以下。
spike-not-null : (N : ℕ) → (∀ n → N ≤ℕ n
                 → ∣ altSum spike (suc n) ∣ < 1ℚ) → ⊥
spike-not-null N h =
  <-irrefl refl
    (≤-<-trans (≤-reflexive (sym (spike-altSum-abs-one N))) (h N NP.≤-refl))

------------------------------------------------------------------------
-- The first two differences vanish
--
-- 前两个差为零

-- The total of the first d terms, ignoring their signs.
--
-- 前 d 项不计符号的总额。
totSum : (ℕ → ℚ) → ℕ → ℚ
totSum f zero    = 0ℚ
totSum f (suc d) = totSum f d + f d

-- The partial sum of the reciprocal powers from index n upward.
--
-- 从下标 n 起的二进倒数部分和。
rSum : ℕ → ℕ → ℚ
rSum n d = totSum (λ j → recipPow2 (n +ℕ j)) d

-- The step rewriting of the telescope at the successor index.
--
-- 望远镜化在后续下标处的改写步。
rSum-step : (n d : ℕ) → 2ℚ * recipPow2 (n +ℕ suc d) ≡ recipPow2 (n +ℕ d)
rSum-step n d =
  trans (cong (λ z → 2ℚ * recipPow2 z) (NP.+-suc n d))
    (two-r-step (n +ℕ d))

-- Regrouping a doubled pair into a double.
--
-- 把加倍后的一对重新归并成二倍。
rSum-tel-step : (A r : ℚ) → (A + r) + r ≡ A + 2ℚ * r
rSum-tel-step A r =
  trans (+-assoc A r r) (cong (A +_) (sym (two-mul-add r)))

-- One telescoping step, from the successor index to the current one.
--
-- 一步望远镜化：从后继下标回落到当前下标。
rSum-tel-prep : (n d : ℕ)
  → (rSum n d + recipPow2 (n +ℕ d)) + 2ℚ * recipPow2 (n +ℕ suc d)
    ≡ rSum n d + 2ℚ * recipPow2 (n +ℕ d)
rSum-tel-prep n d =
  trans (cong (λ z → (rSum n d + recipPow2 (n +ℕ d)) + z) (rSum-step n d))
    (rSum-tel-step (rSum n d) (recipPow2 (n +ℕ d)))

-- The sum telescopes against twice the leading reciprocal.
--
-- 该和对首项二进倒数的二倍望远镜化。
rSum-tel : (n d : ℕ)
  → rSum n d + 2ℚ * recipPow2 (n +ℕ d) ≡ 2ℚ * recipPow2 n
rSum-tel n zero =
  trans (+-identityˡ (2ℚ * recipPow2 (n +ℕ zero)))
    (cong (2ℚ *_) (cong recipPow2 (NP.+-identityʳ n)))
rSum-tel n (suc d) =
  trans (rSum-tel-prep n d) (rSum-tel n d)

-- The reciprocal powers are non-negative.
--
-- 二进倒数非负。
rSum-nonNeg : (n d : ℕ) → 0ℚ ≤ rSum n d
rSum-nonNeg n zero = ≤-refl {0ℚ}
rSum-nonNeg n (suc d) =
  +-mono-≤ (rSum-nonNeg n d) (0≤recipPow2 (n +ℕ d))

-- The geometric sum stays below twice the leading reciprocal.
--
-- 几何和落在首项二进倒数的二倍之下。
rSum≤ : (n d : ℕ) → rSum n d ≤ 2ℚ * recipPow2 n
rSum≤ n d =
  begin≤ rSum n d
  ≤⟨ m≤m+nℚ (rSum n d) (2ℚ * recipPow2 (n +ℕ d)) (two-nonNeg (n +ℕ d)) ⟩
  rSum n d + 2ℚ * recipPow2 (n +ℕ d)
  ≤⟨ ≤-refl ⟩≈[ rSum-tel n d ]

------------------------------------------------------------------------
-- Totalised majorants of alternating sums
--
-- 交错和的总额优控

-- The signed term's absolute value is the bare term.
--
-- 带号项的绝对值就是裸项。
sign-abs-term : (a : ℕ → ℚ) (0≤a : ∀ j → 0ℚ ≤ a j) (d : ℕ)
  → ∣ sign d * a d ∣ ≡ a d
sign-abs-term a 0≤a d =
  trans (sign-mul-abs d (a d)) (0≤p⇒∣p∣≡p {a d} (0≤a d))

-- A non-negative alternating sum is bounded by its total.
--
-- 非负项的交错和由其总额界住。
altSum-abs≤totSum : (a : ℕ → ℚ) (0≤a : ∀ j → 0ℚ ≤ a j) (d : ℕ)
  → ∣ altSum a d ∣ ≤ totSum a d
altSum-abs≤totSum a 0≤a zero = ≤-reflexive (0≤p⇒∣p∣≡p {0ℚ} (≤-refl {0ℚ}))
altSum-abs≤totSum a 0≤a (suc d) =
  begin≤ ∣ altSum a d + sign d * a d ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (altSum a d) (sign d * a d) ⟩
    ∣ altSum a d ∣ + ∣ sign d * a d ∣
    ≤⟨ +-mono-≤ (altSum-abs≤totSum a 0≤a d)
         (≤-reflexive (sign-abs-term a 0≤a d)) ⟩
    totSum a d + a d
    ≤∎

-- Termwise domination carries over to the totals.
--
-- 逐项优控传递到总额。
totSum-mono : (a b : ℕ → ℚ) (le : ∀ j → a j ≤ b j) (d : ℕ)
  → totSum a d ≤ totSum b d
totSum-mono a b le zero = ≤-refl {0ℚ}
totSum-mono a b le (suc d) = +-mono-≤ (totSum-mono a b le d) (le d)

-- A constant factor passes through the total.
--
-- 常因子穿过总额。
totSum-scale : (C : ℚ) (f : ℕ → ℚ) (d : ℕ)
  → totSum (λ j → C * f j) d ≡ C * totSum f d
totSum-scale C f zero = sym (*-zeroʳ C)
totSum-scale C f (suc d) =
  trans (cong (_+ C * f d) (totSum-scale C f d))
    (sym (*-distribˡ-+ C (totSum f d) (f d)))

-- The shifted tail difference is the signed shifted sum.
--
-- 平移后的尾部差就是带号的平移和。
tail-eq : (a : ℕ → ℚ) (n d : ℕ)
  → altSum a (n +ℕ d) - altSum a n
    ≡ sign n * altSum (λ j → a (n +ℕ j)) d
tail-eq a n d =
  trans (cong (λ z → z - altSum a n) (shift a n d))
    (sub-sum-swap (altSum a n) (sign n * altSum (λ j → a (n +ℕ j)) d))

-- A tail difference of an alternating sum is bounded by the total of the
-- shifted terms.
--
-- 交错和的尾部差由平移项的总额界住。
altSum-tail-abs≤totSum : (a : ℕ → ℚ) (0≤a : ∀ j → 0ℚ ≤ a j) (n d : ℕ)
  → ∣ altSum a (n +ℕ d) - altSum a n ∣ ≤ totSum (λ j → a (n +ℕ j)) d
altSum-tail-abs≤totSum a 0≤a n d =
  begin≤ ∣ altSum a (n +ℕ d) - altSum a n ∣
  ≈⟨ cong ∣_∣ (tail-eq a n d) ⟩
  ∣ sign n * altSum (λ j → a (n +ℕ j)) d ∣
  ≤⟨ ≤-trans (≤-reflexive (sign-mul-abs n (altSum (λ j → a (n +ℕ j)) d)))
       (altSum-abs≤totSum (λ j → a (n +ℕ j)) (λ j → 0≤a (n +ℕ j)) d) ⟩
  totSum (λ j → a (n +ℕ j)) d
  ≤∎

------------------------------------------------------------------------
-- Index alignment of two partial sums
--
-- 两个部分和的下标对齐

-- Extending the sum by any number of steps changes it by less than the
-- tolerance as soon as the coefficient at the earlier index does.
--
-- 只要较早指标处的系数已小于容差，任意步数的延展都使该和变化小于容差。
altSum-tail-< : (a : ℕ → ℚ) (dec : ∀ j → a (suc j) ≤ a j)
                (0≤a : ∀ j → 0ℚ ≤ a j) (k n d : ℕ)
              → a n < ε k
              → ∣ altSum a (n +ℕ d) - altSum a n ∣ < ε k
altSum-tail-< a dec 0≤a k n d an< =
  ≤-<-trans (altSum-tail a dec 0≤a n d) an<

-- The later index is the earlier one plus its own excess, so the tail bound
-- at the earlier index controls the gap between any two partial sums.
--
-- 较晚的指标写成较早指标加上自身超出量，故较早指标处的尾界控制任意两项之差。
altSum-align : (a : ℕ → ℚ) (dec : ∀ j → a (suc j) ≤ a j)
               (0≤a : ∀ j → 0ℚ ≤ a j) (k n m : ℕ)
             → n ≤ℕ m
             → a n < ε k
             → ∣ altSum a m - altSum a n ∣ < ε k
altSum-align a dec 0≤a k n m n≤m an< =
  let
    d = m ∸ n
    eq : n +ℕ d ≡ m
    eq = NP.m+[n∸m]≡n n≤m
    tail : ∣ altSum a (n +ℕ d) - altSum a n ∣ ≤ a n
    tail = altSum-tail a dec 0≤a n d
    same : ∣ altSum a (n +ℕ d) - altSum a n ∣
           ≡ ∣ altSum a m - altSum a n ∣
    same = cong (λ z → ∣ z - altSum a n ∣) (cong (altSum a) eq)
  in <-respˡ-≡ same (≤-<-trans tail an<)

------------------------------------------------------------------------
-- The Cauchy estimate and the cosine value
--
-- 柯西估计与余弦值

-- Exchanging the two partial sums preserves the absolute difference.
--
-- 交换两个部分和不改变差的绝对值。
abs-alt-swap : (a : ℕ → ℚ) (n m : ℕ)
  → ∣ altSum a n - altSum a m ∣ ≡ ∣ altSum a m - altSum a n ∣
abs-alt-swap a n m =
  sym (trans (cong ∣_∣ (sym (neg-sub (altSum a n) (altSum a m))))
    (∣-p∣≡∣p∣ (altSum a n - altSum a m)))

-- The zero sequence is Cauchy.
--
-- 零序列是柯西序列。
zero-cauchy : (k n m : ℕ) → 0 ≤ℕ n → 0 ≤ℕ m
            → ∣ 0ℚ - 0ℚ ∣ < ε k
zero-cauchy k n m _ _ =
  ≤-<-trans (≤-reflexive (abs-self-diff 0ℚ)) (0<ε k)

-- The zero sequence as a Cauchy sequence.
--
-- 零序列作为柯西序列。
zeroSeq : CauchySeq
zeroSeq = record
  { f = λ _ → 0ℚ
  ; μ = λ _ → 0
  ; cauchy = zero-cauchy
  }

------------------------------------------------------------------------
-- The finite sum grows with its index
--
-- 有限和随上标增长

-- One more term does not decrease the sum, provided the terms are
-- non-negative.
--
-- 项非负时多加一项不会使和变小。
sumTo-inc : (f : ℕ → ℚ) (0≤f : ∀ i → 0ℚ ≤ f i) (N : ℕ)
          → sumTo f N ≤ sumTo f (suc N)
sumTo-inc f 0≤f N =
  ≤-trans (≤-reflexive (sym (+-identityʳ (sumTo f N))))
    (+-mono-≤ (≤-refl {sumTo f N}) (0≤f (suc N)))

-- The sum grows with a decomposition of its index, so that the depth may
-- be raised by any number of further terms. The statement is kept in the
-- decomposed form: eliminating a `_≤_` witness would force a clause to
-- invert `suc` inside an index, which Cubical Agda does not support
-- (`UnsupportedIndexedMatch`), and rewriting the index would need
-- `subst`. The extra depth is added on the left, the side on which `_+_`
-- computes, and consumers that hold `N ≤ℕ M` therefore carry the
-- remainder as data.
--
-- 和随其上标的分解式增长，故深度可再加任意多个项。陈述保持分解形：消去
-- `_≤_` 见证会迫使某一支在下标内部反演 `suc`，Cubical Agda 不支持
-- （`UnsupportedIndexedMatch`），而改写下标又需 `subst`。加出的深度放在左侧，
-- 即 `_+_` 能归约的那一侧；持 `N ≤ℕ M` 的使用方因此把余量作为数据携带。
sumTo-le-add : (f : ℕ → ℚ) (0≤f : ∀ i → 0ℚ ≤ f i) (k N : ℕ)
             → sumTo f N ≤ sumTo f (k +ℕ N)
sumTo-le-add f 0≤f zero N = ≤-refl
sumTo-le-add f 0≤f (suc k) N =
  ≤-trans (sumTo-le-add f 0≤f k N) (sumTo-inc f 0≤f (k +ℕ N))
