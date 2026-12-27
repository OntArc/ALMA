------------------------------------------------------------------------
-- Lower bounds for alternating partial sums
--
-- 交错部分和的下界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.AltLower where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc) renaming (_≤_ to _≤ℕ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_; _+_; _-_; _*_)
  renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; ≤-antisym; +-mono-≤; +-assoc; +-comm
  ; +-identityʳ; +-inverseʳ; *-identityˡ; 1≢0)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (sym; trans; cong; subst; _≡_)
open import Relation.Nullary using (¬_)

open import Base.RationalRing using (neg-involutive; neg-0; 0≤1)
open import Real.Interval.Atan.Core using
  (altSum; altSum-suc; altSum-one; sign; sign-eq; 1≢neg1)
open import Real.Interval.Atan.Pos using (neg-mul-left)
open import Real.Interval.Rational using (plus-diff)
open import Real.Interval.Series.Bounds using (le-self-add)
open import Real.Interval.Trig.Mono using (neg-nonPos)

------------------------------------------------------------------------
-- Small order lemmas on the rationals
--
-- 有理数上的小型序引理

-- A sum below a rational bounds its left summand from below.
--
-- 和若在有理数之下，则左加项被「该数减去右加项」界住。
le-sub-right : (p q r : ℚ) → p + q ≤ r → p ≤ r - q
le-sub-right p q r pqr = ≤-trans (≤-reflexive (sym cancel)) mono
  where
  -- Regrouping isolates the right summand.
  --
  -- 重排结合后右加项被隔出。
  regroup : (p + q) + neg q ≡ p + (q + neg q)
  regroup = +-assoc p q (neg q)

  -- The isolated pair vanishes.
  --
  -- 隔出的那一对相互抵消。
  vanish : p + (q + neg q) ≡ p
  vanish = trans (cong (λ z → p + z) (+-inverseʳ q)) (+-identityʳ p)

  -- Adding then removing the right summand restores the left one.
  --
  -- 加上再减去右加项即还原左加项。
  cancel : (p + q) + neg q ≡ p
  cancel = trans regroup vanish

  -- Shifting both sides by the same rational keeps the inequality.
  --
  -- 两端同加同一有理数不改变不等号。
  mono : (p + q) + neg q ≤ r + neg q
  mono = +-mono-≤ pqr (≤-refl {neg q})

------------------------------------------------------------------------
-- The two-clause invariant
--
-- 双句不变式

-- Two facts: from the first pair onwards the partial sums stay above the
-- first pair, and — when the next sign is negative — the sum can still
-- absorb one more term. The second clause is what makes the two-step
-- descent work without any parity test on the index.
--
-- 两件事：自第一对起，部分和始终不低于第一对之差；下一符号为负时，和式
-- 还能再吃进一项。第二句正是让两步下降无需对下标作奇偶判定的原因。
Low : (a : ℕ → ℚ) (d : ℕ) → Set
Low a d =
  (a 0 - a 1 ≤ altSum a (suc d))
  × ((sign (suc d) ≡ neg 1ℚ) → a 0 - a 1 + a (suc d) ≤ altSum a (suc d))

-- One step of the invariant, split on the sign of the next index.
--
-- 不变式的一步，按下一个下标的符号分情况。
low-step : (a : ℕ → ℚ) (dec : ∀ n → a (suc n) ≤ a n)
           (0≤a : ∀ n → 0ℚ ≤ a n) (d : ℕ) → Low a d → Low a (suc d)
low-step a dec 0≤a d IH with sign-eq (suc d)
... | inj₁ e1 = clause₁ , clause₂
  where
  -- The next sign is positive, so the partial sum grows by that term.
  --
  -- 下一符号为正，部分和因此增加该项。
  grow : altSum a (suc (suc d)) ≡ altSum a (suc d) + a (suc d)
  grow = trans (altSum-suc a (suc d))
           (cong (λ z → altSum a (suc d) + z)
             (trans (cong (λ z → z * a (suc d)) e1) (*-identityˡ (a (suc d)))))

  -- The partial sum only grows.
  --
  -- 部分和只会增长。
  mono : altSum a (suc d) ≤ altSum a (suc (suc d))
  mono = ≤-trans (le-self-add (0≤a (suc d))) (≤-reflexive (sym grow))

  clause₁ : a 0 - a 1 ≤ altSum a (suc (suc d))
  clause₁ = ≤-trans (proj₁ IH) mono

  clause₂ : (sign (suc (suc d)) ≡ neg 1ℚ)
          → a 0 - a 1 + a (suc (suc d)) ≤ altSum a (suc (suc d))
  clause₂ _ =
    ≤-trans (+-mono-≤ (proj₁ IH) (dec (suc d))) (≤-reflexive (sym grow))
... | inj₂ e2 = clause₁ , clause₂
  where
  -- The next sign is negative, so the partial sum loses that term.
  --
  -- 下一符号为负，部分和因此减去该项。
  drop : altSum a (suc (suc d)) ≡ altSum a (suc d) + neg (a (suc d))
  drop = trans (altSum-suc a (suc d))
           (cong (λ z → altSum a (suc d) + z)
             (trans (cong (λ z → z * a (suc d)) e2) (neg-mul-left (a (suc d)))))

  clause₁ : a 0 - a 1 ≤ altSum a (suc (suc d))
  clause₁ =
    ≤-trans (le-sub-right (a 0 - a 1) (a (suc d)) (altSum a (suc d)) (proj₂ IH e2))
            (≤-reflexive (sym drop))

  clause₂ : (sign (suc (suc d)) ≡ neg 1ℚ)
          → a 0 - a 1 + a (suc (suc d)) ≤ altSum a (suc (suc d))
  clause₂ e = ⊥-elim (1≢neg1
    (trans (sym (trans (cong neg e2) (neg-involutive 1ℚ))) e))

------------------------------------------------------------------------
-- The invariant holds at every depth
--
-- 不变式在每个深度都成立

-- The base case, and then the step at every depth by structural induction.
--
-- 底例，随后按结构归纳给出每个深度的一步。
low-all : (a : ℕ → ℚ) (dec : ∀ n → a (suc n) ≤ a n)
          (0≤a : ∀ n → 0ℚ ≤ a n) (d : ℕ) → Low a d
low-all a dec 0≤a zero = clause₁ , clause₂
  where
  -- The first partial sum is the leading term.
  --
  -- 首个部分和即首项。
  one : altSum a 1 ≡ a 0
  one = altSum-one a

  -- The leading term bounds the first pair from above.
  --
  -- 首项从上方界住第一对之差。
  pair≤ : a 0 - a 1 ≤ a 0
  pair≤ = ≤-trans (+-mono-≤ {a 0} {a 0} {neg (a 1)} {0ℚ} (≤-refl)
                                (neg-nonPos (a 1) (0≤a 1)))
                   (≤-reflexive (+-identityʳ (a 0)))

  -- The first pair cancels on the nose: the two summands commute into the
  -- shape of the difference bridge.
  --
  -- 第一对恰好抵消：两个加项交换次序后即落在差桥的形状上。
  ringEq : a 0 - a 1 + a 1 ≡ a 0
  ringEq = trans (+-comm (a 0 - a 1) (a 1)) (plus-diff (a 1) (a 0))

  clause₁ : a 0 - a 1 ≤ altSum a 1
  clause₁ = ≤-trans pair≤ (≤-reflexive (sym one))

  clause₂ : (sign 1 ≡ neg 1ℚ) → a 0 - a 1 + a 1 ≤ altSum a 1
  clause₂ _ = ≤-reflexive (trans ringEq (sym one))
low-all a dec 0≤a (suc d) = low-step a dec 0≤a d (low-all a dec 0≤a d)

-- Every partial sum from the second one onwards stays above the first pair.
--
-- 自第二个部分和起，每个部分和都不低于第一对之差。
altSum-lower-one : (a : ℕ → ℚ) (dec : ∀ n → a (suc n) ≤ a n)
                   (0≤a : ∀ n → 0ℚ ≤ a n) (e : ℕ)
                 → a 0 - a 1 ≤ altSum a (suc e)
altSum-lower-one a dec 0≤a e = proj₁ (low-all a dec 0≤a e)

------------------------------------------------------------------------
-- The bound holds at every positive index
--
-- 每个正下标处下界都成立

-- Sampling indices come from a modulus, and a modulus only guarantees
-- positivity. Splitting on the index turns that positivity into the successor
-- shape the induction produces, so the index never has to be rewritten.
--
-- 采样下标由模数给出，而模数只保证为正。按下标分情况即可把这一正性化成归纳给
-- 出的后继形状，下标因此从不需被重写。
altSum-lower-pos : (a : ℕ → ℚ) (dec : ∀ n → a (suc n) ≤ a n)
                   (0≤a : ∀ n → 0ℚ ≤ a n) (M : ℕ) → 1 ≤ℕ M
                 → a 0 - a 1 ≤ altSum a M
altSum-lower-pos a dec 0≤a zero ()
altSum-lower-pos a dec 0≤a (suc e) _ = altSum-lower-one a dec 0≤a e

------------------------------------------------------------------------
-- The index-uniform form fails at the first index
--
-- 与下标无关的形式在首个下标处即失效

-- The witness: a leading unit term and nothing after it. Its first partial
-- sum is already zero, so it cannot lie above the first pair.
--
-- 见证：首项为单位、其后全为零。它的首个部分和已经是零，故不可能高过第一对
-- 之差。
module FirstPairWitness where
  alt0 : ℕ → ℚ
  alt0 zero = 1ℚ
  alt0 (suc _) = 0ℚ

  -- The terms decrease.
  --
  -- 各项递减。
  dec0 : ∀ n → alt0 (suc n) ≤ alt0 n
  dec0 zero = 0≤1
  dec0 (suc _) = ≤-refl

  -- The terms are non-negative.
  --
  -- 各项非负。
  nonNeg0 : ∀ n → 0ℚ ≤ alt0 n
  nonNeg0 zero = 0≤1
  nonNeg0 (suc _) = ≤-refl

  -- Subtracting zero leaves the unit.
  --
  -- 减去零仍是单位。
  subZero : 1ℚ - 0ℚ ≡ 1ℚ
  subZero = trans (cong (λ z → 1ℚ + z) neg-0) (+-identityʳ 1ℚ)

  -- No lower bound independent of the index: the claim already fails at zero,
  -- where the partial sum is zero while the first pair is one.
  --
  -- 不存在与下标无关的下界：断言在零处即失效，那里部分和为零而第一对为一。
  no-lower : ¬ ((d : ℕ) → alt0 0 - alt0 1 ≤ altSum alt0 d)
  no-lower h = 1≢0 (≤-antisym (subst (λ z → z ≤ 0ℚ) subZero (h 0)) 0≤1)
