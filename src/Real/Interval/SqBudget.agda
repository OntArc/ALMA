------------------------------------------------------------------------
-- Bounds for square gaps and the tolerance budget
--
-- 平方之差的界与容差预算
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.SqBudget where

open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _+_; _-_; _*_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; +-identityʳ; *-comm; *-identityˡ
  ; *-distribʳ-+; 0≤∣p∣; ∣p*q∣≡∣p∣*∣q∣; ∣p+q∣≤∣p∣+∣q∣; 0≤p⇒∣p∣≡p)
open import Relation.Binary.PropositionalEquality using (cong; sym)

open import Real using (embed; embed1≡1; embed-+-hom; 2ℚ)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; sq-diff)
open import Real.Interval.Reasoning using (begin≤_; _≤∎; _≈⟨_⟩_; _≤⟨_⟩_)
open import Real.Interval.Series.Bounds using (0≤2ℚ)

------------------------------------------------------------------------
-- The square-sum patch costs at most eleven tolerances
--
-- 平方和的补丁至多花十一份容差

-- One tolerance below one makes the doubled square-gap patch, plus the
-- convergence term itself, cost no more than eleven copies of it.
--
-- 容差不超过一时，双份平方差补丁加上收敛项本身，花费不超过其十一份。
sqBudget : (δ : ℚ) (0≤δ : 0ℚ ≤ δ) (δ≤1 : δ ≤ 1ℚ)
         → δ * (2ℚ + (2ℚ + δ)) + δ * (2ℚ + (2ℚ + δ)) + δ ≤ embed 11 * δ
sqBudget δ 0≤δ δ≤1 = begin≤ δ * W + δ * W + δ
    ≤⟨ +-mono-≤ both (≤-refl {δ}) ⟩
    embed 10 * δ + δ
    ≈⟨ cong (embed 10 * δ +_) (sym (*-identityˡ δ)) ⟩
    embed 10 * δ + 1ℚ * δ
    ≈⟨ cong (embed 10 * δ +_) (cong (_* δ) (sym embed1≡1)) ⟩
    embed 10 * δ + embed 1 * δ
    ≈⟨ sym (*-distribʳ-+ δ (embed 10) (embed 1)) ⟩
    (embed 10 + embed 1) * δ
    ≈⟨ cong (_* δ) (sym (embed-+-hom 10 1)) ⟩
    embed 11 * δ
    ≤∎
  where
  W : ℚ
  W = 2ℚ + (2ℚ + δ)

  -- The widened base is non-negative.
  --
  -- 放宽后的底数非负。
  W-nonNeg : 0ℚ ≤ W
  W-nonNeg =
    begin≤ 0ℚ
      ≈⟨ sym (+-identityʳ 0ℚ) ⟩
      0ℚ + 0ℚ
      ≤⟨ +-mono-≤ 0≤2ℚ (+-mono-≤ 0≤2ℚ 0≤δ) ⟩
      W
      ≤∎

  -- Two copies of the base plus the tolerance stay within five.
  --
  -- 底数的两份加上容差不超过五。
  wide≤5 : W ≤ embed 5
  wide≤5 =
    begin≤ W
      ≤⟨ +-mono-≤ (≤-refl {2ℚ}) (+-mono-≤ (≤-refl {2ℚ}) δ≤1) ⟩
      2ℚ + (2ℚ + 1ℚ)
      ≈⟨ cong (2ℚ +_) (cong (2ℚ +_) (sym embed1≡1)) ⟩
      2ℚ + (2ℚ + embed 1)
      ≈⟨ cong (2ℚ +_) (sym (embed-+-hom 2 1)) ⟩
      2ℚ + embed 3
      ≈⟨ sym (embed-+-hom 2 3) ⟩
      embed 5
      ≤∎

  -- Each patched copy is bounded by five tolerances.
  --
  -- 每一份补丁都被五份容差所界。
  one≤5 : δ * W ≤ embed 5 * δ
  one≤5 =
    begin≤ δ * W
      ≤⟨ *-mono-≤-nonNeg {δ} {δ} {W} {embed 5}
            0≤δ (≤-refl {δ}) W-nonNeg wide≤5 ⟩
      δ * embed 5
      ≈⟨ *-comm δ (embed 5) ⟩
      embed 5 * δ
      ≤∎

  -- The two patched copies plus the tolerance reach ten tolerances.
  --
  -- 两份补丁加容差达到十份容差。
  both : δ * W + δ * W ≤ embed 10 * δ
  both =
    begin≤ δ * W + δ * W
      ≤⟨ +-mono-≤ one≤5 one≤5 ⟩
      embed 5 * δ + embed 5 * δ
      ≈⟨ sym (*-distribʳ-+ δ (embed 5) (embed 5)) ⟩
      (embed 5 + embed 5) * δ
      ≈⟨ cong (_* δ) (sym (embed-+-hom 5 5)) ⟩
      embed 10 * δ
      ≤∎

------------------------------------------------------------------------
-- The square gap grows at most linearly in the gap of the bases
--
-- 平方之差随两底数之差线性增长

-- Two nonnegative bases below a common bound A, apart by at most w, leave
-- their squares apart by at most w times the doubled bound.
--
-- 两个非负底数由同一个界 A 压住、相差不超过 w 时，它们的平方相差不超过 w
-- 与二倍界之积。
sq-lip : (q r A w : ℚ) (0≤w : 0ℚ ≤ w) (0≤q : 0ℚ ≤ q) (q≤A : q ≤ A)
         (0≤r : 0ℚ ≤ r) (r≤A : r ≤ A) (diff≤w : ∣ q - r ∣ ≤ w)
       → ∣ q * q - r * r ∣ ≤ (A + A) * w
sq-lip q r A w 0≤w 0≤q q≤A 0≤r r≤A diff≤w = begin≤
    ∣ q * q - r * r ∣
      ≤⟨ ≤-reflexive (cong (λ z → ∣ z ∣) (sym (sq-diff q r))) ⟩
    ∣ (q - r) * (q + r) ∣
      ≤⟨ ≤-reflexive (∣p*q∣≡∣p∣*∣q∣ (q - r) (q + r)) ⟩
    ∣ q - r ∣ * ∣ q + r ∣
      ≤⟨ *-mono-≤-nonNeg (0≤∣p∣ (q - r)) diff≤w (0≤∣p∣ (q + r)) sum≤AA ⟩
    w * (A + A)
      ≤⟨ ≤-reflexive (*-comm w (A + A)) ⟩
    (A + A) * w
  ≤∎
  where
  q≤A' : ∣ q ∣ ≤ A
  q≤A' = ≤-trans (≤-reflexive (0≤p⇒∣p∣≡p {q} 0≤q)) q≤A

  r≤A' : ∣ r ∣ ≤ A
  r≤A' = ≤-trans (≤-reflexive (0≤p⇒∣p∣≡p {r} 0≤r)) r≤A

  sum≤AA : ∣ q + r ∣ ≤ A + A
  sum≤AA = ≤-trans (∣p+q∣≤∣p∣+∣q∣ q r) (+-mono-≤ q≤A' r≤A')
