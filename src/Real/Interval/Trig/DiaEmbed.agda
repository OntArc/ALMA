------------------------------------------------------------------------
-- Brackets of the diagonal carrier at embedded rationals
--
-- 对角载元在嵌入有理数上的括界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaEmbed where

import Data.Nat.Properties as NP
open import Data.Product using (_,_; _×_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ∣_∣; _*_; _-_; -_; _<_; _÷_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using
  (≤-trans; ≤-refl; ≤-reflexive; ≤-total; 0≤∣p∣; +-mono-≤; *-assoc; *-zeroˡ
  ; *-zeroʳ; ≤-<-trans; <⇒≤; 0≤p⇒∣p∣≡p; ∣p-q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣
  ; ∣p+q∣≤∣p∣+∣q∣; <-respˡ-≡; *-comm; ∣p*q∣≡∣p∣*∣q∣; +-assoc
  ; +-identityʳ; *-identityˡ; *-identityʳ; +-identityˡ; +-inverseˡ; +-inverseʳ
  ; *-distribˡ-+; neg-distrib-+; neg-distribʳ-*)
  renaming (+-comm to +-commℚ)
open import Relation.Binary.PropositionalEquality using (sym; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (half; module CauchySeq)
open import Real.CauchyToInterval using (point)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using (+ℝ-identityˡ; x-ℝx)
open import Real.Interval.Embed using (embedℚ-sub)
open import Real.Interval.Elementary.ExpRat using (embed-nonNeg)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; 0≤half)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using (≤ℝ-+-mono; ≤ℝ-resp-≈)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.SubLaws using (sub-cancel-common; sub-sub)
open import Real.Interval.Trig.CosDiag using (cosDia)
open import Real.Interval.Trig.CosDiagCong using (cosDia-cong)
open import Real.Interval.Trig.CosPointBounds using (cosDia-lower; cosDia-le-one)
open import Real.Interval.Trig.DiaConst
open import Real.Interval.Trig.DiaEven
open import Real.Interval.Trig.DiaGapMod
open import Real.Interval.Trig.DiaPoint using (embedℚ≈point)
open import Real.Interval.Trig.DiaTail
open import Real.Interval.Trig.SinDiaCong using (sinDia-cong)
open import Real.Interval.Trig.SinDiaReal using (sinDia)
open import Real.Interval.Trig.SinPoint using (sinDiaPoint≈sinqW)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.Interval.Trig.SinWideBounds using
  (sinqW-lower-sq; sinqW≤q-closed)
open import Real.Interval.Trig.Wide using (unit≤2)

------------------------------------------------------------------------
-- The halved square
--
-- 平方之半

-- Half the square of a non-negative rational is non-negative.
--
-- 非负有理数的平方之半非负。
sq-half-nonNeg : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) → 0ℚ ≤ℚ h * (h * half)
sq-half-nonNeg h 0≤h =
  begin≤ 0ℚ
    ≤⟨ ≤-reflexive (sym (*-zeroˡ half)) ⟩
  0ℚ * half
    ≤⟨ *-mono-≤-nonNeg {a = 0ℚ} {a' = h * h} {b = half} {b' = half}
         (≤-refl {0ℚ}) sq-nonNeg₀ 0≤half (≤-refl {half}) ⟩
  (h * h) * half
    ≤⟨ ≤-reflexive (*-assoc h h half) ⟩
  h * (h * half)
  ≤∎
  where
  -- The square is non-negative.
  --
  -- 平方非负。
  sq-nonNeg₀ : 0ℚ ≤ℚ h * h
  sq-nonNeg₀ =
    ≤-trans (≤-reflexive (sym (*-zeroˡ h)))
      (*-mono-≤-nonNeg {a = 0ℚ} {a' = h} {b = h} {b' = h}
        (≤-refl {0ℚ}) 0≤h 0≤h (≤-refl {h}))

------------------------------------------------------------------------
-- The quadratic deficit of the embedded cosine
--
-- 嵌入余弦的二次差额

-- The diagonal cosine at an embedded rational of the unit interval lies
-- above one minus half its square: the point-level lower bound is carried
-- along the equivalence between the embedded carrier and the point carrier
-- of the same rational.
--
-- 单位区间的嵌入有理处的对角余弦落在一减其平方之半之上：点层的下界沿嵌入
-- 载元与同一有理点载元之间的等价迁移过来。
cos-dia-embed-lower : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  → embedℚ (1ℚ - h * (h * half)) ≤ℝ cosDia (embedℚ h)
cos-dia-embed-lower h 0≤h h≤1 =
  ≤ℝ-resp-≈ ≈ℝ-refl
    (≈ℝ-sym (cosDia-cong (embedℚ h) (point h) (embedℚ≈point h)))
    (cosDia-lower h 0≤h h≤1)

-- The diagonal cosine at an embedded rational of the unit interval lies
-- below one: the point-level ceiling is carried along the same equivalence,
-- and together with the lower bound it brackets the cosine on both sides.
--
-- 单位区间的嵌入有理处的对角余弦在一之下：点层的上界沿同一等价迁移过来，
-- 与下界一起把它两侧夹住。
cos-dia-embed-le-one : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  → cosDia (embedℚ h) ≤ℝ 1ℝ
cos-dia-embed-le-one h 0≤h h≤1 =
  ≤ℝ-resp-≈
    (≈ℝ-sym (cosDia-cong (embedℚ h) (point h) (embedℚ≈point h))) ≈ℝ-refl
    (cosDia-le-one h 0≤h h≤1)

------------------------------------------------------------------------
-- The defect of the embedded cosine from one
--
-- 嵌入余弦与一的差额

-- The defect from one is at least minus half the square: the cosine stays
-- above one minus a halved square, so subtracting one leaves it above the
-- negated halved square. The normal form is the one the derivative
-- estimate consumes.
--
-- 与一的差额至少是负的平方之半：余弦在一减平方之半之上，故减去一后仍在负的
-- 平方之半之上。此正规范式正是导数估计所消费的形态。
cos-dia-embed-resid-lower : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  → 0ℝ -ℝ embedℚ (h * (h * half)) ≤ℝ cosDia (embedℚ h) -ℝ 1ℝ
cos-dia-embed-resid-lower h 0≤h h≤1 =
  ≤ℝ-resp-≈ left-eq ≈ℝ-refl
    (≤ℝ-+-mono {x = 1ℝ -ℝ e} {y = cosDia (embedℚ h)} {z = negℝ 1ℝ} step)
  where
  -- The halved square as a real.
  --
  -- 作为实数的平方之半。
  e : RealI
  e = embedℚ (h * (h * half))

  -- The lower bound rewritten as one minus the halved square.
  --
  -- 把下界改写成减去平方之半。
  step : 1ℝ -ℝ e ≤ℝ cosDia (embedℚ h)
  step =
    ≤ℝ-resp-≈ (embedℚ-sub 1ℚ (h * (h * half))) ≈ℝ-refl
      (cos-dia-embed-lower h 0≤h h≤1)

  -- Subtracting one from both sides leaves the negated halved square.
  --
  -- 两侧减去一后留下负的平方之半。
  left-eq : (1ℝ -ℝ e) +ℝ negℝ 1ℝ ≈ℝ 0ℝ -ℝ e
  left-eq =
    beginℝ
      (1ℝ -ℝ e) +ℝ negℝ 1ℝ
    ≈ℝ⟨ sub-sub 1ℝ e 1ℝ ⟩
      1ℝ -ℝ (e +ℝ 1ℝ)
    ≈ℝ⟨ ≈ℝ-sym (+ℝ-cong (+ℝ-identityˡ 1ℝ) ≈ℝ-refl) ⟩
      (0ℝ +ℝ 1ℝ) -ℝ (e +ℝ 1ℝ)
    ≈ℝ⟨ sub-cancel-common 0ℝ e 1ℝ ⟩
      0ℝ -ℝ e
    ∎ℝ

-- The defect from one is at most half the square: the cosine stays below
-- one, so the defect is non-positive and hence dominated by the
-- non-negative halved square.
--
-- 与一的差额至多是平方之半：余弦在一之下，故差额非正，从而被非负的平方之半
-- 压住。
cos-dia-embed-resid-upper : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  → cosDia (embedℚ h) -ℝ 1ℝ ≤ℝ embedℚ (h * (h * half))
cos-dia-embed-resid-upper h 0≤h h≤1 =
  ≤ℝ-trans
    (≤ℝ-resp-≈ ≈ℝ-refl (x-ℝx 1ℝ)
      (≤ℝ-+-mono {x = cosDia (embedℚ h)} {y = 1ℝ} {z = negℝ 1ℝ}
        (cos-dia-embed-le-one h 0≤h h≤1)))
    (embed-nonNeg (h * (h * half)) (sq-half-nonNeg h 0≤h))

------------------------------------------------------------------------
-- The derivative normal form at the embedded cosine
--
-- 嵌入余弦的导数正规范式

-- The embedded cosine minus one is bracketed by the two halves of its
-- square: below by the negated halved square, above by the halved square
-- itself. The pair is what the difference of the residual splits into.
--
-- 嵌入余弦减一被其平方之半从两侧夹住：下界是负的平方之半，上界是平方之半
-- 本身。残差的差分正是按这一对展开的。
cos-dia-embed-bracket : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  → (0ℝ -ℝ embedℚ (h * (h * half)) ≤ℝ cosDia (embedℚ h) -ℝ 1ℝ)
    × (cosDia (embedℚ h) -ℝ 1ℝ ≤ℝ embedℚ (h * (h * half)))
cos-dia-embed-bracket h 0≤h h≤1 =
  cos-dia-embed-resid-lower h 0≤h h≤1
    , cos-dia-embed-resid-upper h 0≤h h≤1

------------------------------------------------------------------------
-- The wide sine at the embedded carrier
--
-- 嵌入载元上的宽域正弦

-- The wide sine at the rational h and the diagonal sine of the embedded
-- carrier agree: the two equivalences chain up, the point bridge reading
-- the wide sine off the point carrier first.
--
-- 有理 h 处的宽域正弦与嵌入载元的对角正弦一致：两条等价串起来，先由点层桥
-- 把宽域正弦读到点载元上。
sinqW≈sin-dia-embed : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  → sinqW h 0≤h (unit≤2 h h≤1) ≈ℝ sinDia (embedℚ h)
sinqW≈sin-dia-embed h 0≤h h≤1 =
  ≈ℝ-trans (≈ℝ-sym (sinDiaPoint≈sinqW h 0≤h (unit≤2 h h≤1)))
    (≈ℝ-sym (sinDia-cong (embedℚ h) (point h) (embedℚ≈point h)))

------------------------------------------------------------------------
-- The quadratic deficit of the embedded sine
--
-- 嵌入正弦的二次差额

-- The diagonal sine at an embedded rational of the unit interval lies above
-- the rational minus half its square: the point-level lower bound of the
-- wide sine is carried to the embedded carrier.
--
-- 单位区间的嵌入有理处的对角正弦在该有理数减其平方之半之上：宽域正弦的点层
-- 下界迁移到嵌入载元。
sin-dia-embed-lower : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  → embedℚ (h - h * (h * half)) ≤ℝ sinDia (embedℚ h)
sin-dia-embed-lower h 0≤h h≤1 =
  ≤ℝ-resp-≈ ≈ℝ-refl (sinqW≈sin-dia-embed h 0≤h h≤1)
    (sinqW-lower-sq h 0≤h h≤1)

-- The diagonal sine at an embedded rational of the unit interval lies below
-- the rational itself, so the sine never overshoots its argument.
--
-- 单位区间的嵌入有理处的对角正弦在该有理数本身之下，故正弦不越过其自变量。
sin-dia-embed-le : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  → sinDia (embedℚ h) ≤ℝ embedℚ h
sin-dia-embed-le h 0≤h h≤1 =
  ≤ℝ-resp-≈ (sinqW≈sin-dia-embed h 0≤h h≤1) ≈ℝ-refl
    (sinqW≤q-closed h 0≤h h≤1)

------------------------------------------------------------------------
-- The defect of the embedded sine from its argument
--
-- 嵌入正弦与自变量的差额

-- The defect of the sine below its argument is at most half the square: the
-- sine never exceeds the argument, so the defect is non-positive and hence
-- dominated by the non-negative halved square.
--
-- 正弦低于自变量的差额至多是平方之半：正弦不越过自变量，故差额非正，从而被
-- 非负的平方之半压住。
sin-dia-embed-resid-upper : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  → sinDia (embedℚ h) -ℝ embedℚ h ≤ℝ embedℚ (h * (h * half))
sin-dia-embed-resid-upper h 0≤h h≤1 =
  ≤ℝ-trans
    (≤ℝ-resp-≈ ≈ℝ-refl (x-ℝx (embedℚ h))
      (≤ℝ-+-mono {x = sinDia (embedℚ h)} {y = embedℚ h}
        {z = negℝ (embedℚ h)} (sin-dia-embed-le h 0≤h h≤1)))
    (embed-nonNeg (h * (h * half)) (sq-half-nonNeg h 0≤h))

-- The defect of the sine below its argument is at least minus half the
-- square: the sine stays above the rational minus a halved square, so
-- subtracting the rational leaves it above the negated halved square.
--
-- 正弦低于自变量的差额至少是负的平方之半：正弦在有理数减平方之半之上，故减去
-- 该有理数后仍在负的平方之半之上。
sin-dia-embed-resid-lower : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  → 0ℝ -ℝ embedℚ (h * (h * half)) ≤ℝ sinDia (embedℚ h) -ℝ embedℚ h
sin-dia-embed-resid-lower h 0≤h h≤1 =
  ≤ℝ-resp-≈ left-eq ≈ℝ-refl
    (≤ℝ-+-mono {x = b -ℝ e} {y = sinDia (embedℚ h)} {z = negℝ b} step)
  where
  -- The rational as a real.
  --
  -- 作为实数的有理数。
  b : RealI
  b = embedℚ h

  -- The halved square as a real.
  --
  -- 作为实数的平方之半。
  e : RealI
  e = embedℚ (h * (h * half))

  -- The lower bound rewritten as the rational minus the halved square.
  --
  -- 把下界改写成该有理数减去平方之半。
  step : b -ℝ e ≤ℝ sinDia (embedℚ h)
  step =
    ≤ℝ-resp-≈ (embedℚ-sub h (h * (h * half))) ≈ℝ-refl
      (sin-dia-embed-lower h 0≤h h≤1)

  -- Subtracting the rational from both sides leaves the negated halved
  -- square.
  --
  -- 两侧减去该有理数后留下负的平方之半。
  left-eq : (b -ℝ e) +ℝ negℝ b ≈ℝ 0ℝ -ℝ e
  left-eq =
    beginℝ
      (b -ℝ e) +ℝ negℝ b
    ≈ℝ⟨ sub-sub b e b ⟩
      b -ℝ (e +ℝ b)
    ≈ℝ⟨ ≈ℝ-sym (+ℝ-cong (+ℝ-identityˡ b) ≈ℝ-refl) ⟩
      (0ℝ +ℝ b) -ℝ (e +ℝ b)
    ≈ℝ⟨ sub-cancel-common 0ℝ e b ⟩
      0ℝ -ℝ e
    ∎ℝ

------------------------------------------------------------------------
-- The derivative normal form at the embedded sine
--
-- 嵌入正弦的导数正规范式

-- The embedded sine minus its argument is bracketed by the two halves of
-- the square, mirroring the cosine pair: below by the negated halved
-- square, above by the halved square itself.
--
-- 嵌入正弦减去自变量被其平方之半从两侧夹住，与余弦那一对镜像：下界是负的
-- 平方之半，上界是平方之半本身。
sin-dia-embed-bracket : (h : ℚ) (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  → (0ℝ -ℝ embedℚ (h * (h * half)) ≤ℝ sinDia (embedℚ h) -ℝ embedℚ h)
    × (sinDia (embedℚ h) -ℝ embedℚ h ≤ℝ embedℚ (h * (h * half)))
sin-dia-embed-bracket h 0≤h h≤1 =
  sin-dia-embed-resid-lower h 0≤h h≤1
    , sin-dia-embed-resid-upper h 0≤h h≤1
