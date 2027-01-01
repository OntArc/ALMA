------------------------------------------------------------------------
-- Window constants and magnitude constants of the wide carriers
--
-- 宽域载元的窗口常数界与量级常数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaConst where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s; _+_; _∸_; _≤_; _⊔_)
  renaming (_*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ∣_∣; _*_; _-_; -_; _<_; _÷_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using
  (≤-trans; ≤-refl; ≤-reflexive; ≤-total; 0≤∣p∣; +-mono-≤; *-assoc; *-zeroˡ
  ; *-zeroʳ; ≤-<-trans; <⇒≤; 0≤p⇒∣p∣≡p; ∣p-q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣
  ; ∣p+q∣≤∣p∣+∣q∣; <-respˡ-≡; *-comm; ∣p*q∣≡∣p∣*∣q∣; +-assoc
  ; +-identityʳ; *-identityˡ; *-identityʳ; +-identityˡ; +-inverseˡ; +-inverseʳ
  ; *-distribˡ-+; neg-distrib-+; neg-distribʳ-*)
  renaming (+-comm to +-commℚ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; cong₂; refl; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1; sub-shift-cancel; sub-zero)
open import Real using (2ℚ; ε; module CauchySeq)
open import Real.CauchyToInterval using (point)
open import Real.Interval.Atan.Core using (altSum; altSum-bounds; altSum-cong)
open import Real.Interval.Bounded using (bound; m≤m+nℚ)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; tri-diff; powQ-diff-split)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Trig.CosDiaClose using (idx-dominates)
open import Real.Interval.Trig.CosDiagPoint using (centre-cosqW; cosqW-idx; cosqW-idx-suc)
open import Real.Interval.Trig.CosDoubleModulus using (1≤2ℚ)
open import Real.Interval.Trig.CosGap using (cos-gap-q2; cosAbs-one≤q2)
open import Real.Interval.Trig.DiaTail
open import Real.Interval.Trig.Order using
  (cosPairW; cosW-mod; cosqW; sinAbs-zero≡q; width-lim-0)
open import Real.Interval.Trig.Series using (altSeq)
open import Real.Interval.Trig.SinPoint using (centre-sinqW; sinqW-idx; sinqW-idx-suc)
open import Real.Interval.Trig.SinUpWide using (sinAbs-dec-wide)
open import Real.Interval.Trig.SinWide using
  (sinOdd; sinOdd≡sinAbs; sinPairW; sinqW)
open import Real.Interval.Trig.Term using (cosAbs; sinAbs; sinAbs-nonNeg)
open import Real.IntervalEquiv using (centre; width)

------------------------------------------------------------------------
-- The two magnitude constants of the window
--
-- 窗口的两个量级常数

-- A wide centre is bounded by eight, and a window prefix adds one to it;
-- both are named once so that the tolerance-only moduli below read as
-- constants rather than as expanded numerals.
--
-- 宽域中心被八界住，窗口前缀再加一；两者各名一次，使下面只依赖容差的模数读起
-- 来是常数而不是展开的数字。
mag8 : ℚ
mag8 = 2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ

-- A window prefix adds one to the eight-fold bound.
--
-- 窗口前缀在八界之上再加一。
mag9 : ℚ
mag9 = mag8 +ℚ 1ℚ

------------------------------------------------------------------------
-- Window-constant centre bounds of the wide carriers
--
-- 宽域载元中心的窗口常数界

-- A fresh index at least one is the successor of its predecessor.
--
-- 不小于一的下标是其前驱的后继。
index-suc-decomp : (k : ℕ) → 1 ≤ k → Σ ℕ (λ m → k ≡ suc m)
index-suc-decomp zero k1 = ⊥-elim (NP.1+n≰n {zero} k1)
index-suc-decomp (suc m) _ = m , refl

-- One is below the expanded constant.
--
-- 一不超过展开形常数。
one≤cosq-const : 1ℚ ≤ℚ 2ℚ * 2ℚ
one≤cosq-const =
  ≤-trans (≤-reflexive (sym (*-identityˡ 1ℚ)))
    (*-mono-≤-nonNeg 0≤1 1≤2ℚ 0≤1 1≤2ℚ)

-- Two is below the expanded constant.
--
-- 二不超过展开形常数。
two≤cosq-const : 2ℚ ≤ℚ 2ℚ * 2ℚ
two≤cosq-const =
  ≤-trans (≤-reflexive (sym (*-identityʳ 2ℚ)))
    (*-mono-≤-nonNeg 0≤2ℚ (≤-refl {2ℚ}) 0≤1 1≤2ℚ)

-- The expanded constant is below its own doubling.
--
-- 展开形常数不超过自身的两倍。
cosq-const≤doubled : 2ℚ * 2ℚ ≤ℚ 2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ
cosq-const≤doubled =
  m≤m+nℚ (2ℚ * 2ℚ) (2ℚ * 2ℚ) (≤-trans 0≤1 one≤cosq-const)

-- The wide cosine centre stays below a constant on the whole width-two
-- window, whatever the base point and the level: the frozen prefix misses
-- one by at most its first tail coefficient, which the square of the base
-- point dominates, and the square itself is capped by the window bound.
--
-- 宽域余弦中心在整个宽度二窗口上被一个常数界住，与基点、层号均无关：冻结前缀与
-- 一之差不超过其首个尾部系数，后者被基点平方界住，而平方本身又被窗口界封顶。
cosqW-centre-abs-bounded :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (n : ℕ)
  → ∣ centre (cosqW q 0≤q q≤2) n ∣ ≤ℚ 2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ
cosqW-centre-abs-bounded q 0≤q q≤2 n =
  let
    k = cosqW-idx q 0≤q q≤2 n
    k1 = NP.≤-trans (s≤s z≤n) (cosqW-idx-suc q 0≤q q≤2 n)
    m , k=suc-m = index-suc-decomp k k1
  in
  begin≤ ∣ centre (cosqW q 0≤q q≤2) n ∣
    ≈⟨ cong ∣_∣ (centre-cosqW q 0≤q q≤2 n) ⟩
  ∣ altSum (cosAbs q) k ∣
    ≈⟨ cong (λ j → ∣ altSum (cosAbs q) j ∣) k=suc-m ⟩
  ∣ altSum (cosAbs q) (suc m) ∣
    ≈⟨ cong ∣_∣ (sym (trans (+-commℚ 1ℚ (altSum (cosAbs q) (suc m) - 1ℚ))
           (sub-shift-cancel (altSum (cosAbs q) (suc m)) 1ℚ))) ⟩
  ∣ 1ℚ +ℚ (altSum (cosAbs q) (suc m) - 1ℚ) ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ 1ℚ (altSum (cosAbs q) (suc m) - 1ℚ) ⟩
  ∣ 1ℚ ∣ +ℚ ∣ altSum (cosAbs q) (suc m) - 1ℚ ∣
    ≤⟨ +-mono-≤ (≤-reflexive (0≤p⇒∣p∣≡p 0≤1))
         (≤-trans (cos-gap-q2 q 0≤q q≤2 m) (cosAbs-one≤q2 q 0≤q q≤2)) ⟩
  1ℚ +ℚ q * q
    ≤⟨ +-mono-≤ one≤cosq-const (*-mono-≤-nonNeg 0≤q q≤2 0≤q q≤2) ⟩
  2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ
  ≤∎

-- The wide sine centre stays below the same constant, using only the head
-- of the prefix: the coefficients decrease from index zero and stay
-- non-negative on the window, so the prefix never exceeds the base point,
-- which the window bound caps.
--
-- 宽域正弦中心被同一常数界住，只用到前缀首项：系数自下标零起递减且在窗口上非负，
-- 故前缀不超过基点，后者由窗口界封顶。
sinqW-centre-abs-bounded :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (n : ℕ)
  → ∣ centre (sinqW q 0≤q q≤2) n ∣ ≤ℚ 2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ
sinqW-centre-abs-bounded q 0≤q q≤2 n =
  begin≤ ∣ centre (sinqW q 0≤q q≤2) n ∣
    ≈⟨ cong ∣_∣ (centre-sinqW q 0≤q q≤2 n) ⟩
  ∣ altSum (sinOdd q) (sinqW-idx q 0≤q q≤2 n) ∣
    ≈⟨ cong ∣_∣ (altSum-cong (sinOdd q) (sinAbs q) (sinOdd≡sinAbs q)
           (sinqW-idx q 0≤q q≤2 n)) ⟩
  ∣ altSum (sinAbs q) (sinqW-idx q 0≤q q≤2 n) ∣
    ≈⟨ 0≤p⇒∣p∣≡p
         (proj₁ (altSum-bounds (sinAbs q) (sinAbs-dec-wide q 0≤q q≤2)
           (sinAbs-nonNeg q 0≤q) (sinqW-idx q 0≤q q≤2 n))) ⟩
  altSum (sinAbs q) (sinqW-idx q 0≤q q≤2 n)
    ≤⟨ ≤-trans
         (proj₂ (altSum-bounds (sinAbs q) (sinAbs-dec-wide q 0≤q q≤2)
           (sinAbs-nonNeg q 0≤q) (sinqW-idx q 0≤q q≤2 n)))
         (≤-reflexive (sinAbs-zero≡q q)) ⟩
  q
    ≤⟨ q≤2 ⟩
  2ℚ
    ≤⟨ ≤-trans two≤cosq-const cosq-const≤doubled ⟩
  2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ
  ≤∎

-- The wide cosine centre reads the frozen prefix at the very level.
--
-- 宽域余弦中心就落在同层的冻结前缀上。
cosqW-centre-frozen :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosqW q 0≤q q≤2) n - altSum (cosAbs q) (suc (suc n)) ∣ < ε k)
cosqW-centre-frozen q 0≤q q≤2 k = cosW-mod k , step
  where
  step : ∀ n → cosW-mod k ≤ n
       → ∣ centre (cosqW q 0≤q q≤2) n - altSum (cosAbs q) (suc (suc n)) ∣ < ε k
  step n N≤n =
    ≤-<-trans
      (≤-reflexive
        (cong (λ z → ∣ z - altSum (cosAbs q) (suc (suc n)) ∣)
          (centre-cosqW q 0≤q q≤2 n)))
      (cosPairW q 0≤q q≤2 k (cosqW-idx q 0≤q q≤2 n) (suc (suc n))
        (idx-dominates q 0≤q q≤2 k n N≤n)
        (NP.≤-trans (s≤s N≤n) (NP.n≤1+n (suc n))))

-- The wide sine centre reads the frozen prefix at the very level.
--
-- 宽域正弦中心就落在同层的冻结前缀上。
sinqW-centre-frozen :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (sinqW q 0≤q q≤2) n - altSum (sinOdd q) (suc n) ∣ < ε k)
sinqW-centre-frozen q 0≤q q≤2 k = cosW-mod k , step
  where
  step : ∀ n → cosW-mod k ≤ n
       → ∣ centre (sinqW q 0≤q q≤2) n - altSum (sinOdd q) (suc n) ∣ < ε k
  step n N≤n =
    ≤-<-trans
      (≤-reflexive
        (cong (λ z → ∣ z - altSum (sinOdd q) (suc n) ∣)
          (centre-sinqW q 0≤q q≤2 n)))
      (sinPairW q 0≤q q≤2 k (sinqW-idx q 0≤q q≤2 n) (suc n)
        (NP.≤-trans (s≤s N≤n) (sinqW-idx-suc q 0≤q q≤2 n))
        (s≤s N≤n))

-- The wide cosine has level-zero width one, whatever the base point.
--
-- 宽域余弦的零层宽度为一，与基点无关。
cosqW-width0 :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ)
  → width (cosqW q 0≤q q≤2) 0 ≤ℚ 1ℚ
cosqW-width0 q 0≤q q≤2 =
  ≤-reflexive (width-lim-0 (altSeq (cosAbs q) (λ k → suc (cosW-mod k))
    (cosPairW q 0≤q q≤2)))

-- The wide sine has level-zero width one as well.
--
-- 宽域正弦的零层宽度同样为一。
sinqW-width0 :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ)
  → width (sinqW q 0≤q q≤2) 0 ≤ℚ 1ℚ
sinqW-width0 q 0≤q q≤2 =
  ≤-reflexive (width-lim-0 (altSeq (sinOdd q) (λ k → suc (cosW-mod k))
    (sinPairW q 0≤q q≤2)))

------------------------------------------------------------------------
-- The window prefixes at the level of the centre bound
--
-- 中心界层级上的窗口前缀

-- The window prefix of the wide cosine stays one past the centre bound:
-- the prefix differs from the centre by less than the level, and the
-- centre already sits inside the constant.
--
-- 宽域余弦的窗口前缀落在中心界加一之内：前缀与中心相差不足该层，中心本身已在
-- 该常数之内。
cosqW-prefix-abs≤ :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (K n : ℕ)
  → ε K ≤ℚ 1ℚ
  → ∣ altSum (cosAbs q) (suc (suc n)) - centre (cosqW q 0≤q q≤2) n ∣ < ε K
  → ∣ altSum (cosAbs q) (suc (suc n)) ∣ ≤ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ) +ℚ 1ℚ
cosqW-prefix-abs≤ q 0≤q q≤2 K n εK≤1 gap =
  begin≤ ∣ altSum (cosAbs q) (suc (suc n)) ∣
    ≈⟨ sym (cong ∣_∣ (sub-zero (altSum (cosAbs q) (suc (suc n))))) ⟩
    ∣ altSum (cosAbs q) (suc (suc n)) - 0ℚ ∣
    ≤⟨ tri-diff (altSum (cosAbs q) (suc (suc n)))
         (centre (cosqW q 0≤q q≤2) n) 0ℚ ⟩
    ∣ altSum (cosAbs q) (suc (suc n)) - centre (cosqW q 0≤q q≤2) n ∣
      +ℚ ∣ centre (cosqW q 0≤q q≤2) n - 0ℚ ∣
    ≈⟨ cong (λ z → ∣ altSum (cosAbs q) (suc (suc n))
                    - centre (cosqW q 0≤q q≤2) n ∣ +ℚ ∣ z ∣)
         (sub-zero (centre (cosqW q 0≤q q≤2) n)) ⟩
    ∣ altSum (cosAbs q) (suc (suc n)) - centre (cosqW q 0≤q q≤2) n ∣
      +ℚ ∣ centre (cosqW q 0≤q q≤2) n ∣
    ≤⟨ +-mono-≤ (<⇒≤ gap) (cosqW-centre-abs-bounded q 0≤q q≤2 n) ⟩
    ε K +ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)
    ≤⟨ +-mono-≤ {x = ε K} {y = 1ℚ} {u = (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)} {v = (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)}
         εK≤1 (≤-refl {x = (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)}) ⟩
    1ℚ +ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)
    ≈⟨ +-commℚ 1ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ) ⟩
    (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ) +ℚ 1ℚ
    ≤∎

-- The window prefix of the wide sine obeys the same constant.
--
-- 宽域正弦的窗口前缀服从同一常数。
sinqW-prefix-abs≤ :
  (q : ℚ) (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ) (K n : ℕ)
  → ε K ≤ℚ 1ℚ
  → ∣ altSum (sinAbs q) (suc n) - centre (sinqW q 0≤q q≤2) n ∣ < ε K
  → ∣ altSum (sinAbs q) (suc n) ∣ ≤ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ) +ℚ 1ℚ
sinqW-prefix-abs≤ q 0≤q q≤2 K n εK≤1 gap =
  begin≤ ∣ altSum (sinAbs q) (suc n) ∣
    ≈⟨ sym (cong ∣_∣ (sub-zero (altSum (sinAbs q) (suc n)))) ⟩
    ∣ altSum (sinAbs q) (suc n) - 0ℚ ∣
    ≤⟨ tri-diff (altSum (sinAbs q) (suc n))
         (centre (sinqW q 0≤q q≤2) n) 0ℚ ⟩
    ∣ altSum (sinAbs q) (suc n) - centre (sinqW q 0≤q q≤2) n ∣
      +ℚ ∣ centre (sinqW q 0≤q q≤2) n - 0ℚ ∣
    ≈⟨ cong (λ z → ∣ altSum (sinAbs q) (suc n)
                    - centre (sinqW q 0≤q q≤2) n ∣ +ℚ ∣ z ∣)
         (sub-zero (centre (sinqW q 0≤q q≤2) n)) ⟩
    ∣ altSum (sinAbs q) (suc n) - centre (sinqW q 0≤q q≤2) n ∣
      +ℚ ∣ centre (sinqW q 0≤q q≤2) n ∣
    ≤⟨ +-mono-≤ (<⇒≤ gap) (sinqW-centre-abs-bounded q 0≤q q≤2 n) ⟩
    ε K +ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)
    ≤⟨ +-mono-≤ {x = ε K} {y = 1ℚ} {u = (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)} {v = (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)}
         εK≤1 (≤-refl {x = (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)}) ⟩
    1ℚ +ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ)
    ≈⟨ +-commℚ 1ℚ (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ) ⟩
    (2ℚ * 2ℚ +ℚ 2ℚ * 2ℚ) +ℚ 1ℚ
    ≤∎

------------------------------------------------------------------------
-- A product difference under two magnitude bounds
--
-- 两个量级界下的乘积差

-- A difference of products is bounded by the two factor differences
-- weighted by the two magnitudes, once each difference is measured at the
-- same tolerance: the split of the product difference into two adjacent
-- differences turns the estimate into two products of a difference and a
-- magnitude.
--
-- 乘积差由两个因子差按两个量级加权之和界住，只要两个差落在同一容差上：把乘积
-- 差拆成两个相邻的差，估计就化成「一个差乘一个量级」的两项。
prod-diff-const :
  (a a' b b' M N d : ℚ)
  → 0ℚ ≤ℚ M → 0ℚ ≤ℚ N → ∣ b ∣ ≤ℚ M → ∣ a' ∣ ≤ℚ N
  → ∣ a - a' ∣ ≤ℚ d → ∣ b - b' ∣ ≤ℚ d
  → ∣ a * b - a' * b' ∣ ≤ℚ N * d +ℚ M * d
prod-diff-const a a' b b' M N d 0≤M 0≤N b≤M a'≤N aa'≤d bb'≤d =
  begin≤ ∣ a * b - a' * b' ∣
    ≈⟨ cong ∣_∣ (sym (powQ-diff-split a a' b b')) ⟩
    ∣ (a - a') * b +ℚ a' * (b - b') ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ ((a - a') * b) (a' * (b - b')) ⟩
    ∣ (a - a') * b ∣ +ℚ ∣ a' * (b - b') ∣
    ≈⟨ cong₂ _+ℚ_ (∣p*q∣≡∣p∣*∣q∣ (a - a') b) (∣p*q∣≡∣p∣*∣q∣ a' (b - b')) ⟩
    ∣ a - a' ∣ * ∣ b ∣ +ℚ ∣ a' ∣ * ∣ b - b' ∣
    ≤⟨ +-mono-≤
         (*-mono-≤-nonNeg {a = ∣ a - a' ∣} {a' = d} {b = ∣ b ∣} {b' = M}
            (0≤∣p∣ (a - a')) aa'≤d (0≤∣p∣ b) b≤M)
         (*-mono-≤-nonNeg {a = ∣ a' ∣} {a' = N} {b = ∣ b - b' ∣} {b' = d}
            (0≤∣p∣ a') a'≤N (0≤∣p∣ (b - b')) bb'≤d) ⟩
    d * M +ℚ N * d
    ≈⟨ cong (λ z → z +ℚ N * d) (*-comm d M) ⟩
    M * d +ℚ N * d
    ≈⟨ +-commℚ (M * d) (N * d) ⟩
    N * d +ℚ M * d
    ≤∎
