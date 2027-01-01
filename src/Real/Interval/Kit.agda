------------------------------------------------------------------------
-- Rational algebra and convergence engines
--
-- 有理代数与收敛引擎
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Kit where

open import Data.Nat using (ℕ; zero; suc; _^_; _∸_; s≤s; z≤n)
  renaming (_*_ to _ℕ*_; _≤_ to _≤ℕ_; _+_ to _+ℕ_)
open import Data.Nat.Properties as ℕP using (m≤m+n; ^-monoʳ-≤)
  renaming (≤-trans to ≤-transℕ; ≤-reflexive to ≤-reflexiveℕ
  ; *-assoc to *-assocℕ)
open import Data.Product using (_,_; Σ; proj₁; proj₂)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; _<_; ∣_∣; nonNegative; NonZero; Positive
  ; NonNegative)  renaming (-_ to neg)
open import Data.Rational.Base using (1/_; _÷_; positive)
open import Data.Rational.Properties using
  (neg-antimono-≤; ∣p∣≡p∨∣p∣≡-p; +-inverseʳ; +-identityˡ; +-mono-≤
  ; *-identityˡ; *-identityʳ; *-assoc; *-comm; *-inverseʳ; *-inverseˡ
  ; *-distribʳ-+; *-distribˡ-+; ≤-refl; ≤-reflexive; ≤-trans; 0≤p⇒∣p∣≡p
  ; pos⇒nonZero; positive⁻¹; 1/pos⇒pos; pos*pos⇒pos; pos⇒nonNeg; <-≤-trans
  ; ≤-<-trans; <⇒≤; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; *-cancelˡ-≤-pos
  ; *-cancelˡ-<-nonNeg; ∣p+q∣≤∣p∣+∣q∣; ∣p*q∣≡∣p∣*∣q∣; 0≤∣p∣
  ; ∣-p∣≡∣p∣; +-mono-<; +-monoʳ-<; +-assoc; +-comm; +-inverseˡ; +-identityʳ
  ; *-zeroˡ; *-monoʳ-<-pos; *-monoˡ-<-pos; neg-distribˡ-*)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; trans; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using
  (0<1; telescope; lt-add; *ʳ-sub; *ˡ-sub; neg-0; cancel-common
  ; sub-shift-cancel)
open import Real using
  (embed; half; embed2-nonZero; 2ℚ; 2ℚ≡1+1; ε; 0<ε; embed-mono-≤; embed-suc-pos
  ; 0<embed; 0≤embed; embed-mono-<; reciprocal-cong; embed-*-hom; embed1≡1
  ; embed-+-hom; ε-half)
open import Real.IntervalEquiv using
  (centre; recipPow2; bound-w; pos-2^t; frac-strict; B<2^sucB; 2m; n<2^n; 1≤2^n
  ; recip≤1)
open import Real.Interval using (RealI)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Mul.Near using (sub-nonpos)
open import Real.Interval.Rational using
  (suc∸1; 0<2^t; negsub; recip-*-hom; powQ; powQ-suc)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎; _≤⟨_⟩≈[_]; _≤⟨_⟩<⟨_⟩≤[_]; _<⟨_⟩≈[_])

------------------------------------------------------------------------
-- Rational sum bounds
--
-- 有理解之和的界

-- A sum of two rationals at most one is at most two.
--
-- 两个不超过一的有理数之和不超二。
add-le-two : (q r : ℚ) → q ≤ 1ℚ → r ≤ 1ℚ → q + r ≤ 2ℚ
add-le-two q r q≤1 r≤1 =
  ≤-trans (+-mono-≤ q≤1 r≤1) (≤-reflexive (sym 2ℚ≡1+1))

------------------------------------------------------------------------
-- Convergence engines
--
-- 收敛引擎

-- ≈ℝ-of-eq   pointwise centre equality -> _≈ℝ_.
-- ≈ℝ-of-rec  |centre difference| ≤ C · recipPow2 n -> _≈ℝ_.
--
-- 由逐点中心相等得到 _≈ℝ_。
-- 误差被逐层几何衰减界控制得到 _≈ℝ_。
≈ℝ-of-eq : (x y : RealI)
         → (∀ n → centre x n ≡ centre y n) → x ≈ℝ y
≈ℝ-of-eq x y h k = 0 , λ n _ →
  let
    eq0 : centre x n - centre y n ≡ 0ℚ
    eq0 = begin
      centre x n - centre y n
        ≡⟨ cong (λ w → w - centre y n) (h n) ⟩
      centre y n - centre y n
        ≡⟨ +-inverseʳ (centre y n) ⟩
      0ℚ
      ∎

    abs0 : ∣ centre x n - centre y n ∣ ≡ 0ℚ
    abs0 = begin
      ∣ centre x n - centre y n ∣
        ≡⟨ cong ∣_∣ eq0 ⟩
      ∣ 0ℚ ∣
        ≡⟨ 0≤p⇒∣p∣≡p {0ℚ} (≤-refl {0ℚ}) ⟩
      0ℚ
      ∎
  in subst (λ z → z < ε k) (sym abs0) (0<ε k)

------------------------------------------------------------------------
-- recipPow2 basics
--
-- recipPow2 基础

-- The successor-adjusted denominator equals the dyadic denominator.
--
-- 后继调整后的分母等于二进分母。
embed-suc∸1 : ∀ k → embed (suc (2 ^ k ∸ 1)) ≡ embed (2 ^ k)
embed-suc∸1 k = begin
  embed (suc (2 ^ k ∸ 1))
    ≡⟨ cong embed (suc∸1 (0<2^t k)) ⟩
  embed (2 ^ k)
  ∎

0<recipPow2 : ∀ n → 0ℚ < recipPow2 n
0<recipPow2 n =
  positive⁻¹ (recipPow2 n)
    {{1/pos⇒pos (embed (suc (2 ^ n ∸ 1))) {{embed-suc-pos}}}}

0≤recipPow2 : ∀ n → 0ℚ ≤ recipPow2 n
0≤recipPow2 n = <⇒≤ (0<recipPow2 n)

------------------------------------------------------------------------
-- Embedding arithmetic
--
-- 嵌入算术

-- The embedded successor of a successor adds one, since the embedding
-- splits over the sum and one embeds to the rational one.
--
-- 后继的后继加一：嵌入对和可拆，且一的嵌入即有理数一。
embed-suc-eq : (k : ℕ) → embed (suc (suc k)) ≡ embed (suc k) + 1ℚ
embed-suc-eq k = begin
  embed (suc (suc k))
    ≡⟨ cong embed (sym (trans (ℕP.+-suc (suc k) zero)
                              (cong suc (ℕP.+-identityʳ (suc k))))) ⟩
  embed (suc k +ℕ 1)
    ≡⟨ embed-+-hom (suc k) 1 ⟩
  embed (suc k) + embed 1
    ≡⟨ cong (λ z → embed (suc k) + z) embed1≡1 ⟩
  embed (suc k) + 1ℚ
  ∎

------------------------------------------------------------------------
-- Reciprocal antitone
--
-- 倒数反单调

-- 0 < a ≤ b ⟹ 1/b ≤ 1/a.
--
-- 若 0 < a ≤ b，则 1/b ≤ 1/a。

-- Reciprocal is antitone on positive rationals.
--
-- 倒数在正有理数上反单调。
recip-antitone : ∀ {a b : ℚ} (0<a : 0ℚ < a) (a≤b : a ≤ b) →
   1/_ (b) {{pos⇒nonZero b {{positive (<-≤-trans 0<a a≤b)}}}}
   ≤ 1/_ (a) {{pos⇒nonZero a {{positive 0<a}}}}
recip-antitone {a} {b} 0<a a≤b =
  *-cancelˡ-≤-pos (a * b)
    {{pos*pos⇒pos a {{positive 0<a}} b {{positive 0<b}}}}
    (begin≤ ((a * b) * (1/_ (b) {{pos⇒nonZero b {{positive 0<b}}}}))
      ≈⟨ ab·b⁻¹≡a ⟩ a ≤⟨ a≤b ⟩≈[ sym ab·a⁻¹≡b ])
  where
    0<b : 0ℚ < b
    0<b = <-≤-trans 0<a a≤b

    ab·b⁻¹≡a : (a * b) * (1/_ (b) {{pos⇒nonZero b {{positive 0<b}}}}) ≡ a
    ab·b⁻¹≡a =
      begin
        (a * b) * (1/_ (b) {{pos⇒nonZero b {{positive 0<b}}}})
          ≡⟨ *-assoc a b (1/_ (b) {{pos⇒nonZero b {{positive 0<b}}}}) ⟩
        a * (b * (1/_ (b) {{pos⇒nonZero b {{positive 0<b}}}}))
          ≡⟨ cong (a *_) (*-inverseʳ b {{pos⇒nonZero b {{positive 0<b}}}}) ⟩
        a * 1ℚ
          ≡⟨ *-identityʳ a ⟩
        a
      ∎

    ab·a⁻¹≡b : (a * b) * (1/_ (a) {{pos⇒nonZero a {{positive 0<a}}}}) ≡ b
    ab·a⁻¹≡b =
      begin
        (a * b) * (1/_ (a) {{pos⇒nonZero a {{positive 0<a}}}})
          ≡⟨ *-assoc a b (1/_ (a) {{pos⇒nonZero a {{positive 0<a}}}}) ⟩
        a * (b * (1/_ (a) {{pos⇒nonZero a {{positive 0<a}}}}))
          ≡⟨ cong (a *_) (*-comm b (1/_ (a) {{pos⇒nonZero a {{positive 0<a}}}})) ⟩
        a * ((1/_ (a) {{pos⇒nonZero a {{positive 0<a}}}}) * b)
          ≡⟨ sym (*-assoc a (1/_ (a) {{pos⇒nonZero a {{positive 0<a}}}}) b) ⟩
        (a * (1/_ (a) {{pos⇒nonZero a {{positive 0<a}}}})) * b
          ≡⟨ cong (_* b) (*-inverseʳ a {{pos⇒nonZero a {{positive 0<a}}}}) ⟩
        1ℚ * b
          ≡⟨ *-identityˡ b ⟩
        b
      ∎

-- The reciprocal of the dyadic scale is antitone in the index.
--
-- 二进刻度的倒数对索引单调不增。
recipPow2-mono : ∀ {n m : ℕ} → n ≤ℕ m → recipPow2 m ≤ recipPow2 n
recipPow2-mono {n} {m} n≤m =
  recip-antitone {a = embed (suc (2 ^ n ∸ 1))} {b = embed (suc (2 ^ m ∸ 1))}
    (positive⁻¹ (embed (suc (2 ^ n ∸ 1))) {{embed-suc-pos}})
    (begin≤ embed (suc (2 ^ n ∸ 1)) ≈⟨ embed-suc∸1 n ⟩
       embed (2 ^ n) ≤⟨ embed-mono-≤ (^-monoʳ-≤ 2 n≤m) ⟩≈[ sym (embed-suc∸1 m) ])

------------------------------------------------------------------------
-- Natural-number inequalities
--
-- 自然数不等式

-- n ≤ 2n ≤ 4n.
--
-- 自然数上 n ≤ 2n ≤ 4n。
n≤2n : ∀ n → n ≤ℕ 2 ℕ* n
n≤2n n = ≤-transℕ (m≤m+n n n) (≤-reflexiveℕ (sym (2m n)))

2*2n≡4n : ∀ n → 2 ℕ* (2 ℕ* n) ≡ 4 ℕ* n
2*2n≡4n n =
  begin
    2 ℕ* (2 ℕ* n)
      ≡⟨ sym (*-assocℕ 2 2 n) ⟩
    (2 ℕ* 2) ℕ* n
      ≡⟨ refl ⟩
    4 ℕ* n
  ∎

2n≤4n : ∀ n → 2 ℕ* n ≤ℕ 4 ℕ* n
2n≤4n n = ≤-transℕ (n≤2n (2 ℕ* n)) (≤-reflexiveℕ (2*2n≡4n n))

-- Every index is at most four times itself.
--
-- 任意指标不超过自身的四倍。
n≤4n : ∀ n → n ≤ℕ 4 ℕ* n
n≤4n n = ≤-transℕ (n≤2n n) (2n≤4n n)

------------------------------------------------------------------------
-- Monotone multiplication by a non-negative factor
--
-- 非负因子下的乘法单调

*-mono-≤-nonNeg : ∀ {a a' b b' : ℚ} → 0ℚ ≤ a → a ≤ a' → 0ℚ ≤ b → b ≤ b' →
                  a * b ≤ a' * b'
*-mono-≤-nonNeg {a} {a'} {b} {b'} 0≤a a≤a' 0≤b b≤b' =
  ≤-trans (*-monoʳ-≤-nonNeg b {{nonNegative 0≤b}} a≤a')
          (*-monoˡ-≤-nonNeg a' {{nonNegative (≤-trans 0≤a a≤a')}} b≤b')

------------------------------------------------------------------------
-- Archimedean tail
--
-- 阿基米德收尾

-- The decaying geometric term eventually falls below the given
-- precision.
--
-- 几何衰减项最终落在给定精度之下。
recipPow2-bound : (C : ℚ) → 0ℚ ≤ C → (k : ℕ) →
  Σ ℕ (λ N → ∀ n → N ≤ℕ n → C * recipPow2 n < ε k)
recipPow2-bound C 0≤C k =
  N , λ n N≤n → ≤-<-trans (mono n N≤n) key
  where
    M : ℕ
    M = proj₁ (bound-w C 0≤C)

    C≤M : C ≤ embed M
    C≤M = proj₂ (bound-w C 0≤C)

    N : ℕ
    N = suc (M ℕ* suc k)

    key : embed M * recipPow2 N < ε k
    key = frac-strict M k N (B<2^sucB (M ℕ* suc k))

    mono : ∀ n → N ≤ℕ n → C * recipPow2 n ≤ embed M * recipPow2 N
    mono n N≤n =
      *-mono-≤-nonNeg 0≤C C≤M (0≤recipPow2 n) (recipPow2-mono N≤n)

≈ℝ-of-rec : (x y : RealI) (C : ℚ) → 0ℚ ≤ C →
  (∀ n → ∣ centre x n - centre y n ∣ ≤ C * recipPow2 n) → x ≈ℝ y
≈ℝ-of-rec x y C 0≤C h k =
  let N , w = recipPow2-bound C 0≤C k
  in N , λ n N≤n → ≤-<-trans (h n) (w n N≤n)

------------------------------------------------------------------------
-- Absolute value and triangle utilities
--
-- 绝对值与三角不等式工具

-- The absolute difference is symmetric.
--
-- 绝对差对称。
abs-swap : ∀ a b → ∣ a - b ∣ ≡ ∣ b - a ∣
abs-swap a b = begin
  ∣ a - b ∣
    ≡⟨ cong ∣_∣ (sym (negsub b a)) ⟩
  ∣ neg (b - a) ∣
    ≡⟨ ∣-p∣≡∣p∣ (b - a) ⟩
  ∣ b - a ∣
  ∎

-- Triangle inequality for the absolute difference.
--
-- 绝对差的三角不等式。
tri-diff : ∀ a b c → ∣ a - c ∣ ≤ ∣ a - b ∣ + ∣ b - c ∣
tri-diff a b c =
  subst (λ z → ∣ z ∣ ≤ ∣ a - b ∣ + ∣ b - c ∣) (telescope a b c)
        (∣p+q∣≤∣p∣+∣q∣ (a - b) (b - c))

-- A difference of squares factors into the product of the difference and
-- the sum. The two cross terms cancel after the common factor is moved to
-- the left and the second sum is commuted.
--
-- 平方差分解为差与和之积。把公因子移到左侧并交换第二个和后，两个交叉项相消。
sq-diff : ∀ a c → (a - c) * (a + c) ≡ a * a - c * c
sq-diff a c = begin
  (a - c) * (a + c)
    ≡⟨ *ʳ-sub a c (a + c) ⟩
  a * (a + c) - c * (a + c)
    ≡⟨ cong₂ _-_ (*-distribˡ-+ a a c) (*-distribˡ-+ c a c) ⟩
  (a * a + a * c) - (c * a + c * c)
    ≡⟨ cong (λ t → (a * a + a * c) - (t + c * c)) (*-comm c a) ⟩
  (a * a + a * c) - (a * c + c * c)
    ≡⟨ cong ((a * a + a * c) -_) (+-comm (a * c) (c * c)) ⟩
  (a * a + a * c) - (c * c + a * c)
    ≡⟨ cancel-common (a * a) (c * c) (a * c) ⟩
  a * a - c * c
  ∎

-- The gap of two squares grows at most quadratically in the bounds: one
-- base bounded by K and the two bases apart by δ leave the squares apart by
-- at most δ times the sum of the two bounds.
--
-- 两个平方的差按界二次增长：一个底数由 K 界住、两底数相差 δ 时，平方之差不超过
-- δ 与两个界之和的积。
sq-gap : (a c K δ : ℚ) → ∣ a ∣ ≤ K → ∣ a - c ∣ ≤ δ
       → ∣ a * a - c * c ∣ ≤ δ * (K + (K + δ))
sq-gap a c K δ a≤K diff≤δ = begin≤
    ∣ a * a - c * c ∣
      ≤⟨ ≤-reflexive (cong ∣_∣ (sym (sq-diff a c))) ⟩
    ∣ (a - c) * (a + c) ∣
      ≤⟨ ≤-reflexive (∣p*q∣≡∣p∣*∣q∣ (a - c) (a + c)) ⟩
    ∣ a - c ∣ * ∣ a + c ∣
      ≤⟨ *-mono-≤-nonNeg (0≤∣p∣ (a - c)) diff≤δ
            (0≤∣p∣ (a + c)) (abs-sum≤bounds) ⟩
    δ * (K + (K + δ))
  ≤∎
  where
  -- The second base is bounded by the first bound plus the tolerance.
  --
  -- 第二个底数由第一个界加容差界住。
  c≤K+δ : ∣ c ∣ ≤ K + δ
  c≤K+δ = begin≤
      ∣ c ∣
        ≤⟨ ≤-reflexive (cong ∣_∣ (sym (sub-shift-cancel c a))) ⟩
      ∣ (c - a) + a ∣
        ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (c - a) a ⟩
      ∣ c - a ∣ + ∣ a ∣
        ≤⟨ +-mono-≤ (≤-reflexive (abs-swap c a)) (≤-refl {∣ a ∣}) ⟩
      ∣ a - c ∣ + ∣ a ∣
        ≤⟨ +-mono-≤ diff≤δ a≤K ⟩
      δ + K
        ≤⟨ ≤-reflexive (+-comm δ K) ⟩
      K + δ
    ≤∎

  -- The sum of the two bases is bounded by the two bounds.
  --
  -- 两底数之和由两个界界住。
  abs-sum≤bounds : ∣ a + c ∣ ≤ K + (K + δ)
  abs-sum≤bounds =
    ≤-trans (∣p+q∣≤∣p∣+∣q∣ a c) (+-mono-≤ a≤K c≤K+δ)

------------------------------------------------------------------------
-- Doubling bounds
--
-- 倍增界

-- A positive rational lies strictly below its own double.
--
-- 正有理数严格小于自身加自身。
pos-lt-double : (a : ℚ) → 0ℚ < a → a < a + a
pos-lt-double a 0<a =
  subst (λ z → z < a + a) (+-identityʳ a) (+-monoʳ-< a 0<a)

-- A nonnegative increment does not decrease the left operand.
--
-- 非负增量使左操作数不减。
le-plus : (a c : ℚ) → 0ℚ ≤ c → a ≤ a + c
le-plus a c 0≤c =
  ≤-trans (≤-reflexive (sym (+-identityʳ a))) (+-mono-≤ (≤-refl {a}) 0≤c)

------------------------------------------------------------------------
-- Half-scale utilities
--
-- 二分之一尺度工具

-- Doubling is multiplication by two.
--
-- 自加即乘二。
add-self : ∀ W → W + W ≡ 2ℚ * W
add-self W =
  begin
    W + W
      ≡⟨ cong (λ z → z + W) (sym (*-identityˡ W)) ⟩
    1ℚ * W + W
      ≡⟨ cong (λ z → 1ℚ * W + z) (sym (*-identityˡ W)) ⟩
    1ℚ * W + 1ℚ * W
      ≡⟨ sym (*-distribʳ-+ W 1ℚ 1ℚ) ⟩
    (1ℚ + 1ℚ) * W
      ≡⟨ cong (λ z → z * W) (sym 2ℚ≡1+1) ⟩
    2ℚ * W
  ∎

2ℚ*half≡1 : 2ℚ * half ≡ 1ℚ
2ℚ*half≡1 = begin
  2ℚ * half
    ≡⟨ *-inverseʳ (embed 2) {{embed2-nonZero}} ⟩
  1ℚ
  ∎

-- Two halves add up to one.
--
-- 两个一半相加等于一。
half+half≡1 : half + half ≡ 1ℚ
half+half≡1 =
  begin
    half + half
      ≡⟨ add-self half ⟩
    2ℚ * half
      ≡⟨ 2ℚ*half≡1 ⟩
    1ℚ
  ∎

-- Two copies of a product by a half add back to the factor.
--
-- 一个数与一半的乘积取两份相加还原该数。
two-half : ∀ X → X * half + X * half ≡ X
two-half X =
  begin
    X * half + X * half
      ≡⟨ sym (*-distribˡ-+ X half half) ⟩
    X * (half + half)
      ≡⟨ cong (X *_) half+half≡1 ⟩
    X * 1ℚ
      ≡⟨ *-identityʳ X ⟩
    X
  ∎

0<half : 0ℚ < half
0<half = positive⁻¹ half {{1/pos⇒pos (embed 2) {{embed-suc-pos}}}}

0≤half : 0ℚ ≤ half
0≤half = <⇒≤ 0<half

-- A half is at most one, and one minus a half is a half by regrouping
-- the sum and cancelling.
--
-- 一半不大于一；一减去一半还是一半：重组和式后消去。
1-half≡half : 1ℚ - half ≡ half
1-half≡half = begin
  1ℚ - half
    ≡⟨ cong (λ w → w - half) (sym half+half≡1) ⟩
  (half + half) - half
    ≡⟨ +-assoc half half (neg half) ⟩
  half + (half + neg half)
    ≡⟨ cong (half +_) (+-inverseʳ half) ⟩
  half + 0ℚ
    ≡⟨ +-identityʳ half ⟩
  half
  ∎

-- One half is at most one.
--
-- 二分之一不超过一。
half≤1 : half ≤ 1ℚ
half≤1 =
  *-cancelˡ-≤-pos 2ℚ {{embed-suc-pos {1}}}
    (begin≤ (2ℚ * half) ≈⟨ 2ℚ*half≡1 ⟩
       1ℚ ≤⟨ embed-mono-≤ {1} {2} (s≤s z≤n) ⟩≈[ sym (*-identityʳ 2ℚ) ])

-- Contracting a non-negative value by a half keeps it below the other factor.
--
-- 非负值乘半后不超过另一个因子。
half-drop : ∀ {a b : ℚ} → 0ℚ ≤ a → a ≤ b → a * half ≤ b
half-drop {a} {b} 0≤a a≤b =
  ≤-trans (*-mono-≤-nonNeg 0≤a a≤b 0≤half half≤1)
          (≤-reflexive (*-identityʳ b))

-- One lies below two.
--
-- 一小于二。
1<2 : 1ℚ < embed 2
1<2 = embed-mono-< {1} {2} (s≤s (s≤s z≤n))

-- A half lies below one.
--
-- 一半小于一。
half<1 : half < 1ℚ
half<1 =
  subst (λ z → half < z)
        (*-inverseʳ (embed 2) {{pos⇒nonZero (embed 2) {{embed-suc-pos}}}})
        (*-monoˡ-<-pos half {{positive 0<half}} 1<2)

------------------------------------------------------------------------
-- Positivity of B + 1
--
-- B + 1 的正性

B+1-pos : (B : ℚ) → 0ℚ ≤ B → Positive (B + 1ℚ)
B+1-pos B 0≤B = positive (<-≤-trans 0<1 1≤B+1)
  where
  1≤B+1 : 1ℚ ≤ B + 1ℚ
  1≤B+1 = ≤-trans (≤-reflexive (sym (+-identityˡ 1ℚ)))
                  (+-mono-≤ 0≤B (≤-refl {1ℚ}))

------------------------------------------------------------------------
-- Reciprocal distributivity
--
-- 倒数分配

-- The reciprocal of a product of positives is the product of the
-- reciprocals; specialized from `recip-*-hom` by supplying the
-- `Positive` instances.
--
-- 两个正数乘积的倒数等于倒数之积；由 `recip-*-hom` 特化得到，
-- 通过提供 `Positive` 实例完成。
inv-distrib : (p q : ℚ) → .{{pp : Positive p}} → .{{qq : Positive q}} →
  1/_ (p * q) {{pos⇒nonZero (p * q) {{pos*pos⇒pos p {{pp}} q {{qq}}}}}} ≡
  (1/_ p {{pos⇒nonZero p {{pp}}}}) * (1/_ q {{pos⇒nonZero q {{qq}}}})
inv-distrib p q {{pp}} {{qq}} =
  recip-*-hom p q
    ⦃ pos⇒nonZero p {{pp}} ⦄
    ⦃ pos⇒nonZero q {{qq}} ⦄
    ⦃ pos⇒nonZero (p * q) {{pos*pos⇒pos p {{pp}} q {{qq}}}} ⦄

------------------------------------------------------------------------
-- Reciprocal strictly antitone
--
-- 倒数严格反单调

-- Reciprocal strictly reverses the order on positive rationals.
--
-- 倒数在正有理数上严格反转序。
strict-recip : (a b : ℚ) → (0<a : 0ℚ < a) → (a<b : a < b) →
  1/_ b {{pos⇒nonZero b {{positive (<-≤-trans 0<a (<⇒≤ a<b))}}}}
  < 1/_ a {{pos⇒nonZero a {{positive 0<a}}}}
strict-recip a b 0<a a<b =
  let
    0<b = <-≤-trans 0<a (<⇒≤ a<b)
    a-nz = pos⇒nonZero a {{positive 0<a}}
    b-nz = pos⇒nonZero b {{positive 0<b}}
    ab-pos : Positive (a * b)
    ab-pos = pos*pos⇒pos a {{positive 0<a}} b {{positive 0<b}}
    ab-nn : NonNegative (a * b)
    ab-nn = pos⇒nonNeg (a * b) {{ab-pos}}
    lhs-eq : (a * b) * 1/_ b {{b-nz}} ≡ a
    lhs-eq =
      begin
        (a * b) * 1/_ b {{b-nz}}
          ≡⟨ *-assoc a b _ ⟩
        a * (b * 1/_ b {{b-nz}})
          ≡⟨ cong (a *_) (*-inverseʳ b {{b-nz}}) ⟩
        a * 1ℚ
          ≡⟨ *-identityʳ a ⟩
        a
        ∎
    rhs-eq : b ≡ (a * b) * 1/_ a {{a-nz}}
    rhs-eq =
      begin
        b
          ≡⟨ sym (*-identityʳ b) ⟩
        b * 1ℚ
          ≡⟨ cong (b *_) (sym (*-inverseʳ a {{a-nz}})) ⟩
        b * (a * 1/_ a {{a-nz}})
          ≡⟨ sym (*-assoc b a (1/_ a {{a-nz}})) ⟩
        (b * a) * 1/_ a {{a-nz}}
          ≡⟨ cong (λ z → z * 1/_ a {{a-nz}}) (*-comm b a) ⟩
        (a * b) * 1/_ a {{a-nz}}
        ∎
  in *-cancelˡ-<-nonNeg (a * b) {{ab-nn}}
       (begin< ((a * b) * 1/_ b {{b-nz}})
         ≤⟨ ≤-reflexive lhs-eq ⟩<⟨ a<b ⟩≤[ ≤-reflexive rhs-eq ])

------------------------------------------------------------------------
-- ε tail selection
--
-- ε 尾部选取

-- Choose a level whose scaled tolerance is below the sixth of the target.
--
-- 选一层，其缩放容差低于目标的六分之一。
pick : (B : ℚ) → 0ℚ ≤ B → (k : ℕ) →
  Σ ℕ (λ m → ε m * (B + 1ℚ) ≤ (ε k) ÷ embed 6)
pick B 0≤B k = m , bound
  where
  Bp = B + 1ℚ
  1≤Bp : 1ℚ ≤ Bp
  1≤Bp = ≤-trans (≤-reflexive (sym (+-identityˡ 1ℚ)))
                  (+-mono-≤ 0≤B (≤-refl {1ℚ}))
  0<Bp : 0ℚ < Bp
  0<Bp = <-≤-trans 0<1 1≤Bp
  D = embed (suc k) * embed 6 * Bp
  PE = embed (suc k) * embed 6
  PE-pos : Positive PE
  PE-pos = pos*pos⇒pos (embed (suc k)) {{embed-suc-pos}}
                       (embed 6) {{positive (0<embed 5)}}
  0<D : 0ℚ < D
  0<D = positive⁻¹ D {{pos*pos⇒pos PE {{PE-pos}} Bp {{positive 0<Bp}}}}
  0≤D : 0ℚ ≤ D
  0≤D = <⇒≤ 0<D
  M = proj₁ (bound-w D 0≤D)
  D≤M : D ≤ embed M
  D≤M = proj₂ (bound-w D 0≤D)
  m = suc M
  0<embedM : 0ℚ < embed M
  0<embedM = <-≤-trans 0<D D≤M
  M≤sM : embed M ≤ embed (suc (suc M))
  M≤sM = embed-mono-≤
           (ℕP.m≤n⇒m≤1+n (ℕP.m≤n⇒m≤1+n (ℕP.≤-refl {M})))
  M-nz : NonZero (embed M)
  M-nz = pos⇒nonZero (embed M) {{positive 0<embedM}}
  invM = 1/_ (embed M) {{M-nz}}
  step1 : ε m ≤ invM
  step1 = recip-antitone 0<embedM M≤sM
  D-nz : NonZero D
  D-nz = pos⇒nonZero D {{positive 0<D}}
  invD = 1/_ D {{D-nz}}
  step2 : invM ≤ invD
  step2 = recip-antitone 0<D D≤M
  εm≤1/D : ε m ≤ invD
  εm≤1/D = ≤-trans step1 step2
  Bp-nn : NonNegative Bp
  Bp-nn = pos⇒nonNeg Bp {{positive 0<Bp}}
  mult = *-monoʳ-≤-nonNeg Bp {{Bp-nn}} εm≤1/D
  A = embed (suc k)
  E = embed 6
  P = A * E
  A-nz : NonZero A
  A-nz = pos⇒nonZero A {{embed-suc-pos}}
  E-nz : NonZero E
  E-nz = pos⇒nonZero E {{positive (0<embed 5)}}
  P-pos : Positive P
  P-pos = pos*pos⇒pos A {{embed-suc-pos}} E {{positive (0<embed 5)}}
  Bp-pos : Positive Bp
  Bp-pos = positive 0<Bp
  Bp-nz : NonZero Bp
  Bp-nz = pos⇒nonZero Bp {{Bp-pos}}
  invBp = 1/_ Bp {{Bp-nz}}
  invA = 1/_ A {{A-nz}}
  invE = 1/_ E {{E-nz}}
  invP = invA * invE
  invD-expand : invD ≡ invA * invE * invBp
  invD-expand = begin
    invD
      ≡⟨ inv-distrib P Bp {{P-pos}} {{Bp-pos}} ⟩
    (1/_ P {{pos⇒nonZero P {{P-pos}}}}) * invBp
      ≡⟨ cong (_* invBp) (inv-distrib A E {{embed-suc-pos}} {{positive (0<embed 5)}}) ⟩
    invA * invE * invBp
    ∎
  cancel : Bp * invD ≡ invP
  cancel = begin
    Bp * invD
      ≡⟨ cong (Bp *_) invD-expand ⟩
    Bp * (invA * invE * invBp)
      ≡⟨ cong (Bp *_) (*-comm (invA * invE) invBp) ⟩
    Bp * (invBp * (invA * invE))
      ≡⟨ sym (*-assoc Bp invBp (invA * invE)) ⟩
    (Bp * invBp) * invP
      ≡⟨ cong (_* invP) (*-inverseʳ Bp {{Bp-nz}}) ⟩
    1ℚ * invP
      ≡⟨ *-identityˡ invP ⟩
    invP
    ∎
  eq : invD * Bp ≡ (ε k) ÷ E
  eq = begin
    invD * Bp
      ≡⟨ *-comm invD Bp ⟩
    Bp * invD
      ≡⟨ cancel ⟩
    invP
      ≡⟨⟩
    (ε k) ÷ E
    ∎
  bound : ε m * Bp ≤ (ε k) ÷ E
  bound = ≤-trans mult (≤-reflexive eq)

------------------------------------------------------------------------
-- Rational and Nat toolkit used by the norm development
--
-- 范数开发所用的有理数/自然数工具

-- embed 2 and embed 3 are positive.
--
-- embed 2 与 embed 3 为正。
0<embed2 : 0ℚ < embed 2
0<embed2 = embed-mono-< (s≤s z≤n)

-- Nonpositive inputs have nonnegative negation.
--
-- 非正数的取负非负。
neg-of-nonpos : {x : ℚ} → x ≤ 0ℚ → 0ℚ ≤ neg x
neg-of-nonpos {x} x≤0 =
  let step : x + neg x ≤ 0ℚ + neg x
      step = +-mono-≤ x≤0 ≤-refl
      lhs0 : x + neg x ≡ 0ℚ
      lhs0 = +-inverseʳ x
      step1 : 0ℚ ≤ 0ℚ + neg x
      step1 = subst (λ z → z ≤ 0ℚ + neg x) lhs0 step
      rhs : 0ℚ + neg x ≡ neg x
      rhs = +-identityˡ (neg x)
  in subst (λ z → 0ℚ ≤ z) rhs step1

-- The absolute value of a nonpositive rational is its negation.
--
-- 非正数的绝对值等于其相反数。
npos⇒∣p∣≡neg : {x : ℚ} → x ≤ 0ℚ → ∣ x ∣ ≡ neg x
npos⇒∣p∣≡neg {x} x≤0 =
  begin ∣ x ∣
       ≡⟨ sym (∣-p∣≡∣p∣ x) ⟩ ∣ neg x ∣
       ≡⟨ 0≤p⇒∣p∣≡p (neg-of-nonpos x≤0) ⟩ neg x ∎

------------------------------------------------------------------------
-- halveQ algebra
--
-- halveQ 的代数

-- Halving is multiplication by one half.
--
-- 折半即乘二分之一。
halveQ : ℚ → ℚ
halveQ x = x * half

-- Halving is monotone.
--
-- 取半单调。
halveQ-mono : {a b : ℚ} → a ≤ b → halveQ a ≤ halveQ b
halveQ-mono {a} {b} p =
  let embed2-pos : Positive (embed 2)
      embed2-pos = positive (embed-mono-< (s≤s z≤n))
      half≡ : half ≡ (1/_) (embed 2) {{pos⇒nonZero (embed 2) {{embed2-pos}}}}
      half≡ = refl
      half-pos : Positive half
      half-pos = subst Positive (sym half≡)
                   (1/pos⇒pos (embed 2) {{embed2-pos}})
      half≥0 : NonNegative half
      half≥0 = pos⇒nonNeg half {{half-pos}}
  in *-monoʳ-≤-nonNeg half {{half≥0}} p

0≤halveQ : {x : ℚ} → 0ℚ ≤ x → 0ℚ ≤ halveQ x
0≤halveQ {x} 0≤x =
  subst (λ z → z ≤ halveQ x) (sym (*-zeroˡ half)) (halveQ-mono 0≤x)

-- Halving distributes over addition.
--
-- 取半对加法分配。
halveQ-distrib : (a b : ℚ) → halveQ (a + b) ≡ halveQ a + halveQ b
halveQ-distrib a b = *-distribʳ-+ half a b

-- Halving a doubled value returns it.
--
-- 取半把加倍的值还原。
halveQ-double : (x : ℚ) → halveQ (x + x) ≡ x
halveQ-double x =
  begin (x + x) * half
    ≡⟨ *-distribʳ-+ half x x ⟩ x * half + x * half
    ≡⟨ sym (*-distribˡ-+ x half half) ⟩ x * (half + half)
    ≡⟨ cong (x *_) half+half≡1 ⟩ x * 1ℚ
    ≡⟨ *-identityʳ x ⟩ x ∎

-- Halving commutes with negation.
--
-- 取半与取负交换。
halveQ-neg : (a : ℚ) → halveQ (neg a) ≡ neg (halveQ a)
halveQ-neg a = sym (neg-distribˡ-* a half)

------------------------------------------------------------------------
-- Order and difference utilities on ℚ
--
-- ℚ 上的序与差工具

same⇒diff0 : {a b : ℚ} → a ≡ b → ∣ a - b ∣ ≡ 0ℚ
same⇒diff0 {a} {b} eq =
  begin ∣ a - b ∣
    ≡⟨ cong ∣_∣ (trans (cong (λ x → x - b) eq) (+-inverseʳ b)) ⟩ ∣ 0ℚ ∣
    ≡⟨ 0≤p⇒∣p∣≡p ≤-refl ⟩ 0ℚ ∎

0≤diff : {a b : ℚ} → a ≤ b → 0ℚ ≤ b - a
0≤diff {a} {b} a≤b =
  ≤-trans (≤-reflexive (sym (+-inverseʳ a))) (+-mono-≤ a≤b ≤-refl)

-- Moving the subtrahend to the right: a - b ≤ w gives a ≤ b + w.
--
-- 把减数移到右边：a - b ≤ w 得 a ≤ b + w。
move-≤ : {a b w : ℚ} → a - b ≤ w → a ≤ b + w
move-≤ {a} {b} {w} h =
  let e : (a + neg b) + b ≡ a
      e =
        begin
          (a + neg b) + b ≡⟨ +-assoc a (neg b) b ⟩
          a + (neg b + b) ≡⟨ cong (a +_) (+-inverseˡ b) ⟩
          a + 0ℚ ≡⟨ +-identityʳ a ⟩
          a
        ∎
  in subst (λ z → z ≤ b + w) e
       (subst (λ z → (a + neg b) + b ≤ z) (+-comm w b)
              (+-mono-≤ h ≤-refl))

-- The converse movement: a ≤ b + w gives a - b ≤ w.
--
-- 反向搬运：a ≤ b + w 得 a - b ≤ w。
move-≤-back : {a b w : ℚ} → a ≤ b + w → a - b ≤ w
move-≤-back {a} {b} {w} h =
  let e : (b + w) + neg b ≡ w
      e =
        begin
          (b + w) + neg b ≡⟨ +-comm (b + w) (neg b) ⟩
          neg b + (b + w) ≡⟨ sym (+-assoc (neg b) b w) ⟩
          (neg b + b) + w ≡⟨ cong (_+ w) (+-inverseˡ b) ⟩
          0ℚ + w ≡⟨ +-identityˡ w ⟩
          w
        ∎
  in subst (λ z → a + neg b ≤ z) e (+-mono-≤ h ≤-refl)

------------------------------------------------------------------------
-- recipPow2 utilities
--
-- recipPow2 工具

-- Every embedded power of two is non vanishing.
--
-- 每个嵌入的二幂非零。
nz2n : (n : ℕ) → NonZero (embed (2 ^ n))
nz2n n = pos⇒nonZero (embed (2 ^ n)) {{pos-2^t n}}

-- The successor of a power of two minus one is nonzero once embedded.
--
-- 二的幂减一再加一，其嵌入非零。
nzSuc : (n : ℕ) → NonZero (embed (suc (2 ^ n ∸ 1)))
nzSuc n = pos⇒nonZero (embed (suc (2 ^ n ∸ 1)))
  {{positive (embed-mono-< (s≤s z≤n))}}

-- A reciprocal power is the reciprocal of the embedded power of two.
--
-- 倒数幂是嵌入的二的幂的倒数。
recipPow2≡ : (n : ℕ) →
  recipPow2 n ≡ (1/_) (embed (2 ^ n)) {{nz2n n}}
recipPow2≡ n =
  reciprocal-cong (embed (suc (2 ^ n ∸ 1))) (embed (2 ^ n))
    {{nzSuc n}} {{nz2n n}}
    (embed-suc∸1 n)

-- Every reciprocal power is positive.
--
-- 每个倒数幂为正。
recipPow2-pos : (n : ℕ) → Positive (recipPow2 n)
recipPow2-pos n =
  let e-pos : Positive (embed (2 ^ n))
      e-pos = positive (embed-mono-< (ℕP.≤-<-trans z≤n (n<2^n n)))
  in subst Positive (sym (recipPow2≡ n))
       (1/pos⇒pos (embed (2 ^ n)) {{e-pos}})

-- Reciprocal powers multiply by adding their indices.
--
-- 倒数幂相乘时指数相加。
recipPow2-mul : (a b : ℕ) →
  recipPow2 (a +ℕ b) ≡ recipPow2 a * recipPow2 b
recipPow2-mul a b =
  let ea = embed (2 ^ a)
      eb = embed (2 ^ b)
      pa : Positive ea
      pa = positive (embed-mono-< (ℕP.≤-<-trans z≤n (n<2^n a)))
      pb : Positive eb
      pb = positive (embed-mono-< (ℕP.≤-<-trans z≤n (n<2^n b)))
      e0 : 2 ^ (a +ℕ b) ≡ (2 ^ a) ℕ* (2 ^ b)
      e0 = ℕP.^-distribˡ-+-* 2 a b
      e1 : embed (2 ^ (a +ℕ b)) ≡ ea * eb
      e1 =
        begin embed (2 ^ (a +ℕ b))
          ≡⟨ cong embed e0 ⟩
        embed ((2 ^ a) ℕ* (2 ^ b))
          ≡⟨ embed-*-hom (2 ^ a) (2 ^ b) ⟩
        ea * eb ∎
      nab : NonZero (ea * eb)
      nab = pos⇒nonZero (ea * eb)
              {{pos*pos⇒pos ea {{pa}} eb {{pb}}}}
      step : (1/_) (embed (2 ^ (a +ℕ b))) {{nz2n (a +ℕ b)}}
               ≡ (1/_) (ea * eb) {{nab}}
      step = reciprocal-cong (embed (2 ^ (a +ℕ b))) (ea * eb)
               {{nz2n (a +ℕ b)}} {{nab}} e1
  in begin recipPow2 (a +ℕ b)
       ≡⟨ recipPow2≡ (a +ℕ b) ⟩
     (1/_) (embed (2 ^ (a +ℕ b))) {{nz2n (a +ℕ b)}}
       ≡⟨ step ⟩
     (1/_) (ea * eb) {{nab}}
       ≡⟨ recip-*-hom ea eb {{nz2n a}} {{nz2n b}} {{nab}} ⟩
     (1/_) ea {{nz2n a}} * (1/_) eb {{nz2n b}}
       ≡⟨ cong₂ (λ p q → p * q) (sym (recipPow2≡ a)) (sym (recipPow2≡ b)) ⟩
     recipPow2 a * recipPow2 b ∎

-- Every reciprocal power is at most one.
--
-- 每个倒数幂不大于一。
recipPow2-n≤1 : (n : ℕ) → recipPow2 n ≤ 1ℚ
recipPow2-n≤1 n =
  let e = embed (2 ^ n)
      1≤e : 1ℚ ≤ e
      1≤e = embed-mono-≤ (1≤2^n n)
      q : (1/_) e {{nz2n n}} ≤ 1ℚ
      q = recip≤1 e 1≤e (nz2n n)
  in subst (λ z → z ≤ 1ℚ) (sym (recipPow2≡ n)) q

-- Doubling the index gives a smaller reciprocal.
--
-- 索引加倍得到更小的倒数。
recipPow2-≤ : (n : ℕ) → recipPow2 (n +ℕ n) ≤ recipPow2 n
recipPow2-≤ n =
  let r = recipPow2 n
      0≤r = 0≤recipPow2 n
      e : recipPow2 (n +ℕ n) ≡ r * r
      e = recipPow2-mul n n
      s : r * r ≤ r
      s = subst (λ z → r * r ≤ z) (*-identityʳ r)
            (*-monoˡ-≤-nonNeg r {{nonNegative 0≤r}} (recipPow2-n≤1 n))
  in ≤-trans (≤-reflexive e) s

------------------------------------------------------------------------
-- Tail bound and absolute-error composition
--
-- 衰减收尾界与绝对值误差合并

frac-< : (d e : ℚ) (0<d : 0ℚ < d) {e-pos : Positive e} (C : ℚ)
  → C < d * e
  → C * (1/_) e {{pos⇒nonZero e {{e-pos}}}} < d
frac-< d e 0<d {e-pos} C h =
  let ie = (1/_) e {{pos⇒nonZero e {{e-pos}}}}
      ie-pos : Positive ie
      ie-pos = 1/pos⇒pos e {{e-pos}}
      ie·de≡d : ie * (d * e) ≡ d
      ie·de≡d =
        begin ie * (d * e)
          ≡⟨ sym (*-assoc ie d e) ⟩ (ie * d) * e
          ≡⟨ cong (_* e) (*-comm ie d) ⟩ (d * ie) * e
          ≡⟨ *-assoc d ie e ⟩ d * (ie * e)
          ≡⟨ cong (d *_) (*-inverseˡ e {{pos⇒nonZero e {{e-pos}}}}) ⟩
          d * 1ℚ ≡⟨ *-identityʳ d ⟩ d ∎
      ie·C< : ie * C < d
      ie·C< = subst (λ z → ie * C < z) ie·de≡d
                (*-monoʳ-<-pos ie {{ie-pos}} h)
  in subst (λ z → z < d) (sym (*-comm C ie)) ie·C<

-- For a bound C and a tolerance d there is a level past which C times the
-- reciprocal power stays below d.
--
-- 对界 C 与容差 d，存在一层之后 C 乘倒数幂低于 d。
-- The tail estimate: once K ≤ n, C times the reciprocal power stays below d.
--
-- 尾部估计：一旦 K ≤ n，C 乘倒数幂低于 d。
tail-bound-proof : (C d : ℚ) (0<d : 0ℚ < d) (K : ℕ) →
  C * ((1/_) d ⦃ pos⇒nonZero d {{positive 0<d}} ⦄) ≤ embed K →
  ∀ n → K ≤ℕ n → C * recipPow2 n < d
tail-bound-proof C d 0<d K q≤K n K≤n =
  let d-nz = pos⇒nonZero d {{positive 0<d}}
      id = (1/_) d ⦃ d-nz ⦄
      K<2n = ℕP.<-≤-trans (n<2^n K) (^-monoʳ-≤ 2 K≤n)
      e = embed (2 ^ n)
      e-pos = positive (embed-mono-< (ℕP.≤-<-trans z≤n K<2n))
      dq≡C =
        begin d * (C * id) ≡⟨ sym (*-assoc d C id) ⟩ (d * C) * id
          ≡⟨ cong (_* id) (*-comm d C) ⟩ (C * d) * id
          ≡⟨ *-assoc C d id ⟩ C * (d * id)
          ≡⟨ cong (C *_) (*-inverseʳ d {{d-nz}}) ⟩ C * 1ℚ
          ≡⟨ *-identityʳ C ⟩ C ∎
      d·e>C =
        subst (λ z → z < d * e) dq≡C
          (≤-<-trans (*-monoˡ-≤-nonNeg d {{pos⇒nonNeg d {{positive 0<d}}}} q≤K)
                     (*-monoʳ-<-pos d {{positive 0<d}} (embed-mono-< K<2n)))
  in subst (λ z → C * z < d) (sym (recipPow2≡ n))
       (frac-< d e 0<d {e-pos} C d·e>C)

tail-bound : (C : ℚ) → 0ℚ ≤ C → (d : ℚ) → 0ℚ < d →
  Σ ℕ (λ N → ∀ n → N ≤ℕ n → C * recipPow2 n < d)
tail-bound C 0≤C d 0<d =
  let d-nz = pos⇒nonZero d {{positive 0<d}}
      id = (1/_) d ⦃ d-nz ⦄
      id-pos : Positive id
      id-pos = 1/pos⇒pos d {{positive 0<d}}
      q = C * id
      0≤q : 0ℚ ≤ q
      0≤q = subst (λ z → z ≤ q) (*-zeroˡ id)
              (*-monoʳ-≤-nonNeg id {{pos⇒nonNeg id {{id-pos}}}} 0≤C)
      K = proj₁ (bound-w q 0≤q)
      q≤K = proj₂ (bound-w q 0≤q)
      proof : ∀ n → K ≤ℕ n → C * recipPow2 n < d
      proof n K≤n = tail-bound-proof C d 0<d K q≤K n K≤n
  in K , proof

-- Absolute values add up: bounds on the summands bound the sum.
--
-- 绝对值相加：两个加数的界给出和的界。
add-right : {a b k l : ℚ} → ∣ a ∣ ≤ k → ∣ b ∣ ≤ l → ∣ a + b ∣ ≤ k + l
add-right {a} {b} {k} {l} pa pb =
  ≤-trans (∣p+q∣≤∣p∣+∣q∣ a b) (+-mono-≤ pa pb)

-- A power of a non-negative base stays non-negative.
--
-- 非负底数的幂仍非负。
powQ-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (n : ℕ) → 0ℚ ≤ powQ q n
powQ-nonNeg q 0≤q zero = <⇒≤ 0<1
powQ-nonNeg q 0≤q (suc n) =
  begin≤ 0ℚ
    ≤⟨ ≤-reflexive (sym (*-zeroˡ (powQ q n))) ⟩
  0ℚ * powQ q n
    ≤⟨ *-mono-≤-nonNeg (≤-refl) 0≤q (powQ-nonNeg q 0≤q n) (≤-refl) ⟩
  q * powQ q n
    ≤⟨ ≤-reflexive (sym (powQ-suc q n)) ⟩
  powQ q (suc n)
  ≤∎

-- A directed difference below a tolerance lifts to a strict bound.
--
-- 定向差低于容差时抬升为严格界。
sub-lt-add : (a b e : ℚ) → a - b < e → a < b + e
sub-lt-add a b e h =
  a <⟨ lt-add a e b h ⟩≈[ +-comm e b ]

-- The oriented difference of a smaller left endpoint is inside any tolerance.
--
-- 较小下端点的定向差落在任意容差之内。
diff-lt : (a b : ℚ) (j : ℕ) → a ≤ b → a - b < ε j
diff-lt a b j a≤b = ≤-<-trans (sub-nonpos a b a≤b) (0<ε j)

-- The sum of a number and its multiple is a product by the next factor.
--
-- 一数与其倍数之和等于乘以次一因子。
nat-dist : (a c : ℕ) → a +ℕ c ℕ* a ≡ (c +ℕ 1) ℕ* a
nat-dist a c =
  begin
    a +ℕ c ℕ* a
  ≡⟨ cong (λ z → z +ℕ c ℕ* a) (sym (ℕP.*-identityˡ a)) ⟩
    1 ℕ* a +ℕ c ℕ* a
  ≡⟨ sym (ℕP.*-distribʳ-+ a 1 c) ⟩
    (1 +ℕ c) ℕ* a
  ≡⟨ cong (_ℕ* a) (ℕP.+-comm 1 c) ⟩
    (c +ℕ 1) ℕ* a
  ∎

-- Three factors reassociate.
--
-- 三个因子重新结合。
nat-reassoc : (a c : ℕ) → 2 ℕ* (c ℕ* a) ≡ (2 ℕ* c) ℕ* a
nat-reassoc a c = sym (ℕP.*-assoc 2 c a)

-- A doubled left factor carries over to the right factor.
--
-- 左侧的二倍因子转移到右侧因子。
nat-rot : (n a : ℕ) → (2 ℕ* n) ℕ* a ≡ n ℕ* (2 ℕ* a)
nat-rot n a =
  begin
    (2 ℕ* n) ℕ* a
  ≡⟨ cong (_ℕ* a) (ℕP.*-comm 2 n) ⟩
    (n ℕ* 2) ℕ* a
  ≡⟨ ℕP.*-assoc n 2 a ⟩
    n ℕ* (2 ℕ* a)
  ∎

-- Twice a number plus one stays below twice its successor.
--
-- 一数的二倍加一不超过其后继的二倍。
nat-succ-le : (b : ℕ) → 2 ℕ* b +ℕ 1 ≤ℕ 2 ℕ* suc b
nat-succ-le b =
  ℕP.≤-trans (ℕP.+-mono-≤ (ℕP.≤-refl {2 ℕ* b}) (s≤s z≤n))
             (ℕP.≤-reflexive (trans (ℕP.+-comm (2 ℕ* b) 2) (sym (ℕP.*-suc 2 b))))

-- One is below every power of two.
--
-- 一低于二的每一幂。
one≤pow2 : (k : ℕ) → 1 ≤ℕ 2 ^ k
one≤pow2 zero = s≤s z≤n
one≤pow2 (suc k) = ℕP.*-mono-≤ {1} {2} {1} {2 ^ k} (s≤s z≤n) (one≤pow2 k)

-- Two times a number is the number plus itself.
--
-- 二乘一个数即该数加自身。
two-mul-ℕ : (x : ℕ) → 2 ℕ* x ≡ x +ℕ x
two-mul-ℕ x = cong (x +ℕ_) (ℕP.+-identityʳ x)

-- A positive number is below its double.
--
-- 正数低于其两倍。
suc≤dbl : (x : ℕ) → 1 ≤ℕ x → suc x ≤ℕ 2 ℕ* x
suc≤dbl x h =
  ℕP.≤-trans (ℕP.+-mono-≤ {1} {x} {x} {x} h (ℕP.≤-reflexive refl))
    (ℕP.≤-reflexive (sym (two-mul-ℕ x)))

-- Two powers of two outgrow the linear factor.
--
-- 二的幂压过线性因子。
pow2-ge-lin : (j : ℕ) → ((j +ℕ 2) +ℕ 2) ≤ℕ 2 ^ (j +ℕ 2)
pow2-ge-lin zero = s≤s (s≤s (s≤s (s≤s z≤n)))
pow2-ge-lin (suc j) =
  ℕP.≤-trans (s≤s (pow2-ge-lin j)) (suc≤dbl (2 ^ (j +ℕ 2)) (one≤pow2 (j +ℕ 2)))

-- The linear factor is below the power at the same index.
--
-- 线性因子低于同指数的幂。
pow2-ge-add2 : (m : ℕ) → 2 ≤ℕ m → m +ℕ 2 ≤ℕ 2 ^ m
pow2-ge-add2 m h =
  ℕP.≤-trans (ℕP.≤-reflexive (sym (cong (λ z → z +ℕ 2) (ℕP.m∸n+n≡m h))))
    (ℕP.≤-trans (pow2-ge-lin (m ∸ 2))
      (ℕP.≤-reflexive (cong (2 ^_) (ℕP.m∸n+n≡m h))))

-- A base below two has all its powers dominated by the dyadic powers.
--
-- 底数不超过二时，它的各次幂都被二进幂压住。
powQ-le-pow2 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j : ℕ) →
  powQ q j ≤ embed (2 ^ j)
powQ-le-pow2 q 0≤q q≤2 zero = ≤-refl
powQ-le-pow2 q 0≤q q≤2 (suc j) =
  begin≤ (powQ q (suc j))
    ≈⟨ powQ-suc q j ⟩
  q * powQ q j
    ≤⟨ *-mono-≤-nonNeg {a = q} {a' = 2ℚ} {b = powQ q j} {b' = embed (2 ^ j)}
         0≤q q≤2 (powQ-nonNeg q 0≤q j) (powQ-le-pow2 q 0≤q q≤2 j) ⟩
  2ℚ * embed (2 ^ j)
    ≈⟨ sym (embed-*-hom 2 (2 ^ j)) ⟩
  embed (2 ℕ* 2 ^ j)
  ≤∎

-- The power is monotone in the base on non-negative bases.
--
-- 在非负底数上，幂对底数单调。
powQ-mono : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r) (j : ℕ) →
  powQ q j ≤ powQ r j
powQ-mono q r 0≤q q≤r zero = ≤-refl
powQ-mono q r 0≤q q≤r (suc j) =
  begin≤ (powQ q (suc j))
    ≈⟨ powQ-suc q j ⟩
  q * powQ q j
    ≤⟨ *-mono-≤-nonNeg {a = q} {a' = r} {b = powQ q j} {b' = powQ r j}
         0≤q q≤r (powQ-nonNeg q 0≤q j)
         (powQ-mono q r 0≤q q≤r j) ⟩
  r * powQ r j
    ≈⟨ sym (powQ-suc r j) ⟩
  powQ r (suc j)
  ≤∎

-- The coefficient sum equals the successor coefficient carried by the
-- same power.
--
-- 系数和等于同一幂所载的次一系数。
powQ-coef-eqA : (j : ℕ) →
  2 ^ j +ℕ 2 ℕ* ((j +ℕ 2) ℕ* 2 ^ j) ≡ (2 ℕ* (j +ℕ 2) +ℕ 1) ℕ* 2 ^ j
powQ-coef-eqA j =
  trans (cong (λ z → 2 ^ j +ℕ z) (nat-reassoc (2 ^ j) (j +ℕ 2)))
        (nat-dist (2 ^ j) (2 ℕ* (j +ℕ 2)))

-- The doubled coefficient rotates onto the successive power.
--
-- 二倍系数旋转到后继的幂上。
powQ-coef-eqB : (j : ℕ) →
  (2 ℕ* suc (j +ℕ 2)) ℕ* 2 ^ j ≡ (suc j +ℕ 2) ℕ* 2 ^ suc j
powQ-coef-eqB j = nat-rot (suc (j +ℕ 2)) (2 ^ j)

-- The coefficient slack of one inductive step.
--
-- 一步归纳的系数余量。
powQ-coef-le : (j : ℕ) →
  2 ^ j +ℕ 2 ℕ* ((j +ℕ 2) ℕ* 2 ^ j) ≤ℕ (suc j +ℕ 2) ℕ* 2 ^ suc j
powQ-coef-le j =
  ℕP.≤-trans (ℕP.≤-reflexive (powQ-coef-eqA j))
    (ℕP.≤-trans (ℕP.*-mono-≤ (nat-succ-le (j +ℕ 2)) (ℕP.≤-refl {2 ^ j}))
                (ℕP.≤-reflexive (powQ-coef-eqB j)))

------------------------------------------------------------------------
-- Coefficient slack
--
-- 系数的余量

-- Multiplication over subtraction splits a difference of products into
-- two adjacent differences.
--
-- 乘法对减法分配，把乘积之差拆成两个相邻的差。
powQ-diff-split : (q r A B : ℚ) → (q - r) * A + r * (A - B) ≡ q * A - r * B
powQ-diff-split q r A B =
  begin
    (q - r) * A + r * (A - B)
  ≡⟨ cong₂ _+_ (*ʳ-sub q r A) (*ˡ-sub r A B) ⟩
    (q * A - r * A) + (r * A - r * B)
  ≡⟨ telescope (q * A) (r * A) (r * B) ⟩
    q * A - r * B
  ∎

-- At level zero the difference of powers vanishes, so it lies below any
-- non-negative multiple of the embedding of two.
--
-- 零层的幂差为零，故不高于二的嵌入与任意非负因子之积。
powQ-diff-base : (q r d : ℚ) (0≤d : 0ℚ ≤ d) →
  powQ q 0 - powQ r 0 ≤ embed 2 * d
powQ-diff-base q r d 0≤d =
  begin≤ 0ℚ
    ≈⟨ sym (*-zeroˡ d) ⟩
  0ℚ * d
    ≤⟨ *-mono-≤-nonNeg {a = 0ℚ} {a' = embed 2} {b = d} {b' = d}
         (≤-refl {0ℚ}) (0≤embed 2) 0≤d (≤-refl {d}) ⟩
  embed 2 * d
  ≤∎

-- Powers of two elements below two differ by the geometric multiple of
-- the gap.
--
-- 二以下两元素的幂差由间隙的几何倍控制。
powQ-diff : (q r d : ℚ) (0≤r : 0ℚ ≤ r) (r≤q : r ≤ q) (q≤2 : q ≤ 2ℚ)
          (qrd : q - r ≤ d) (j : ℕ) →
          powQ q j - powQ r j ≤ embed ((j +ℕ 2) ℕ* 2 ^ j) * d
powQ-diff q r d 0≤r r≤q q≤2 qrd zero =
  powQ-diff-base q r d (≤-trans (0≤diff r≤q) qrd)
powQ-diff q r d 0≤r r≤q q≤2 qrd (suc j) =
  begin≤ (powQ q (suc j) - powQ r (suc j))
    ≈⟨ cong₂ _-_ (powQ-suc q j) (powQ-suc r j) ⟩
  q * powQ q j - r * powQ r j
    ≈⟨ sym (powQ-diff-split q r (powQ q j) (powQ r j)) ⟩
  (q - r) * powQ q j + r * (powQ q j - powQ r j)
    ≤⟨ +-mono-≤
        (*-mono-≤-nonNeg (0≤diff r≤q) qrd
          (powQ-nonNeg q (≤-trans 0≤r r≤q) j)
          (powQ-le-pow2 q (≤-trans 0≤r r≤q) q≤2 j))
        (*-mono-≤-nonNeg 0≤r (≤-trans r≤q q≤2)
          (0≤diff (powQ-mono r q 0≤r r≤q j))
          (powQ-diff q r d 0≤r r≤q q≤2 qrd j)) ⟩
  d * embed (2 ^ j) + 2ℚ * (embed ((j +ℕ 2) ℕ* 2 ^ j) * d)
    ≈⟨ cong₂ _+_ (*-comm d (embed (2 ^ j)))
        (sym (*-assoc 2ℚ (embed ((j +ℕ 2) ℕ* 2 ^ j)) d)) ⟩
  embed (2 ^ j) * d + (2ℚ * embed ((j +ℕ 2) ℕ* 2 ^ j)) * d
    ≈⟨ sym (*-distribʳ-+ d (embed (2 ^ j)) (2ℚ * embed ((j +ℕ 2) ℕ* 2 ^ j))) ⟩
  (embed (2 ^ j) + 2ℚ * embed ((j +ℕ 2) ℕ* 2 ^ j)) * d
    ≈⟨ cong (λ z → (embed (2 ^ j) + z) * d)
        (sym (embed-*-hom 2 ((j +ℕ 2) ℕ* 2 ^ j))) ⟩
  (embed (2 ^ j) + embed (2 ℕ* ((j +ℕ 2) ℕ* 2 ^ j))) * d
    ≈⟨ cong (_* d) (sym (embed-+-hom (2 ^ j) (2 ℕ* ((j +ℕ 2) ℕ* 2 ^ j)))) ⟩
  embed (2 ^ j +ℕ 2 ℕ* ((j +ℕ 2) ℕ* 2 ^ j)) * d
    ≤⟨ *-mono-≤-nonNeg (0≤embed (2 ^ j +ℕ 2 ℕ* ((j +ℕ 2) ℕ* 2 ^ j)))
        (embed-mono-≤ (powQ-coef-le j))
        (≤-trans (0≤diff r≤q) qrd) (≤-refl {d}) ⟩
  embed ((suc j +ℕ 2) ℕ* 2 ^ suc j) * d
  ≤∎

-- The absolute difference of powers obeys the same geometric multiple of
-- the gap.
--
-- 幂差的绝对值服从同一间隙几何倍。
powQ-diff-abs : (q r d : ℚ) (0≤r : 0ℚ ≤ r) (r≤q : r ≤ q) (q≤2 : q ≤ 2ℚ)
              (qrd : q - r ≤ d) (j : ℕ) →
              ∣ powQ q j - powQ r j ∣ ≤ embed ((j +ℕ 2) ℕ* 2 ^ j) * d
powQ-diff-abs q r d 0≤r r≤q q≤2 qrd j =
  begin≤ ∣ powQ q j - powQ r j ∣
    ≈⟨ 0≤p⇒∣p∣≡p (0≤diff (powQ-mono r q 0≤r r≤q j)) ⟩
  powQ q j - powQ r j
    ≤⟨ powQ-diff q r d 0≤r r≤q q≤2 qrd j ⟩
  embed ((j +ℕ 2) ℕ* 2 ^ j) * d
  ≤∎

-- The coefficient stays below the fourth power.
--
-- 系数不超过四的幂。
coef-le-pow4 : (m : ℕ) → (m +ℕ 2) ≤ℕ 2 ^ m
             → (m +ℕ 2) ℕ* 2 ^ m ≤ℕ 4 ^ m
coef-le-pow4 m h =
  ℕP.≤-trans (ℕP.*-mono-≤ {m +ℕ 2} {2 ^ m} {2 ^ m} {2 ^ m} h (ℕP.≤-reflexive refl))
    (ℕP.≤-reflexive (sym (ℕP.^-distribʳ-* m 2 2)))

-- The negation of a non-negative rational is non-positive, whence the
-- difference of two rationals does not exceed its minuend.
--
-- 非负有理数取负后非正，故两有理数之差不超过其被减数。
sub≤self : (a b : ℚ) (0≤b : 0ℚ ≤ b) → a + neg b ≤ a
sub≤self a b 0≤b =
  ≤-trans
    (+-mono-≤ {a} {a} {neg b} {0ℚ} (≤-refl {a})
      (≤-trans (neg-antimono-≤ 0≤b) (≤-reflexive neg-0)))
    (≤-reflexive (+-identityʳ a))

-- Splitting on which of the two signed forms the absolute value takes, the
-- bound is read off the matching side.
--
-- 按绝对值取哪一种带号形式分类，界从相符的一侧读出。
abs-lt-two-split : (t C : ℚ) (t<C : t < C) (-t<C : neg t < C)
  → (∣ t ∣ ≡ t) ⊎ (∣ t ∣ ≡ neg t) → ∣ t ∣ < C
abs-lt-two-split t C t<C -t<C (inj₁ e) =
  ≤-<-trans (≤-reflexive e) t<C
abs-lt-two-split t C t<C -t<C (inj₂ e) =
  ≤-<-trans (≤-reflexive e) -t<C

-- A rational below a tolerance in both directions has its absolute value
-- below that tolerance.
--
-- 两侧都低于某容差的有理数，其绝对值也低于该容差。
abs-lt-two : (t C : ℚ) (t<C : t < C) (-t<C : neg t < C) → ∣ t ∣ < C
abs-lt-two t C t<C -t<C =
  abs-lt-two-split t C t<C -t<C (∣p∣≡p∨∣p∣≡-p t)

------------------------------------------------------------------------
-- The cosine sequence of a bounded representative
--
-- 有界代表的余弦序列

-- A non-negative rational is at most its double.
--
-- 非负有理数不超过它的二倍。
one≤two-mul : (p : ℚ) (0≤p : 0ℚ ≤ p) → p ≤ 2ℚ * p
one≤two-mul p 0≤p =
  begin≤ p
  ≤⟨ ≤-reflexive (sym (+-identityʳ p)) ⟩
  p + 0ℚ
  ≤⟨ +-mono-≤ (≤-refl {p}) 0≤p ⟩
  p + p
  ≤⟨ ≤-reflexive (add-self p) ⟩
  2ℚ * p
  ≤∎

-- One plus one halves back to one.
--
-- 一加一再折半回到一。
one-one-half : (1ℚ + 1ℚ) * half ≡ 1ℚ
one-one-half =
  trans (*-distribʳ-+ half 1ℚ 1ℚ) (two-half 1ℚ)

-- Doubling after the fixed factor cancels the half, since two times a
-- half is one.
--
-- 带固定因子的二倍抵消半步：二乘二分之一等于一。
two-half-mul : (q : ℚ) → (2ℚ * half) * q ≡ q
two-half-mul q = trans (cong (_* q) 2ℚ*half≡1) (*-identityˡ q)

-- The half step inside a double is absorbed.
--
-- 二倍内部的半步被吸收。
two-half-assoc : (q : ℚ) → 2ℚ * (half * q) ≡ q
two-half-assoc q = trans (sym (*-assoc 2ℚ half q)) (two-half-mul q)

-- The absolute difference of an empty tail vanishes.
--
-- 空尾部的绝对差为零。
abs-self-diff : (p : ℚ) → ∣ p - p ∣ ≡ 0ℚ
abs-self-diff p =
  trans (cong ∣_∣ (+-inverseʳ p)) (0≤p⇒∣p∣≡p {0ℚ} (≤-refl {0ℚ}))

-- Two copies of the base difference stay below the tolerance, the doubled
-- half level being the full tolerance.
--
-- 两份底数差之和低于容差：两份半层相加即完整容差。
close-half : (q r : ℚ) (k : ℕ)
           → r - q < ε (suc (2 ℕ* k)) → (r - q) + (r - q) < ε k
close-half q r k rq =
  <-≤-trans (+-mono-< rq rq) (≤-reflexive (ε-half k))

-- Twice the base difference stays below the tolerance, the doubling being
-- the sum with itself.
--
-- 两倍底数差低于容差：加倍即与自身相加。
close-increase : (q r : ℚ) (k : ℕ)
               → r - q < ε (suc (2 ℕ* k)) → 2ℚ * (r - q) < ε k
close-increase q r k rq =
  ≤-<-trans (≤-reflexive (sym (add-self (r - q)))) (close-half q r k rq)
