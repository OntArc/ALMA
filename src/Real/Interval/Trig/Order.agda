------------------------------------------------------------------------
-- Sine and cosine at rational arguments
--
-- 有理点上的正弦与余弦
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Order where

open import Data.Nat using (ℕ; zero; suc; _^_; _∸_)
  renaming (_≤_ to _≤ℕ_; _+_ to _+ℕ_; _<_ to _<ℕ_)
import Data.Nat.Base as NB
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _-_; _*_; _÷_; ∣_∣)
open import Data.Rational.Base using (1/_; positive) renaming (-_ to neg)
open import Data.Rational.Properties as ℚP using
  (≤-refl; ≤-reflexive; ≤-trans; <⇒≤; ≤-<-trans; +-mono-≤; +-mono-<
  ; *-monoʳ-<-pos; *-identityˡ; *-identityʳ; *-zeroˡ; neg-antimono-≤
  ; neg-distribˡ-*; +-identityˡ; positive⁻¹; 1/pos⇒pos; <-≤-trans; pos⇒nonZero
  ; 0≤p⇒∣p∣≡p; ∣-p∣≡∣p∣)
open import Data.Sum using (inj₁; inj₂; _⊎_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open ≡-Reasoning
open import Relation.Nullary.Negation using (¬_)

open import Base.RationalRing using (neg-involutive; lt-shift)
open import Real using
  (embed; ε; 0<embed; 0≤embed; half; CauchySeq; reciprocal-cong; 2ℚ
  ; embed-suc-pos)
open import Real.Archimedean using (ε-archimedean)
open import Real.CauchyToInterval using
  (K; cauchy→realI; M; M-mono; μ≤M; centre-c; centre-cauchy→realI)
open import Real.IntervalEquiv using
  (1≤embed-suc; recip≤1; centre; width; l; u; width-n; recipPow2; n<2^n)
open import Real.Interval using (RealI; δ; δ-pos; pos-pow)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Atan.Core using
  (altSum; altSum-one; altSum-bounds; altSum-tail; shift; sign)
open import Real.Interval.Division using (_/ℝ_)
open import Real.Interval.Embed using (δ0≡half)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Exp.Core using (term; term-suc; term-nonNeg; sucNonZero)
open import Real.Interval.Exp.UpperBound using (term-two-eq)
open import Real.Interval.Kit using
  (half<1; 0<half; two-half; *-mono-≤-nonNeg; add-self; recipPow2-bound
  ; recipPow2-mono; abs-swap)
open import Real.Interval.Mul.Limit using (sub-self-neg)
open import Real.Interval.Mul.Order using (≈-<-respʳ; pos*pos)
open import Real.Interval.Node using (u-zero)
open import Real.Interval.Order using (_<ℝ_; <-irrefl)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (<⇒≤ℝ)
open import Real.Interval.OrderLaws using (centre-width≤l)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.Rational using
  (cancel-plus; pos-diff; neg-sub-neg; suc∸1)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≤⟨_⟩_; _≤∎; _<⟨_⟩<[_]; _≤⟨_⟩<[_])
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Trig.Term using
  (sinAbs; cosAbs; sinAbs-dec; cosAbs-dec; sinAbs-nonNeg; cosAbs-nonNeg
  ; cosAbs-tail-dec; cosAbs-lt-ε; term-one≡q; cosAbs-tail-dec-three
  ; cosAbs-lt-ε-three)
open import Real.Interval.Trig.Series using (altLimit; sinPair; cosPair)

------------------------------------------------------------------------
-- The sine and cosine values
--
-- 正弦余弦的值

-- Sine at a rational point in the unit interval, as the alternating
-- limit of its coefficients. The positivity premise is kept separate
-- from the cosine version so that the two values carry different
-- types.
--
-- 单位区间内有理点上的正弦，取其系数的交错极限。正性前提与余弦版本
-- 分开，使这两个值具有不同的类型。
sinq : (q : ℚ) → 0ℚ < q → q ≤ 1ℚ → RealI
sinq q 0<q q≤1 =
  altLimit (sinAbs q) (λ k → suc k) (sinPair q (<⇒≤ 0<q) q≤1)

-- Cosine at a rational point in the unit interval, as the alternating
-- limit of its coefficients.
--
-- 单位区间内有理点上的余弦，取其系数的交错极限。
cosq : (q : ℚ) → 0ℚ ≤ q → q ≤ 1ℚ → RealI
cosq q 0≤q q≤1 =
  altLimit (cosAbs q) (λ k → suc (suc k)) (cosPair q 0≤q q≤1)

------------------------------------------------------------------------
-- Lower bounds for the partial sums
--
-- 部分和的下界

-- Multiplying by minus one negates.
--
-- 乘以负一即取负。
neg-one-mul : (x : ℚ) → neg 1ℚ * x ≡ neg x
neg-one-mul x = trans (sym (neg-distribˡ-* 1ℚ x)) (cong neg (*-identityˡ x))

-- A partial sum splits into its first coefficient minus the tail
-- partial sum starting at the next index.
--
-- 部分和分解为首项系数减去从下一个下标开始的部分和。
altSum-shift-one : (a : ℕ → ℚ) (m : ℕ)
  → altSum a (suc m) ≡ a 0 - altSum (λ j → a (suc j)) m
altSum-shift-one a m = begin
  altSum a (suc m)
    ≡⟨ shift a 1 m ⟩
  altSum a 1 + neg 1ℚ * altSum (λ j → a (suc j)) m
    ≡⟨ cong (λ z → z + neg 1ℚ * altSum (λ j → a (suc j)) m) (altSum-one a) ⟩
  a 0 + neg 1ℚ * altSum (λ j → a (suc j)) m
    ≡⟨ cong (λ z → a 0 + z) (neg-one-mul (altSum (λ j → a (suc j)) m)) ⟩
  a 0 + neg (altSum (λ j → a (suc j)) m)
    ∎

-- Any partial sum of at least two terms lies above the first
-- coefficient minus the second: the remaining alternating tail is
-- bounded by its own leading coefficient.
--
-- 至少两项的部分和不低于首项减次项：其余交错尾巴被它自己的首项系数
-- 所界。
series-lower : (a : ℕ → ℚ) (dec : ∀ k → a (suc k) ≤ a k)
               (0≤a : ∀ k → 0ℚ ≤ a k) (m : ℕ)
             → 1 ≤ℕ m → a 0 - a 1 ≤ altSum a m
series-lower a dec 0≤a zero ()
series-lower a dec 0≤a (suc m) _ =
  subst (λ z → a 0 - a 1 ≤ z) (sym (altSum-shift-one a m))
    (+-mono-≤ {a 0} {a 0} {neg (a 1)} {neg (altSum (λ j → a (suc j)) m)}
      (≤-refl {a 0})
      (neg-antimono-≤
        (proj₂ (altSum-bounds (λ j → a (suc j))
          (λ j → dec (suc j)) (λ j → 0≤a (suc j)) m))))

------------------------------------------------------------------------
-- The first coefficients against the halved precision
--
-- 首项系数与半精度

-- The halved product of a non-negative rational is non-negative.
--
-- 非负有理数与二分之一的乘积非负。
q-half-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) → 0ℚ ≤ q * half
q-half-nonNeg q 0≤q =
  subst (λ z → z ≤ q * half) (*-zeroˡ 0ℚ)
    (*-mono-≤-nonNeg {0ℚ} {q} {0ℚ} {half}
      (≤-refl {0ℚ}) 0≤q (≤-refl {0ℚ}) (<⇒≤ 0<half))

------------------------------------------------------------------------
-- Termwise order does not pass to the alternating sums
--
-- 逐项序不传递给交错和

-- The coefficient sequence that starts at one and vanishes afterwards.
--
-- 从一开头、随后全为零的系数列。
altTop : ℕ → ℚ
altTop zero = 1ℚ
altTop (suc _) = 0ℚ

-- The coefficient sequence that keeps one at the first place and a half
-- at the second.
--
-- 首项为一、次项为一半的系数列。
altStep : ℕ → ℚ
altStep zero = 1ℚ
altStep (suc zero) = half
altStep (suc (suc _)) = 0ℚ

-- The step sequence dominates the top sequence termwise.
--
-- 阶梯列逐项支配顶列。
altTop≤altStep : ∀ n → altTop n ≤ altStep n
altTop≤altStep zero = ≤-refl
altTop≤altStep (suc zero) = <⇒≤ 0<half
altTop≤altStep (suc (suc n)) = ≤-refl

-- At the second step the two alternating sums are one and a half.
--
-- 第二步上两个交错和分别是一与一半。
altTop-sum : altSum altTop 2 ≡ 1ℚ
altTop-sum = refl

-- The dominating sequence sums to a half at the same step.
--
-- 支配列在同一步上求和为一半。
altStep-sum : altSum altStep 2 ≡ half
altStep-sum = refl

-- One is not below a half.
--
-- 一不在半之下。
not-one≤half : ¬ (1ℚ ≤ half)
not-one≤half 1≤half = ℚP.<-irrefl refl (≤-<-trans 1≤half half<1)

-- Termwise dominance alone cannot order the alternating sums: the
-- dominating sequence sums below the dominated one, which is the
-- obstruction that stops the cosine from being compared term by term as
-- its base grows.
--
-- 逐项支配单独不能给交错和定序：支配列的和反而落在被支配列之下，这正是
-- 余弦随底数增长时不能逐项比较的阻碍。
altSum-not-mono :
  ¬ ((a b : ℕ → ℚ) → (∀ n → a n ≤ b n) → ∀ n → altSum a n ≤ altSum b n)
altSum-not-mono h =
  not-one≤half
    (subst (λ z → 1ℚ ≤ z) altStep-sum
      (subst (λ z → z ≤ altSum altStep 2) altTop-sum
        (h altTop altStep altTop≤altStep 2)))

-- The second exponential term of q in the unit interval is at most q
-- halved, since it is q multiplied by its own halved copy.
--
-- 单位区间内 q 的第二个指数通项不超过 q 的一半：它是 q 与其半值的
-- 乘积。
term-two≤q-half : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                → term q (suc (suc zero)) ≤ q * half
term-two≤q-half q 0≤q q≤1 = begin≤
  term q (suc (suc zero))
    ≤⟨ ≤-reflexive (term-two-eq q) ⟩
  q * (q * half)
    ≤⟨ *-mono-≤-nonNeg {q} {1ℚ} {q * half} {q * half}
         0≤q q≤1 (q-half-nonNeg q 0≤q) (≤-refl {q * half}) ⟩
  1ℚ * (q * half)
    ≤⟨ ≤-reflexive (*-identityˡ (q * half)) ⟩
  q * half ≤∎

-- Halving is monotone on the unit interval.
--
-- 半值映射在单位区间上单调。
q-half≤half : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) → q * half ≤ half
q-half≤half q 0≤q q≤1 =
  ≤-trans (*-mono-≤-nonNeg {q} {1ℚ} {half} {half}
             0≤q q≤1 (<⇒≤ 0<half) (≤-refl {half}))
           (≤-reflexive (*-identityˡ half))

-- The first cosine coefficient is a halved exponential term, hence at
-- most one half.
--
-- 第一个余弦系数是一个半值指数通项，故不超过二分之一。
cosAbs-one≤half : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                → cosAbs q 1 ≤ half
cosAbs-one≤half q 0≤q q≤1 =
  ≤-trans (term-two≤q-half q 0≤q q≤1) (q-half≤half q 0≤q q≤1)

-- One third is positive, being the reciprocal of an embedded
-- successor.
--
-- 三分之一为正：它是一个嵌入后继的倒数。
third-pos : 0ℚ < 1/_ (embed 3) {{sucNonZero 2}}
third-pos =
  positive⁻¹ (1/_ (embed 3) {{sucNonZero 2}})
    {{1/pos⇒pos (embed 3) {{positive (0<embed 2)}}}}

-- One third is at most one.
--
-- 三分之一不大于一。
third≤1 : 1/_ (embed 3) {{sucNonZero 2}} ≤ 1ℚ
third≤1 = recip≤1 (embed 3) (1≤embed-suc 2) (sucNonZero 2)

-- Dividing by three is multiplying by one third; the two sides agree
-- definitionally.
--
-- 除以三即乘以三分之一；两端在定义意义上相等。
qdiv-form : (q : ℚ) → q ÷ embed 3 ≡ q * (1/_ (embed 3) {{sucNonZero 2}})
qdiv-form q = refl

-- A non-negative rational divided by three stays non-negative.
--
-- 非负有理数除以三仍非负。
qdiv-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) → 0ℚ ≤ q ÷ embed 3
qdiv-nonNeg q 0≤q =
  subst (λ z → 0ℚ ≤ z) (sym (qdiv-form q))
    (subst (λ z → z ≤ q * (1/_ (embed 3) {{sucNonZero 2}})) (*-zeroˡ 0ℚ)
      (*-mono-≤-nonNeg {0ℚ} {q} {0ℚ} {1/_ (embed 3) {{sucNonZero 2}}}
        (≤-refl {0ℚ}) 0≤q (≤-refl {0ℚ}) (<⇒≤ third-pos)))

-- Dividing by three does not increase a non-negative rational.
--
-- 除以三不增大非负有理数。
qdiv-three≤q : (q : ℚ) (0≤q : 0ℚ ≤ q) → q ÷ embed 3 ≤ q
qdiv-three≤q q 0≤q =
  subst (λ z → z ≤ q) (sym (qdiv-form q))
    (≤-trans (*-mono-≤-nonNeg {q} {q} {1/_ (embed 3) {{sucNonZero 2}}} {1ℚ}
                0≤q (≤-refl {q}) (<⇒≤ third-pos) third≤1)
             (≤-reflexive (*-identityʳ q)))

-- The third exponential term of q in the unit interval is still at
-- most q halved: two successive increment quotients at most one leave
-- the halved bound intact.
--
-- 单位区间内 q 的第三个指数通项仍不超过 q 的一半：两个不大于一的
-- 增量商保持半值界不变。
term-three≤q-half : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                  → term q (suc (suc (suc zero))) ≤ q * half
term-three≤q-half q 0≤q q≤1 = begin≤
  term q (suc (suc (suc zero)))
    ≤⟨ ≤-reflexive (term-suc q 2) ⟩
  term q (suc (suc zero)) * _÷_ q (embed 3) {{sucNonZero 2}}
    ≤⟨ *-mono-≤-nonNeg {term q (suc (suc zero))} {q * half}
                       {_÷_ q (embed 3) {{sucNonZero 2}}}
                       {_÷_ q (embed 3) {{sucNonZero 2}}}
         (term-nonNeg q 0≤q (suc (suc zero)))
         (term-two≤q-half q 0≤q q≤1)
         (qdiv-nonNeg q 0≤q)
         (≤-refl {_÷_ q (embed 3) {{sucNonZero 2}}}) ⟩
  (q * half) * _÷_ q (embed 3) {{sucNonZero 2}}
    ≤⟨ *-mono-≤-nonNeg {q * half} {q * half}
                       {_÷_ q (embed 3) {{sucNonZero 2}}} {q}
         (q-half-nonNeg q 0≤q) (≤-refl {q * half})
         (qdiv-nonNeg q 0≤q)
         (qdiv-three≤q q 0≤q) ⟩
  (q * half) * q
    ≤⟨ *-mono-≤-nonNeg {q * half} {q * half} {q} {1ℚ}
         (q-half-nonNeg q 0≤q) (≤-refl {q * half})
         0≤q q≤1 ⟩
  (q * half) * 1ℚ
    ≤⟨ ≤-reflexive (*-identityʳ (q * half)) ⟩
  q * half ≤∎

-- The first sine coefficient is the third exponential term.
--
-- 第一个正弦系数就是第三个指数通项。
sinAbs-one≤q-half : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
                  → sinAbs q 1 ≤ q * half
sinAbs-one≤q-half q 0≤q q≤1 = term-three≤q-half q 0≤q q≤1

-- The first sine coefficient is strictly below q, by strict monotonicity
-- of multiplication with a positive factor and one half below one.
--
-- 第一个正弦系数严格小于 q：用正因子乘法的严格单调性与二分之一小于
-- 一。
sinAbs-one<q : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ) → sinAbs q 1 < q
sinAbs-one<q q 0<q q≤1 =
  ≤-<-trans (sinAbs-one≤q-half q (<⇒≤ 0<q) q≤1)
    (subst (λ z → q * half < z)
      (*-identityʳ q)
      (*-monoʳ-<-pos q {{positive 0<q}} half<1))

-- The first cosine coefficient is strictly below one.
--
-- 第一个余弦系数严格小于一。
cosAbs-one<1 : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) → cosAbs q 1 < 1ℚ
cosAbs-one<1 q 0≤q q≤1 =
  ≤-<-trans (cosAbs-one≤half q 0≤q q≤1) half<1

------------------------------------------------------------------------
-- Rational floors give positive values
--
-- 有理下界给出正值

-- The sampled index is monotone from its first value.
--
-- 采样下标自首值起单调。
M-chain : (x : CauchySeq) (n : ℕ) → M x 0 ≤ℕ M x n
M-chain x zero = NP.≤-refl
M-chain x (suc n) = NP.≤-trans (M-chain x n) (M-mono x n)

-- A modulus bounded below by one keeps every sampled index at least
-- one, which the floor estimate needs.
--
-- 模数不小于一时，每个采样下标也不小于一；下界估计需要这一点。
M≥1 : (x : CauchySeq) (μ≥1 : ∀ k → 1 ≤ℕ CauchySeq.μ x k) (n : ℕ)
    → 1 ≤ℕ M x n
M≥1 x μ≥1 n = NP.≤-trans (NP.≤-trans (μ≥1 (K 0)) (μ≤M x 0)) (M-chain x n)

-- The width of a limit at level zero is one: the two circle centres
-- differ by twice the dyadic radius, and twice one half is one.
--
-- 极限在零层的宽度是一：两个圆心相差两倍二进半径，而二分之一的
-- 两倍是一。
width-lim-0 : (x : CauchySeq) → width (cauchy→realI x) 0 ≡ 1ℚ
width-lim-0 x = begin
  width (cauchy→realI x) 0
    ≡⟨ cancel-plus (centre-c x 0) (δ 0) (neg (δ 0)) ⟩
  δ 0 + neg (neg (δ 0))
    ≡⟨ cong (δ 0 +_) (neg-involutive (δ 0)) ⟩
  δ 0 + δ 0
    ≡⟨ cong₂ _+_ δ0≡half δ0≡half ⟩
  half + half
    ≡⟨ cong₂ _+_ (sym (*-identityˡ half)) (sym (*-identityˡ half)) ⟩
  1ℚ * half + 1ℚ * half
    ≡⟨ two-half 1ℚ ⟩
  1ℚ ∎

-- Widths of a limit shrink like dyadic radii, since the level zero
-- width is one and each level multiplies it by the dyadic reciprocal.
--
-- 极限宽度按二进半径的速度收缩：零层宽度为一，每层再乘以二进倒数。
width-lim-n : (x : CauchySeq) (n : ℕ) → width (cauchy→realI x) n ≤ recipPow2 n
width-lim-n x n =
  ≤-trans (width-n (cauchy→realI x) n)
    (≤-reflexive (trans (cong (λ z → z * recipPow2 n) (width-lim-0 x))
      (*-identityˡ (recipPow2 n))))

-- A power of two with positive exponent is at least one, so the
-- predecessor can be cancelled.
--
-- 正指数的二的幂不小于一，从而可以消去前驱。
pow-pos : (n : ℕ) → 1 ≤ℕ 2 ^ suc n
pow-pos n = NP.≤-trans (NB.s≤s NB.z≤n) (NP.<⇒≤ (n<2^n (suc n)))

-- Cancelling the predecessor of a positive numeral returns the numeral.
--
-- 对正数消去前驱得到原数。
suc-pred : (m : ℕ) → 1 ≤ℕ m → suc (m ∸ 1) ≡ m
suc-pred m 1≤m = begin
  suc (m ∸ 1)       ≡⟨ cong suc (sym (NP.+-identityʳ (m ∸ 1))) ⟩
  suc ((m ∸ 1) +ℕ 0) ≡⟨ sym (NP.+-suc (m ∸ 1) 0) ⟩
  (m ∸ 1) +ℕ 1       ≡⟨ NP.m∸n+n≡m {m} {1} 1≤m ⟩
  m ∎

-- The dyadic radius is the dyadic reciprocal one level later.
--
-- 二进半径就是晚一层的二进倒数。
δ≡recipPow2-suc : (n : ℕ) → δ n ≡ recipPow2 (suc n)
δ≡recipPow2-suc n =
  sym (reciprocal-cong (embed (suc (2 ^ suc n ∸ 1))) (embed (2 ^ suc n))
    {{pos⇒nonZero (embed (suc (2 ^ suc n ∸ 1))) {{embed-suc-pos}}}}
    {{pos⇒nonZero (embed (2 ^ suc n)) {{pos-pow n}}}}
    (cong embed (suc-pred (2 ^ suc n) (pow-pos n))))

-- The dyadic radius at a level is dominated by the dyadic reciprocal
-- at the same level.
--
-- 某层的二进半径被同层的二进倒数所界。
δ≤recipPow2 : (n : ℕ) → δ n ≤ recipPow2 n
δ≤recipPow2 n = begin≤
  δ n               ≤⟨ ≤-reflexive (δ≡recipPow2-suc n) ⟩
  recipPow2 (suc n) ≤⟨ recipPow2-mono {n} {suc n} (NP.n≤1+n n) ⟩
  recipPow2 n       ≤∎

-- The radius plus the width at a level is at most twice the dyadic
-- reciprocal, which is where the smallness estimate enters.
--
-- 某层的半径与宽度之和不超过二进倒数的两倍；小量估计正从这里进入。
sum-bound : (x : CauchySeq) (n : ℕ) → δ n + width (cauchy→realI x) n ≤ 2ℚ * recipPow2 n
sum-bound x n =
  subst (λ z → δ n + width (cauchy→realI x) n ≤ z) (add-self (recipPow2 n))
    (+-mono-≤ (δ≤recipPow2 n) (width-lim-n x n))

-- The doubled dyadic radius is positive.
--
-- 双倍二进半径为正。
δ-double-pos : (n : ℕ) → 0ℚ < δ n + δ n
δ-double-pos n =
  subst (λ z → z < δ n + δ n) (+-identityˡ 0ℚ)
    (+-mono-< (δ-pos n) (δ-pos n))

-- A limit whose coefficients stay above a fixed positive rational is
-- positive: at a small enough tolerance the radius plus the width
-- falls below that floor, and the floor itself sits under the centre.
--
-- 系数始终高于某个正有理数的极限是正的：容差足够小时半径与宽度之和
-- 低于该下界，而下界又位于中心之下。
value-lower-pos :
  (a : ℕ → ℚ) (μ : ℕ → ℕ)
  (pair : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
                          → ∣ altSum a n - altSum a m ∣ < ε k)
  (μ≥1 : ∀ k → 1 ≤ℕ μ k)
  (c : ℚ) (0<c : 0ℚ < c)
  (lower : ∀ m → 1 ≤ℕ m → c ≤ altSum a m)
  → 0ℝ <ℝ altLimit a μ pair
value-lower-pos a μ pair μ≥1 c 0<c lower = proj₁ pw , main
  where
  eps : Σ ℕ (λ k → ε k < c)
  eps = ε-archimedean c 0<c

  k : ℕ
  k = proj₁ eps

  x : CauchySeq
  x = record { f = (λ n → altSum a n) ; μ = μ ; cauchy = pair }

  pw : Σ ℕ (λ N → ∀ n → N ≤ℕ n → 2ℚ * recipPow2 n < ε k)
  pw = recipPow2-bound 2ℚ 0≤2ℚ k

  N : ℕ
  N = proj₁ pw

  c≤centre : c ≤ centre (cauchy→realI x) N
  c≤centre = subst (λ z → c ≤ z) (sym (centre-cauchy→realI x N))
               (lower (M x N) (M≥1 x μ≥1 N))

  sum< : δ N + width (cauchy→realI x) N < c
  sum< = ≤-<-trans (sum-bound x N)
           (begin< 2ℚ * recipPow2 N
             <⟨ proj₂ pw N (NP.≤-refl {N}) ⟩<[ proj₂ eps ])

  main : u 0ℝ N < l (altLimit a μ pair) N
  main = subst (λ z → z < l (altLimit a μ pair) N) (sym (u-zero N))
           (<-≤-trans
             (lt-shift (δ N) (centre (cauchy→realI x) N) (width (cauchy→realI x) N)
               (<-≤-trans sum< c≤centre))
             (centre-width≤l (cauchy→realI x) N))

------------------------------------------------------------------------
-- Sine and cosine are positive on the unit interval
--
-- 正弦与余弦在单位区间上是正的

-- The sine coefficient at zero is q.
--
-- 零号正弦系数是 q。
sinAbs-zero≡q : (q : ℚ) → sinAbs q 0 ≡ q
sinAbs-zero≡q q = term-one≡q q

-- The cosine coefficient at zero is one.
--
-- 零号余弦系数是一。
cosAbs-zero≡1 : (q : ℚ) → cosAbs q 0 ≡ 1ℚ
cosAbs-zero≡1 q = refl

-- Cosine is positive on the unit interval, with one minus the first
-- coefficient as the rational floor.
--
-- 余弦在单位区间上为正，以一减首项系数为有理下界。
cosq-pos : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) → 0ℝ <ℝ cosq q 0≤q q≤1
cosq-pos q 0≤q q≤1 =
  value-lower-pos (cosAbs q) (λ k → suc (suc k)) (cosPair q 0≤q q≤1)
    (λ k → NB.s≤s NB.z≤n)
    (cosAbs q 0 - cosAbs q 1)
    (pos-diff (cosAbs q 1) (cosAbs q 0)
      (subst (λ z → cosAbs q 1 < z) (sym (cosAbs-zero≡1 q))
        (cosAbs-one<1 q 0≤q q≤1)))
    (series-lower (cosAbs q) (cosAbs-dec q 0≤q q≤1) (cosAbs-nonNeg q 0≤q))

-- Sine is positive on the interval with positive arguments, with the
-- first coefficient minus the second as the floor.
--
-- 正弦在正自变量的区间上为正，以首项减次项为下界。
sinq-pos : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ) → 0ℝ <ℝ sinq q 0<q q≤1
sinq-pos q 0<q q≤1 =
  value-lower-pos (sinAbs q) (λ k → suc k) (sinPair q (<⇒≤ 0<q) q≤1)
    (λ k → NB.s≤s NB.z≤n)
    (sinAbs q 0 - sinAbs q 1)
    (pos-diff (sinAbs q 1) (sinAbs q 0)
      (subst (λ z → sinAbs q 1 < z) (sym (sinAbs-zero≡q q))
        (sinAbs-one<q q 0<q q≤1)))
    (series-lower (sinAbs q) (sinAbs-dec q (<⇒≤ 0<q) q≤1)
      (sinAbs-nonNeg q (<⇒≤ 0<q)))

------------------------------------------------------------------------
-- Tangent as sine over cosine
--
-- 正切即正弦除以余弦

-- The tangent at a positive rational point of the unit interval is the
-- quotient of sine by cosine; the cosine positivity proved above supplies
-- the non-zero witness that division needs.
--
-- 单位区间内正有理点上的正切是正弦与余弦之商；上文证明的余弦正性提供
-- 除法所需的非零见证。
tanq : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ) → RealI
tanq q 0<q q≤1 =
  _/ℝ_ (sinq q 0<q q≤1) (cosq q (<⇒≤ 0<q) q≤1)
    (inj₁ (cosq-pos q (<⇒≤ 0<q) q≤1))

------------------------------------------------------------------------
-- The order properties of the tangent
--
-- 正切的序性质

-- Sine is non-negative on the interval with non-negative arguments.
--
-- 正弦在非负自变量的区间上非负。
sinq-nonNeg : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ) → 0ℝ ≤ℝ sinq q 0<q q≤1
sinq-nonNeg q 0<q q≤1 = <⇒≤ℝ (sinq-pos q 0<q q≤1)

-- Cosine is non-negative on the unit interval.
--
-- 余弦在单位区间上非负。
cosq-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) → 0ℝ ≤ℝ cosq q 0≤q q≤1
cosq-nonNeg q 0≤q q≤1 = <⇒≤ℝ (cosq-pos q 0≤q q≤1)

-- The tangent at a positive rational point of the unit interval is
-- positive: sine and the reciprocal of cosine are both positive, so
-- their product is.
--
-- 单位区间内正有理点上的正切为正：正弦与余弦的倒数均为正，故其乘积
-- 为正。
tanq-pos : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ) → 0ℝ <ℝ tanq q 0<q q≤1
tanq-pos q 0<q q≤1 =
  pos*pos (sinq q 0<q q≤1)
    (recipℝ (cosq q (<⇒≤ 0<q) q≤1) (cosq-pos q (<⇒≤ 0<q) q≤1))
    (sinq-pos q 0<q q≤1)
    (recipℝ-pos (cosq q (<⇒≤ 0<q) q≤1) (cosq-pos q (<⇒≤ 0<q) q≤1))

-- The tangent is non-negative wherever it is defined.
--
-- 正切在其有定义处非负。
tanq-nonNeg : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ) → 0ℝ ≤ℝ tanq q 0<q q≤1
tanq-nonNeg q 0<q q≤1 = <⇒≤ℝ (tanq-pos q 0<q q≤1)

------------------------------------------------------------------------
-- No zeros inside the unit interval
--
-- 单位区间内没有零点

-- Cosine never vanishes on the unit interval: it stays strictly
-- positive there, so equivalence with zero would make zero strictly
-- below itself.
--
-- 余弦在单位区间上不为零：它在那里严格为正，故与零等价会使零严格低于
-- 自身。
cosq-nonzero : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
             → ¬_ (cosq q 0≤q q≤1 ≈ℝ 0ℝ)
cosq-nonzero q 0≤q q≤1 cosq≈0 =
  <-irrefl 0ℝ (≈-<-respʳ cosq≈0 (cosq-pos q 0≤q q≤1))

-- Sine never vanishes on the interval of positive arguments.
--
-- 正弦在正自变量的区间上不为零。
sinq-nonzero : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
             → ¬_ (sinq q 0<q q≤1 ≈ℝ 0ℝ)
sinq-nonzero q 0<q q≤1 sinq≈0 =
  <-irrefl 0ℝ (≈-<-respʳ sinq≈0 (sinq-pos q 0<q q≤1))

------------------------------------------------------------------------
-- Tail estimates for the wide cosine series
--
-- 宽域余弦级数的尾部估计

-- The tail sequence starts one step in, where the coefficients already
-- decrease, which is what the tail lemma needs.
--
-- 尾序列从下标一开始，那里系数已开始递减，正是尾部引理所需。
cosTail : ℚ → ℕ → ℚ
cosTail q j = cosAbs q (suc j)

-- The shifted coefficients decrease at every step.
--
-- 平移后的系数每步递减。
cosTail-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j : ℕ)
  → cosTail q (suc j) ≤ cosTail q j
cosTail-dec q 0≤q q≤2 j = cosAbs-tail-dec q 0≤q q≤2 j

-- The shifted coefficients are non-negative.
--
-- 平移后的系数非负。
cosTail-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (j : ℕ) → 0ℚ ≤ cosTail q j
cosTail-nonNeg q 0≤q j = cosAbs-nonNeg q 0≤q (suc j)

-- The dyadic modulus at which the shifted coefficients fall below the
-- precision.
--
-- 平移系数落在精度之下所需的二进模数。
cosW-mod : ℕ → ℕ
cosW-mod k = proj₁ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k)

-- Past that modulus the shifted coefficient is below the precision.
--
-- 过了该模数，平移系数即落在精度之下。
cosTail-lt-ε : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k j : ℕ)
  → cosW-mod k ≤ℕ j → cosTail q j < ε k
cosTail-lt-ε q 0≤q q≤2 k j N≤j = cosAbs-lt-ε q 0≤q q≤2 k j N≤j

-- Two partial sums of the shifted series agree within one precision.
--
-- 平移级数的两个部分和落在同一精度之内。
cosTailPair-s : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k t u : ℕ)
  → cosW-mod k ≤ℕ t → cosW-mod k ≤ℕ u → t ≤ℕ u ⊎ u ≤ℕ t
  → ∣ altSum (cosTail q) t - altSum (cosTail q) u ∣ < ε k
cosTailPair-s q 0≤q q≤2 k t u N≤t N≤u (inj₁ t≤u) =
  subst (λ z → z < ε k) (abs-swap (altSum (cosTail q) u) (altSum (cosTail q) t))
    (begin< (∣ altSum (cosTail q) u - altSum (cosTail q) t ∣)
      ≤⟨ subst (λ z → ∣ z - altSum (cosTail q) t ∣ ≤ cosTail q t)
            (cong (altSum (cosTail q)) (NP.m+[n∸m]≡n {t} {u} t≤u))
            (altSum-tail (cosTail q) (cosTail-dec q 0≤q q≤2)
              (cosTail-nonNeg q 0≤q) t (u ∸ t)) ⟩<[
      cosTail-lt-ε q 0≤q q≤2 k t N≤t ])
cosTailPair-s q 0≤q q≤2 k t u N≤t N≤u (inj₂ u≤t) =
  begin< (∣ altSum (cosTail q) t - altSum (cosTail q) u ∣)
    ≤⟨ subst (λ z → ∣ z - altSum (cosTail q) u ∣ ≤ cosTail q u)
          (cong (altSum (cosTail q)) (NP.m+[n∸m]≡n {u} {t} u≤t))
          (altSum-tail (cosTail q) (cosTail-dec q 0≤q q≤2)
            (cosTail-nonNeg q 0≤q) u (t ∸ u)) ⟩<[
    cosTail-lt-ε q 0≤q q≤2 k u N≤u ]

-- The pair estimate with the ordering decided internally.
--
-- 内部判定次序后的成对估计。
cosTailPair : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k t u : ℕ)
  → cosW-mod k ≤ℕ t → cosW-mod k ≤ℕ u
  → ∣ altSum (cosTail q) t - altSum (cosTail q) u ∣ < ε k
cosTailPair q 0≤q q≤2 k t u N≤t N≤u =
  cosTailPair-s q 0≤q q≤2 k t u N≤t N≤u (NP.≤-total t u)

-- Subtracting the same minuend from both sides leaves the reversed
-- difference.
--
-- 两边同减一个被减数，剩下反向的差。
sub-cancel-common : ∀ p x y → (p - x) - (p - y) ≡ y - x
sub-cancel-common p x y =
  trans (cancel-plus p (neg x) (neg y)) (neg-sub-neg x y)

-- The cosine series is its leading term minus the shifted tail.
--
-- 余弦级数等于其首项减去平移后的尾部。
cosShift : (q : ℚ) (n : ℕ) (0<n : 0 <ℕ n)
  → altSum (cosAbs q) n ≡ cosAbs q 0 - altSum (cosTail q) (n ∸ 1)
cosShift q n 0<n =
  subst (λ z → altSum (cosAbs q) z ≡ cosAbs q 0 - altSum (cosTail q) (n ∸ 1))
    (suc∸1 0<n) (altSum-shift-one (cosAbs q) (n ∸ 1))

-- A successor bound descends to the predecessor.
--
-- 后继的界可下降到前驱。
cosPred : (a b : ℕ) → suc a ≤ℕ b → a ≤ℕ b ∸ 1
cosPred a b sa≤b = NP.∸-monoˡ-≤ 1 sa≤b

-- A successor bound makes the index positive.
--
-- 后继的界使下标为正。
cosPos : (a b : ℕ) → suc a ≤ℕ b → 0 <ℕ b
cosPos a b sa≤b = NP.<-≤-trans (NB.s≤s NB.z≤n) sa≤b

-- The two partial sums differ only in their common leading term.
--
-- 两个部分和仅相差于公共的首项。
pair-eq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k n m : ℕ)
  (N≤n : suc (cosW-mod k) ≤ℕ n) (N≤m : suc (cosW-mod k) ≤ℕ m)
  → ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣
      ≡ ∣ altSum (cosTail q) (m ∸ 1) - altSum (cosTail q) (n ∸ 1) ∣
pair-eq q 0≤q q≤2 k n m N≤n N≤m = begin
  ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣
    ≡⟨ cong₂ (λ x y → ∣ x - y ∣)
          (cosShift q n (cosPos (cosW-mod k) n N≤n))
          (cosShift q m (cosPos (cosW-mod k) m N≤m)) ⟩
  ∣ (cosAbs q 0 - altSum (cosTail q) (n ∸ 1))
      - (cosAbs q 0 - altSum (cosTail q) (m ∸ 1)) ∣
    ≡⟨ cong ∣_∣
          (sub-cancel-common (cosAbs q 0)
            (altSum (cosTail q) (n ∸ 1)) (altSum (cosTail q) (m ∸ 1)) ) ⟩
  ∣ altSum (cosTail q) (m ∸ 1) - altSum (cosTail q) (n ∸ 1) ∣
    ∎

-- The wide cosine series is Cauchy once its index reaches the modulus.
--
-- 指标达到模数后，宽域余弦级数即为 Cauchy 列。
cosPairW : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k n m : ℕ)
  → suc (cosW-mod k) ≤ℕ n → suc (cosW-mod k) ≤ℕ m
  → ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣ < ε k
cosPairW q 0≤q q≤2 k n m N≤n N≤m =
  subst (λ z → z < ε k)
    (sym (pair-eq q 0≤q q≤2 k n m N≤n N≤m))
    (cosTailPair q 0≤q q≤2 k (m ∸ 1) (n ∸ 1)
      (cosPred (cosW-mod k) m N≤m) (cosPred (cosW-mod k) n N≤n))

-- The wide cosine, defined as the alternating limit of the coefficients
-- up to two.
--
-- 宽域余弦，取系数在二以内时的交错极限。
cosqW : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) → RealI
cosqW q 0≤q q≤2 =
  altLimit (cosAbs q) (λ k → suc (cosW-mod k)) (cosPairW q 0≤q q≤2)

------------------------------------------------------------------------
-- The remainder of a decreasing alternating sum
--
-- 递减交错和相对首项的余项

-- An alternating sum whose coefficients decrease from the second index
-- on misses its head by at most the second coefficient.
--
-- 自第二个下标起递减的交错和，与首项之差不超过第二个系数。
altSum-rest : (a : ℕ → ℚ)
              (dec : ∀ j → a (suc (suc j)) ≤ a (suc j))
              (0≤a : ∀ j → 0ℚ ≤ a (suc j))
              (m : ℕ)
            → ∣ altSum a (suc m) - a 0 ∣ ≤ a 1
altSum-rest a dec 0≤a m =
  ≤-trans (≤-reflexive abs-shift) tail-bound
  where
  S : ℚ
  S = altSum (λ j → a (suc j)) m

  bounds : (0ℚ ≤ S) × (S ≤ a 1)
  bounds = altSum-bounds (λ j → a (suc j)) dec 0≤a m

  tail-bound : ∣ S ∣ ≤ a 1
  tail-bound = ≤-trans (≤-reflexive (0≤p⇒∣p∣≡p (proj₁ bounds))) (proj₂ bounds)

  head-shift : altSum a (suc m) - a 0 ≡ neg S
  head-shift = begin
    altSum a (suc m) - a 0
      ≡⟨ cong (λ z → z - a 0) (altSum-shift-one a m) ⟩
    (a 0 - S) - a 0
      ≡⟨ sub-self-neg (a 0) S ⟩
    neg S
      ∎

  abs-shift : ∣ altSum a (suc m) - a 0 ∣ ≡ ∣ S ∣
  abs-shift = trans (cong ∣_∣ head-shift) (∣-p∣≡∣p∣ S)

------------------------------------------------------------------------
-- The wide cosine series at the bound three
--
-- 三这一界内的宽域余弦级数

-- The same modulus machinery with the ninth embedding in place of two: the
-- coefficient estimate of Term already carries the three bound, only the
-- dyadic modulus has to be moved.
--
-- 同一模数机制改用九这一嵌入替代二：Term 里的系数估计已带三这一界，只需换二进模数。
cosW-mod-three : ℕ → ℕ
cosW-mod-three k = proj₁ (recipPow2-bound (embed 9) (0≤embed 9) k)

-- The tail now starts three steps in, where the three bound anchors it.
--
-- 尾部改从第三步起，三这一界正是在那里锚定。
cosTail-three : ℚ → ℕ → ℚ
cosTail-three q j = cosAbs q (suc (suc (suc j)))

-- The shifted coefficients decrease at every step under the three bound.
--
-- 三这一界下平移后的系数每步递减。
cosTail-dec-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (j : ℕ)
  → cosTail-three q (suc j) ≤ cosTail-three q j
cosTail-dec-three q 0≤q q≤3 j = cosAbs-tail-dec-three q 0≤q q≤3 (suc (suc j))

-- The shifted coefficients are non-negative.
--
-- 平移后的系数非负。
cosTail-nonNeg-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (j : ℕ) → 0ℚ ≤ cosTail-three q j
cosTail-nonNeg-three q 0≤q j = cosAbs-nonNeg q 0≤q (suc (suc (suc j)))

-- Past the modulus the shifted coefficient is below the precision.
--
-- 过了该模数，平移系数即落在精度之下。
cosTail-lt-ε-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (k j : ℕ)
  → cosW-mod-three k ≤ℕ j → cosTail-three q j < ε k
cosTail-lt-ε-three q 0≤q q≤3 k j N≤j = cosAbs-lt-ε-three q 0≤q q≤3 k j N≤j

-- Two partial sums of the three bounded shifted series agree within one
-- precision, which is the pair estimate the Cauchy condition needs.
--
-- 三界平移级数的两个部分和落在同一精度之内，即 Cauchy 条件所需的成对估计。
cosTailPair-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (k t u : ℕ)
  → cosW-mod-three k ≤ℕ t → cosW-mod-three k ≤ℕ u
  → ∣ altSum (cosTail-three q) t - altSum (cosTail-three q) u ∣ < ε k
cosTailPair-three q 0≤q q≤3 k t u N≤t N≤u with NP.≤-total t u
... | inj₁ t≤u =
  subst (λ z → z < ε k) (abs-swap (altSum (cosTail-three q) u) (altSum (cosTail-three q) t))
    (begin< (∣ altSum (cosTail-three q) u - altSum (cosTail-three q) t ∣)
      ≤⟨ subst (λ z → ∣ z - altSum (cosTail-three q) t ∣ ≤ cosTail-three q t)
            (cong (altSum (cosTail-three q)) (NP.m+[n∸m]≡n {t} {u} t≤u))
            (altSum-tail (cosTail-three q) (cosTail-dec-three q 0≤q q≤3)
              (cosTail-nonNeg-three q 0≤q) t (u ∸ t)) ⟩<[
      cosTail-lt-ε-three q 0≤q q≤3 k t N≤t ])
... | inj₂ u≤t =
  begin< (∣ altSum (cosTail-three q) t - altSum (cosTail-three q) u ∣)
    ≤⟨ subst (λ z → ∣ z - altSum (cosTail-three q) u ∣ ≤ cosTail-three q u)
          (cong (altSum (cosTail-three q)) (NP.m+[n∸m]≡n {u} {t} u≤t))
          (altSum-tail (cosTail-three q) (cosTail-dec-three q 0≤q q≤3)
            (cosTail-nonNeg-three q 0≤q) u (t ∸ u)) ⟩<[
    cosTail-lt-ε-three q 0≤q q≤3 k u N≤u ]

-- Beyond index three the series is its three-term value minus the shifted
-- tail: the third sign is minus one, and the tail therefore enters negatively.
--
-- 下标三以后级数等于其三项值减去平移尾部：第三步符号为负一，尾部故以负号进入。
cosShift-three : (q : ℚ) (n : ℕ) (3≤n : 3 ≤ℕ n)
  → altSum (cosAbs q) n ≡ altSum (cosAbs q) 3 - altSum (cosTail-three q) (n ∸ 3)
cosShift-three q n 3≤n = begin
  altSum (cosAbs q) n
    ≡⟨ cong (altSum (cosAbs q)) (sym (NP.m+[n∸m]≡n {3} {n} 3≤n)) ⟩
  altSum (cosAbs q) (3 +ℕ (n ∸ 3))
    ≡⟨ shift (cosAbs q) 3 (n ∸ 3) ⟩
  altSum (cosAbs q) 3 + sign 3 * altSum (λ j → cosAbs q (3 +ℕ j)) (n ∸ 3)
    ≡⟨ cong (altSum (cosAbs q) 3 +_) (cong (λ s → s * T) (cong neg (neg-involutive 1ℚ))) ⟩
  altSum (cosAbs q) 3 + (neg 1ℚ) * T
    ≡⟨ cong (altSum (cosAbs q) 3 +_)
         (trans (sym (neg-distribˡ-* 1ℚ T)) (cong neg (*-identityˡ T))) ⟩
  altSum (cosAbs q) 3 + neg (altSum (cosTail-three q) (n ∸ 3))
    ≡⟨ refl ⟩
  altSum (cosAbs q) 3 - altSum (cosTail-three q) (n ∸ 3)
    ∎
  where
  T : ℚ
  T = altSum (λ j → cosAbs q (3 +ℕ j)) (n ∸ 3)

-- A successor triple bound descends three steps.
--
-- 后继三重的界可下降三步。
cosPred-three : (a b : ℕ) → suc (suc (suc a)) ≤ℕ b → a ≤ℕ b ∸ 3
cosPred-three a b sa≤b =
  subst (λ z → z ≤ℕ b ∸ 3) (sym three-sub) (NP.∸-monoˡ-≤ 3 sa≤b)
  where
  three-sub : suc (suc (suc a)) ∸ 3 ≡ a
  three-sub = refl

-- The two partial sums differ only in their common three-term value.
--
-- 两个部分和仅相差于公共的三项值。
pair-eq-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (k n m : ℕ)
  (N≤n : suc (suc (suc (cosW-mod-three k))) ≤ℕ n)
  (N≤m : suc (suc (suc (cosW-mod-three k))) ≤ℕ m)
  → ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣
      ≡ ∣ altSum (cosTail-three q) (m ∸ 3) - altSum (cosTail-three q) (n ∸ 3) ∣
pair-eq-three q 0≤q q≤3 k n m N≤n N≤m = begin
  ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣
    ≡⟨ cong₂ (λ x y → ∣ x - y ∣)
          (cosShift-three q n (NP.≤-trans (NB.s≤s (NB.s≤s (NB.s≤s NB.z≤n))) N≤n))
          (cosShift-three q m (NP.≤-trans (NB.s≤s (NB.s≤s (NB.s≤s NB.z≤n))) N≤m)) ⟩
  ∣ (altSum (cosAbs q) 3 - altSum (cosTail-three q) (n ∸ 3))
      - (altSum (cosAbs q) 3 - altSum (cosTail-three q) (m ∸ 3)) ∣
    ≡⟨ cong ∣_∣
          (sub-cancel-common (altSum (cosAbs q) 3)
            (altSum (cosTail-three q) (n ∸ 3)) (altSum (cosTail-three q) (m ∸ 3))) ⟩
  ∣ altSum (cosTail-three q) (m ∸ 3) - altSum (cosTail-three q) (n ∸ 3) ∣
    ∎

-- The three bounded cosine series is Cauchy once its index reaches the
-- modulus of the ninth embedding.
--
-- 指标达到九这一嵌入的模数之后，三界余弦级数即为 Cauchy 列。
cosPairW-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) (k n m : ℕ)
  → suc (suc (suc (cosW-mod-three k))) ≤ℕ n
  → suc (suc (suc (cosW-mod-three k))) ≤ℕ m
  → ∣ altSum (cosAbs q) n - altSum (cosAbs q) m ∣ < ε k
cosPairW-three q 0≤q q≤3 k n m N≤n N≤m =
  subst (λ z → z < ε k)
    (sym (pair-eq-three q 0≤q q≤3 k n m N≤n N≤m))
    (cosTailPair-three q 0≤q q≤3 k (m ∸ 3) (n ∸ 3)
      (cosPred-three (cosW-mod-three k) m N≤m)
      (cosPred-three (cosW-mod-three k) n N≤n))

-- The wide cosine at the bound three, defined as the alternating limit of
-- its coefficients under the ninth embedding modulus.
--
-- 三界宽域余弦，取系数在九这一嵌入模数下的交错极限。
cosqW-three : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤3 : q ≤ embed 3) → RealI
cosqW-three q 0≤q q≤3 =
  altLimit (cosAbs q) (λ k → suc (suc (suc (cosW-mod-three k))))
    (cosPairW-three q 0≤q q≤3)
