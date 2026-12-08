------------------------------------------------------------------------
-- Sine and cosine at rational arguments
--
-- 有理点上的正弦与余弦
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Order where

open import Data.Nat using (ℕ; zero; suc; _^_; _∸_)
  renaming (_≤_ to _≤ℕ_; _+_ to _+ℕ_)
import Data.Nat.Base as NB
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _-_; _*_; _÷_; NonZero; Positive; ∣_∣)
open import Data.Rational.Base using (1/_; positive) renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; <⇒≤; ≤-<-trans; +-mono-≤; *-monoʳ-<-pos
  ; *-identityˡ; *-identityʳ; *-zeroˡ; neg-antimono-≤; neg-distribˡ-*
  ; +-identityˡ; +-identityʳ; +-assoc; +-inverseʳ; positive⁻¹; 1/pos⇒pos
  ; +-mono-<-≤; <-≤-trans; <-trans; pos⇒nonZero)
open import Data.Sum using (inj₁)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive; 0<1)
open import Real using
  (embed; ε; 0<embed; half; CauchySeq; reciprocal-cong; 2ℚ; 2ℚ≡1+1
  ; embed-suc-pos)
open import Real.Archimedean using (ε-archimedean)
open import Real.CauchyToInterval using
  (K; cauchy→realI; M; M-mono; μ≤M; centre-c; centre-cauchy→realI)
open import Real.IntervalEquiv using
  (1≤embed-suc; recip≤1; centre; width; l; u; width-n; recipPow2; n<2^n)
open import Real.Interval using (RealI; δ; pos-pow)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Atan.Core using
  (altSum; altSum-suc; altSum-bounds; shift)
open import Real.Interval.Division using (_/ℝ_)
open import Real.Interval.Exp.Core using (term; term-suc; term-nonNeg; sucNonZero)
open import Real.Interval.Exp.UpperBound using (term-two-eq)
open import Real.Interval.Kit using
  (0<half; two-half; pos-lt-double; *-mono-≤-nonNeg; add-self; recipPow2-bound
  ; recipPow2-mono)
open import Real.Interval.Node using (u-dyadic)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderLaws using (centre-width≤l)
open import Real.Interval.Rational using (cancel-plus; pos-diff; ÷-cancel)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≤⟨_⟩_; _≤∎; _<⟨_⟩<[_])
open import Real.Interval.Trig.Term using
  (sinAbs; cosAbs; sinAbs-dec; cosAbs-dec; sinAbs-nonNeg; cosAbs-nonNeg)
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

-- The first partial sum of an alternating series is its leading
-- coefficient.
--
-- 交错级数的第一个部分和就是它的首项系数。
altSum-one : (a : ℕ → ℚ) → altSum a 1 ≡ a 0
altSum-one a = begin
  altSum a 1            ≡⟨ altSum-suc a 0 ⟩
  altSum a 0 + 1ℚ * a 0 ≡⟨ +-identityˡ (1ℚ * a 0) ⟩
  1ℚ * a 0              ≡⟨ *-identityˡ (a 0) ⟩
  a 0                   ∎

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

-- One half is below one, since doubling the half yields one.
--
-- 二分之一小于一：取半值之双倍得到一。
half<1 : half < 1ℚ
half<1 =
  subst (λ z → half < z)
    (trans (cong₂ _+_ (sym (*-identityˡ half)) (sym (*-identityˡ half)))
           (two-half 1ℚ))
    (pos-lt-double half 0<half)

-- The halved product of a non-negative rational is non-negative.
--
-- 非负有理数与二分之一的乘积非负。
q-half-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) → 0ℚ ≤ q * half
q-half-nonNeg q 0≤q =
  subst (λ z → z ≤ q * half) (*-zeroˡ 0ℚ)
    (*-mono-≤-nonNeg {0ℚ} {q} {0ℚ} {half}
      (≤-refl {0ℚ}) 0≤q (≤-refl {0ℚ}) (<⇒≤ 0<half))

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

-- The dyadic radius at level zero is one half.
--
-- 零层的二进半径是二分之一。
δ0≡half : δ 0 ≡ half
δ0≡half = refl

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

-- Two is non-negative.
--
-- 二非负。
0≤2ℚ : 0ℚ ≤ 2ℚ
0≤2ℚ = subst₂ _≤_ (sym (+-identityˡ 0ℚ)) (sym 2ℚ≡1+1)
        (+-mono-≤ (<⇒≤ 0<1) (<⇒≤ 0<1))

-- The radius plus the width at a level is at most twice the dyadic
-- reciprocal, which is where the smallness estimate enters.
--
-- 某层的半径与宽度之和不超过二进倒数的两倍；小量估计正从这里进入。
sum-bound : (x : CauchySeq) (n : ℕ) → δ n + width (cauchy→realI x) n ≤ 2ℚ * recipPow2 n
sum-bound x n =
  subst (λ z → δ n + width (cauchy→realI x) n ≤ z) (add-self (recipPow2 n))
    (+-mono-≤ (δ≤recipPow2 n) (width-lim-n x n))

-- Adding a term and then subtracting it cancels.
--
-- 先加后减同一项即消去。
add-neg-cancel : (p q : ℚ) → (p + q) + neg q ≡ p
add-neg-cancel p q = begin
  (p + q) + neg q ≡⟨ +-assoc p q (neg q) ⟩
  p + (q + neg q) ≡⟨ cong (λ z → p + z) (+-inverseʳ q) ⟩
  p + 0ℚ          ≡⟨ +-identityʳ p ⟩
  p ∎

-- A strict bound on a sum carries over to its first summand once the
-- second summand is moved across.
--
-- 和的严格上界可以搬移到第一个加项上，第二个加项移过去。
shift-strict : (p q C : ℚ) → p + q < C → p < C - q
shift-strict p q C h =
  subst₂ _<_ (add-neg-cancel p q) refl (+-mono-<-≤ h (≤-refl {neg q}))

-- The upper endpoint of the unit interval at a level is exactly the
-- dyadic radius.
--
-- 某层单位区间的上端点恰为二进半径。
u-0ℝ : (n : ℕ) → u 0ℝ n ≡ δ n
u-0ℝ n = trans (u-dyadic 0ℚ n) (+-identityʳ (δ n))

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
  main = subst (λ z → z < l (altLimit a μ pair) N) (sym (u-0ℝ N))
           (<-≤-trans
             (shift-strict (δ N) (width (cauchy→realI x) N) (centre (cauchy→realI x) N)
               (<-≤-trans sum< c≤centre))
             (centre-width≤l (cauchy→realI x) N))

------------------------------------------------------------------------
-- Sine and cosine are positive on the unit interval
--
-- 正弦与余弦在单位区间上是正的

-- Dividing by one leaves a rational unchanged.
--
-- 除以一不改变有理数。
q÷1≡q : (q : ℚ) → q ÷ embed 1 ≡ q
q÷1≡q q =
  trans (sym (*-identityʳ (q ÷ embed 1)))
    (÷-cancel q (embed 1) {{sucNonZero 0}})

-- The first exponential term is q itself.
--
-- 第一个指数通项就是 q 本身。
term-one≡q : (q : ℚ) → term q 1 ≡ q
term-one≡q q = begin
  term q 1                 ≡⟨ term-suc q 0 ⟩
  term q 0 * (q ÷ embed 1) ≡⟨ *-identityˡ (q ÷ embed 1) ⟩
  q ÷ embed 1              ≡⟨ q÷1≡q q ⟩
  q ∎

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
