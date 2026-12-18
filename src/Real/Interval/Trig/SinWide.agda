------------------------------------------------------------------------
-- The wide sine: coefficient contraction up to two
--
-- 宽域正弦：二以内的系数收缩
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinWide where

open import Data.Nat using (ℕ; zero; suc; s≤s; z≤n; _∸_)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_; _<_ to _<ℕ_)
import Data.Nat.Base as NB
open import Data.Nat.Properties as NP using (+-suc; ≤-total; m+[n∸m]≡n)
open import Data.Product.Base using (proj₁; proj₂; Σ; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _*_; _+_)
open import Data.Rational.Base using
  (1/_; _÷_; NonZero; Positive; positive; ∣_∣; _-_) renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; *-comm; *-identityʳ; *-identityˡ; <⇒≤; *-assoc
  ; +-inverseʳ; ≤-<-trans)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; cong; cong₂; trans; module ≡-Reasoning)
open ≡-Reasoning

open import Real using
  (embed; 0<embed; embed-mono-≤; 2ℚ; ε; CauchySeq; _s≈_; 0<ε)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using (altSum-cong; idx; altSum; altSum-tail)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Exp.Core using
  (term; term-suc; term-nonNeg; div-suc-nonNeg; sucNonZero)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; recipPow2-bound; abs-swap; powQ-nonNeg)
open import Real.Interval.Rational using (powQ; powQ-suc; suc∸1)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎; _≤⟨_⟩≤⟨_⟩<[_])
open import Real.Interval.RetractCauchy using (cauchy→realI-cong)
open import Real.Interval.Trig.Order using
  (cosW-mod; cosPred; cosPos; sub-cancel-common; altSum-shift-one; sinq)
open import Real.Interval.Trig.Series using (altLimit)
open import Real.Interval.Trig.Step using (cosStep-third≤1)
open import Real.Interval.Trig.Wide using (unit≤2)
open import Real.Interval.Trig.Term using
  (sinAbs; sinAbs-nonNeg; cosStep-term; cosStep-third; cosStep-third-nonNeg
  ; cosGeo-shift; term-one≡q; quot-le-suc; powQ-le-recipPow2)

------------------------------------------------------------------------
-- The odd index in its own recursion
--
-- 奇下标按其自身的递归定义

-- The sine coefficients sit at the odd indices one, three, five and so
-- on.  Reading them at a recursively defined index keeps each successor
-- step visible definitionally, exactly as the cosine coefficients do at
-- the even indices.
--
-- 正弦系数落在奇下标一、三、五等处。按递归定义的下标读取，使后继步在
-- 定义意义上可见，与余弦系数在偶下标上的做法一致。
sinIdx : ℕ → ℕ
sinIdx zero = 1
sinIdx (suc n) = suc (suc (sinIdx n))

-- The recursive odd index is the closed odd index of the sine terms.
--
-- 递归奇下标即正弦通项的闭式奇下标。
sinIdx-eq : (n : ℕ) → sinIdx n ≡ idx n
sinIdx-eq zero = refl
sinIdx-eq (suc n) =
  trans (cong (λ z → suc (suc z)) (sinIdx-eq n))
        (cong (λ z → suc (suc z)) (sym (NP.+-suc n n)))

-- The sine coefficients at the recursive odd index.
--
-- 正弦系数取在递归奇下标上。
sinOdd : ℚ → ℕ → ℚ
sinOdd q n = term q (sinIdx n)

-- The renamed coefficients are the sine coefficients, pointwise.
--
-- 改名后的系数逐点等于正弦系数。
sinOdd≡sinAbs : (q : ℚ) (n : ℕ) → sinOdd q n ≡ sinAbs q n
sinOdd≡sinAbs q n = cong (term q) (sinIdx-eq n)

-- The renamed coefficients are non-negative for a non-negative base.
--
-- 对非负底数，改名后的系数非负。
sinOdd-nonNeg : (q : ℚ) (0≤q : 0ℚ ≤ q) (n : ℕ) → 0ℚ ≤ sinOdd q n
sinOdd-nonNeg q 0≤q n = term-nonNeg q 0≤q (sinIdx n)

------------------------------------------------------------------------
-- One pair of sine steps contracts by a third
--
-- 正弦的一对步按三分之一收缩

-- Two sine steps shrink by a third beyond the first index: the cosine
-- contraction is stated for an arbitrary starting index, so reading it at
-- the odd index gives the sine step without repeating the arithmetic.
--
-- 自首下标之后，正弦两步按三分之一缩小：余弦收缩对任意起始下标成立，
-- 因此在奇下标处读取即得正弦步，无需重做算术。
sinOdd-step : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j : ℕ)
  → sinOdd q (suc (suc j)) ≤ sinOdd q (suc j) * cosStep-third
sinOdd-step q 0≤q q≤2 j = cosStep-term q 0≤q q≤2 (sinIdx j)

-- Folding the pair bound with the exponent shift keeps the two-factor
-- shape of the geometric bound.
--
-- 把成对界与指数平移折叠，保持几何界的两因子形状。
sinGeo-fold : (q : ℚ) (j : ℕ)
  → (sinOdd q 1 * powQ cosStep-third j) * cosStep-third
    ≡ sinOdd q 1 * powQ cosStep-third (suc j)
sinGeo-fold q j =
  trans (*-assoc (sinOdd q 1) (powQ cosStep-third j) cosStep-third)
        (cong (λ z → sinOdd q 1 * z) (cosGeo-shift j))

-- Iterating the contraction bounds the sine coefficients geometrically
-- from the first index on.
--
-- 迭代收缩自首下标起给出正弦系数的几何界。
sinOdd-geo : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j : ℕ)
  → sinOdd q (suc j) ≤ sinOdd q 1 * powQ cosStep-third j
sinOdd-geo q 0≤q q≤2 zero =
  ≤-reflexive (sym (*-identityʳ (sinOdd q 1)))
sinOdd-geo q 0≤q q≤2 (suc j) =
  begin≤ (sinOdd q (suc (suc j)))
    ≤⟨ sinOdd-step q 0≤q q≤2 j ⟩
         sinOdd q (suc j) * cosStep-third
    ≤⟨ *-mono-≤-nonNeg {a = sinOdd q (suc j)}
         {a' = sinOdd q 1 * powQ cosStep-third j}
         {b = cosStep-third} {b' = cosStep-third}
         (sinOdd-nonNeg q 0≤q (suc j))
         (sinOdd-geo q 0≤q q≤2 j)
         cosStep-third-nonNeg (≤-refl) ⟩
         (sinOdd q 1 * powQ cosStep-third j) * cosStep-third
    ≈⟨ sinGeo-fold q j ⟩
         sinOdd q 1 * powQ cosStep-third (suc j)
    ≤∎

------------------------------------------------------------------------
-- The first sine coefficient stays below two
--
-- 首个正弦系数不超过二

-- The third sine coefficient is six times three; both of its increments
-- are at most one below two, so the coefficient stays below the base.
--
-- 第三个正弦系数是六分之三，它的两个增量在二以下都不超过一，故该系数
-- 不超过底数本身。
sinOdd-one≤two : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) → sinOdd q 1 ≤ 2ℚ
sinOdd-one≤two q 0≤q q≤2 =
  begin≤ (sinOdd q 1)
    ≈⟨ sym (term-suc q 2) ⟩
  term q 2 * (q ÷ embed 3)
    ≤⟨ *-mono-≤-nonNeg (term-nonNeg q 0≤q 2) (≤-refl)
         (div-suc-nonNeg q 0≤q 2)
         (quot-le-suc q 0≤q 2
           (≤-trans q≤2
             (embed-mono-≤ {m = 2} {n = 3} (s≤s (s≤s (z≤n {suc zero}))))) ) ⟩
  term q 2 * 1ℚ
    ≈⟨ *-identityʳ (term q 2) ⟩
  term q 2
    ≈⟨ sym (term-suc q 1) ⟩
  term q 1 * (q ÷ embed 2)
    ≤⟨ *-mono-≤-nonNeg (term-nonNeg q 0≤q 1) (≤-refl)
         (div-suc-nonNeg q 0≤q 1)
         (quot-le-suc q 0≤q 1 q≤2) ⟩
  term q 1 * 1ℚ
    ≈⟨ *-identityʳ (term q 1) ⟩
  term q 1
    ≈⟨ term-one≡q q ⟩
  q
    ≤⟨ q≤2 ⟩
  2ℚ
  ≤∎

------------------------------------------------------------------------
-- Wide sine coefficients fall below the precision
--
-- 宽域正弦系数落在精度之下

-- From the first index on, the sine coefficients fall below the k-th
-- precision once the index passes the dyadic modulus that the cosine
-- side already fixed.
--
-- 自首下标起，只要下标超过余弦一侧已定下的二进模数，正弦系数就落在
-- 第 k 层精度之下。
sinOdd-lt-ε : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k n : ℕ)
  → cosW-mod k ≤ℕ n
  → sinOdd q (suc n) < ε k
sinOdd-lt-ε q 0≤q q≤2 k n N≤n =
  begin< (sinOdd q (suc n))
    ≤⟨ sinOdd-geo q 0≤q q≤2 n ⟩≤⟨ *-mono-≤-nonNeg
        (sinOdd-nonNeg q 0≤q 1) (sinOdd-one≤two q 0≤q q≤2)
        (powQ-nonNeg cosStep-third cosStep-third-nonNeg n)
        (powQ-le-recipPow2 n) ⟩<[
    proj₂ (recipPow2-bound 2ℚ (<⇒≤ (0<embed 1)) k) n N≤n ]

------------------------------------------------------------------------
-- The shifted wide sine coefficients
--
-- 平移后的宽域正弦系数

-- The tail of the sine series starts at the first odd term.
--
-- 正弦级数的尾部从首个奇次项开始。
sinTail : ℚ → ℕ → ℚ
sinTail q j = sinOdd q (suc j)

-- Multiplying by the third reciprocal never raises a non-negative value.
--
-- 乘以三分之一不会抬高非负值。
mul-third-le : (x : ℚ) (0≤x : 0ℚ ≤ x) → x * cosStep-third ≤ x
mul-third-le x 0≤x =
  ≤-trans
    (*-mono-≤-nonNeg 0≤x (≤-refl) cosStep-third-nonNeg cosStep-third≤1)
    (≤-reflexive (*-identityʳ x))

-- The shifted coefficients decrease at every step, the pair contraction
-- being absorbed by the third reciprocal.
--
-- 平移系数每一步都递减，成对收缩被三分之一吸收。
sinTail-dec : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j : ℕ)
  → sinTail q (suc j) ≤ sinTail q j
sinTail-dec q 0≤q q≤2 j =
  ≤-trans (sinOdd-step q 0≤q q≤2 j)
    (mul-third-le (sinOdd q (suc j)) (sinOdd-nonNeg q 0≤q (suc j)))

-- The shifted coefficients are non-negative.
--
-- 平移后的系数非负。
sinTail-nonNeg-coeff : (q : ℚ) (0≤q : 0ℚ ≤ q) (j : ℕ) → 0ℚ ≤ sinTail q j
sinTail-nonNeg-coeff q 0≤q j = sinOdd-nonNeg q 0≤q (suc j)

-- Past the modulus the shifted coefficient is below the precision.
--
-- 过了模数，平移系数即落在精度之下。
sinTail-lt-ε : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k j : ℕ)
  → cosW-mod k ≤ℕ j → sinTail q j < ε k
sinTail-lt-ε q 0≤q q≤2 k j N≤j = sinOdd-lt-ε q 0≤q q≤2 k j N≤j

-- With the order decided, the shifted pair estimate follows from the tail
-- bound and the precision bound, the index shift being carried by the
-- addition equation rather than by rewriting inside the sum.
--
-- 次序判定后，平移成对估计由尾部界与精度界给出，下标平移用加法等式承担，
-- 不在部分和内部改写。
sinTailPair-s : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k t u : ℕ)
  → cosW-mod k ≤ℕ t → cosW-mod k ≤ℕ u → t ≤ℕ u ⊎ u ≤ℕ t
  → ∣ altSum (sinTail q) t - altSum (sinTail q) u ∣ < ε k
sinTailPair-s q 0≤q q≤2 k t u N≤t N≤u (inj₁ t≤u) =
  begin< (∣ altSum (sinTail q) t - altSum (sinTail q) u ∣)
    ≤⟨ ≤-reflexive
         (trans
           (cong (λ z → ∣ altSum (sinTail q) t - z ∣)
             (sym (cong (altSum (sinTail q)) (NP.m+[n∸m]≡n {t} {u} t≤u))))
           (abs-swap (altSum (sinTail q) t)
             (altSum (sinTail q) (t +ℕ (u ∸ t)))) ) ⟩≤⟨
    altSum-tail (sinTail q) (sinTail-dec q 0≤q q≤2)
      (sinTail-nonNeg-coeff q 0≤q) t (u ∸ t) ⟩<[
    sinTail-lt-ε q 0≤q q≤2 k t N≤t ]
sinTailPair-s q 0≤q q≤2 k t u N≤t N≤u (inj₂ u≤t) =
  begin< (∣ altSum (sinTail q) t - altSum (sinTail q) u ∣)
    ≤⟨ ≤-reflexive
         (cong (λ z → ∣ z - altSum (sinTail q) u ∣)
           (sym (cong (altSum (sinTail q)) (NP.m+[n∸m]≡n {u} {t} u≤t))) ) ⟩≤⟨
    altSum-tail (sinTail q) (sinTail-dec q 0≤q q≤2)
      (sinTail-nonNeg-coeff q 0≤q) u (t ∸ u) ⟩<[
    sinTail-lt-ε q 0≤q q≤2 k u N≤u ]

-- The pair estimate with the order decided internally.
--
-- 内部判定次序后的成对估计。
sinTailPair : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k t u : ℕ)
  → cosW-mod k ≤ℕ t → cosW-mod k ≤ℕ u
  → ∣ altSum (sinTail q) t - altSum (sinTail q) u ∣ < ε k
sinTailPair q 0≤q q≤2 k t u N≤t N≤u =
  sinTailPair-s q 0≤q q≤2 k t u N≤t N≤u (NP.≤-total t u)

-- The sine series is its leading term minus the shifted tail.
--
-- 正弦级数等于其首项减去平移后的尾部。
sinShift : (q : ℚ) (n : ℕ) (0<n : 0 <ℕ n)
  → altSum (sinOdd q) n ≡ sinOdd q 0 - altSum (sinTail q) (n ∸ 1)
sinShift q n 0<n =
  trans (cong (altSum (sinOdd q)) (sym (suc∸1 0<n)))
        (altSum-shift-one (sinOdd q) (n ∸ 1))

-- The two partial sums differ only in their common leading term.
--
-- 两个部分和仅差于公共的首项。
sinPair-eq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k n m : ℕ)
  (N≤n : suc (cosW-mod k) ≤ℕ n) (N≤m : suc (cosW-mod k) ≤ℕ m)
  → ∣ altSum (sinOdd q) n - altSum (sinOdd q) m ∣
      ≡ ∣ altSum (sinTail q) (m ∸ 1) - altSum (sinTail q) (n ∸ 1) ∣
sinPair-eq q 0≤q q≤2 k n m N≤n N≤m = begin
  ∣ altSum (sinOdd q) n - altSum (sinOdd q) m ∣
    ≡⟨ cong₂ (λ x y → ∣ x - y ∣)
          (sinShift q n (cosPos (cosW-mod k) n N≤n))
          (sinShift q m (cosPos (cosW-mod k) m N≤m)) ⟩
  ∣ (sinOdd q 0 - altSum (sinTail q) (n ∸ 1))
      - (sinOdd q 0 - altSum (sinTail q) (m ∸ 1)) ∣
    ≡⟨ cong ∣_∣
          (sub-cancel-common (sinOdd q 0)
            (altSum (sinTail q) (n ∸ 1)) (altSum (sinTail q) (m ∸ 1))) ⟩
  ∣ altSum (sinTail q) (m ∸ 1) - altSum (sinTail q) (n ∸ 1) ∣
    ∎

-- The wide sine series is Cauchy once its index reaches the modulus.
--
-- 指标达到模数后，宽域正弦级数即为 Cauchy 列。
sinPairW : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k n m : ℕ)
  → suc (cosW-mod k) ≤ℕ n → suc (cosW-mod k) ≤ℕ m
  → ∣ altSum (sinOdd q) n - altSum (sinOdd q) m ∣ < ε k
sinPairW q 0≤q q≤2 k n m N≤n N≤m =
  ≤-<-trans (≤-reflexive (sinPair-eq q 0≤q q≤2 k n m N≤n N≤m))
    (sinTailPair q 0≤q q≤2 k (m ∸ 1) (n ∸ 1)
      (cosPred (cosW-mod k) m N≤m) (cosPred (cosW-mod k) n N≤n))

-- The wide sine, defined as the alternating limit of the coefficients up
-- to two.
--
-- 宽域正弦，取系数在二以内时的交错极限。
sinqW : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) → RealI
sinqW q 0≤q q≤2 =
  altLimit (sinOdd q) (λ k → suc (cosW-mod k)) (sinPairW q 0≤q q≤2)

------------------------------------------------------------------------
-- The wide sine agrees with the sine of the unit interval
--
-- 宽域正弦与单位区间正弦一致

-- The renamed coefficients make the two sums equal, so either side is
-- within any precision of the other.
--
-- 改名后的系数使两个部分和相等，故任一侧都在任意精度内接近另一侧。
sinGap-ˡ : (q : ℚ) (n k : ℕ)
  → (altSum (sinOdd q) n + neg (altSum (sinAbs q) n)) < ε k
sinGap-ˡ q n k =
  ≤-<-trans
    (≤-reflexive
      (trans (cong (λ z → z + neg (altSum (sinAbs q) n))
                   (altSum-cong (sinOdd q) (sinAbs q) (sinOdd≡sinAbs q) n))
             (+-inverseʳ (altSum (sinAbs q) n))))
    (0<ε k)

-- The same agreement read in the opposite direction.
--
-- 同一一致性的反方向读法。
sinGap-ʳ : (q : ℚ) (n k : ℕ)
  → (altSum (sinAbs q) n + neg (altSum (sinOdd q) n)) < ε k
sinGap-ʳ q n k =
  ≤-<-trans
    (≤-reflexive
      (trans (cong (λ z → z + neg (altSum (sinOdd q) n))
                   (sym (altSum-cong (sinOdd q) (sinAbs q) (sinOdd≡sinAbs q) n)))
             (+-inverseʳ (altSum (sinOdd q) n))))
    (0<ε k)

-- The two series share one sequence up to renaming, so they agree as
-- Cauchy sequences whatever moduli their records carry.
--
-- 两个级数在改名意义下共用同一序列，故无论记录里带什么模数，作为 Cauchy
-- 序列都一致。
sinSeq-agree : (q : ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → _s≈_ (altSum (sinOdd q) n) (altSum (sinAbs q) n) k)
sinSeq-agree q k = zero , (λ n _ → sinGap-ˡ q n k , sinGap-ʳ q n k)

-- The wide sine and the unit-interval sine denote the same real.
--
-- 宽域正弦与单位区间正弦表示同一个实数。
sinqW≈sinq : (q : ℚ) (0<q : 0ℚ < q) (q≤1 : q ≤ 1ℚ)
  → sinqW q (<⇒≤ 0<q) (unit≤2 q q≤1) ≈ℝ sinq q 0<q q≤1
sinqW≈sinq q 0<q q≤1 = cauchy→realI-cong (sinSeq-agree q)
