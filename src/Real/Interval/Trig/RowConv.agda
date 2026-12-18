------------------------------------------------------------------------
-- The binomial row and the convolution row
--
-- 二项式行与卷积行
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.RowConv where

open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _∸_) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational as ℚR using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_; ∣_∣)
  renaming (_≤_ to _≤ℚ_)
open import Data.Rational.Properties using
  (*-assoc; *-comm; *-identityˡ; *-identityʳ; *-distribˡ-+; *-distribʳ-+
  ; *-cancelˡ-≤-pos; neg-distribˡ-*; +-assoc; +-identityˡ; +-comm
  ; ≤-reflexive; ≤-<-trans; *-zeroʳ; +-identityʳ; ≤-refl; ≤-trans; +-mono-≤
  ; ∣p*q∣≡∣p∣*∣q∣; ∣p+q∣≤∣p∣+∣q∣; 0≤p⇒∣p∣≡p; 0≤∣p∣; ∣-p∣≡∣p∣
  ; *-zeroˡ; +-inverseʳ; +-inverseˡ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂)

open import Base.RationalRing using (flip3; swap-mid)
open import Real using
  (embed; ε; 2ℚ; embed-*; embed-mono-≤; 0≤embed; embed-suc-pos; 2ℚ≡1+1)
open import Real.CauchyToInterval using (M)
open import Real.IntervalEquiv using (centre)
open import Real.Interval.Atan.Core using
  (altSum-cong; idx; altSum; altSum-suc; altSum-bounds; altSum-diff; shift; sign
  ; sign-add; sign-abs)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Exp.Factorial using
  (invProd; prod; prod-invProd; invProd-mul-embed; term-factorial)
open import Real.Interval.Rational using (powQ; powQ-suc)
open import Real.Interval.Trig.ParitySum using (bc; dbl)
open import Real.Interval.Trig.Term using
  (cosAbs; sinAbs; cosIdx; cosIdx-eq; cosAbs-dec; cosAbs-nonNeg; sinAbs-nonNeg)
open import Real.Interval.Trig.Series using (altSeq; cosPair; altLimit)
open import Real.Interval.Trig.Order using
  (cosq; cosqW; cosPairW; cosW-mod; sinAbs-zero≡q)
open import Real.Interval.Trig.Limit using
  (centre-altLimit; altLimit-cong-eq)
open import Real.Interval.Trig.Coeff using (nsumQ; coef)
open import Real.Interval.Trig.GenConv using (gen-coef-term)
open import Real.Interval.Trig.SumShift using
  (row; row-term; nsumQ-mul; nsumQ-cong; nsumQ-dbl; nsumQ-add; nsumQ-prefix-≤
  ; dbl-add; dbl-∸; dbl-∸-suc; dbl-suc-∸; powQ-add-binom)

------------------------------------------------------------------------
-- The binomial row of the sum
--
-- 和式的二项式行

-- The cosine term of a sum is the binomial row of the summands, scaled by
-- the inverse factorial.
--
-- 和的余弦通项是两个被加数的二项式行，再乘以倒数阶乘。
cosAbs-row : (q r : ℚ) (n : ℕ)
           → cosAbs (q + r) n ≡ row q r (cosIdx n) * invProd (cosIdx n)
cosAbs-row q r n =
  trans (term-factorial (q + r) (cosIdx n))
        (cong (λ z → z * invProd (cosIdx n)) (powQ-add-binom q r (cosIdx n)))

-- The scaled row pulls the scale inside every summand.
--
-- 带尺度的行把尺度拉进每个被加项。
cosAbs-row-sum : (q r : ℚ) (n : ℕ)
               → cosAbs (q + r) n
                 ≡ nsumQ (λ k → row-term q r (cosIdx n) k * invProd (cosIdx n))
                         (suc (cosIdx n))
cosAbs-row-sum q r n =
  trans (cosAbs-row q r n)
        (sym (nsumQ-mul (row-term q r (cosIdx n)) (invProd (cosIdx n)) (suc (cosIdx n))))

------------------------------------------------------------------------
-- The summands of the row in coefficient form
--
-- 行被加项的系数形式

-- Adding back a truncated subtraction restores the argument.
--
-- 补回截断减法即还原原参数。
∸-add : (k m : ℕ) → k ≤ m → k +ℕ (m ∸ k) ≡ m
∸-add k m b = trans (NP.+-comm k (m ∸ k)) (NP.m∸n+n≡m b)

-- The binomial coefficient turns into the convolution coefficient times the
-- factorial at the doubled index.
--
-- 二项系数化为卷积系数乘以双倍指标处的阶乘。
embed-row-a : (m k : ℕ) (b : k ≤ m)
            → embed (bc m k) ≡ coef k (m ∸ k) * prod (k +ℕ (m ∸ k))
embed-row-a m k b =
  trans (sym (cong (λ j → embed (bc j k)) (∸-add k m b)))
        (sym (gen-coef-term k (m ∸ k)))

-- The factorial index drops back to the original order.
--
-- 阶乘指标回到原阶数。
embed-row-coef : (m k : ℕ) (b : k ≤ m)
               → embed (bc m k) ≡ coef k (m ∸ k) * prod m
embed-row-coef m k b =
  trans (embed-row-a m k b) (cong (λ j → coef k (m ∸ k) * prod j) (∸-add k m b))

-- Every summand of the row is a convolution coefficient with the two powers
-- kept in place.
--
-- 行的每个被加项都是卷积系数，两份幂保持原位。
row-term-coef : (q r : ℚ) (m k : ℕ) (b : k ≤ m)
              → row-term q r m k ≡ coef k (m ∸ k) * prod m * powQ q k * powQ r (m ∸ k)
row-term-coef q r m k b =
  cong (λ z → z * powQ q k * powQ r (m ∸ k)) (embed-row-coef m k b)

------------------------------------------------------------------------
-- The row summands with the factorial outside
--
-- 阶乘提到外面的行被加项

-- Pulling the second factor to the front of a four-factor product.
--
-- 把四因子乘积的第二个因子提到最前。
mul-p-comm-a : (c p q r : ℚ) → (c * p) * (q * r) ≡ p * (c * (q * r))
mul-p-comm-a c p q r =
  trans (cong (λ z → z * (q * r)) (*-comm c p)) (*-assoc p c (q * r))

-- The same with the tail regrouped.
--
-- 同一结论，尾部重新结合。
mul-p-comm : (c p q r : ℚ) → (c * p) * (q * r) ≡ p * ((c * q) * r)
mul-p-comm c p q r =
  trans (mul-p-comm-a c p q r) (cong (p *_) (sym (*-assoc c q r)))

-- The row summand splits into the factorial and the two powers.
--
-- 行被加项拆成阶乘与两份幂。
row-term-prod-a : (q r : ℚ) (m k : ℕ) (b : k ≤ m)
                → row-term q r m k ≡ (coef k (m ∸ k) * prod m) * (powQ q k * powQ r (m ∸ k))
row-term-prod-a q r m k b =
  trans (cong (λ z → (z * powQ q k) * powQ r (m ∸ k)) (embed-row-coef m k b))
        (*-assoc (coef k (m ∸ k) * prod m) (powQ q k) (powQ r (m ∸ k)))

-- The factorial stands outside the summand.
--
-- 阶乘立在每个被加项的外侧。
row-term-prod : (q r : ℚ) (m k : ℕ) (b : k ≤ m)
              → row-term q r m k ≡ prod m * (coef k (m ∸ k) * powQ q k * powQ r (m ∸ k))
row-term-prod q r m k b = trans (row-term-prod-a q r m k b) (mul-p-comm (coef k (m ∸ k)) (prod m) (powQ q k) (powQ r (m ∸ k)))

------------------------------------------------------------------------
-- The row as a bare convolution sum
--
-- 行化为纯卷积和

-- The scaled summand keeps the factorial on the right.
--
-- 带阶乘的和项把阶乘留在右侧。
row-term-prod' : (q r : ℚ) (m k : ℕ) (b : k ≤ m)
               → row-term q r m k ≡ coef k (m ∸ k) * powQ q k * powQ r (m ∸ k) * prod m
row-term-prod' q r m k b =
  trans (row-term-prod q r m k b) (*-comm (prod m) (coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)))

-- The row is a sum of coefficients times powers, scaled by the factorial.
--
-- 行是系数乘幂的求和，再乘以阶乘。
row-coef-sum : (q r : ℚ) (m : ℕ)
             → row q r m
               ≡ nsumQ (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k) * prod m) (suc m)
row-coef-sum q r m =
  nsumQ-cong (row-term q r m)
             (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k) * prod m)
             (suc m)
             (λ k k< → row-term-prod' q r m k (NP.≤-pred k<))

-- The factorial factor turns into the convolution sum times the factorial.
--
-- 阶乘因子化为卷积和乘阶乘。
row-mul-inv-p : (q r : ℚ) (m : ℕ)
              → row q r m * invProd m
                ≡ (nsumQ (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)) (suc m) * prod m) * invProd m
row-mul-inv-p q r m =
  trans (cong (λ z → z * invProd m) (row-coef-sum q r m))
        (cong (λ z → z * invProd m)
              (nsumQ-mul (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)) (prod m) (suc m)))

-- The factorial and its reciprocal meet at the front.
--
-- 阶乘与其倒数在最前面相遇。
row-mul-inv-q : (q r : ℚ) (m : ℕ)
              → (nsumQ (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)) (suc m) * prod m) * invProd m
                ≡ (prod m * invProd m) * nsumQ (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)) (suc m)
row-mul-inv-q q r m =
  trans (cong (λ z → z * invProd m)
              (*-comm (nsumQ (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)) (suc m)) (prod m)))
        (flip3 (prod m) (nsumQ (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)) (suc m)) (invProd m))

-- The pair collapses to one, leaving the bare convolution sum.
--
-- 这一对化为一，只留下纯卷积和。
row-mul-inv-r : (q r : ℚ) (m : ℕ)
              → (prod m * invProd m) * nsumQ (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)) (suc m)
                ≡ nsumQ (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)) (suc m)
row-mul-inv-r q r m =
  trans (cong (λ z → z * nsumQ (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)) (suc m))
              (prod-invProd m))
        (*-identityˡ (nsumQ (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)) (suc m)))

-- The first two regroupings in one step.
--
-- 前两步合并为一步。
row-mul-inv-a : (q r : ℚ) (m : ℕ)
              → row q r m * invProd m
                ≡ (prod m * invProd m) * nsumQ (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)) (suc m)
row-mul-inv-a q r m = trans (row-mul-inv-p q r m) (row-mul-inv-q q r m)

-- The scaled row equals the bare convolution sum.
--
-- 带尺度的行等于纯卷积和。
row-mul-inv : (q r : ℚ) (m : ℕ)
            → row q r m * invProd m
              ≡ nsumQ (λ k → coef k (m ∸ k) * powQ q k * powQ r (m ∸ k)) (suc m)
row-mul-inv q r m = trans (row-mul-inv-a q r m) (row-mul-inv-r q r m)

------------------------------------------------------------------------
-- The cosine term at the doubled bound
--
-- 双倍界处的余弦通项

-- The cosine index is the doubled index.
--
-- 余弦下标即双倍下标。
cosIdx-dbl : (n : ℕ) → cosIdx n ≡ dbl n
cosIdx-dbl n = trans (cosIdx-eq n) (dbl-add n)

-- The cosine term of a sum reads through the doubled index.
--
-- 和的余弦通项经双倍下标读出。
cosAbs-row-dbl : (q r : ℚ) (n : ℕ)
               → cosAbs (q + r) n ≡ row q r (dbl n) * invProd (dbl n)
cosAbs-row-dbl q r n =
  trans (cosAbs-row q r n) (cong (λ z → row q r z * invProd z) (cosIdx-dbl n))

-- The scaled row is the bare convolution sum at the doubled bound.
--
-- 带尺度的行即双倍界处的纯卷积和。
cosAbs-split-a : (q r : ℚ) (n : ℕ)
               → cosAbs (q + r) n
                 ≡ nsumQ (λ k → coef k (dbl n ∸ k) * powQ q k * powQ r (dbl n ∸ k)) (suc (dbl n))
cosAbs-split-a q r n = trans (cosAbs-row-dbl q r n) (row-mul-inv q r (dbl n))

-- The cosine term splits into even and odd convolution halves.
--
-- 余弦通项劈成偶半与奇半各自的卷积和。
cosAbs-split : (q r : ℚ) (n : ℕ)
             → cosAbs (q + r) n
               ≡ nsumQ (λ i → coef (dbl i) (dbl n ∸ dbl i) * powQ q (dbl i) * powQ r (dbl n ∸ dbl i)) (suc n)
                 + nsumQ (λ i → coef (suc (dbl i)) (dbl n ∸ suc (dbl i)) * powQ q (suc (dbl i)) * powQ r (dbl n ∸ suc (dbl i))) n
cosAbs-split q r n =
  trans (cosAbs-split-a q r n)
        (nsumQ-dbl (λ k → coef k (dbl n ∸ k) * powQ q k * powQ r (dbl n ∸ k)) n)

------------------------------------------------------------------------
-- The doubled indices of the two halves
--
-- 两半的双倍指标

-- The even half reads through the doubled difference.
--
-- 偶半经双倍差读出。
cosAbs-split-even : (q r : ℚ) (n : ℕ)
                  → cosAbs (q + r) n
                    ≡ nsumQ (λ i → coef (dbl i) (dbl (n ∸ i)) * powQ q (dbl i) * powQ r (dbl (n ∸ i))) (suc n)
                      + nsumQ (λ i → coef (suc (dbl i)) (dbl n ∸ suc (dbl i)) * powQ q (suc (dbl i)) * powQ r (dbl n ∸ suc (dbl i))) n
cosAbs-split-even q r n =
  trans (cosAbs-split q r n)
        (cong (λ s → s + nsumQ (λ i → coef (suc (dbl i)) (dbl n ∸ suc (dbl i)) * powQ q (suc (dbl i)) * powQ r (dbl n ∸ suc (dbl i))) n)
              (nsumQ-cong (λ k → coef (dbl k) (dbl n ∸ dbl k) * powQ q (dbl k) * powQ r (dbl n ∸ dbl k))
                          (λ k → coef (dbl k) (dbl (n ∸ k)) * powQ q (dbl k) * powQ r (dbl (n ∸ k)))
                          (suc n)
                          (λ k _ → cong (λ z → coef (dbl k) z * powQ q (dbl k) * powQ r z) (dbl-∸ k n))))

-- The odd half reads one below the doubled difference.
--
-- 奇半经双倍差少一读出。
cosAbs-split-dbl : (q r : ℚ) (n : ℕ)
                 → cosAbs (q + r) n
                   ≡ nsumQ (λ i → coef (dbl i) (dbl (n ∸ i)) * powQ q (dbl i) * powQ r (dbl (n ∸ i))) (suc n)
                     + nsumQ (λ i → coef (suc (dbl i)) (dbl (n ∸ i) ∸ suc zero) * powQ q (suc (dbl i)) * powQ r (dbl (n ∸ i) ∸ suc zero)) n
cosAbs-split-dbl q r n =
  trans (cosAbs-split-even q r n)
        (cong (λ s → nsumQ (λ i → coef (dbl i) (dbl (n ∸ i)) * powQ q (dbl i) * powQ r (dbl (n ∸ i))) (suc n) + s)
              (nsumQ-cong (λ k → coef (suc (dbl k)) (dbl n ∸ suc (dbl k)) * powQ q (suc (dbl k)) * powQ r (dbl n ∸ suc (dbl k)))
                          (λ k → coef (suc (dbl k)) (dbl (n ∸ k) ∸ suc zero) * powQ q (suc (dbl k)) * powQ r (dbl (n ∸ k) ∸ suc zero))
                          n
                          (λ k _ → cong (λ z → coef (suc (dbl k)) z * powQ q (suc (dbl k)) * powQ r z) (dbl-∸-suc k n))))

------------------------------------------------------------------------
-- The cosine coefficients of the two factors
--
-- 两因子的余弦系数

-- The cosine coefficient reads through the doubled index.
--
-- 余弦系数经双倍下标读出。
cosAbs-dbl : (q : ℚ) (n : ℕ) → cosAbs q n ≡ powQ q (dbl n) * invProd (dbl n)
cosAbs-dbl q n =
  trans (term-factorial q (cosIdx n)) (cong (λ z → powQ q z * invProd z) (cosIdx-dbl n))

-- The even summand is the product of two cosine coefficients.
--
-- 偶被加项是两个余弦系数之积。
coef-prod-a : (a b c d : ℚ) → ((a * b) * c) * d ≡ (a * c) * (b * d)
coef-prod-a a b c d = trans (*-assoc (a * b) c d) (swap-mid a b c d)

-- The two factors swap to the coefficient order.
--
-- 两因子换到系数序。
coef-prod-b : (a b c d : ℚ) → (a * c) * (b * d) ≡ (c * a) * (d * b)
coef-prod-b a b c d =
  trans (cong (λ z → z * (b * d)) (*-comm a c))
        (cong (λ z → (c * a) * z) (*-comm b d))

-- The summand first reaches the two powers paired with the two reciprocals.
--
-- 被加项先化成两个幂与两个倒数的配对积。
coef-prod-ab : (q r : ℚ) (i k : ℕ)
             → coef (dbl i) (dbl k) * powQ q (dbl i) * powQ r (dbl k)
               ≡ (powQ q (dbl i) * invProd (dbl i)) * (powQ r (dbl k) * invProd (dbl k))
coef-prod-ab q r i k =
  trans (coef-prod-a (invProd (dbl i)) (invProd (dbl k)) (powQ q (dbl i)) (powQ r (dbl k)))
        (coef-prod-b (invProd (dbl i)) (invProd (dbl k)) (powQ q (dbl i)) (powQ r (dbl k)))

-- The convolution summand is the product of two cosine coefficients.
--
-- 卷积被加项是两个余弦系数之积。
coef-prod : (q r : ℚ) (i k : ℕ)
          → coef (dbl i) (dbl k) * powQ q (dbl i) * powQ r (dbl k)
            ≡ cosAbs q i * cosAbs r k
coef-prod q r i k =
  trans (coef-prod-ab q r i k)
        (cong₂ _*_ (sym (cosAbs-dbl q i)) (sym (cosAbs-dbl r k)))

-- The even half is the cosine convolution of the two factors.
--
-- 偶半是两因子的余弦卷积。
cosAbs-even : (q r : ℚ) (n : ℕ)
            → cosAbs (q + r) n
              ≡ nsumQ (λ i → cosAbs q i * cosAbs r (n ∸ i)) (suc n)
                + nsumQ (λ i → coef (suc (dbl i)) (dbl (n ∸ i) ∸ suc zero) * powQ q (suc (dbl i)) * powQ r (dbl (n ∸ i) ∸ suc zero)) n
cosAbs-even q r n =
  trans (cosAbs-split-dbl q r n)
        (cong (λ s → s + nsumQ (λ i → coef (suc (dbl i)) (dbl (n ∸ i) ∸ suc zero) * powQ q (suc (dbl i)) * powQ r (dbl (n ∸ i) ∸ suc zero)) n)
              (nsumQ-cong (λ k → coef (dbl k) (dbl (n ∸ k)) * powQ q (dbl k) * powQ r (dbl (n ∸ k)))
                          (λ k → cosAbs q k * cosAbs r (n ∸ k))
                          (suc n)
                          (λ k _ → coef-prod q r k (n ∸ k))))

------------------------------------------------------------------------
-- The sine coefficients of the two factors
--
-- 两因子的正弦系数

-- The sine index is the successor of the doubled index.
--
-- 正弦下标是双倍下标的后继。
sinIdx-dbl : (k : ℕ) → idx k ≡ suc (dbl k)
sinIdx-dbl k = cong suc (dbl-add k)

-- The sine coefficient reads through the odd index.
--
-- 正弦系数经奇下标读出。
sinAbs-dbl : (q : ℚ) (k : ℕ)
           → sinAbs q k ≡ powQ q (suc (dbl k)) * invProd (suc (dbl k))
sinAbs-dbl q k =
  trans (term-factorial q (idx k))
        (cong (λ z → powQ q z * invProd z) (sinIdx-dbl k))

-- The odd summand is the product of two sine coefficients.
--
-- 奇被加项是两个正弦系数之积。
odd-term-a : (q r : ℚ) (i n : ℕ) (b : i < n)
           → coef (suc (dbl i)) (dbl (n ∸ i) ∸ suc zero) * powQ q (suc (dbl i))
             * powQ r (dbl (n ∸ i) ∸ suc zero)
             ≡ coef (suc (dbl i)) (suc (dbl (n ∸ suc i))) * powQ q (suc (dbl i))
               * powQ r (suc (dbl (n ∸ suc i)))
odd-term-a q r i n b =
  cong (λ z → coef (suc (dbl i)) z * powQ q (suc (dbl i)) * powQ r z)
       (dbl-suc-∸ i n b)

-- The odd summand reaches the two sine factors in reciprocal-first order.
--
-- 奇被加项先化到倒数在前的两个正弦因子。
odd-term-b : (q r : ℚ) (i n : ℕ) (b : i < n)
           → coef (suc (dbl i)) (dbl (n ∸ i) ∸ suc zero) * powQ q (suc (dbl i))
             * powQ r (dbl (n ∸ i) ∸ suc zero)
             ≡ (invProd (suc (dbl i)) * powQ q (suc (dbl i)))
               * (invProd (suc (dbl (n ∸ suc i))) * powQ r (suc (dbl (n ∸ suc i))))
odd-term-b q r i n b =
  trans (odd-term-a q r i n b)
        (coef-prod-a (invProd (suc (dbl i))) (invProd (suc (dbl (n ∸ suc i))))
                     (powQ q (suc (dbl i))) (powQ r (suc (dbl (n ∸ suc i)))))

-- The two sine factors swap to the coefficient order.
--
-- 两个正弦因子换到系数序。
odd-term-c : (q r : ℚ) (i n : ℕ) (b : i < n)
           → coef (suc (dbl i)) (dbl (n ∸ i) ∸ suc zero) * powQ q (suc (dbl i))
             * powQ r (dbl (n ∸ i) ∸ suc zero)
             ≡ (powQ q (suc (dbl i)) * invProd (suc (dbl i)))
               * (powQ r (suc (dbl (n ∸ suc i))) * invProd (suc (dbl (n ∸ suc i))))
odd-term-c q r i n b =
  trans (odd-term-b q r i n b)
        (coef-prod-b (invProd (suc (dbl i))) (invProd (suc (dbl (n ∸ suc i))))
                     (powQ q (suc (dbl i))) (powQ r (suc (dbl (n ∸ suc i)))))

-- The odd summand is the product of two sine coefficients.
--
-- 奇被加项是两个正弦系数之积。
odd-term : (q r : ℚ) (i n : ℕ) (b : i < n)
         → coef (suc (dbl i)) (dbl (n ∸ i) ∸ suc zero) * powQ q (suc (dbl i))
           * powQ r (dbl (n ∸ i) ∸ suc zero)
           ≡ sinAbs q i * sinAbs r (n ∸ suc i)
odd-term q r i n b =
  trans (odd-term-c q r i n b)
        (cong₂ _*_ (sym (sinAbs-dbl q i)) (sym (sinAbs-dbl r (n ∸ suc i))))

-- The cosine of a sum splits into its cosine and sine convolutions.
--
-- 和的余弦劈成余弦卷积与正弦卷积。
cosAbs-add : (q r : ℚ) (n : ℕ)
           → cosAbs (q + r) n
             ≡ nsumQ (λ i → cosAbs q i * cosAbs r (n ∸ i)) (suc n)
               + nsumQ (λ i → sinAbs q i * sinAbs r (n ∸ suc i)) n
cosAbs-add q r n =
  trans (cosAbs-even q r n)
        (cong (λ s → nsumQ (λ i → cosAbs q i * cosAbs r (n ∸ i)) (suc n) + s)
              (nsumQ-cong (λ k → coef (suc (dbl k)) (dbl (n ∸ k) ∸ suc zero) * powQ q (suc (dbl k)) * powQ r (dbl (n ∸ k) ∸ suc zero))
                          (λ k → sinAbs q k * sinAbs r (n ∸ suc k))
                          n
                          (λ k lt → odd-term q r k n lt)))

------------------------------------------------------------------------
-- The convolution sequence of the two factors
--
-- 两因子的卷积序列

-- The convolution term at one level is the cosine and sine convolution.
--
-- 一层的卷积项即余弦卷积与正弦卷积。
convT : ℚ → ℚ → ℕ → ℚ
convT q r j = nsumQ (λ i → cosAbs q i * cosAbs r (j ∸ i)) (suc j)
            + nsumQ (λ i → sinAbs q i * sinAbs r (j ∸ suc i)) j

-- The cosine of a sum reads its centre through the convolution sequence.
--
-- 和的余弦把中心经卷积序列读出。
cosAdd-centre : (q r : ℚ) (0≤qr : 0ℚ ≤ℚ q + r) (qr≤1 : q + r ≤ℚ 1ℚ) (n : ℕ)
              → centre (cosq (q + r) 0≤qr qr≤1) n
                ≡ altSum (convT q r)
                    (M (altSeq (cosAbs (q + r)) (λ k → suc (suc k)) (cosPair (q + r) 0≤qr qr≤1)) n)
cosAdd-centre q r 0≤qr qr≤1 n =
  trans (centre-altLimit (cosAbs (q + r)) (λ k → suc (suc k)) (cosPair (q + r) 0≤qr qr≤1) n)
        (altSum-cong (cosAbs (q + r)) (convT q r) (cosAbs-add q r)
                     (M (altSeq (cosAbs (q + r)) (λ k → suc (suc k)) (cosPair (q + r) 0≤qr qr≤1)) n))

------------------------------------------------------------------------
-- The convolution sequence is the cosine sequence of the sum
--
-- 卷积序列即和的余弦序列

-- The convolution term at every level is the cosine term of the sum.
--
-- 每一层的卷积项都是和的余弦通项。
convId : (q r : ℚ) (j : ℕ) → cosAbs (q + r) j ≡ convT q r j
convId q r j = cosAbs-add q r j

-- The convolution partial sums are Cauchy with the same modulus.
--
-- 卷积部分和与余弦部分和同一模数、同样柯西。
convPair : (q r : ℚ) (0≤qr : 0ℚ ≤ℚ q + r) (qr≤1 : q + r ≤ℚ 1ℚ) (k n m : ℕ)
         → suc (suc k) ≤ n → suc (suc k) ≤ m
         → ∣ altSum (convT q r) n - altSum (convT q r) m ∣ ℚR.< ε k
convPair q r 0≤qr qr≤1 k n m n≥ m≥ =
  ≤-<-trans
    (≤-reflexive
      (cong₂ (λ x y → ∣ x - y ∣)
             (altSum-cong (convT q r) (cosAbs (q + r)) (λ j → sym (convId q r j)) n)
             (altSum-cong (convT q r) (cosAbs (q + r)) (λ j → sym (convId q r j)) m)))
    (cosPair (q + r) 0≤qr qr≤1 k n m n≥ m≥)

-- The cosine of a sum reads as the limit of the convolution sequence,
-- the term-level split of `cosAbs-add` carried to `altLimit`; this is
-- not the addition formula, whose statement is `CosAddGap.cos-add`.
--
-- 和的余弦读作卷积序列的极限，即 `cosAbs-add` 的项层劈分搬到
-- `altLimit`；这不是加法公式，加法公式的陈述在 `CosAddGap.cos-add`。
cosq-conv-limit : (q r : ℚ) (0≤qr : 0ℚ ≤ℚ q + r) (qr≤1 : q + r ≤ℚ 1ℚ)
       → cosq (q + r) 0≤qr qr≤1
         ≈ℝ altLimit (convT q r) (λ k → suc (suc k)) (convPair q r 0≤qr qr≤1)
cosq-conv-limit q r 0≤qr qr≤1 =
  altLimit-cong-eq (cosAbs (q + r)) (convT q r)
    (λ k → suc (suc k)) (λ k → suc (suc k))
    (cosPair (q + r) 0≤qr qr≤1) (convPair q r 0≤qr qr≤1)
    (convId q r)

------------------------------------------------------------------------
-- The convolution sequence up to two
--
-- 卷积序列在二以内的情形

-- The convolution partial sums are Cauchy with the wide modulus, which
-- also covers sums above one.
--
-- 卷积部分和按宽域模数柯西，从而覆盖和超过一的情形。
convPairW : (q r : ℚ) (0≤qr : 0ℚ ≤ℚ q + r) (qr≤2 : q + r ≤ℚ 2ℚ) (k n m : ℕ)
          → suc (cosW-mod k) ≤ n → suc (cosW-mod k) ≤ m
          → ∣ altSum (convT q r) n - altSum (convT q r) m ∣ ℚR.< ε k
convPairW q r 0≤qr qr≤2 k n m n≥ m≥ =
  ≤-<-trans
    (≤-reflexive
      (cong₂ (λ x y → ∣ x - y ∣)
             (altSum-cong (convT q r) (cosAbs (q + r)) (λ j → sym (convId q r j)) n)
             (altSum-cong (convT q r) (cosAbs (q + r)) (λ j → sym (convId q r j)) m)))
    (cosPairW (q + r) 0≤qr qr≤2 k n m n≥ m≥)

-- Up to two, the cosine of a sum reads as the limit of the convolution
-- sequence; the same term-level split, only with the wide modulus.
--
-- 和不超过二时，余弦读作卷积序列的极限；同一项层劈分，只换成宽域模数。
cosqW-conv-limit : (q r : ℚ) (0≤qr : 0ℚ ≤ℚ q + r) (qr≤2 : q + r ≤ℚ 2ℚ)
        → cosqW (q + r) 0≤qr qr≤2
          ≈ℝ altLimit (convT q r) (λ k → suc (cosW-mod k)) (convPairW q r 0≤qr qr≤2)
cosqW-conv-limit q r 0≤qr qr≤2 =
  altLimit-cong-eq (cosAbs (q + r)) (convT q r)
    (λ k → suc (cosW-mod k)) (λ k → suc (cosW-mod k))
    (cosPairW (q + r) 0≤qr qr≤2) (convPairW q r 0≤qr qr≤2)
    (convId q r)
