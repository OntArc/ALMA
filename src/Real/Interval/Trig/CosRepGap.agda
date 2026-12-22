------------------------------------------------------------------------
-- The total cosine reads its representative
--
-- 全域余弦读取代表元
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosRepGap where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _≥_) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Properties as ℕP using ()
open import Data.Product using (_,_)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _*_; _<_; _≤_; ∣_∣)
  renaming (-_ to neg)
open import Data.Rational.Base using (_÷_; 1/_; positive)
open import Data.Rational.Properties using
  (+-comm; +-identityˡ; ≤-refl; ≤-reflexive; ≤-trans; ≤-<-trans; <-trans
  ; <-≤-trans; +-mono-≤; +-mono-<-≤; <⇒≤; 0≤p⇒∣p∣≡p; <-irrefl; *-monoʳ-<-pos
  ; *-zeroʳ; positive⁻¹; 1/pos⇒pos; neg-antimono-<; neg-antimono-≤)
open import Relation.Binary.PropositionalEquality using
  (_≡_; _≢_; refl; sym; cong; trans; module ≡-Reasoning)
open ≡-Reasoning
open import Relation.Nullary.Negation using (¬_)

open import Base.RationalRing using (sub-zero)
open import Real using (embed; 0<embed; ε; 0<ε)
open import Real.Interval using (RealI; δ; δ-pos)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Countermodel using
  (prepend; shifted; shifted-centre0; diff-double; double-div2)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Exp.Core using (term; term-zero-suc; sucNonZero)
open import Real.Interval.Kit using (le-plus)
open import Real.Interval.Node using (centre-0ℝ)
open import Real.Interval.Separation using (centre-suc-shift)
open import Real.Interval.Trig.CosTotal using (cosTermG)
open import Real.Interval.Trig.Term using (cosAbs)
open import Real.IntervalEquiv using (centre; width; 0<width; node-suc)

------------------------------------------------------------------------
-- Arithmetic of the tolerances
--
-- 容差的算术

-- A positive addend keeps a sum positive.
--
-- 正加数使和为正。
0<add : (a b : ℚ) → 0ℚ < a → 0ℚ ≤ b → 0ℚ < a + b
0<add a b 0<a 0≤b = <-≤-trans 0<a (le-plus a b 0≤b)

-- A positive number is larger than its negation.
--
-- 正数大于它的相反数。
neg-lt-pos : (K : ℚ) → 0ℚ < K → neg K < K
neg-lt-pos K 0<K = <-trans (neg-antimono-< 0<K) 0<K

-- Moving a positive amount across zero stays strictly increasing.
--
-- 以正量平移越过零点仍严格增。
neg-add-lt-add : (p K : ℚ) → 0ℚ < K → neg K + p < p + K
neg-add-lt-add p K 0<K =
  <-≤-trans (+-mono-<-≤ (neg-lt-pos K 0<K) (≤-refl {p}))
            (≤-reflexive (+-comm K p))

-- Shrinking by a positive amount stays strictly below growing by it.
--
-- 减去正量严格小于加上同一正量。
sub-lt-add-self : (p K : ℚ) → 0ℚ < K → p - K < p + K
sub-lt-add-self p K 0<K =
  ≤-<-trans (≤-reflexive (+-comm p (neg K))) (neg-add-lt-add p K 0<K)

-- Subtracting twice a nonnegative amount is no larger than subtracting it once,
-- once the sign has been moved to the left end.
--
-- 减去非负量的两倍不大于只减一次，先把符号移到左端。
sub-neg-double-le : (p K : ℚ) → 0ℚ ≤ K → neg (K + K) + p ≤ p - K
sub-neg-double-le p K 0≤K =
  ≤-trans (+-mono-≤ (neg-antimono-≤ (le-plus K K 0≤K)) (≤-refl {p}))
          (≤-reflexive (+-comm (neg K) p))

-- Subtracting twice a nonnegative amount is no larger than subtracting it once.
--
-- 减去非负量的两倍不大于只减一次。
sub-le-double : (p K : ℚ) → 0ℚ ≤ K → p - (K + K) ≤ p - K
sub-le-double p K 0≤K =
  ≤-trans (≤-reflexive (+-comm p (neg (K + K)))) (sub-neg-double-le p K 0≤K)

------------------------------------------------------------------------
-- The representative
--
-- 代表元

-- The offset applied to the first layer of the zero real.
--
-- 施加在零实数第 0 层上的偏移。
d : ℚ
d = δ 2

-- The offset is positive.
--
-- 该偏移为正。
0<d : 0ℚ < d
0<d = δ-pos 2

-- The zero real with its first layer offset by one eighth; from the
-- second layer on it keeps the zero real's layers.
--
-- 第 0 层偏移八分之一的零实数，自第 1 层起保留零实数的层。
T : RealI
T = shifted 0ℝ d 0<d

-- The centre of the offset first layer.
--
-- 偏移后第 0 层的中心。
q : ℚ
q = centre 0ℝ 0 + d

-- The width of the offset first layer.
--
-- 偏移后第 0 层的宽度。
W : ℚ
W = width 0ℝ 0 + d

-- The offset first layer keeps a positive width.
--
-- 偏移后的第 0 层宽度为正。
0<W : 0ℚ < W
0<W = 0<add (width 0ℝ 0) d (0<width 0ℝ) (<⇒≤ 0<d)

-- Hence its width is nonnegative.
--
-- 于是其宽度非负。
0≤W : 0ℚ ≤ W
0≤W = <⇒≤ 0<W

-- The tail's width is twice the offset width.
--
-- 尾部的宽度是偏移宽度的两倍。
width-T : RealI.u T - RealI.l T ≡ W + W
width-T = diff-double q W

-- Halving the doubled interval gives back twice the offset width.
--
-- 加倍区间再减半回到两倍偏移宽度。
width-z : ((q + (W + W)) - (q - (W + W))) ÷ embed 2 ≡ W + W
width-z =
  trans (cong (λ v → v ÷ embed 2) (diff-double q (W + W)))
        (double-div2 (W + W))

-- A representative whose first layer is the doubled width around q and
-- whose tail is the offset zero real; from the third layer on it
-- coincides with the zero real.
--
-- 第 0 层取以 q 为中心、两倍宽度的区间，尾部取偏移零实数；自第 2 层
-- 起与零实数重合的代表元。
z : RealI
z = prepend (q - (W + W)) (q + (W + W)) lo-z T (n1 , n2 , n3)
  where
    lo-z : q - (W + W) < q + (W + W)
    lo-z = sub-lt-add-self q (W + W) (0<add W W 0<W 0≤W)

    n1 : q - (W + W) ≤ RealI.l T
    n1 = sub-le-double q W 0≤W

    n2 : RealI.u T ≤ q + (W + W)
    n2 = +-mono-≤ (≤-refl {q}) (le-plus W W 0≤W)

    n3 : RealI.u T - RealI.l T ≤ ((q + (W + W)) - (q - (W + W))) ÷ embed 2
    n3 = ≤-reflexive (trans width-T (sym width-z))

-- Stepping once through the representative's tail.
--
-- 代表元的尾部前进一步。
centre-z-step : (n : ℕ) → centre z (suc n) ≡ centre T n
centre-z-step n = cong (λ r → centre r 0) (node-suc z n)

-- The first layer's centre of the representative is one eighth.
--
-- 代表元第 1 层的中心是八分之一。
centre-z1 : centre z 1 ≡ δ 2
centre-z1 = begin
    centre z 1
  ≡⟨ centre-z-step 0 ⟩
    centre T 0
  ≡⟨ shifted-centre0 0ℝ d 0<d ⟩
    centre 0ℝ 0 + d
  ≡⟨ cong (λ c → c + d) (centre-0ℝ 0) ⟩
    0ℚ + d
  ≡⟨ +-identityˡ d ⟩
    d
  ∎

-- From the second layer on the representative has the zero real's centres.
--
-- 自第 2 层起代表元的中心与零实数相同。
centre-z-tail : (m : ℕ) → centre z (suc (suc m)) ≡ 0ℚ
centre-z-tail m = begin
    centre z (suc (suc m))
  ≡⟨ centre-z-step (suc m) ⟩
    centre T (suc m)
  ≡⟨ centre-suc-shift 0ℝ d 0<d m ⟩
    centre 0ℝ (suc m)
  ≡⟨ centre-0ℝ (suc m) ⟩
    0ℚ
  ∎

-- From the second layer on the representative agrees with the zero real.
--
-- 自第 2 层起代表元的中心与零实数逐层相减得零。
diff-zero :
  (m : ℕ) → centre z (suc (suc m)) - centre 0ℝ (suc (suc m)) ≡ 0ℚ
diff-zero m = begin
    centre z (suc (suc m)) - centre 0ℝ (suc (suc m))
  ≡⟨ cong (λ c → c - centre 0ℝ (suc (suc m))) (centre-z-tail m) ⟩
    0ℚ - centre 0ℝ (suc (suc m))
  ≡⟨ cong (λ c → 0ℚ - c) (centre-0ℝ (suc (suc m))) ⟩
    0ℚ - 0ℚ
  ≡⟨ sub-zero 0ℚ ⟩
    0ℚ
  ∎

-- The corresponding absolute differences vanish.
--
-- 相应的绝对差为零。
abs-diff-zero : (m : ℕ) → ∣ centre z (suc (suc m)) - centre 0ℝ (suc (suc m)) ∣ ≡ 0ℚ
abs-diff-zero m = begin
    ∣ centre z (suc (suc m)) - centre 0ℝ (suc (suc m)) ∣
  ≡⟨ cong ∣_∣ (diff-zero m) ⟩
    ∣ 0ℚ ∣
  ≡⟨ 0≤p⇒∣p∣≡p {0ℚ} (≤-refl {0ℚ}) ⟩
    0ℚ
  ∎

-- Two does not lie below one.
--
-- 二不小于一。
not-two≤one : ¬ (2 ≤ℕ 1)
not-two≤one h = ℕP.1+n≢0 (ℕP.m≤n⇒m∸n≡0 h)

-- Two does not lie below zero.
--
-- 二不小于零。
not-two≤zero : ¬ (2 ≤ℕ 0)
not-two≤zero ()

-- The representative is equivalent to the zero real.
--
-- 代表元与零实数等价。
z≈0 : z ≈ℝ 0ℝ
z≈0 k = 2 , go
  where
    go : (n : ℕ) → n ≥ 2 → ∣ centre z n - centre 0ℝ n ∣ < ε k
    go zero h = ⊥-elim (not-two≤zero h)
    go (suc zero) h = ⊥-elim (not-two≤one h)
    go (suc (suc m)) _ = ≤-<-trans (≤-reflexive (abs-diff-zero m)) (0<ε k)

------------------------------------------------------------------------
-- Positivity of the cosine coefficients
--
-- 余弦系数为正

-- A product of two positive rationals is positive.
--
-- 两个正有理数之积为正。
mul-pos : (a b : ℚ) → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
mul-pos a b 0<a 0<b =
  ≤-<-trans (≤-reflexive (sym (*-zeroʳ a)))
            (*-monoʳ-<-pos a ⦃ positive 0<a ⦄ 0<b)

-- The reciprocal of a positive successor is positive.
--
-- 正后继的倒数为正。
recip-suc-pos : (k : ℕ) → 0ℚ < 1/_ (embed (suc k)) {{sucNonZero k}}
recip-suc-pos k =
  positive⁻¹ (1/_ (embed (suc k)) {{sucNonZero k}})
    {{1/pos⇒pos (embed (suc k)) {{positive (0<embed k)}}}}

-- Dividing a positive rational by a positive successor stays positive.
--
-- 正有理数除以正后继仍为正。
div-pos : (q : ℚ) → 0ℚ < q → (k : ℕ) → 0ℚ < q ÷ embed (suc k)
div-pos q 0<q k =
  mul-pos q (1/_ (embed (suc k)) {{sucNonZero k}}) 0<q (recip-suc-pos k)

-- Every cosine coefficient of a positive rational is positive.
--
-- 正有理数的每个余弦系数都为正。
term-pos : (q : ℚ) → 0ℚ < q → (k : ℕ) → 0ℚ < term q k
term-pos q 0<q zero = 0<embed 0
term-pos q 0<q (suc k) =
  mul-pos (term q k) (q ÷ embed (suc k)) (term-pos q 0<q k) (div-pos q 0<q k)

------------------------------------------------------------------------
-- The failure of representative invariance
--
-- 代表不变性的失败

-- The first cosine coefficient of the representative is a positive term.
--
-- 代表元的第一个余弦系数是一个正项。
cosTermG-z : cosTermG z 1 ≡ term (δ 2) 2
cosTermG-z = begin
    cosTermG z 1
  ≡⟨ cong (λ c → cosAbs (∣ c ∣) 1) centre-z1 ⟩
    cosAbs (∣ δ 2 ∣) 1
  ≡⟨ cong (λ c → cosAbs c 1) (0≤p⇒∣p∣≡p {δ 2} (<⇒≤ (δ-pos 2))) ⟩
    cosAbs (δ 2) 1
  ∎

-- The first cosine coefficient of the zero real vanishes.
--
-- 零实数的第一个余弦系数为零。
cosTermG-0 : cosTermG 0ℝ 1 ≡ 0ℚ
cosTermG-0 = begin
    cosTermG 0ℝ 1
  ≡⟨ cong (λ c → cosAbs (∣ c ∣) 1) (centre-0ℝ 1) ⟩
    cosAbs (∣ 0ℚ ∣) 1
  ≡⟨ cong (λ c → cosAbs c 1) (0≤p⇒∣p∣≡p {0ℚ} (≤-refl {0ℚ})) ⟩
    cosAbs 0ℚ 1
  ≡⟨ term-zero-suc 1 ⟩
    0ℚ
  ∎

-- The representative's first coefficient is positive.
--
-- 代表元的第一个系数为正。
cosTermG-z-pos : 0ℚ < cosTermG z 1
cosTermG-z-pos =
  <-≤-trans (term-pos (δ 2) (δ-pos 2) 2) (≤-reflexive (sym cosTermG-z))

-- The two coefficients differ.
--
-- 两个系数不同。
cosTermG-gap : cosTermG z 1 ≢ cosTermG 0ℝ 1
cosTermG-gap e =
  <-irrefl refl (≤-<-trans (≤-reflexive (trans e cosTermG-0)) cosTermG-z-pos)

-- No uniform reading of the coefficient index survives a change of
-- representative: two equivalent reals already differ at the first
-- coefficient.
--
-- 系数列不可能在代表之下不变：两个等价实数在第一个系数上已经不同。
cosTermG-rep-dependent :
  ¬ ((x y : RealI) → x ≈ℝ y → (j : ℕ) → cosTermG x j ≡ cosTermG y j)
cosTermG-rep-dependent h = cosTermG-gap (h z 0ℝ z≈0 1)
