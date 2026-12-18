------------------------------------------------------------------------
-- Reading the cosine series at points
--
-- 在点代表上读取余弦级数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosRead where

open import Data.Nat using
  (ℕ; zero; suc; z≤n; s≤s; _∸_; NonZero; pred; ≢-nonZero)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_; _⊔_ to _⊔ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; proj₁; proj₂; _,_; _×_)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; -_; _*_; _≤_; _<_; ∣_∣; nonNegative)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-<-trans; ≤-reflexive; ≤-total; <⇒≤; +-mono-≤; +-identityˡ
  ; +-assoc; +-identityʳ; *-assoc; *-identityˡ; *-identityʳ; *-zeroˡ; *-zeroʳ
  ; *-comm; *-distribʳ-+; *-distribˡ-+; +-comm; neg-antimono-≤; ∣p∣≡p∨∣p∣≡-p
  ; ∣p+q∣≤∣p∣+∣q∣; ∣p*q∣≡∣p∣*∣q∣; +-inverseʳ; ∣-p∣≡∣p∣; <-irrefl
  ; 0≤p⇒∣p∣≡p; 0≤∣p∣; *-monoˡ-≤-nonNeg; *-cancelˡ-≤-pos; <-≤-trans
  ; neg-distribˡ-*; neg-distrib-+; ⊔-lub)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using
  (0≤1; 0<1; neg-sub; sub-shift-cancel; swap-mid; flip3; sub-add-split
  ; neg-involutive; neg-0)
open import Real using
  (CauchySeq; ε; 0<ε; embed; 0≤embed; 2ℚ; 2ℚ≡1+1; half; _≈_; _s≈_; embed-*-hom
  ; embed-+-hom; embed-mono-≤; embed-suc-pos)
open import Real.CauchyToInterval using
  (cauchy→realI; point; centre-point; centre-cauchy→realI)
open import Real.IntervalEquiv using (centre; recipPow2)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using
  (altSum-cong; altSum; shift; sign; altSum-suc)
open import Real.Interval.Bounded using (bound; m≤m+nℚ)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using
  (recipPow2-bound; two-half; *-mono-≤-nonNeg; 2ℚ*half≡1; 0≤half; 1-half≡half
  ; half+half≡1; abs-swap)
open import Real.Interval.Rational using (r≤|r|; powQ; mag; mag-≤)
open import Real.Interval.RetractCauchy using (cauchy→realI-cong)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎; _≤⟨_⟩≈[_]; _≤⟨_⟩<[_]; _≤⟨_⟩≤⟨_⟩<[_])
open import Real.Interval.Reasoning.Nat using (beginℕ≤_; _≤ℕ⟨_⟩_; _≤ℕ∎)
open import Real.Interval.Series.SumTools
open import Real.Interval.Trig.Term using
  (cosAbs; cosIdx; cosAbs-nonNeg; cosAbs-geo-three)
open import Real.Interval.Trig.Series using (altLimit; altSeq)
open import Real.Interval.Trig.CosSeqCore
open import Real.Interval.Trig.CosCauchy

------------------------------------------------------------------------
-- The cosine series of a point representative
--
-- 点代表的余弦级数

-- Shifting the cosine index by three adds six to the even index.
--
-- 余弦下标移位三，偶下标加六。
cosIdx-shift3 : (n : ℕ)
              → cosIdx (suc (suc (suc n)))
                ≡ suc (suc (suc (suc (suc (suc (cosIdx n))))))
cosIdx-shift3 n = refl

-- The cosine term of a point representative reads the point directly.
--
-- 点代表的余弦项直接读该点。
cosTerm-point : (r : ℚ) (n : ℕ)
              → cosTerm (point r) n ≡ cosAbs ∣ r ∣ (suc (suc (suc n)))
cosTerm-point r n =
  cong (λ c → cosAbs ∣ c ∣ (suc (suc (suc n)))) (centre-point r n)

-- The sign flips when the index moves by three.
--
-- 下标移动三，符号翻转。
sign-shift3 : (n : ℕ) → sign (suc (suc (suc n))) ≡ - sign n
sign-shift3 n = neg-involutive (- sign n)

-- Subtracting a number and adding another is subtracting their difference.
--
-- 先减一个数再加一个数，等于减去两者之差。
sub-add-shiftℚ : (a b c : ℚ) → (a - b) + c ≡ a - (b + - c)
sub-add-shiftℚ a b c =
  begin
    (a - b) + c
      ≡⟨ +-assoc a (- b) c ⟩
    a + (- b + c)
      ≡⟨ cong (a +_) (cong (- b +_) (sym (neg-involutive c))) ⟩
    a + (- b + - (- c))
      ≡⟨ cong (a +_) (sym (neg-distrib-+ b (- c))) ⟩
    a + - (b + - c)
  ∎

-- Negating a signed product flips the sign three steps onward.
--
-- 带符号乘积取负等于符号前进三步后的乘积。
sign3-mul : (n : ℕ) (u : ℚ) → - (sign n * u) ≡ sign (suc (suc (suc n))) * u
sign3-mul n u =
  begin
    - (sign n * u)
      ≡⟨ neg-distribˡ-* (sign n) u ⟩
    - (sign n) * u
      ≡⟨ cong (λ z → z * u) (sym (sign-shift3 n)) ⟩
    sign (suc (suc (suc n))) * u
  ∎

-- A series shifted by three is the negated tail of the original series.
--
-- 移位三的级数等于原级数尾段的相反数。
altSum-shift3 : (t : ℕ → ℚ) (N : ℕ)
              → altSum (λ n → t (suc (suc (suc n)))) N
                ≡ altSum t 3 - altSum t (suc (suc (suc N)))
altSum-shift3 t zero = sym (+-inverseʳ (altSum t 3))
altSum-shift3 t (suc N) =
  begin
    altSum (λ n → t (suc (suc (suc n)))) (suc N)
      ≡⟨ altSum-suc (λ n → t (suc (suc (suc n)))) N ⟩
    altSum (λ n → t (suc (suc (suc n)))) N + sign N * t (suc (suc (suc N)))
      ≡⟨ cong (_+ sign N * t (suc (suc (suc N)))) (altSum-shift3 t N) ⟩
    (altSum t 3 - altSum t (suc (suc (suc N)))) + sign N * t (suc (suc (suc N)))
      ≡⟨ sub-add-shiftℚ (altSum t 3) (altSum t (suc (suc (suc N))))
             (sign N * t (suc (suc (suc N)))) ⟩
    altSum t 3 - (altSum t (suc (suc (suc N)))
                  + - (sign N * t (suc (suc (suc N)))))
      ≡⟨ cong (λ w → altSum t 3 - (altSum t (suc (suc (suc N))) + w))
             (sign3-mul N (t (suc (suc (suc N)))) ) ⟩
    altSum t 3 - (altSum t (suc (suc (suc N)))
                  + sign (suc (suc (suc N))) * t (suc (suc (suc N))))
      ≡⟨ cong (λ w → altSum t 3 - w) (sym (altSum-suc t (suc (suc (suc N))))) ⟩
    altSum t 3 - altSum t (suc (suc (suc (suc N))))
  ∎

-- The point representative's cosine series is the shifted cosine series.
--
-- 点代表的余弦级数就是移位后的余弦级数。
cosAlt-shift3 : (r : ℚ) (N : ℕ)
              → altSum (λ n → cosAbs ∣ r ∣ (suc (suc (suc n)))) N
                ≡ altSum (cosAbs ∣ r ∣) 3
                  - altSum (cosAbs ∣ r ∣) (suc (suc (suc N)))
cosAlt-shift3 r N = altSum-shift3 (cosAbs ∣ r ∣) N

-- The point representative's cosine partial sums are the negated tail of
-- the cosine series at the point.
--
-- 点代表的余弦部分和等于该点余弦级数尾段的相反数。
cosAlt-point-sum : (r : ℚ) (N : ℕ)
                 → altSum (cosTerm (point r)) N
                   ≡ altSum (cosAbs ∣ r ∣) 3
                     - altSum (cosAbs ∣ r ∣) (suc (suc (suc N)))
cosAlt-point-sum r N =
  trans (altSum-cong (cosTerm (point r))
           (λ n → cosAbs ∣ r ∣ (suc (suc (suc n)))) (cosTerm-point r) N)
        (cosAlt-shift3 r N)

------------------------------------------------------------------------
-- The point representative and its uniform bound
--
-- 点代表与其一致界

-- The left endpoint of the point representative is the point minus a half.
--
-- 点代表的左端点等于该点减去一半。
l-point : (r : ℚ) → RealI.l (point r) ≡ r - half
l-point r = refl

-- The right endpoint of the point representative is the point plus a half.
--
-- 点代表的右端点等于该点加上一半。
u-point : (r : ℚ) → RealI.u (point r) ≡ r + half
u-point r = refl

-- The uniform bound of a point representative reads off its two endpoints.
--
-- 点代表的一致界由其两端点读出。
bound-point-eq : (r : ℚ)
  → bound (point r) ≡ ∣ r - half ∣ + ∣ r + half ∣ + 1ℚ
bound-point-eq r =
  cong₂ (λ a b → ∣ a ∣ + ∣ b ∣ + 1ℚ) (l-point r) (u-point r)

-- Minus a half has magnitude at most a half.
--
-- 负一半的量级不超过一半。
abs-neg-half≤half : ∣ - half ∣ ≤ half
abs-neg-half≤half = ≤-reflexive (trans (∣-p∣≡∣p∣ half) (0≤p⇒∣p∣≡p 0≤half))

-- One plus a half is non-negative.
--
-- 一加一半非负。
0≤1+half : 0ℚ ≤ 1ℚ + half
0≤1+half =
  begin≤ 0ℚ
    ≤⟨ 0≤1 ⟩
    1ℚ
    ≤⟨ ≤-reflexive (sym (+-identityʳ 1ℚ)) ⟩
    1ℚ + 0ℚ
    ≤⟨ +-mono-≤ (≤-refl {1ℚ}) 0≤half ⟩
    1ℚ + half
    ≤∎

-- A half is below one plus a half.
--
-- 一半不超过一加一半。
half≤1+half : half ≤ 1ℚ + half
half≤1+half =
  begin≤ half
    ≤⟨ m≤m+nℚ half 1ℚ 0≤1 ⟩
    half + 1ℚ
    ≤⟨ ≤-reflexive (+-comm half 1ℚ) ⟩
    1ℚ + half
    ≤∎

-- A half has magnitude below one plus a half.
--
-- 一半的量级不超过一加一半。
abs-half≤1+half : ∣ half ∣ ≤ 1ℚ + half
abs-half≤1+half = ≤-trans (≤-reflexive (0≤p⇒∣p∣≡p 0≤half)) half≤1+half

-- The magnitude of the interval between minus a half and a half is at most a
-- half.
--
-- 以负一半与一半为端点的区间量级不超过一半。
mag-half-self : mag (- half) half ≤ half
mag-half-self =
  ⊔-lub {half} {∣ - half ∣} {∣ half ∣} abs-neg-half≤half (≤-refl {half})

-- The magnitude of the interval between a half and one plus a half is at most
-- one plus a half.
--
-- 以一半与一加一半为端点的区间量级不超过一加一半。
mag-half-wide : mag half (1ℚ + half) ≤ 1ℚ + half
mag-half-wide =
  ⊔-lub {1ℚ + half} {∣ half ∣} {∣ 1ℚ + half ∣}
    abs-half≤1+half (≤-reflexive (0≤p⇒∣p∣≡p 0≤1+half))

-- The point minus a half stays above minus a half.
--
-- 点减一半落在负一半之上。
sub-half-lower : (r : ℚ) → 0ℚ ≤ r → - half ≤ r - half
sub-half-lower r 0≤r =
  begin≤ - half
    ≤⟨ ≤-reflexive (sym (+-identityʳ (- half))) ⟩
    - half + 0ℚ
    ≤⟨ +-mono-≤ { - half } { - half } { 0ℚ } { r } (≤-refl { - half }) 0≤r ⟩
    - half + r
    ≤⟨ ≤-reflexive (+-comm (- half) r) ⟩
    r - half
    ≤∎

-- The point minus a half stays below a half.
--
-- 点减一半不超过一半。
sub-half-upper : (r : ℚ) → r ≤ 1ℚ → r - half ≤ half
sub-half-upper r r≤1 =
  begin≤ r - half
    ≤⟨ +-mono-≤ r≤1 (≤-refl { - half }) ⟩
    1ℚ - half
    ≤⟨ ≤-reflexive 1-half≡half ⟩
    half
    ≤∎

-- The point plus a half stays above a half.
--
-- 点加一半落在半之上。
add-half-lower : (r : ℚ) → 0ℚ ≤ r → half ≤ r + half
add-half-lower r 0≤r =
  begin≤ half
    ≤⟨ ≤-reflexive (sym (+-identityʳ half)) ⟩
    half + 0ℚ
    ≤⟨ +-mono-≤ (≤-refl {half}) 0≤r ⟩
    half + r
    ≤⟨ ≤-reflexive (+-comm half r) ⟩
    r + half
    ≤∎

-- The point minus a half stays within a half of the point.
--
-- 点减一半落在该点的一半之内。
abs-sub-half : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
             → ∣ r - half ∣ ≤ half
abs-sub-half r 0≤r r≤1 =
  ≤-trans (mag-≤ {l = - half} {u = half} {x = r - half}
    (sub-half-lower r 0≤r) (sub-half-upper r r≤1)) mag-half-self

-- The point plus a half stays within one plus a half.
--
-- 点加一半落在一加一半之内。
abs-add-half : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
             → ∣ r + half ∣ ≤ 1ℚ + half
abs-add-half r 0≤r r≤1 =
  ≤-trans (mag-≤ {l = half} {u = 1ℚ + half} {x = r + half}
    (add-half-lower r 0≤r) (+-mono-≤ r≤1 (≤-refl {half}))) mag-half-wide

-- Three is the embedding of the numeral three.
--
-- 三即数字三的嵌入。
embed-three : 1ℚ + 1ℚ + 1ℚ ≡ embed 3
embed-three =
  begin
    1ℚ + 1ℚ + 1ℚ
      ≡⟨ cong (_+ 1ℚ) (sym (embed-+-hom 1 1)) ⟩
    embed 2 + 1ℚ
      ≡⟨ sym (embed-+-hom 2 1) ⟩
    embed 3
  ∎

-- The two endpoint bounds add up to three.
--
-- 两个端点界相加为三。
bound-point-arith : half + (1ℚ + half) + 1ℚ ≡ embed 3
bound-point-arith =
  begin
    half + (1ℚ + half) + 1ℚ
      ≡⟨ cong (_+ 1ℚ) (sym (+-assoc half 1ℚ half)) ⟩
    (half + 1ℚ) + half + 1ℚ
      ≡⟨ cong (λ z → z + 1ℚ) (cong (_+ half) (+-comm half 1ℚ)) ⟩
    (1ℚ + half) + half + 1ℚ
      ≡⟨ cong (λ z → z + 1ℚ) (+-assoc 1ℚ half half) ⟩
    1ℚ + (half + half) + 1ℚ
      ≡⟨ cong (λ z → z + 1ℚ) (cong (1ℚ +_) half+half≡1) ⟩
    1ℚ + 1ℚ + 1ℚ
      ≡⟨ embed-three ⟩
    embed 3
  ∎

-- A point in the unit interval has uniform bound at most three.
--
-- 单位区间内的点其一致界不超过三。
bound-point : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
            → bound (point r) ≤ embed 3
bound-point r 0≤r r≤1 =
  begin≤
    bound (point r)
      ≈⟨ bound-point-eq r ⟩
    ∣ r - half ∣ + ∣ r + half ∣ + 1ℚ
      ≤⟨ +-mono-≤ (+-mono-≤ (abs-sub-half r 0≤r r≤1)
                            (abs-add-half r 0≤r r≤1))
                  (≤-refl {1ℚ}) ⟩
    half + (1ℚ + half) + 1ℚ
      ≈⟨ bound-point-arith ⟩
    embed 3
      ≤∎

-- The cosine series of the point representative.
--
-- 点代表的余弦序列。
cosAlt-point-seq : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) → CauchySeq
cosAlt-point-seq r 0≤r r≤1 =
  altSeq (cosTerm (point r)) cosMod (cosPair-bound (point r) (bound-point r 0≤r r≤1))

-- The partial sums of that sequence are the negated cosine tail at the point.
--
-- 该序列的部分和等于该点余弦级数尾段的相反数。
cosAlt-point-f : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (N : ℕ)
  → CauchySeq.f (cosAlt-point-seq r 0≤r r≤1) N
    ≡ altSum (cosAbs ∣ r ∣) 3 - altSum (cosAbs ∣ r ∣) (suc (suc (suc N)))
cosAlt-point-f r 0≤r r≤1 N = cosAlt-point-sum r N

------------------------------------------------------------------------
-- The cosine series read at a rational point
--
-- 在有理点上读出的余弦级数

-- One is at most the embedding of three.
--
-- 一不超过三的嵌入。
one≤embed-three : 1ℚ ≤ embed 3
one≤embed-three =
  begin≤ 1ℚ
    ≤⟨ m≤m+nℚ 1ℚ 1ℚ 0≤1 ⟩
    1ℚ + 1ℚ
    ≤⟨ m≤m+nℚ (1ℚ + 1ℚ) 1ℚ 0≤1 ⟩
    1ℚ + 1ℚ + 1ℚ
    ≤⟨ ≤-reflexive (sym embed-three) ⟩
    embed 3
    ≤∎

-- A point of the unit interval has absolute value at most three.
--
-- 单位区间内的点其绝对值不超过三。
abs≤three : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) → ∣ r ∣ ≤ embed 3
abs≤three r 0≤r r≤1 =
  begin≤ ∣ r ∣
    ≤⟨ ≤-reflexive (0≤p⇒∣p∣≡p 0≤r) ⟩
    r
    ≤⟨ r≤1 ⟩
    1ℚ
    ≤⟨ one≤embed-three ⟩
    embed 3
    ≤∎

-- From the third coefficient on, the cosine coefficients at a point of the
-- unit interval are dominated by nine dyadic reciprocals.
--
-- 自第三个系数起，单位区间内点的余弦系数由九倍二进倒数优控。
cosAbs-geo-point : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (m : ℕ)
  → cosAbs ∣ r ∣ (3 +ℕ m) ≤ embed 9 * recipPow2 m
cosAbs-geo-point r 0≤r r≤1 m =
  cosAbs-geo-three ∣ r ∣ (0≤∣p∣ r) (abs≤three r 0≤r r≤1) m

-- A tail of cosine coefficients at a point is bounded by the wide scale.
--
-- 有理点上余弦系数的一段尾部由宽量标界住。
cosAbs-tailBound : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n d : ℕ)
  → totSum (λ j → cosAbs ∣ r ∣ ((3 +ℕ n) +ℕ j)) d
    ≤ wideC * recipPow2 n
cosAbs-tailBound r 0≤r r≤1 n d =
  begin≤ totSum (λ j → cosAbs ∣ r ∣ ((3 +ℕ n) +ℕ j)) d
    ≤⟨ totSum-mono (λ j → cosAbs ∣ r ∣ ((3 +ℕ n) +ℕ j))
         (λ j → embed 9 * recipPow2 (n +ℕ j))
         (λ j → ≤-trans
                   (≤-reflexive (cong (λ z → cosAbs ∣ r ∣ z) (NP.+-assoc 3 n j)))
                   (cosAbs-geo-point r 0≤r r≤1 (n +ℕ j))) d ⟩
    totSum (λ j → embed 9 * recipPow2 (n +ℕ j)) d
    ≤⟨ ≤-reflexive (totSum-scale (embed 9) (λ j → recipPow2 (n +ℕ j)) d) ⟩
    embed 9 * rSum n d
    ≤⟨ nineRSum≤wide n d ⟩
    wideC * recipPow2 n
    ≤∎

-- From the modulus on, the shifted cosine partial sums at a point differ by
-- less than the k-th precision.
--
-- 自模数起，有理点上平移的余弦部分和相差不足第 k 层精度。
cosAbs-partial-lt : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k n d : ℕ)
  → cosMod k ≤ℕ n
  → ∣ altSum (cosAbs ∣ r ∣) ((3 +ℕ n) +ℕ d) - altSum (cosAbs ∣ r ∣) (3 +ℕ n) ∣
    < ε k
cosAbs-partial-lt r 0≤r r≤1 k n d N≤n =
  begin< ∣ altSum (cosAbs ∣ r ∣) ((3 +ℕ n) +ℕ d) - altSum (cosAbs ∣ r ∣) (3 +ℕ n) ∣
    ≤⟨ altSum-tail-abs≤totSum (cosAbs ∣ r ∣) (cosAbs-nonNeg ∣ r ∣ (0≤∣p∣ r))
         (3 +ℕ n) d ⟩≤⟨
    cosAbs-tailBound r 0≤r r≤1 n d ⟩<[
    proj₂ (recipPow2-bound wideC 0≤wideC k) n N≤n ]

-- Three added on the outside keeps the index above the modulus.
--
-- 外侧加三使下标仍高于模数。
mono-three-add : (m : ℕ) → m ≤ℕ 3 +ℕ m
mono-three-add m =
  NP.≤-trans (NP.m≤m+n m 3) (NP.≤-reflexive (NP.+-comm m 3))

-- A tail starting at the third coefficient is bounded by the k-th precision.
--
-- 自第三个系数起的一段尾部由第 k 层精度界住。
cosAbs-tail-lt : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k n d : ℕ)
  → cosMod k ≤ℕ n
  → ∣ altSum (cosAbs ∣ r ∣) (3 +ℕ (n +ℕ d)) - altSum (cosAbs ∣ r ∣) (3 +ℕ n) ∣
    < ε k
cosAbs-tail-lt r 0≤r r≤1 k n d N≤n =
  ≤-<-trans
    (≤-reflexive
      (cong (λ z → ∣ z - altSum (cosAbs ∣ r ∣) (3 +ℕ n) ∣)
        (cong (altSum (cosAbs ∣ r ∣)) (sym (NP.+-assoc 3 n d)))))
    (cosAbs-partial-lt r 0≤r r≤1 k n d N≤n)

-- The cosine term of a point reads the coefficient three places onward.
--
-- 点的余弦项读的是往后三位的系数。
cosTerm-point-three : (r : ℚ) (n : ℕ)
  → cosTerm (point r) n ≡ cosAbs ∣ r ∣ (3 +ℕ n)
cosTerm-point-three r n = cosTerm-point r n

-- The partial sums of the point sequence are the prefix minus a shifted tail.
--
-- 点代表序列的部分和是前缀减去一段平移的尾段。
cosAlt-point-tail : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (N : ℕ)
  → CauchySeq.f (cosAlt-point-seq r 0≤r r≤1) N
    ≡ altSum (cosAbs ∣ r ∣) 3 - altSum (cosAbs ∣ r ∣) (3 +ℕ N)
cosAlt-point-tail r 0≤r r≤1 N = cosAlt-point-f r 0≤r r≤1 N

-- Three steps of the index add up to the same shift on the inside.
--
-- 三次下标相加把平移放到内层。
shift-idx3 : (n m : ℕ) → n ≤ℕ m
  → 3 +ℕ m ≡ (3 +ℕ n) +ℕ (m ∸ n)
shift-idx3 n m n≤m =
  trans (cong (3 +ℕ_) (sym (NP.m+[n∸m]≡n {n} {m} n≤m)))
        (sym (NP.+-assoc 3 n (m ∸ n)))

-- Three more coefficients past the modulus stay below the k-th precision.
--
-- 越过模数后三位系数仍低于第 k 层精度。
cosAbs-shift3 : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k m : ℕ)
  → cosMod k ≤ℕ m
  → ∣ altSum (cosAbs ∣ r ∣) ((3 +ℕ m) +ℕ 3) - altSum (cosAbs ∣ r ∣) (3 +ℕ m) ∣
    < ε k
cosAbs-shift3 r 0≤r r≤1 k m M≤m =
  begin< ∣ altSum (cosAbs ∣ r ∣) ((3 +ℕ m) +ℕ 3)
      - altSum (cosAbs ∣ r ∣) (3 +ℕ m) ∣
    ≤⟨ altSum-tail-abs≤totSum (cosAbs ∣ r ∣) (cosAbs-nonNeg ∣ r ∣ (0≤∣p∣ r))
         (3 +ℕ m) 3 ⟩≤⟨
    cosAbs-tailBound r 0≤r r≤1 m 3 ⟩<[
    proj₂ (recipPow2-bound wideC 0≤wideC k) m M≤m ]

-- The Cauchy estimate for the shifted partial sums of a point.
--
-- 有理点上平移部分和的柯西估计。
cosAbsShift-pair : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k n m : ℕ)
  → cosMod k ≤ℕ n → cosMod k ≤ℕ m → (n ≤ℕ m) ⊎ (m ≤ℕ n)
  → ∣ altSum (cosAbs ∣ r ∣) (3 +ℕ n) - altSum (cosAbs ∣ r ∣) (3 +ℕ m) ∣
    < ε k
cosAbsShift-pair r 0≤r r≤1 k n m M≤n M≤m (inj₁ n≤m) =
  begin< ∣ altSum (cosAbs ∣ r ∣) (3 +ℕ n) - altSum (cosAbs ∣ r ∣) (3 +ℕ m) ∣
    ≤⟨ ≤-reflexive (abs-alt-swap (cosAbs ∣ r ∣) (3 +ℕ n) (3 +ℕ m)) ⟩≤⟨
    ≤-reflexive (cong (λ z → ∣ z - altSum (cosAbs ∣ r ∣) (3 +ℕ n) ∣)
      (cong (altSum (cosAbs ∣ r ∣)) (shift-idx3 n m n≤m))) ⟩<[
    cosAbs-partial-lt r 0≤r r≤1 k n (m ∸ n) M≤n ]
cosAbsShift-pair r 0≤r r≤1 k n m M≤n M≤m (inj₂ m≤n) =
  ≤-<-trans
    (≤-reflexive (cong (λ z → ∣ z - altSum (cosAbs ∣ r ∣) (3 +ℕ m) ∣)
      (cong (altSum (cosAbs ∣ r ∣)) (shift-idx3 m n m≤n))))
    (cosAbs-partial-lt r 0≤r r≤1 k m (n ∸ m) M≤m)

-- The shifted partial sums of a point form a Cauchy sequence.
--
-- 有理点上平移的部分和构成柯西序列。
cosAbsShiftSeq : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) → CauchySeq
cosAbsShiftSeq r 0≤r r≤1 = record
  { f = λ N → altSum (cosAbs ∣ r ∣) (3 +ℕ N)
  ; μ = cosMod
  ; cauchy = λ k n m M≤n M≤m →
      cosAbsShift-pair r 0≤r r≤1 k n m M≤n M≤m (NP.≤-total n m)
  }

-- The shifted sequence reads the shifted partial sums.
--
-- 平移序列读的就是平移后的部分和。
cosAbsShift-f : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (N : ℕ)
  → CauchySeq.f (cosAbsShiftSeq r 0≤r r≤1) N
    ≡ altSum (cosAbs ∣ r ∣) (3 +ℕ N)
cosAbsShift-f r 0≤r r≤1 N = refl

-- The point sequence is the prefix minus the shifted partial sums.
--
-- 点代表序列即前缀减去平移后的部分和。
cosAlt-vs-shift : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (N : ℕ)
  → CauchySeq.f (cosAlt-point-seq r 0≤r r≤1) N
    ≡ altSum (cosAbs ∣ r ∣) 3 - CauchySeq.f (cosAbsShiftSeq r 0≤r r≤1) N
cosAlt-vs-shift r 0≤r r≤1 N =
  trans (cosAlt-point-tail r 0≤r r≤1 N)
    (cong (λ w → altSum (cosAbs ∣ r ∣) 3 - w)
      (sym (cosAbsShift-f r 0≤r r≤1 N)))

-- An index below the shifted start reads as three plus its excess.
--
-- 低于平移起点的下标读作三加余量。
sub-three : (n : ℕ) → 3 ≤ℕ n → n ≡ 3 +ℕ (n ∸ 3)
sub-three n 3≤n = sym (NP.m+[n∸m]≡n {3} {n} 3≤n)

-- The shifted start is at least three.
--
-- 平移起点至少是三。
three≤of : (k n : ℕ) → 3 +ℕ cosMod k ≤ℕ n → 3 ≤ℕ n
three≤of k n h = NP.≤-trans (NP.m≤m+n 3 (cosMod k)) h

-- The modulus survives the subtraction of the shift.
--
-- 模数经平移量的减法后仍成立。
cosMod≤sub : (k n : ℕ) → 3 +ℕ cosMod k ≤ℕ n → cosMod k ≤ℕ n ∸ 3
cosMod≤sub k n h =
  NP.≤-trans
    (NP.≤-reflexive
      (trans (sym (NP.m+n∸n≡m (cosMod k) 3))
        (sym (cong (λ z → z ∸ 3) (NP.+-comm 3 (cosMod k))))))
    (NP.∸-monoˡ-≤ 3 h)

-- The reversed pair of shifted indices reads the unshifted difference.
--
-- 反序的平移下标对读的是未平移的差。
cosAbs-pair-flip : (r : ℚ) (n m : ℕ) (3≤n : 3 ≤ℕ n) (3≤m : 3 ≤ℕ m)
  → ∣ altSum (cosAbs ∣ r ∣) n - altSum (cosAbs ∣ r ∣) m ∣
    ≡ ∣ altSum (cosAbs ∣ r ∣) (3 +ℕ (m ∸ 3))
        - altSum (cosAbs ∣ r ∣) (3 +ℕ (n ∸ 3)) ∣
cosAbs-pair-flip r n m 3≤n 3≤m =
  begin
    ∣ altSum (cosAbs ∣ r ∣) n - altSum (cosAbs ∣ r ∣) m ∣
      ≡⟨ cong (λ z → ∣ z - altSum (cosAbs ∣ r ∣) m ∣)
           (cong (altSum (cosAbs ∣ r ∣)) (sub-three n 3≤n)) ⟩
    ∣ altSum (cosAbs ∣ r ∣) (3 +ℕ (n ∸ 3)) - altSum (cosAbs ∣ r ∣) m ∣
      ≡⟨ cong (λ z → ∣ altSum (cosAbs ∣ r ∣) (3 +ℕ (n ∸ 3)) - z ∣)
           (cong (altSum (cosAbs ∣ r ∣)) (sub-three m 3≤m)) ⟩
    ∣ altSum (cosAbs ∣ r ∣) (3 +ℕ (n ∸ 3))
      - altSum (cosAbs ∣ r ∣) (3 +ℕ (m ∸ 3)) ∣
      ≡⟨ abs-alt-swap (cosAbs ∣ r ∣) (3 +ℕ (n ∸ 3)) (3 +ℕ (m ∸ 3)) ⟩
    ∣ altSum (cosAbs ∣ r ∣) (3 +ℕ (m ∸ 3))
      - altSum (cosAbs ∣ r ∣) (3 +ℕ (n ∸ 3)) ∣
  ∎

-- The Cauchy estimate for the unshifted partial sums of a point.
--
-- 有理点上未平移部分和的柯西估计。
cosAbs-point-pair : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k n m : ℕ)
  → 3 +ℕ cosMod k ≤ℕ n → 3 +ℕ cosMod k ≤ℕ m → (n ≤ℕ m) ⊎ (m ≤ℕ n)
  → ∣ altSum (cosAbs ∣ r ∣) n - altSum (cosAbs ∣ r ∣) m ∣ < ε k
cosAbs-point-pair r 0≤r r≤1 k n m H≤n H≤m (inj₁ n≤m) =
  begin< ∣ altSum (cosAbs ∣ r ∣) n - altSum (cosAbs ∣ r ∣) m ∣
    ≤⟨ ≤-reflexive
         (cong (λ z → ∣ z - altSum (cosAbs ∣ r ∣) m ∣)
           (cong (altSum (cosAbs ∣ r ∣)) (sub-three n (three≤of k n H≤n)))) ⟩≤⟨
    ≤-reflexive
      (cong (λ z → ∣ altSum (cosAbs ∣ r ∣) (3 +ℕ (n ∸ 3)) - z ∣)
        (cong (altSum (cosAbs ∣ r ∣)) (sub-three m (three≤of k m H≤m)))) ⟩<[
    cosAbsShift-pair r 0≤r r≤1 k (n ∸ 3) (m ∸ 3)
      (cosMod≤sub k n H≤n) (cosMod≤sub k m H≤m)
      (inj₁ (NP.∸-monoˡ-≤ 3 n≤m)) ]
cosAbs-point-pair r 0≤r r≤1 k n m H≤n H≤m (inj₂ m≤n) =
  ≤-<-trans
    (≤-reflexive (cosAbs-pair-flip r n m
      (three≤of k n H≤n) (three≤of k m H≤m)))
    (cosAbsShift-pair r 0≤r r≤1 k (m ∸ 3) (n ∸ 3)
      (cosMod≤sub k m H≤m) (cosMod≤sub k n H≤n)
      (inj₁ (NP.∸-monoˡ-≤ 3 m≤n)))

-- The unshifted partial sums of a point form a Cauchy sequence.
--
-- 有理点上未平移的部分和构成柯西序列。
cosAbsSeq : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) → CauchySeq
cosAbsSeq r 0≤r r≤1 = record
  { f = λ N → altSum (cosAbs ∣ r ∣) N
  ; μ = λ k → 3 +ℕ cosMod k
  ; cauchy = λ k n m H≤n H≤m →
      cosAbs-point-pair r 0≤r r≤1 k n m H≤n H≤m (NP.≤-total n m)
  }

-- The unshifted sequence reads the partial sums themselves.
--
-- 未平移序列读的就是部分和本身。
cosAbsSeq-f : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (N : ℕ)
  → CauchySeq.f (cosAbsSeq r 0≤r r≤1) N ≡ altSum (cosAbs ∣ r ∣) N
cosAbsSeq-f r 0≤r r≤1 N = refl

-- Adding three on both sides preserves the order.
--
-- 两侧同加三保持序。
three-add-mono : (a b : ℕ) → 3 +ℕ a ≤ℕ b → 3 +ℕ a ≤ℕ 3 +ℕ b
three-add-mono a b h =
  beginℕ≤ 3 +ℕ a
    ≤ℕ⟨ h ⟩ b
    ≤ℕ⟨ NP.m≤m+n b 3 ⟩ b +ℕ 3
    ≤ℕ⟨ NP.≤-reflexive (NP.+-comm b 3) ⟩ 3 +ℕ b
    ≤ℕ∎

-- An absolute bound below a tolerance yields both oriented bounds.
--
-- 低于容差的绝对值界给出两个方向的界。
abs-lt-split : (t C : ℚ) (t<C : ∣ t ∣ < C) → (t < C) × (- t < C)
abs-lt-split t C t<C =
  ≤-<-trans (r≤|r| t) t<C , ≤-<-trans ((Real.Interval.Rational.-r≤|r|) t) t<C

-- A signed difference bound gives the symmetric reading.
--
-- 带符号的差值界给出对称读法。
close-of-pair : (k : ℕ) (p q : ℚ) (h : (p - q < ε k) × (- (p - q) < ε k))
  → _s≈_ p q k
close-of-pair k p q (h₁ , h₂) =
  h₁ , ≤-<-trans (≤-reflexive (sym (neg-sub p q))) h₂

-- The unshifted and shifted partial sums are close from the shifted modulus
-- on.
--
-- 自平移模数起，未平移与平移部分和彼此接近。
cosAbs-shift-eq : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
                → cosAbsSeq r 0≤r r≤1 ≈ cosAbsShiftSeq r 0≤r r≤1
cosAbs-shift-eq r 0≤r r≤1 k =
  3 +ℕ cosMod k , λ n H≤n →
    close-of-pair k (altSum (cosAbs ∣ r ∣) n) (altSum (cosAbs ∣ r ∣) (3 +ℕ n))
      (abs-lt-split (altSum (cosAbs ∣ r ∣) n - altSum (cosAbs ∣ r ∣) (3 +ℕ n)) (ε k)
        (cosAbs-point-pair r 0≤r r≤1 k n (3 +ℕ n) H≤n
          (three-add-mono (cosMod k) n H≤n) (NP.≤-total n (3 +ℕ n))))

-- The two partial sum readings give the same real number.
--
-- 两种部分和读法给出同一个实数。
cosAbs-shift-limit : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ)
  → cauchy→realI (cosAbsSeq r 0≤r r≤1) ≈ℝ cauchy→realI (cosAbsShiftSeq r 0≤r r≤1)
cosAbs-shift-limit r 0≤r r≤1 =
  cauchy→realI-cong (cosAbs-shift-eq r 0≤r r≤1)

------------------------------------------------------------------------
-- Index arithmetic at the limit layer
--
-- 在极限层的下标算术

-- Reading a shifted index as three successors.
--
-- 把平移三位的下标读作三次后继。
three-add-suc³ : (n : ℕ) → 3 +ℕ n ≡ suc (suc (suc n))
three-add-suc³ zero = refl
three-add-suc³ (suc n) = cong suc (three-add-suc³ n)

------------------------------------------------------------------------
-- A cumulative modulus
--
-- 累积模数

-- The running maximum of a modulus.
--
-- 模数的逐步最大值。
cumMod : (μ : ℕ → ℕ) → ℕ → ℕ
cumMod μ zero = μ zero
cumMod μ (suc k) = cumMod μ k ⊔ℕ μ (suc k)

-- Each value is dominated by the running maximum.
--
-- 每个取值被逐步最大值上界。
μ≤cumMod : (μ : ℕ → ℕ) (k : ℕ) → μ k ≤ℕ cumMod μ k
μ≤cumMod μ zero = NP.≤-refl
μ≤cumMod μ (suc k) = NP.m≤n⊔m (cumMod μ k) (μ (suc k))

-- The running maximum is monotone.
--
-- 逐步最大值单调。
cumMod-mono : (μ : ℕ → ℕ) (k : ℕ) → cumMod μ k ≤ℕ cumMod μ (suc k)
cumMod-mono μ k = NP.m≤m⊔n (cumMod μ k) (μ (suc k))

-- The running maximum grows along an additive shift.
--
-- 逐步最大值沿加法平移单调。
cumMod-add : (μ : ℕ → ℕ) (k d : ℕ)
  → cumMod μ k ≤ℕ cumMod μ (k +ℕ d)
cumMod-add μ k zero =
  NP.≤-reflexive (cong (cumMod μ) (sym (NP.+-identityʳ k)))
cumMod-add μ k (suc d) =
  beginℕ≤ cumMod μ k
    ≤ℕ⟨ cumMod-add μ k d ⟩ cumMod μ (k +ℕ d)
    ≤ℕ⟨ cumMod-mono μ (k +ℕ d) ⟩ cumMod μ (suc (k +ℕ d))
    ≤ℕ⟨ NP.≤-reflexive (cong (cumMod μ) (sym (NP.+-suc k d))) ⟩ cumMod μ (k +ℕ suc d)
    ≤ℕ∎

-- The running maximum is monotone in the index.
--
-- 逐步最大值对下标单调。
cumMod-mono≤ : (μ : ℕ → ℕ) (k j : ℕ) → k ≤ℕ j
  → cumMod μ k ≤ℕ cumMod μ j
cumMod-mono≤ μ k j h =
  NP.≤-trans (cumMod-add μ k (j ∸ k))
    (NP.≤-reflexive (cong (cumMod μ) (NP.m+[n∸m]≡n {k} {j} h)))

------------------------------------------------------------------------
-- Centre values at the limit layer
--
-- 极限层的中心值

-- Pointwise equal centres make two interval reals equivalent.
--
-- 逐层相等的中心使两个区间实数等价。
≈ℝ-of-centre : {x y : RealI} → ((n : ℕ) → centre x n ≡ centre y n)
  → x ≈ℝ y
≈ℝ-of-centre {x} {y} h k = 0 , λ n _ →
  ≤-<-trans
    (≤-reflexive
      (trans (cong ∣_∣ (trans (cong (λ z → z - centre y n) (h n))
                (+-inverseʳ (centre y n))))
             (0≤p⇒∣p∣≡p {0ℚ} (≤-refl {0ℚ}))))
    (0<ε k)

-- The centre of the cosine limit at a point representative is the prefix
-- minus the shifted tail.
--
-- 点代表的余弦极限的中心是前缀减去平移尾段。
cosLimit-point-centre : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
  → centre (cosLimit (point r) (bound-point r 0≤r r≤1)) n
    ≡ altSum (cosAbs ∣ r ∣) 3
      - altSum (cosAbs ∣ r ∣)
          (3 +ℕ Real.CauchyToInterval.M (cosAltSeq (point r) (bound-point r 0≤r r≤1)) n)
cosLimit-point-centre r 0≤r r≤1 n =
  trans (centre-cauchy→realI (cosAltSeq (point r) (bound-point r 0≤r r≤1)) n)
    (cosAlt-point-f r 0≤r r≤1
      (Real.CauchyToInterval.M (cosAltSeq (point r) (bound-point r 0≤r r≤1)) n))

-- The centre of the unshifted cosine series is a partial sum.
--
-- 未平移余弦级数的中心是部分和。
cosAbsSeq-centre : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (n : ℕ)
  → centre (cauchy→realI (cosAbsSeq r 0≤r r≤1)) n
    ≡ altSum (cosAbs ∣ r ∣) (Real.CauchyToInterval.M (cosAbsSeq r 0≤r r≤1) n)
cosAbsSeq-centre r 0≤r r≤1 n =
  trans (centre-cauchy→realI (cosAbsSeq r 0≤r r≤1) n)
        (cosAbsSeq-f r 0≤r r≤1 (Real.CauchyToInterval.M (cosAbsSeq r 0≤r r≤1) n))
