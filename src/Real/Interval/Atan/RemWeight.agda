------------------------------------------------------------------------
-- Weighted geometric sums and the weighted remainder of the atan series
--
-- 加权几何和与反正切级数的加权余项
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.RemWeight where

open import Data.Nat using (ℕ; zero; suc; _∸_; z≤n; s≤s) renaming
  (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; ∣_∣; nonNegative)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; +-mono-≤; +-identityˡ; +-identityʳ; +-inverseʳ
  ; *-assoc; *-identityˡ; *-identityʳ; *-zeroˡ; *-distribʳ-+; *-monoˡ-≤-nonNeg
  ; *-monoʳ-≤-nonNeg; 0≤p⇒∣p∣≡p)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:-_; _:=_; con)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1)
open import Real using (embed; embed1≡1; embed-succ; embed-+-hom; 0≤embed; 2ℚ)
open import Real.Interval.Atan.Core using
  (qpow; qpow-zero; qpow-suc; qpow-nonNeg; qpow-add; qpow-sq-mul; altSum
  ; altSum-cong; idx; idx·inv≡1; dbl-add-suc; atanInv; atanInv-nonNeg; atanTerm
  ; atanTerm-zero)
open import Real.Interval.Atan.GeomBase using (qpow-gap)
open import Real.Interval.Atan.Rem2 using
  (qpow-one; altSum-scale; lin2; bound2; atanTerm-rem2)
open import Real.Interval.Atan.Series using (altSum-split; qpow-mono)
open import Real.Interval.Kit using (0≤diff; sub≤self; *-mono-≤-nonNeg)
open import Real.Interval.Node using (mul-nonNeg)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.Bounds using (two-mul-add)
open import Real.Interval.Series.SumTools using
  (sumTo; sumTo-cong; sumTo-add; sumTo-mono; sumTo-scale; altSum-diff-abs)

------------------------------------------------------------------------
-- The weighted term
--
-- 加权项

-- The index times the power: the weights whose prefix sums converge
-- below one, with the square of the gap as the constant.
--
-- 下标乘幂：底数小于一时其前缀和收敛，以间隙的平方为常数。
geomTerm : ℚ → ℕ → ℚ
geomTerm r j = embed j * qpow r j

-- The predecessor embedding is the successor minus one.
--
-- 前驱的嵌入即后继减一。
embed-sub-one : (N : ℕ) → embed N ≡ embed (suc N) - 1ℚ
embed-sub-one N = sym (begin
    embed (suc N) - 1ℚ
      ≡⟨ cong (_- 1ℚ) (embed-succ N) ⟩
    (embed N + 1ℚ) - 1ℚ
      ≡⟨ solve 1 (λ x → (x :+ con 1ℚ) :- con 1ℚ := x) refl (embed N) ⟩
    embed N
  ∎)

------------------------------------------------------------------------
-- The closed form of the weighted prefix sum
--
-- 加权前缀和的闭式

-- The weighted prefix sum times the squared gap is the base minus a
-- remainder that carries the successor index and the successor power.
--
-- 加权前缀和乘间隙平方等于底数减去一个带后继下标与后继幂的余项。
geom-weight-id : (r : ℚ) (N : ℕ)
               → sumTo (geomTerm r) N * ((1ℚ - r) * (1ℚ - r))
                 ≡ r - qpow r (suc N) * (embed (suc N) - embed N * r)
geom-weight-id r zero = trans base (sym rhs-zero)
  where
  f0 : embed 0 * qpow r 0 ≡ 0ℚ
  f0 = trans (cong (embed 0 *_) (qpow-zero r)) (*-zeroˡ 1ℚ)

  base : sumTo (geomTerm r) 0 * ((1ℚ - r) * (1ℚ - r)) ≡ 0ℚ
  base = trans (cong (_* ((1ℚ - r) * (1ℚ - r))) f0) (*-zeroˡ ((1ℚ - r) * (1ℚ - r)))

  rhs-zero : r - qpow r 1 * (embed 1 - embed 0 * r) ≡ 0ℚ
  rhs-zero = begin
      r - qpow r 1 * (embed 1 - embed 0 * r)
        ≡⟨ cong (λ z → r - z * (embed 1 - embed 0 * r)) (qpow-one r) ⟩
      r - r * (embed 1 - embed 0 * r)
        ≡⟨ cong (λ z → r - r * (embed 1 - z)) (*-zeroˡ r) ⟩
      r - r * (embed 1 - 0ℚ)
        ≡⟨ cong (λ z → r - r * (z - 0ℚ)) embed1≡1 ⟩
      r - r * (1ℚ - 0ℚ)
        ≡⟨ solve 1 (λ x → (x :- (x :* (con 1ℚ :- con 0ℚ))) := con 0ℚ) refl r ⟩
      0ℚ
    ∎

geom-weight-id r (suc N) = begin
    sumTo (geomTerm r) (suc N) * ((1ℚ - r) * (1ℚ - r))
      ≡⟨ *-distribʳ-+ ((1ℚ - r) * (1ℚ - r)) (sumTo (geomTerm r) N)
           (geomTerm r (suc N)) ⟩
    sumTo (geomTerm r) N * ((1ℚ - r) * (1ℚ - r))
      + geomTerm r (suc N) * ((1ℚ - r) * (1ℚ - r))
      ≡⟨ cong₂ _+_ (geom-weight-id r N) refl ⟩
    (r - qpow r (suc N) * (embed (suc N) - embed N * r))
      + ((embed (suc N) * qpow r (suc N)) * ((1ℚ - r) * (1ℚ - r)))
      ≡⟨ cong (λ z → (r - qpow r (suc N) * (embed (suc N) - z * r))
                       + ((embed (suc N) * qpow r (suc N)) * ((1ℚ - r) * (1ℚ - r))))
             (embed-sub-one N) ⟩
    (r - qpow r (suc N) * (embed (suc N) - (embed (suc N) - 1ℚ) * r))
      + ((embed (suc N) * qpow r (suc N)) * ((1ℚ - r) * (1ℚ - r)))
      ≡⟨ solve 3 (λ x y z →
             ((x :- (y :* (z :- ((z :- con 1ℚ) :* x))))
               :+ ((z :* y) :* ((con 1ℚ :- x) :* (con 1ℚ :- x))))
           := (x :- ((y :* x) :* ((z :+ con 1ℚ) :- (z :* x)))))
           refl r (qpow r (suc N)) (embed (suc N)) ⟩
    r - (qpow r (suc N) * r) * ((embed (suc N) + 1ℚ) - embed (suc N) * r)
      ≡⟨ cong (λ z → r - (qpow r (suc N) * r) * (z - embed (suc N) * r))
             (sym (embed-succ (suc N))) ⟩
    r - qpow r (suc (suc N)) * (embed (suc (suc N)) - embed (suc N) * r)
  ∎

------------------------------------------------------------------------
-- The weighted prefix sum is bounded
--
-- 加权前缀和有界

-- Below one the weighted prefix sum times the squared gap never exceeds
-- the base, uniformly in the length of the prefix.
--
-- 底数小于一时，加权前缀和乘间隙平方不超过底数，且对前缀长度一致成立。
geom-weight : (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (N : ℕ)
            → sumTo (geomTerm r) N * ((1ℚ - r) * (1ℚ - r)) ≤ r
geom-weight r 0≤r r≤1 N =
  ≤-trans (≤-reflexive (geom-weight-id r N))
    (sub≤self r (qpow r (suc N) * (embed (suc N) - embed N * r)) nonNeg)
  where
  fac≡ : embed (suc N) - embed N * r ≡ embed N * (1ℚ - r) + 1ℚ
  fac≡ = begin
      embed (suc N) - embed N * r
        ≡⟨ cong (λ z → z - embed N * r) (embed-succ N) ⟩
      (embed N + 1ℚ) - embed N * r
        ≡⟨ solve 2 (λ a x →
               ((a :+ con 1ℚ) :- (a :* x)) := ((a :* (con 1ℚ :- x)) :+ con 1ℚ))
             refl (embed N) r ⟩
      embed N * (1ℚ - r) + 1ℚ
    ∎

  fac-nonNeg : 0ℚ ≤ embed (suc N) - embed N * r
  fac-nonNeg = begin≤
      0ℚ
        ≈⟨ sym (+-identityˡ 0ℚ) ⟩
      0ℚ + 0ℚ
        ≤⟨ +-mono-≤ (mul-nonNeg (0≤embed N) (0≤diff r≤1)) 0≤1 ⟩
      embed N * (1ℚ - r) + 1ℚ
        ≈⟨ sym fac≡ ⟩
      embed (suc N) - embed N * r
    ≤∎

  nonNeg : 0ℚ ≤ qpow r (suc N) * (embed (suc N) - embed N * r)
  nonNeg = mul-nonNeg (qpow-nonNeg r 0≤r (suc N)) fac-nonNeg

------------------------------------------------------------------------
-- The plain geometric prefix sum is bounded
--
-- 朴素几何前缀和有界

-- The prefix sum of the powers times the gap is the unit minus the
-- successor power, hence never exceeds the unit.
--
-- 幂的前缀和乘间隙等于一减去后继幂，故永不超过一。
geom-prefix-id : (r : ℚ) (M : ℕ)
               → sumTo (λ j → qpow r j) M * (1ℚ - r) ≡ 1ℚ - qpow r (suc M)
geom-prefix-id r zero = begin
    sumTo (λ j → qpow r j) 0 * (1ℚ - r)
      ≡⟨ cong (_* (1ℚ - r)) (qpow-zero r) ⟩
    1ℚ * (1ℚ - r)
      ≡⟨ solve 1 (λ x → (con 1ℚ :* (con 1ℚ :- x)) := (con 1ℚ :- x)) refl r ⟩
    1ℚ - r
      ≡⟨ cong (1ℚ -_) (sym (qpow-one r)) ⟩
    1ℚ - qpow r 1
  ∎
geom-prefix-id r (suc M) = begin
    sumTo (λ j → qpow r j) (suc M) * (1ℚ - r)
      ≡⟨⟩
    (sumTo (λ j → qpow r j) M + qpow r (suc M)) * (1ℚ - r)
      ≡⟨ *-distribʳ-+ (1ℚ - r) (sumTo (λ j → qpow r j) M) (qpow r (suc M)) ⟩
    sumTo (λ j → qpow r j) M * (1ℚ - r) + qpow r (suc M) * (1ℚ - r)
      ≡⟨ cong₂ _+_ (geom-prefix-id r M) refl ⟩
    (1ℚ - qpow r (suc M)) + qpow r (suc M) * (1ℚ - r)
      ≡⟨ solve 2 (λ rk x →
             ((con 1ℚ :- rk) :+ (rk :* (con 1ℚ :- x)))
           := (con 1ℚ :- (rk :* x)))
           refl (qpow r (suc M)) r ⟩
    1ℚ - qpow r (suc M) * r
  ∎

-- Below one the plain prefix sum times the gap stays within the unit,
-- uniformly in the length of the prefix.
--
-- 底数小于一时，朴素前缀和乘间隙不超过一，且对前缀长度一致成立。
geom-prefix : (r : ℚ) (0≤r : 0ℚ ≤ r) (M : ℕ)
            → sumTo (λ j → qpow r j) M * (1ℚ - r) ≤ 1ℚ
geom-prefix r 0≤r M =
  ≤-trans (≤-reflexive (geom-prefix-id r M))
    (sub≤self 1ℚ (qpow r (suc M)) (qpow-nonNeg r 0≤r (suc M)))

------------------------------------------------------------------------
-- The linear gap weight is bounded
--
-- 线性间隙权有界

-- The successor index times the power times the gap stays within the
-- unit: the gap inequality already dominates the shifted weight.
--
-- 后继下标乘幂再乘间隙不超过一：间隙不等式已经支配了这个平移权。
qpow-weight-gap : (t : ℚ) (0≤t : 0ℚ ≤ t) (t≤1 : t ≤ 1ℚ) (j : ℕ)
                → embed (suc j) * qpow t j * (1ℚ - t) ≤ 1ℚ
qpow-weight-gap t 0≤t t≤1 j = begin≤
    embed (suc j) * qpow t j * (1ℚ - t)
      ≈⟨ cong (λ z → z * qpow t j * (1ℚ - t)) (embed-succ j) ⟩
    (embed j + 1ℚ) * qpow t j * (1ℚ - t)
      ≈⟨ solve 3 (λ a rk x →
             ((a :+ con 1ℚ) :* rk :* x) := ((rk :* (a :* x)) :+ (rk :* x)))
           refl (embed j) (qpow t j) (1ℚ - t) ⟩
    qpow t j * (embed j * (1ℚ - t)) + qpow t j * (1ℚ - t)
      ≤⟨ +-mono-≤ (≤-refl {qpow t j * (embed j * (1ℚ - t))})
           (*-mono-≤-nonNeg {a = qpow t j} {a' = qpow t j}
                            {b = 1ℚ - t} {b' = 1ℚ}
              (qpow-nonNeg t 0≤t j) (≤-refl {qpow t j}) 0≤s s≤1) ⟩
    qpow t j * (embed j * (1ℚ - t)) + qpow t j * 1ℚ
      ≈⟨ solve 3 (λ rk a x →
             ((rk :* (a :* x)) :+ (rk :* con 1ℚ)) := (rk :* (con 1ℚ :+ (a :* x))))
           refl (qpow t j) (embed j) (1ℚ - t) ⟩
    qpow t j * (1ℚ + embed j * (1ℚ - t))
      ≤⟨ qpow-gap t (1ℚ - t) 0≤t 0≤s ts≤1 j ⟩
    1ℚ
  ≤∎
  where
  -- The gap itself is nonnegative.
  --
  -- 间隙本身非负。
  0≤s : 0ℚ ≤ 1ℚ - t
  0≤s = 0≤diff t≤1

  -- The gap never exceeds the unit.
  --
  -- 间隙永不超过一。
  s≤1 : 1ℚ - t ≤ 1ℚ
  s≤1 = sub≤self 1ℚ t 0≤t

  -- The base plus the gap is the unit.
  --
  -- 底数加间隙等于一。
  ts≤1 : t + (1ℚ - t) ≤ 1ℚ
  ts≤1 = ≤-reflexive (solve 1 (λ x → (x :+ (con 1ℚ :- x)) := con 1ℚ) refl t)

------------------------------------------------------------------------
-- The weighted gap contraction of the square weights
--
-- 平方权的加权间隙收缩

-- The index times the power, times the gap, is at most the unit: the
-- zero layer vanishes, and each successor gains only the factor `t` on
-- top of 522.3.
--
-- 下标乘幂再乘间隙不超过一：零层消失，每一后继只是在 522.3 之上多一个因子 `t`。
geom-term-gap : (t : ℚ) (0≤t : 0ℚ ≤ t) (t≤1 : t ≤ 1ℚ) (k : ℕ)
              → geomTerm t k * (1ℚ - t) ≤ 1ℚ
geom-term-gap t 0≤t t≤1 zero =
  ≤-trans (≤-reflexive vanish) 0≤1
  where
  vanish : geomTerm t 0 * (1ℚ - t) ≡ 0ℚ
  vanish = begin
      geomTerm t 0 * (1ℚ - t)
        ≡⟨ cong (_* (1ℚ - t)) (*-zeroˡ 1ℚ) ⟩
      0ℚ * (1ℚ - t)
        ≡⟨ *-zeroˡ (1ℚ - t) ⟩
      0ℚ
    ∎
geom-term-gap t 0≤t t≤1 (suc j) = begin≤
    (embed (suc j) * (qpow t j * t)) * (1ℚ - t)
      ≈⟨ solve 4 (λ a qk x y →
             ((a :* (qk :* x)) :* y) := (((a :* qk) :* y) :* x))
           refl (embed (suc j)) (qpow t j) t (1ℚ - t) ⟩
    ((embed (suc j) * qpow t j) * (1ℚ - t)) * t
      ≤⟨ *-mono-≤-nonNeg {a = (embed (suc j) * qpow t j) * (1ℚ - t)} {a' = 1ℚ}
                          {b = t} {b' = t}
           nonNeg (qpow-weight-gap t 0≤t t≤1 j) 0≤t ≤-refl ⟩
    1ℚ * t
      ≈⟨ *-identityˡ t ⟩
    t
      ≤⟨ t≤1 ⟩
    1ℚ
  ≤∎
  where
  nonNeg : 0ℚ ≤ (embed (suc j) * qpow t j) * (1ℚ - t)
  nonNeg = mul-nonNeg (mul-nonNeg (0≤embed (suc j)) (qpow-nonNeg t 0≤t j))
                     (0≤diff t≤1)

------------------------------------------------------------------------
-- The square weights are summable
--
-- 平方权可和

-- With the gap cubed, the prefix sum of the squares of the weighted
-- terms is bounded by the base: one factor of the gap contracts the
-- square to the linear weight, two more carry 521.3.
--
-- 乘上间隙的三次方，加权项之平方的前缀和被底数界定：一个间隙因子把平方收缩到线性权，
-- 另两个因子承接 521.3。
geom-weight-sq : (t : ℚ) (0≤t : 0ℚ ≤ t) (t≤1 : t ≤ 1ℚ) (M : ℕ)
               → sumTo (λ k → geomTerm t k * geomTerm t k) M
                 * ((1ℚ - t) * ((1ℚ - t) * (1ℚ - t))) ≤ t
geom-weight-sq t 0≤t t≤1 M = begin≤
    sumTo (λ k → geomTerm t k * geomTerm t k) M
      * ((1ℚ - t) * ((1ℚ - t) * (1ℚ - t)))
      ≈⟨ sym (*-assoc (sumTo (λ k → geomTerm t k * geomTerm t k) M) (1ℚ - t)
                 ((1ℚ - t) * (1ℚ - t))) ⟩
    (sumTo (λ k → geomTerm t k * geomTerm t k) M * (1ℚ - t))
      * ((1ℚ - t) * (1ℚ - t))
      ≈⟨ cong (_* ((1ℚ - t) * (1ℚ - t)))
             (sym (sumTo-scale (λ k → geomTerm t k * geomTerm t k) (1ℚ - t) M)) ⟩
    sumTo (λ k → (geomTerm t k * geomTerm t k) * (1ℚ - t)) M
      * ((1ℚ - t) * (1ℚ - t))
      ≤⟨ *-monoʳ-≤-nonNeg ((1ℚ - t) * (1ℚ - t))
             {{nonNegative (mul-nonNeg (0≤diff t≤1) (0≤diff t≤1))}}
             (sumTo-mono (λ k → (geomTerm t k * geomTerm t k) * (1ℚ - t))
               (geomTerm t) per M) ⟩
    sumTo (geomTerm t) M * ((1ℚ - t) * (1ℚ - t))
      ≤⟨ geom-weight t 0≤t t≤1 M ⟩
    t
  ≤∎
  where
  -- The square weight contracts to the linear one under the gap.
  --
  -- 平方权在间隙之下收缩到线性权。
  per : (k : ℕ) → (geomTerm t k * geomTerm t k) * (1ℚ - t) ≤ geomTerm t k
  per k = begin≤
      (geomTerm t k * geomTerm t k) * (1ℚ - t)
        ≈⟨ solve 2 (λ a x → ((a :* a) :* x) := (a :* (a :* x)))
             refl (geomTerm t k) (1ℚ - t) ⟩
      geomTerm t k * (geomTerm t k * (1ℚ - t))
        ≤⟨ *-monoˡ-≤-nonNeg (geomTerm t k)
             {{nonNegative (mul-nonNeg (0≤embed k) (qpow-nonNeg t 0≤t k))}}
             (geom-term-gap t 0≤t t≤1 k) ⟩
      geomTerm t k * 1ℚ
        ≈⟨ *-identityʳ (geomTerm t k) ⟩
      geomTerm t k
    ≤∎

------------------------------------------------------------------------
-- The shifted weighted term
--
-- 移位加权项

-- The successor index times the power: the shape the second-order
-- remainder actually carries.
--
-- 后继下标乘幂：二阶余项实际携带的形状。
shiftTerm : ℚ → ℕ → ℚ
shiftTerm t k = embed (suc k) * qpow t k

-- The shifted weight splits into the plain weight plus the bare power.
--
-- 移位权重分解为朴素权重与裸幂之和。
shiftTerm-split : (t : ℚ) (k : ℕ) (d : ℚ)
                → shiftTerm t k * d ≡ (geomTerm t k * d) + (qpow t k * d)
shiftTerm-split t k d = begin
    shiftTerm t k * d
      ≡⟨ cong (_* d) (cong (λ c → c * qpow t k) (embed-succ k)) ⟩
    ((embed k + 1ℚ) * qpow t k) * d
      ≡⟨ solve 4 (λ a b q x →
             (((a :+ b) :* q) :* x) := ((a :* q) :* x) :+ ((b :* q) :* x))
           refl (embed k) 1ℚ (qpow t k) d ⟩
    (embed k * qpow t k) * d + (1ℚ * qpow t k) * d
      ≡⟨ cong (λ z → (embed k * qpow t k) * d + z * d)
             (*-identityˡ (qpow t k)) ⟩
    (embed k * qpow t k) * d + qpow t k * d
  ∎

-- The squared shifted term is the squared successor index times the power of
-- the square: the exponent may be doubled instead of the term, which is what
-- pairs the engine's weights with the square-base form of the remainder.
--
-- 移位项的平方等于后继下标平方乘平方底数的幂：可以把项自乘换成把指数加倍，
-- 引擎的权由此与余项的平方底数形对齐。
shiftTerm-sq : (t : ℚ) (k : ℕ)
             → shiftTerm t k * shiftTerm t k
               ≡ (embed (suc k) * embed (suc k)) * qpow (t * t) k
shiftTerm-sq t k = begin
  shiftTerm t k * shiftTerm t k
    ≡⟨⟩
  (embed (suc k) * qpow t k) * (embed (suc k) * qpow t k)
    ≡⟨ solve 3 (λ a q r → ((a :* q) :* (a :* r))
                   := ((a :* a) :* (q :* r)))
         refl (embed (suc k)) (qpow t k) (qpow t k) ⟩
  (embed (suc k) * embed (suc k)) * (qpow t k * qpow t k)
    ≡⟨ cong ((embed (suc k) * embed (suc k)) *_)
         (trans (sym (qpow-add t k k)) (sym (qpow-sq-mul t k))) ⟩
  (embed (suc k) * embed (suc k)) * qpow (t * t) k
  ∎

-- A second gap factor turns the power peak into a constant bound.
--
-- 第二个间隙因子把幂峰化为常数界。
qpow-two-gap : (t : ℚ) (0≤t : 0ℚ ≤ t) (t≤1 : t ≤ 1ℚ) (M : ℕ)
             → sumTo (λ j → qpow t j) M * ((1ℚ - t) * (1ℚ - t)) ≤ 1ℚ
qpow-two-gap t 0≤t t≤1 M = begin≤
    sumTo (λ j → qpow t j) M * ((1ℚ - t) * (1ℚ - t))
      ≈⟨ sym (*-assoc (sumTo (λ j → qpow t j) M) (1ℚ - t) (1ℚ - t)) ⟩
    (sumTo (λ j → qpow t j) M * (1ℚ - t)) * (1ℚ - t)
      ≤⟨ *-monoʳ-≤-nonNeg (1ℚ - t) {{nonNegative (0≤diff t≤1)}}
           (geom-prefix t 0≤t M) ⟩
    1ℚ * (1ℚ - t)
      ≈⟨ *-identityˡ (1ℚ - t) ⟩
    1ℚ - t
      ≤⟨ sub≤self 1ℚ t 0≤t ⟩
    1ℚ
  ≤∎

-- The shifted square weights are summable by the gap cubed, with the
-- successor index accumulating to the base plus the unit.
--
-- 移位平方权可由间隙的三次方求和，后继下标累积为底数加一。
geom-weight-shift : (t : ℚ) (0≤t : 0ℚ ≤ t) (t≤1 : t ≤ 1ℚ) (M : ℕ)
                  → sumTo (λ k → shiftTerm t k * shiftTerm t k) M
                    * ((1ℚ - t) * ((1ℚ - t) * (1ℚ - t))) ≤ t + 1ℚ
geom-weight-shift t 0≤t t≤1 M = begin≤
    sumTo (λ k → shiftTerm t k * shiftTerm t k) M
      * ((1ℚ - t) * ((1ℚ - t) * (1ℚ - t)))
      ≈⟨ sym (*-assoc (sumTo (λ k → shiftTerm t k * shiftTerm t k) M) (1ℚ - t)
                 ((1ℚ - t) * (1ℚ - t))) ⟩
    (sumTo (λ k → shiftTerm t k * shiftTerm t k) M * (1ℚ - t))
      * ((1ℚ - t) * (1ℚ - t))
      ≈⟨ cong (_* ((1ℚ - t) * (1ℚ - t)))
             (sym (sumTo-scale (λ k → shiftTerm t k * shiftTerm t k) (1ℚ - t) M)) ⟩
    sumTo (λ k → (shiftTerm t k * shiftTerm t k) * (1ℚ - t)) M
      * ((1ℚ - t) * (1ℚ - t))
      ≤⟨ *-monoʳ-≤-nonNeg ((1ℚ - t) * (1ℚ - t))
             {{nonNegative (mul-nonNeg (0≤diff t≤1) (0≤diff t≤1))}}
             (sumTo-mono (λ k → (shiftTerm t k * shiftTerm t k) * (1ℚ - t))
               (shiftTerm t) per M) ⟩
    sumTo (shiftTerm t) M * ((1ℚ - t) * (1ℚ - t))
      ≈⟨ sym (sumTo-scale (shiftTerm t) ((1ℚ - t) * (1ℚ - t)) M) ⟩
    sumTo (λ k → shiftTerm t k * ((1ℚ - t) * (1ℚ - t))) M
      ≈⟨ sumTo-cong (λ k → shiftTerm t k * ((1ℚ - t) * (1ℚ - t)))
             (λ k → (geomTerm t k * ((1ℚ - t) * (1ℚ - t)))
                  + (qpow t k * ((1ℚ - t) * (1ℚ - t))))
             (λ k → shiftTerm-split t k ((1ℚ - t) * (1ℚ - t))) M ⟩
    sumTo (λ k → (geomTerm t k * ((1ℚ - t) * (1ℚ - t)))
               + (qpow t k * ((1ℚ - t) * (1ℚ - t)))) M
      ≈⟨ sumTo-add (λ k → geomTerm t k * ((1ℚ - t) * (1ℚ - t)))
                   (λ k → qpow t k * ((1ℚ - t) * (1ℚ - t))) M ⟩
    sumTo (λ k → geomTerm t k * ((1ℚ - t) * (1ℚ - t))) M
      + sumTo (λ k → qpow t k * ((1ℚ - t) * (1ℚ - t))) M
      ≈⟨ cong₂ _+_ (sumTo-scale (geomTerm t) ((1ℚ - t) * (1ℚ - t)) M)
                    (sumTo-scale (qpow t) ((1ℚ - t) * (1ℚ - t)) M) ⟩
    sumTo (geomTerm t) M * ((1ℚ - t) * (1ℚ - t))
      + sumTo (λ j → qpow t j) M * ((1ℚ - t) * (1ℚ - t))
      ≤⟨ +-mono-≤ (geom-weight t 0≤t t≤1 M) (qpow-two-gap t 0≤t t≤1 M) ⟩
    t + 1ℚ
  ≤∎
  where
  -- The shifted square contracts to the shifted weight under the gap.
  --
  -- 移位平方在间隙之下收缩到移位权重。
  per : (k : ℕ) → (shiftTerm t k * shiftTerm t k) * (1ℚ - t) ≤ shiftTerm t k
  per k = begin≤
      (shiftTerm t k * shiftTerm t k) * (1ℚ - t)
        ≈⟨ solve 2 (λ a x → ((a :* a) :* x) := (a :* (a :* x)))
             refl (shiftTerm t k) (1ℚ - t) ⟩
      shiftTerm t k * (shiftTerm t k * (1ℚ - t))
        ≤⟨ *-monoˡ-≤-nonNeg (shiftTerm t k)
             {{nonNegative (mul-nonNeg (0≤embed (suc k)) (qpow-nonNeg t 0≤t k))}}
             (qpow-weight-gap t 0≤t t≤1 k) ⟩
      shiftTerm t k * 1ℚ
        ≈⟨ *-identityʳ (shiftTerm t k) ⟩
      shiftTerm t k
    ≤∎

------------------------------------------------------------------------
-- The shifted linear weight is summable
--
-- 移位线性权可和

-- With the gap squared, the shifted linear weights accumulate to the base
-- plus the unit: the split feeds the plain weight and the bare power to
-- their respective bounds.
--
-- 乘上间隙的平方，移位线性权累积为底数加一：分解把朴素权与裸幂分别送进各自的界。
geom-shift-lin : (s : ℚ) (0≤s : 0ℚ ≤ s) (s≤1 : s ≤ 1ℚ) (M : ℕ)
               → sumTo (λ k → shiftTerm s k * ((1ℚ - s) * (1ℚ - s))) M ≤ s + 1ℚ
geom-shift-lin s 0≤s s≤1 M = begin≤
    sumTo (λ k → shiftTerm s k * ((1ℚ - s) * (1ℚ - s))) M
      ≈⟨ sumTo-cong (λ k → shiftTerm s k * ((1ℚ - s) * (1ℚ - s)))
             (λ k → (geomTerm s k * ((1ℚ - s) * (1ℚ - s)))
                  + (qpow s k * ((1ℚ - s) * (1ℚ - s))))
             (λ k → shiftTerm-split s k ((1ℚ - s) * (1ℚ - s))) M ⟩
    sumTo (λ k → (geomTerm s k * ((1ℚ - s) * (1ℚ - s)))
               + (qpow s k * ((1ℚ - s) * (1ℚ - s)))) M
      ≈⟨ sumTo-add (λ k → geomTerm s k * ((1ℚ - s) * (1ℚ - s)))
                   (λ k → qpow s k * ((1ℚ - s) * (1ℚ - s))) M ⟩
    sumTo (λ k → geomTerm s k * ((1ℚ - s) * (1ℚ - s))) M
      + sumTo (λ k → qpow s k * ((1ℚ - s) * (1ℚ - s))) M
      ≈⟨ cong₂ _+_ (sumTo-scale (geomTerm s) ((1ℚ - s) * (1ℚ - s)) M)
                    (sumTo-scale (qpow s) ((1ℚ - s) * (1ℚ - s)) M) ⟩
    sumTo (geomTerm s) M * ((1ℚ - s) * (1ℚ - s))
      + sumTo (λ j → qpow s j) M * ((1ℚ - s) * (1ℚ - s))
      ≤⟨ +-mono-≤ (geom-weight s 0≤s s≤1 M) (qpow-two-gap s 0≤s s≤1 M) ⟩
    s + 1ℚ
  ≤∎

------------------------------------------------------------------------
-- The shifted linear weight in the predecessor exponent
--
-- 前驱指数上的移位线性权

-- The predecessor exponent makes the index shift a plain sum identity:
-- the term added at the successor index is exactly the shifted weight.
--
-- 前驱指数把下标移位化为一则平凡的求和恒等式：后继下标新增的项恰是移位权。
shiftSum-id : (u : ℚ) (M : ℕ)
            → sumTo (λ j → embed j * qpow u (j ∸ 1)) (suc M)
              ≡ sumTo (shiftTerm u) M
shiftSum-id u zero = begin
    (0ℚ * qpow u 0) + (embed 1 * qpow u 0)
      ≡⟨ cong (_+ (embed 1 * qpow u 0)) (*-zeroˡ (qpow u 0)) ⟩
    0ℚ + (embed 1 * qpow u 0)
      ≡⟨ +-identityˡ (embed 1 * qpow u 0) ⟩
    embed 1 * qpow u 0
  ∎
shiftSum-id u (suc M) = begin
    sumTo (λ j → embed j * qpow u (j ∸ 1)) (suc (suc M))
      ≡⟨ cong (_+ (embed (suc (suc M)) * qpow u (suc M)))
             (shiftSum-id u M) ⟩
    sumTo (shiftTerm u) M + (embed (suc (suc M)) * qpow u (suc M))
      ≡⟨⟩
    sumTo (shiftTerm u) (suc M)
  ∎

-- The predecessor-exponent linear weights are summable by the gap
-- squared, with the base plus the unit as the bound.
--
-- 前驱指数的线性权可由间隙的平方求和，界为底数加一。
geom-lin-shift : (u : ℚ) (0≤u : 0ℚ ≤ u) (u≤1 : u ≤ 1ℚ) (M : ℕ)
               → sumTo (λ j → embed j * qpow u (j ∸ 1) * ((1ℚ - u) * (1ℚ - u))) M
                 ≤ u + 1ℚ
geom-lin-shift u 0≤u u≤1 zero = begin≤
    sumTo (λ j → embed j * qpow u (j ∸ 1) * ((1ℚ - u) * (1ℚ - u))) 0
      ≈⟨ z0 ⟩
    0ℚ
      ≈⟨ sym (+-identityˡ 0ℚ) ⟩
    0ℚ + 0ℚ
      ≤⟨ +-mono-≤ 0≤u 0≤1 ⟩
    u + 1ℚ
  ≤∎
  where
  z0 : sumTo (λ j → embed j * qpow u (j ∸ 1) * ((1ℚ - u) * (1ℚ - u))) 0 ≡ 0ℚ
  z0 = begin
      (0ℚ * qpow u 0) * ((1ℚ - u) * (1ℚ - u))
        ≡⟨ cong (_* ((1ℚ - u) * (1ℚ - u))) (*-zeroˡ (qpow u 0)) ⟩
      0ℚ * ((1ℚ - u) * (1ℚ - u))
        ≡⟨ *-zeroˡ ((1ℚ - u) * (1ℚ - u)) ⟩
      0ℚ
    ∎
geom-lin-shift u 0≤u u≤1 (suc M) = begin≤
    sumTo (λ j → embed j * qpow u (j ∸ 1) * ((1ℚ - u) * (1ℚ - u))) (suc M)
      ≈⟨ sumTo-scale (λ j → embed j * qpow u (j ∸ 1))
             ((1ℚ - u) * (1ℚ - u)) (suc M) ⟩
    sumTo (λ j → embed j * qpow u (j ∸ 1)) (suc M)
      * ((1ℚ - u) * (1ℚ - u))
      ≈⟨ cong (_* ((1ℚ - u) * (1ℚ - u))) (shiftSum-id u M) ⟩
    sumTo (shiftTerm u) M * ((1ℚ - u) * (1ℚ - u))
      ≈⟨ sym (sumTo-scale (shiftTerm u) ((1ℚ - u) * (1ℚ - u)) M) ⟩
    sumTo (λ k → shiftTerm u k * ((1ℚ - u) * (1ℚ - u))) M
      ≤⟨ geom-shift-lin u 0≤u u≤1 M ⟩
    u + 1ℚ
  ≤∎

------------------------------------------------------------------------
-- The linear part of the partial sums
--
-- 部分和的线性部

-- Summing the coefficient of the arctangent term at every layer, without
-- the base increment.
--
-- 逐层把反正切项的系数求和，不含底数增量。
linSum : ℚ → ℕ → ℚ
linSum q N = altSum (λ j → (embed (idx j) * qpow q (j +ℕ j)) * atanInv j) N

------------------------------------------------------------------------
-- The remainder of a single term
--
-- 单项的余项

-- One term of the smaller base over the larger one, minus the linear part
-- of that layer.
--
-- 小底数在大底数上的单项减去该层的线性部。
remTerm : ℚ → ℚ → ℕ → ℚ
remTerm q x j = (atanTerm x j - atanTerm q j) - lin2 q x j * atanInv j

------------------------------------------------------------------------
-- Splitting the difference of the two partial sums
--
-- 两个部分和之差的拆分

-- The difference of the two partial sums is the base increment times the
-- summed linear part plus the summed remainder. The two sums are split by
-- additivity, and the increment is pulled out of the linear one.
--
-- 两个部分和之差等于底数增量乘线性部之和，再加余项之和。两和由可加性
-- 拆开，增量则由线性那份提出。
atanAlt-split : (q x : ℚ) (N : ℕ)
              → altSum (λ j → atanTerm x j - atanTerm q j) N
                ≡ (x - q) * linSum q N + altSum (remTerm q x) N
atanAlt-split q x N = begin
    altSum (λ j → atanTerm x j - atanTerm q j) N
      ≡⟨ altSum-cong (λ j → atanTerm x j - atanTerm q j)
           (λ j → (x - q) * ((embed (idx j) * qpow q (j +ℕ j)) * atanInv j)
                  + remTerm q x j)
           per N ⟩
    altSum (λ j → (x - q) * ((embed (idx j) * qpow q (j +ℕ j)) * atanInv j)
                   + remTerm q x j) N
      ≡⟨ altSum-split
           (λ j → (x - q) * ((embed (idx j) * qpow q (j +ℕ j)) * atanInv j))
           (remTerm q x) N ⟩
    altSum (λ j → (x - q) * ((embed (idx j) * qpow q (j +ℕ j)) * atanInv j)) N
      + altSum (remTerm q x) N
      ≡⟨ cong (_+ altSum (remTerm q x) N)
           (altSum-scale (x - q)
              (λ j → (embed (idx j) * qpow q (j +ℕ j)) * atanInv j) N) ⟩
    (x - q) * linSum q N + altSum (remTerm q x) N
    ∎
  where
  -- The linear part and the remainder reassemble into the single term.
  --
  -- 线性部与余项重新拼回单项。
  per : (j : ℕ)
      → atanTerm x j - atanTerm q j
        ≡ (x - q) * ((embed (idx j) * qpow q (j +ℕ j)) * atanInv j)
          + remTerm q x j
  per j =
    solve 6 (λ d e p i a b →
        (a :- b)
      := ((d :* ((e :* p) :* i)) :+ ((a :- b) :- ((d :* (e :* p)) :* i))))
      refl (x - q) (embed (idx j)) (qpow q (j +ℕ j)) (atanInv j)
        (atanTerm x j) (atanTerm q j)

------------------------------------------------------------------------
-- The zeroth layer of the linear part
--
-- 线性部的第零层

-- At the zeroth layer the linear coefficient times the reciprocal is the
-- increment itself: the odd index is one and the zeroth power is one.
--
-- 第零层上线性系数乘其倒数即增量本身：奇下标为一，零次幂为一。
lin-zero : (q x : ℚ) → lin2 q x 0 * atanInv 0 ≡ x - q
lin-zero q x = begin
    lin2 q x 0 * atanInv 0
      ≡⟨ cong (λ z → ((x - q) * (embed (idx 0) * z)) * atanInv 0) (qpow-zero q) ⟩
    ((x - q) * (embed (idx 0) * 1ℚ)) * atanInv 0
      ≡⟨ cong (_* atanInv 0) (cong ((x - q) *_) (*-identityʳ (embed (idx 0)))) ⟩
    ((x - q) * embed (idx 0)) * atanInv 0
      ≡⟨ *-assoc (x - q) (embed (idx 0)) (atanInv 0) ⟩
    (x - q) * (embed (idx 0) * atanInv 0)
      ≡⟨ cong ((x - q) *_) (idx·inv≡1 0) ⟩
    (x - q) * 1ℚ
      ≡⟨ *-identityʳ (x - q) ⟩
    x - q
    ∎

------------------------------------------------------------------------
-- The zeroth remainder vanishes
--
-- 第零层余项为零

-- At the zeroth layer the term is its own linear part, so the remainder
-- collapses to zero. This is what lets the per-term bound, stated above
-- the first layer only, still cover the whole sum.
--
-- 第零层的单项即其线性部，故余项为零。逐项界只在第一层以上陈述，正是靠
-- 这一条才覆盖整个求和。
remTerm-zero : (q x : ℚ) → remTerm q x 0 ≡ 0ℚ
remTerm-zero q x = begin
    (atanTerm x 0 - atanTerm q 0) - lin2 q x 0 * atanInv 0
      ≡⟨ cong (λ z → (z - atanTerm q 0) - lin2 q x 0 * atanInv 0)
           (atanTerm-zero x) ⟩
    (x - atanTerm q 0) - lin2 q x 0 * atanInv 0
      ≡⟨ cong (λ z → (x - z) - lin2 q x 0 * atanInv 0) (atanTerm-zero q) ⟩
    (x - q) - lin2 q x 0 * atanInv 0
      ≡⟨ cong (λ z → (x - q) - z) (lin-zero q x) ⟩
    (x - q) - (x - q)
      ≡⟨ +-inverseʳ (x - q) ⟩
    0ℚ
    ∎

------------------------------------------------------------------------
-- The depth-uniform bound is nonnegative
--
-- 深度一致界非负

-- The bound is a product of nonnegative factors once the increment is.
--
-- 增量非负时，界是若干非负因子之积。
0≤bound2 : (q x : ℚ) (0≤q : 0ℚ ≤ q) (q≤x : q ≤ x) (n : ℕ)
         → 0ℚ ≤ bound2 q x n
0≤bound2 q x 0≤q q≤x n =
  mul-nonNeg (mul-nonNeg (0≤embed (suc n)) (0≤embed (suc n)))
    (mul-nonNeg (0≤diff q≤x)
      (mul-nonNeg (0≤diff q≤x) (qpow-nonNeg x (≤-trans 0≤q q≤x) n)))

------------------------------------------------------------------------
-- The summed remainder is bounded by the summed bound
--
-- 余项之和被界之和界定

-- The alternating sum of the remainders stays below the total of the
-- per-term bounds: the absolute value is pushed under a plain sum, and
-- the layer bounds are summed termwise.
--
-- 余项的交错和压在逐项界的总和之下：先取绝对值压到普通和，再逐层把界相加。
atanRem-abs : (q x : ℚ) (0≤q : 0ℚ ≤ q) (q≤x : q ≤ x) (N : ℕ) (1≤N : 1 ≤ℕ N)
            → ∣ altSum (remTerm q x) N ∣
              ≤ sumTo (λ j → bound2 q x ((j +ℕ j) ∸ 1) * atanInv j) (N ∸ 1)
atanRem-abs q x 0≤q q≤x N 1≤N = begin≤
    ∣ altSum (remTerm q x) N ∣
      ≈⟨ cong ∣_∣ (sym (altSum-cong (λ t → remTerm q x t - 0ℚ)
           (remTerm q x) drop N)) ⟩
    ∣ altSum (λ t → remTerm q x t - 0ℚ) N ∣
      ≤⟨ altSum-diff-abs (remTerm q x) (λ _ → 0ℚ) N 1≤N ⟩
    sumTo (λ t → ∣ remTerm q x t - 0ℚ ∣) (N ∸ 1)
      ≤⟨ sumTo-mono (λ t → ∣ remTerm q x t - 0ℚ ∣)
           (λ j → bound2 q x ((j +ℕ j) ∸ 1) * atanInv j) per (N ∸ 1) ⟩
    sumTo (λ j → bound2 q x ((j +ℕ j) ∸ 1) * atanInv j) (N ∸ 1)
  ≤∎
  where
  -- Subtracting zero leaves a rational unchanged.
  --
  -- 减去零不改变有理数。
  drop : (t : ℕ) → remTerm q x t - 0ℚ ≡ remTerm q x t
  drop t = +-identityʳ (remTerm q x t)

  -- The same rewriting under the absolute value.
  --
  -- 绝对值下的同一改写。
  drop-abs : (t : ℕ) → ∣ remTerm q x t - 0ℚ ∣ ≡ ∣ remTerm q x t ∣
  drop-abs t = cong ∣_∣ (drop t)

  -- The zeroth layer contributes nothing to the total.
  --
  -- 第零层对总和没有贡献。
  per-zero : ∣ remTerm q x 0 - 0ℚ ∣ ≤ bound2 q x ((0 +ℕ 0) ∸ 1) * atanInv 0
  per-zero =
    ≤-trans (≤-reflexive (begin
        ∣ remTerm q x 0 - 0ℚ ∣
          ≡⟨ drop-abs 0 ⟩
        ∣ remTerm q x 0 ∣
          ≡⟨ cong ∣_∣ (remTerm-zero q x) ⟩
        ∣ 0ℚ ∣
          ≡⟨ 0≤p⇒∣p∣≡p {0ℚ} ≤-refl ⟩
        0ℚ
        ∎))
      (mul-nonNeg (0≤bound2 q x 0≤q q≤x 0) (atanInv-nonNeg 0))

  per : (t : ℕ) → ∣ remTerm q x t - 0ℚ ∣
                  ≤ bound2 q x ((t +ℕ t) ∸ 1) * atanInv t
  per zero = per-zero
  per (suc k) =
    ≤-trans (≤-reflexive (drop-abs (suc k)))
      (atanTerm-rem2 q x 0≤q q≤x (suc k) (s≤s z≤n))

------------------------------------------------------------------------
-- The geometric weight of the remainder bound
--
-- 余项界的几何型权

-- The layer factor the squared increment multiplies: the squared even
-- index over the odd one, times the powers of the dominating base.
--
-- 增量平方所乘的层因子：偶下标平方比奇下标，再乘支配底数的幂。
remWeight : ℚ → ℕ → ℚ
remWeight t j =
  (embed (suc ((j +ℕ j) ∸ 1)) * embed (suc ((j +ℕ j) ∸ 1)))
    * qpow t ((j +ℕ j) ∸ 1) * atanInv j

-- The odd power at a successor layer is the even power of the square times the
-- base: this is what moves the layer weight onto the square of the base, so
-- that the geometric engine applies at `t * t`.
--
-- 后继层处的奇次幂等于平方的偶次幂乘底数：层权由此搬到底数的平方上，
-- 几何引擎才能作用在 `t * t` 上。
remPow-bridge : (t : ℚ) (k : ℕ)
              → qpow t ((suc k +ℕ suc k) ∸ 1) ≡ qpow (t * t) k * t
remPow-bridge t k = begin
  qpow t ((suc k +ℕ suc k) ∸ 1)   ≡⟨ cong (qpow t) (NP.+-suc k k) ⟩
  qpow t (suc (k +ℕ k))           ≡⟨ qpow-suc t (k +ℕ k) ⟩
  qpow t (k +ℕ k) * t             ≡⟨ cong (_* t) (sym (qpow-sq-mul t k)) ⟩
  qpow (t * t) k * t              ∎

-- The doubled successor index splits into two copies of the successor: the
-- weight of the remainder carries twice the successor index of the engine.
--
-- 加倍的 successor 下标拆成两份 successor：余项的权携带两份引擎的 successor 下标。
embed-dbl-suc : (k : ℕ) → embed (suc (suc (k +ℕ k))) ≡ embed (suc k) + embed (suc k)
embed-dbl-suc k =
  trans (cong embed (sym (dbl-add-suc k))) (embed-+-hom (suc k) (suc k))

-- The layer weight at a successor layer, in terms of the square of the base:
-- the odd power is split off into the even power times the base, so that the
-- geometric engine applies to the remaining factor.
--
-- 后继层处的层权改写成平方底数的形式：奇次幂拆成偶次幂乘底数，
-- 几何引擎因此可以作用在剩下的因子上。
remWeight-suc : (t : ℚ) (k : ℕ)
              → remWeight t (suc k)
                ≡ (embed (suc (suc (k +ℕ k))) * embed (suc (suc (k +ℕ k))))
                    * (qpow (t * t) k * t) * atanInv (suc k)
remWeight-suc t k = begin
  remWeight t (suc k)
    ≡⟨⟩
  (embed (suc ((suc k +ℕ suc k) ∸ 1)) * embed (suc ((suc k +ℕ suc k) ∸ 1)))
    * qpow t ((suc k +ℕ suc k) ∸ 1) * atanInv (suc k)
    ≡⟨ cong (λ w → (embed (suc ((suc k +ℕ suc k) ∸ 1))
                     * embed (suc ((suc k +ℕ suc k) ∸ 1))) * w * atanInv (suc k))
         (remPow-bridge t k) ⟩
  (embed (suc ((suc k +ℕ suc k) ∸ 1)) * embed (suc ((suc k +ℕ suc k) ∸ 1)))
    * (qpow (t * t) k * t) * atanInv (suc k)
    ≡⟨ cong (λ u → (embed (suc u) * embed (suc u))
                     * (qpow (t * t) k * t) * atanInv (suc k))
         (NP.+-suc k k) ⟩
  (embed (suc (suc (k +ℕ k))) * embed (suc (suc (k +ℕ k))))
    * (qpow (t * t) k * t) * atanInv (suc k)
  ∎

-- The layer weight of a successor layer in engine form: the doubled index
-- splits into two, the two copies read as twice the successor index, and the
-- squared shifted term stands in for the squared index times the power of the
-- square. The constant carried out is the square of two.
--
-- 后继层的层权化成引擎形：加倍下标拆成两份，两份读成两倍后继下标，
-- 再用移位项的平方替换「下标平方乘平方底数的幂」；提出来的常数是二的平方。
remWeight-shift : (t : ℚ) (k : ℕ)
                → remWeight t (suc k)
                  ≡ ((2ℚ * 2ℚ) * (shiftTerm t k * shiftTerm t k))
                      * (t * atanInv (suc k))
remWeight-shift t k = begin
  remWeight t (suc k)
    ≡⟨ remWeight-suc t k ⟩
  (embed (suc (suc (k +ℕ k))) * embed (suc (suc (k +ℕ k))))
    * (qpow (t * t) k * t) * atanInv (suc k)
    ≡⟨ cong (λ z → (z * z) * (qpow (t * t) k * t) * atanInv (suc k))
         (embed-dbl-suc k) ⟩
  ((embed (suc k) + embed (suc k)) * (embed (suc k) + embed (suc k)))
    * (qpow (t * t) k * t) * atanInv (suc k)
    ≡⟨ cong (λ a → (a * a) * (qpow (t * t) k * t) * atanInv (suc k))
         (sym (two-mul-add (embed (suc k)))) ⟩
  ((2ℚ * embed (suc k)) * (2ℚ * embed (suc k)))
    * (qpow (t * t) k * t) * atanInv (suc k)
    ≡⟨ solve 5 (λ c a q x i →
           ((((c :* a) :* (c :* a)) :* (q :* x)) :* i)
           := (((c :* c) :* ((a :* a) :* q)) :* (x :* i)))
         refl 2ℚ (embed (suc k)) (qpow (t * t) k) t (atanInv (suc k)) ⟩
  ((2ℚ * 2ℚ) * ((embed (suc k) * embed (suc k)) * qpow (t * t) k))
    * (t * atanInv (suc k))
    ≡⟨ cong (λ w → ((2ℚ * 2ℚ) * w) * (t * atanInv (suc k)))
         (sym (shiftTerm-sq t k)) ⟩
  ((2ℚ * 2ℚ) * (shiftTerm t k * shiftTerm t k)) * (t * atanInv (suc k))
  ∎

------------------------------------------------------------------------
-- Pulling the squared increment out of the summed bound
--
-- 从界之和中提出增量平方

-- The total of the layer bounds is the squared increment times the total
-- of the geometric weights: the base of the powers is replaced by the
-- dominating one, which only enlarges the sum.
--
-- 层界之和等于增量平方乘几何权之和：幂的底数换成支配底数，只会把和放大。
atanRem-factor : (q x t : ℚ) (0≤q : 0ℚ ≤ q) (q≤x : q ≤ x) (x≤t : x ≤ t) (N : ℕ)
               → sumTo (λ j → bound2 q x ((j +ℕ j) ∸ 1) * atanInv j) (N ∸ 1)
                 ≤ (sumTo (remWeight t) (N ∸ 1) * (x - q)) * (x - q)
atanRem-factor q x t 0≤q q≤x x≤t N = begin≤
    sumTo (λ j → bound2 q x ((j +ℕ j) ∸ 1) * atanInv j) (N ∸ 1)
      ≤⟨ sumTo-mono (λ j → bound2 q x ((j +ℕ j) ∸ 1) * atanInv j)
           (λ j → remWeight t j * (x - q) * (x - q)) per (N ∸ 1) ⟩
    sumTo (λ j → remWeight t j * (x - q) * (x - q)) (N ∸ 1)
      ≈⟨ sumTo-scale (λ j → remWeight t j * (x - q)) (x - q) (N ∸ 1) ⟩
    sumTo (λ j → remWeight t j * (x - q)) (N ∸ 1) * (x - q)
      ≈⟨ cong (_* (x - q)) (sumTo-scale (remWeight t) (x - q) (N ∸ 1)) ⟩
    (sumTo (remWeight t) (N ∸ 1) * (x - q)) * (x - q)
  ≤∎
  where
  -- The layer count that the remainder of the single term uses.
  --
  -- 单项余项所用的层数。
  nOf : ℕ → ℕ
  nOf j = (j +ℕ j) ∸ 1

  -- The base is nonnegative.
  --
  -- 底数非负。
  0≤x : 0ℚ ≤ x
  0≤x = ≤-trans 0≤q q≤x

  -- The weight-free part the powers multiply.
  --
  -- 幂所乘的、不含幂的部分。
  C : ℕ → ℚ
  C j = ((embed (suc (nOf j)) * embed (suc (nOf j))) * atanInv j)
          * ((x - q) * (x - q))

  0≤C : (j : ℕ) → 0ℚ ≤ C j
  0≤C j =
    mul-nonNeg
      (mul-nonNeg (mul-nonNeg (0≤embed (suc (nOf j))) (0≤embed (suc (nOf j))))
        (atanInv-nonNeg j))
      (mul-nonNeg (0≤diff q≤x) (0≤diff q≤x))

  -- The single bound splits into the power and the weight-free part.
  --
  -- 单个界拆成幂与不含幂的部分。
  open- : (j : ℕ) → bound2 q x (nOf j) * atanInv j
                     ≡ qpow x (nOf j) * C j
  open- j =
    solve 4 (λ A Qx Iv D →
        (((A :* A) :* (D :* (D :* Qx))) :* Iv)
      := (Qx :* (((A :* A) :* Iv) :* (D :* D))))
      refl (embed (suc (nOf j))) (qpow x (nOf j)) (atanInv j) (x - q)

  -- The larger base reassembles the geometric weight.
  --
  -- 较大底数处重新拼成几何权。
  close : (j : ℕ) → qpow t (nOf j) * C j
                     ≡ remWeight t j * (x - q) * (x - q)
  close j =
    solve 4 (λ A Qt Iv D →
        (Qt :* (((A :* A) :* Iv) :* (D :* D)))
      := (((A :* A) :* Qt :* Iv) :* D) :* D)
      refl (embed (suc (nOf j))) (qpow t (nOf j)) (atanInv j) (x - q)

  -- Layerwise, only the base of the powers is enlarged.
  --
  -- 逐层而看，只有幂的底数被放大。
  per : (j : ℕ) → bound2 q x (nOf j) * atanInv j
                  ≤ remWeight t j * (x - q) * (x - q)
  per j = begin≤
      bound2 q x (nOf j) * atanInv j
        ≈⟨ open- j ⟩
      qpow x (nOf j) * C j
        ≤⟨ *-mono-≤-nonNeg (qpow-nonNeg x 0≤x (nOf j))
             (qpow-mono x t 0≤x x≤t (nOf j)) (0≤C j) (≤-refl {C j}) ⟩
      qpow t (nOf j) * C j
        ≈⟨ close j ⟩
      remWeight t j * (x - q) * (x - q)
    ≤∎
