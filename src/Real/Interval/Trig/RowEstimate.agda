------------------------------------------------------------------------
-- Row estimates: shifts, convolution bounds and cosine ceilings
--
-- 行估计：移位、卷积界与余弦上界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.RowEstimate where

open import Data.Nat using (_<_; _∸_; suc; s≤s; zero; z≤n; ℕ)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
open import Data.Nat.Properties as NP using (≤-pred)
open import Data.Rational using (-_; 0ℚ; 1ℚ; _*_; _+_; _≤_; ℚ)
open import Data.Rational.Properties using
  (*-assoc; *-comm; *-identityʳ; *-identityˡ; +-assoc; +-comm; +-identityˡ
  ; +-mono-≤; neg-distribˡ-*; ≤-refl; ≤-reflexive; ≤-trans)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; module ≡-Reasoning; refl; sym; trans)
open ≡-Reasoning

open import Base.RationalRing using (+interchange; cancel-add)
open import Real using
  (0≤embed; 2ℚ; embed; embed-*-hom; embed-+-hom; embed-mono-≤)
open import Real.Interval.Atan.Core using (altSum; altSum-cong; altSum-suc; sign)
open import Real.Interval.Exp.Factorial using (invProd; prod; prod-invProd)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; le-plus)
open import Real.Interval.Rational using (powQ)
open import Real.Interval.Reasoning using (_≈⟨_⟩_; _≤∎; _≤⟨_⟩_; begin≤_)
open import Real.Interval.Series.Bounds using
  (geom; geom-le; geom-nonNeg; le-self-add)
open import Real.Interval.Trig.Coeff using (coef; conv; nsumQ)
open import Real.Interval.Trig.CosConv using (conv-prod; dbl-idx; sum-embed)
open import Real.Interval.Trig.Double using (odd-sum)
open import Real.Interval.Trig.Order using (cosAbs-zero≡1)
open import Real.Interval.Trig.ParitySum using (E; O; bc; dbl; even-odd)
open import Real.Interval.Trig.RowConv using (cosAbs-dbl; sinAbs-dbl)
open import Real.Interval.Trig.SinConv using (scoef-term)
open import Real.Interval.Trig.Step using (powQ-add)
open import Real.Interval.Trig.SumShift using
  (nsumQ-add; nsumQ-cong; nsumQ-head; nsumQ-mul; nsumQ-prefix)
open import Real.Interval.Trig.SumSquare using
  (altSum-mul-diag; convRow; nsumQ-mono-≤; nsumQ-mulˡ; nsumQ-nonNeg; up-term)
open import Real.Interval.Trig.Term using
  (cosAbs; cosAbs-geo-three; cosAbs-nonNeg; cosAbs-one≤two; cosAbs-tail-dec
  ; sinAbs)
open import Real.IntervalEquiv using (recipPow2)

-- The power of one is one at every exponent.
--
-- 一的所有幂次均为一。
powQ-one : (k : ℕ) → powQ 1ℚ k ≡ 1ℚ
powQ-one zero    = refl
powQ-one (suc k) = trans (*-identityˡ (powQ 1ℚ k)) (powQ-one k)

------------------------------------------------------------------------
-- The rows at the unit point
--
-- 单位点处的行

-- At the unit point the cosine coefficient is the reciprocal factorial.
--
-- 在单位点，余弦系数即阶乘倒数。
cosAbs-one : (n : ℕ) → cosAbs 1ℚ n ≡ invProd (dbl n)
cosAbs-one n = begin
  cosAbs 1ℚ n
    ≡⟨ cosAbs-dbl 1ℚ n ⟩
  powQ 1ℚ (dbl n) * invProd (dbl n)
    ≡⟨ cong (λ z → z * invProd (dbl n)) (powQ-one (dbl n)) ⟩
  1ℚ * invProd (dbl n)
    ≡⟨ *-identityˡ (invProd (dbl n)) ⟩
  invProd (dbl n) ∎

-- At the unit point the sine coefficient is the reciprocal factorial at
-- the odd index.
--
-- 在单位点，正弦系数即奇下标处的阶乘倒数。
sinAbs-one : (k : ℕ) → sinAbs 1ℚ k ≡ invProd (suc (dbl k))
sinAbs-one k = begin
  sinAbs 1ℚ k
    ≡⟨ sinAbs-dbl 1ℚ k ⟩
  powQ 1ℚ (suc (dbl k)) * invProd (suc (dbl k))
    ≡⟨ cong (λ z → z * invProd (suc (dbl k))) (powQ-one (suc (dbl k))) ⟩
  1ℚ * invProd (suc (dbl k))
    ≡⟨ *-identityˡ (invProd (suc (dbl k))) ⟩
  invProd (suc (dbl k)) ∎

------------------------------------------------------------------------
-- The rows times the factorial
--
-- 行乘阶乘

-- One summand of the sine row against the doubled factorial.
--
-- 正弦行的单个和项对加倍阶乘。
sin-term : (m i : ℕ) → i < suc m
         → sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i) * prod (dbl (suc m))
           ≡ embed (bc (dbl (suc m)) (suc (dbl i)))
sin-term m i i< =
  trans (cong (λ z → z * prod (dbl (suc m)))
              (cong₂ _*_ (sinAbs-one i) (sinAbs-one (m ∸ i))))
        (scoef-term i m (≤-pred i<))

-- The sine row times the doubled factorial is the odd half sum.
--
-- 正弦行乘加倍阶乘等于奇半和。
sinRow-prod : (m : ℕ)
            → nsumQ (λ i → sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i)) (suc m)
              * prod (dbl (suc m)) ≡ embed (O (suc m))
sinRow-prod m = begin
  nsumQ (λ i → sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i)) (suc m) * prod (dbl (suc m))
    ≡⟨ sym (nsumQ-mul (λ i → sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i))
                      (prod (dbl (suc m))) (suc m)) ⟩
  nsumQ (λ i → sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i) * prod (dbl (suc m))) (suc m)
    ≡⟨ nsumQ-cong (λ i → sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i) * prod (dbl (suc m)))
                  (λ i → embed (bc (dbl (suc m)) (suc (dbl i))))
                  (suc m)
                  (λ i i< → sin-term m i i<) ⟩
  nsumQ (λ i → embed (bc (dbl (suc m)) (suc (dbl i)))) (suc m)
    ≡⟨ sym (sum-embed (λ i → bc (dbl (suc m)) (suc (dbl i))) (suc m)) ⟩
  embed (O (suc m)) ∎

-- The cosine row is the convolution sum at the doubled indices.
--
-- 余弦行即加倍指标处的卷积和。
cos-row-eq : (m : ℕ)
           → nsumQ (λ i → cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i)) (suc m) ≡ conv m
cos-row-eq m =
  nsumQ-cong (λ i → cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i))
             (λ i → coef (dbl i) (dbl (m ∸ i)))
             (suc m)
             (λ i _ → cong₂ _*_ (cosAbs-one i) (cosAbs-one (m ∸ i)))

-- A factor cancels against its reciprocal factorial.
--
-- 因子与其阶乘倒数相消。
cancel-prod : (a b : ℚ) (k : ℕ) → a * prod k ≡ b * prod k → a ≡ b
cancel-prod a b k e = begin
  a
    ≡⟨ sym (*-identityʳ a) ⟩
  a * 1ℚ
    ≡⟨ cong (a *_) (sym (prod-invProd k)) ⟩
  a * (prod k * invProd k)
    ≡⟨ sym (*-assoc a (prod k) (invProd k)) ⟩
  a * prod k * invProd k
    ≡⟨ cong (_* invProd k) e ⟩
  b * prod k * invProd k
    ≡⟨ *-assoc b (prod k) (invProd k) ⟩
  b * (prod k * invProd k)
    ≡⟨ cong (b *_) (prod-invProd k) ⟩
  b * 1ℚ
    ≡⟨ *-identityʳ b ⟩
  b ∎

-- The sine row and the cosine row at the next index agree.
--
-- 正弦行与下一指标的余弦行相同。
rowShift : (m : ℕ)
         → convRow (sinAbs 1ℚ) (sinAbs 1ℚ) m
           ≡ convRow (cosAbs 1ℚ) (cosAbs 1ℚ) (suc m)
rowShift m = cancel-prod _ _ (dbl (suc m)) (begin
  nsumQ (λ i → sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i)) (suc m) * prod (dbl (suc m))
    ≡⟨ sinRow-prod m ⟩
  embed (O (suc m))
    ≡⟨ cong embed (sym (even-odd m)) ⟩
  embed (E (suc m))
    ≡⟨ sym (conv-prod (suc m)) ⟩
  conv (suc m) * prod (dbl (suc m))
    ≡⟨ sym (cong (_* prod (dbl (suc m))) (cos-row-eq (suc m))) ⟩
  nsumQ (λ i → cosAbs 1ℚ i * cosAbs 1ℚ (suc m ∸ i)) (suc (suc m))
      * prod (dbl (suc m)) ∎)

-- A cosine coefficient at any point is its power times the unit row.
--
-- 任意点的余弦系数等于其幂乘单位行。
cosAbs-scale : (q : ℚ) (i : ℕ) → cosAbs q i ≡ powQ q (dbl i) * cosAbs 1ℚ i
cosAbs-scale q i = begin
  cosAbs q i
    ≡⟨ cosAbs-dbl q i ⟩
  powQ q (dbl i) * invProd (dbl i)
    ≡⟨ cong (powQ q (dbl i) *_) (sym (cosAbs-one i)) ⟩
  powQ q (dbl i) * cosAbs 1ℚ i ∎

-- A sine coefficient at any point is its power times the unit row.
--
-- 任意点的正弦系数等于其幂乘单位行。
sinAbs-scale : (q : ℚ) (i : ℕ)
             → sinAbs q i ≡ powQ q (suc (dbl i)) * sinAbs 1ℚ i
sinAbs-scale q i = begin
  sinAbs q i
    ≡⟨ sinAbs-dbl q i ⟩
  powQ q (suc (dbl i)) * invProd (suc (dbl i))
    ≡⟨ cong (powQ q (suc (dbl i)) *_) (sym (sinAbs-one i)) ⟩
  powQ q (suc (dbl i)) * sinAbs 1ℚ i ∎

------------------------------------------------------------------------
-- Scaling the rows by the power
--
-- 用幂缩放行

-- Two products of a power and a term reorder.
--
-- 两项幂与项的乘积重排。
swap4 : (a b c d : ℚ) → (a * c) * (b * d) ≡ (a * b) * (c * d)
swap4 a b c d = begin
  (a * c) * (b * d)
    ≡⟨ *-assoc a c (b * d) ⟩
  a * (c * (b * d))
    ≡⟨ cong (a *_) (sym (*-assoc c b d)) ⟩
  a * (c * b * d)
    ≡⟨ cong (λ z → a * (z * d)) (*-comm c b) ⟩
  a * (b * c * d)
    ≡⟨ cong (a *_) (*-assoc b c d) ⟩
  a * (b * (c * d))
    ≡⟨ sym (*-assoc a b (c * d)) ⟩
  a * b * (c * d) ∎

-- A cosine summand scales by the doubled index power.
--
-- 余弦和项按加倍指标的幂缩放。
cos-term-scale : (q : ℚ) (m i : ℕ) → i < suc m
               → cosAbs q i * cosAbs q (m ∸ i)
                 ≡ powQ q (dbl m) * (cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i))
cos-term-scale q m i i< = begin
  cosAbs q i * cosAbs q (m ∸ i)
    ≡⟨ cong₂ _*_ (cosAbs-scale q i) (cosAbs-scale q (m ∸ i)) ⟩
  (powQ q (dbl i) * cosAbs 1ℚ i) * (powQ q (dbl (m ∸ i)) * cosAbs 1ℚ (m ∸ i))
    ≡⟨ swap4 (powQ q (dbl i)) (powQ q (dbl (m ∸ i))) (cosAbs 1ℚ i) (cosAbs 1ℚ (m ∸ i)) ⟩
  (powQ q (dbl i) * powQ q (dbl (m ∸ i))) * (cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i))
    ≡⟨ cong (_* (cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i)))
            (sym (powQ-add q (dbl i) (dbl (m ∸ i)))) ⟩
  powQ q (dbl i +ℕ dbl (m ∸ i)) * (cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i))
    ≡⟨ cong (λ z → powQ q z * (cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i))) (dbl-idx i m (≤-pred i<)) ⟩
  powQ q (dbl m) * (cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i)) ∎

-- A sine summand scales by the doubled successor index power.
--
-- 正弦和项按加倍后继指标的幂缩放。
sin-term-scale : (q : ℚ) (m i : ℕ) → i < suc m
               → sinAbs q i * sinAbs q (m ∸ i)
                 ≡ powQ q (dbl (suc m)) * (sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i))
sin-term-scale q m i i< = begin
  sinAbs q i * sinAbs q (m ∸ i)
    ≡⟨ cong₂ _*_ (sinAbs-scale q i) (sinAbs-scale q (m ∸ i)) ⟩
  (powQ q (suc (dbl i)) * sinAbs 1ℚ i)
    * (powQ q (suc (dbl (m ∸ i))) * sinAbs 1ℚ (m ∸ i))
    ≡⟨ swap4 (powQ q (suc (dbl i))) (powQ q (suc (dbl (m ∸ i))))
             (sinAbs 1ℚ i) (sinAbs 1ℚ (m ∸ i)) ⟩
  (powQ q (suc (dbl i)) * powQ q (suc (dbl (m ∸ i))))
    * (sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i))
    ≡⟨ cong (_* (sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i)))
            (sym (powQ-add q (suc (dbl i)) (suc (dbl (m ∸ i))))) ⟩
  powQ q (suc (dbl i) +ℕ suc (dbl (m ∸ i)))
    * (sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i))
    ≡⟨ cong (λ z → powQ q z * (sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i)))
            (odd-sum i m (≤-pred i<)) ⟩
  powQ q (dbl (suc m)) * (sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i)) ∎

-- The cosine row scales by the doubled power.
--
-- 余弦行按加倍幂缩放。
cosRow-scale : (q : ℚ) (m : ℕ)
             → convRow (cosAbs q) (cosAbs q) m
               ≡ powQ q (dbl m) * convRow (cosAbs 1ℚ) (cosAbs 1ℚ) m
cosRow-scale q m = begin
  convRow (cosAbs q) (cosAbs q) m
    ≡⟨ nsumQ-cong (λ i → cosAbs q i * cosAbs q (m ∸ i))
                  (λ i → powQ q (dbl m) * (cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i)))
                  (suc m)
                  (λ i i< → cos-term-scale q m i i<) ⟩
  nsumQ (λ i → powQ q (dbl m) * (cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i))) (suc m)
    ≡⟨ nsumQ-cong (λ i → powQ q (dbl m) * (cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i)))
                  (λ i → (cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i)) * powQ q (dbl m))
                  (suc m)
                  (λ i _ → *-comm (powQ q (dbl m)) (cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i))) ⟩
  nsumQ (λ i → (cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i)) * powQ q (dbl m)) (suc m)
    ≡⟨ nsumQ-mul (λ i → cosAbs 1ℚ i * cosAbs 1ℚ (m ∸ i)) (powQ q (dbl m)) (suc m) ⟩
  convRow (cosAbs 1ℚ) (cosAbs 1ℚ) m * powQ q (dbl m)
    ≡⟨ *-comm (convRow (cosAbs 1ℚ) (cosAbs 1ℚ) m) (powQ q (dbl m)) ⟩
  powQ q (dbl m) * convRow (cosAbs 1ℚ) (cosAbs 1ℚ) m ∎

-- The sine row scales by the doubled successor power.
--
-- 正弦行按加倍后继幂缩放。
sinRow-scale : (q : ℚ) (m : ℕ)
             → convRow (sinAbs q) (sinAbs q) m
               ≡ powQ q (dbl (suc m)) * convRow (sinAbs 1ℚ) (sinAbs 1ℚ) m
sinRow-scale q m = begin
  convRow (sinAbs q) (sinAbs q) m
    ≡⟨ nsumQ-cong (λ i → sinAbs q i * sinAbs q (m ∸ i))
                  (λ i → powQ q (dbl (suc m)) * (sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i)))
                  (suc m)
                  (λ i i< → sin-term-scale q m i i<) ⟩
  nsumQ (λ i → powQ q (dbl (suc m)) * (sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i))) (suc m)
    ≡⟨ nsumQ-cong (λ i → powQ q (dbl (suc m)) * (sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i)))
                  (λ i → (sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i)) * powQ q (dbl (suc m)))
                  (suc m)
                  (λ i _ → *-comm (powQ q (dbl (suc m))) (sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i))) ⟩
  nsumQ (λ i → (sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i)) * powQ q (dbl (suc m))) (suc m)
    ≡⟨ nsumQ-mul (λ i → sinAbs 1ℚ i * sinAbs 1ℚ (m ∸ i)) (powQ q (dbl (suc m))) (suc m) ⟩
  convRow (sinAbs 1ℚ) (sinAbs 1ℚ) m * powQ q (dbl (suc m))
    ≡⟨ *-comm (convRow (sinAbs 1ℚ) (sinAbs 1ℚ) m) (powQ q (dbl (suc m))) ⟩
  powQ q (dbl (suc m)) * convRow (sinAbs 1ℚ) (sinAbs 1ℚ) m ∎

-- The two rows agree at every point.
--
-- 两行在任意点相同。
rowShift-q : (q : ℚ) (m : ℕ)
           → convRow (sinAbs q) (sinAbs q) m ≡ convRow (cosAbs q) (cosAbs q) (suc m)
rowShift-q q m = begin
  convRow (sinAbs q) (sinAbs q) m
    ≡⟨ sinRow-scale q m ⟩
  powQ q (dbl (suc m)) * convRow (sinAbs 1ℚ) (sinAbs 1ℚ) m
    ≡⟨ cong (powQ q (dbl (suc m)) *_) (rowShift m) ⟩
  powQ q (dbl (suc m)) * convRow (cosAbs 1ℚ) (cosAbs 1ℚ) (suc m)
    ≡⟨ sym (cosRow-scale q (suc m)) ⟩
  convRow (cosAbs q) (cosAbs q) (suc m) ∎

-- The scaled cosine row times the factorial is the power times the even half.
--
-- 缩放后的余弦行乘阶乘以幂乘偶半。
cosRow-prod-q : (q : ℚ) (m : ℕ)
              → convRow (cosAbs q) (cosAbs q) m * prod (dbl m)
                ≡ powQ q (dbl m) * embed (E m)
cosRow-prod-q q m = begin
  convRow (cosAbs q) (cosAbs q) m * prod (dbl m)
    ≡⟨ cong (_* prod (dbl m)) (cosRow-scale q m) ⟩
  (powQ q (dbl m) * convRow (cosAbs 1ℚ) (cosAbs 1ℚ) m) * prod (dbl m)
    ≡⟨ *-assoc (powQ q (dbl m)) (convRow (cosAbs 1ℚ) (cosAbs 1ℚ) m) (prod (dbl m)) ⟩
  powQ q (dbl m) * (convRow (cosAbs 1ℚ) (cosAbs 1ℚ) m * prod (dbl m))
    ≡⟨ cong (powQ q (dbl m) *_) (trans (cong (_* prod (dbl m)) (cos-row-eq m)) (conv-prod m)) ⟩
  powQ q (dbl m) * embed (E m) ∎

-- The scaled sine row times the factorial is the power times the odd half.
--
-- 缩放后的正弦行乘阶乘以幂乘奇半。
sinRow-prod-q : (q : ℚ) (m : ℕ)
              → convRow (sinAbs q) (sinAbs q) m * prod (dbl (suc m))
                ≡ powQ q (dbl (suc m)) * embed (O (suc m))
sinRow-prod-q q m = begin
  convRow (sinAbs q) (sinAbs q) m * prod (dbl (suc m))
    ≡⟨ cong (_* prod (dbl (suc m))) (sinRow-scale q m) ⟩
  (powQ q (dbl (suc m)) * convRow (sinAbs 1ℚ) (sinAbs 1ℚ) m) * prod (dbl (suc m))
    ≡⟨ *-assoc (powQ q (dbl (suc m))) (convRow (sinAbs 1ℚ) (sinAbs 1ℚ) m) (prod (dbl (suc m))) ⟩
  powQ q (dbl (suc m)) * (convRow (sinAbs 1ℚ) (sinAbs 1ℚ) m * prod (dbl (suc m)))
    ≡⟨ cong (powQ q (dbl (suc m)) *_) (sinRow-prod m) ⟩
  powQ q (dbl (suc m)) * embed (O (suc m)) ∎

-- The cosine row at the next index reads back as the sine row.
--
-- 下一指标的余弦行读回为正弦行。
cosRow-sinRow : (q : ℚ) (m : ℕ)
              → convRow (cosAbs q) (cosAbs q) (suc m) ≡ convRow (sinAbs q) (sinAbs q) m
cosRow-sinRow q m = sym (rowShift-q q m)

-- Reversing the order of a finite sum leaves its value unchanged.
--
-- 有限和逆序后其值不变。
nsumQ-rev : (f : ℕ → ℚ) (k : ℕ)
          → nsumQ (λ i → f (k ∸ i)) (suc k) ≡ nsumQ f (suc k)
nsumQ-rev f zero = refl
nsumQ-rev f (suc k) =
  begin
    nsumQ (λ i → f (suc k ∸ i)) (suc (suc k))
      ≡⟨ nsumQ-head (λ i → f (suc k ∸ i)) (suc k) ⟩
    f (suc k) + nsumQ (λ i → f (k ∸ i)) (suc k)
      ≡⟨ cong (f (suc k) +_) (nsumQ-rev f k) ⟩
    f (suc k) + nsumQ f (suc k)
      ≡⟨ +-comm (f (suc k)) (nsumQ f (suc k)) ⟩
    nsumQ f (suc (suc k))
      ∎

------------------------------------------------------------------------
-- Arithmetic helpers
--
-- 算术辅助

-- If the subtrahend and the gap stay inside the total, the gap stays
-- inside the difference.
--
-- 减数与间距之和不超过总数时，间距不超过差。
le-∸ : (i h k : ℕ) → i +ℕ h ≤ℕ k → h ≤ℕ k ∸ i
le-∸ i h k le =
  NP.≤-trans (NP.≤-reflexive (sym (NP.m+n∸m≡n i h)))
             (NP.∸-mono le (NP.≤-refl {i}))

-- The gap stays inside the difference once the doubled gap does.
--
-- 双倍间距落在总数内时，间距落在差内。
gap-in : (h i k : ℕ) → i ≤ℕ suc h → suc h +ℕ suc h ≤ℕ k → suc h ≤ℕ k ∸ i
gap-in h i k i≤sh 2h≤k =
  le-∸ i (suc h) k
    (NP.≤-trans (NP.+-mono-≤ i≤sh (NP.≤-refl {suc h})) 2h≤k)

-- Case analysis on a sum of two propositions.
--
-- 对两个命题之和作分情况。
case-⊎ : (C : Set) → (∀ {A B : Set} → (A → C) → (B → C) → A ⊎ B → C)
case-⊎ C f g (inj₁ a) = f a
case-⊎ C f g (inj₂ b) = g b

-- A product grows when its left factor grows.
--
-- 左因子增大则积增大。
mul-mono-l : (x x' y : ℚ) → 0ℚ ≤ x → 0ℚ ≤ y → x ≤ x' → x * y ≤ x' * y
mul-mono-l x x' y 0≤x 0≤y p =
  *-mono-≤-nonNeg {a = x} {a' = x'} {b = y} {b' = y} 0≤x p 0≤y ≤-refl

-- A product grows when its right factor grows.
--
-- 右因子增大则积增大。
mul-mono-r : (x y y' : ℚ) → 0ℚ ≤ x → 0ℚ ≤ y → y ≤ y' → x * y ≤ x * y'
mul-mono-r x y y' 0≤x 0≤y q =
  *-mono-≤-nonNeg {a = x} {a' = x} {b = y} {b' = y'} 0≤x ≤-refl 0≤y q

------------------------------------------------------------------------
-- Monotonicity from the first index
--
-- 自首下标起的单调性

-- A sequence decreasing at every index at least one decreases along the
-- whole tail.
--
-- 自下标一起处处递减的序列沿整条尾部递减。
mono-tail : (a : ℕ → ℚ) (dec : ∀ j → a (suc (suc j)) ≤ a (suc j))
          → (n d : ℕ) → a (suc (n +ℕ d)) ≤ a (suc n)
mono-tail a dec n zero = ≤-reflexive (cong a (cong suc (NP.+-identityʳ n)))
mono-tail a dec n (suc d) =
  begin≤
    a (suc (n +ℕ suc d))
  ≤⟨ ≤-reflexive (cong a (cong suc (NP.+-suc n d))) ⟩
    a (suc (suc (n +ℕ d)))
  ≤⟨ dec (n +ℕ d) ⟩
    a (suc (n +ℕ d))
  ≤⟨ mono-tail a dec n d ⟩
    a (suc n)
  ≤∎

-- The tail is bounded by its first entry.
--
-- 尾部由其首项界住。
a-mono : (a : ℕ → ℚ) (dec : ∀ j → a (suc (suc j)) ≤ a (suc j))
       → (h i : ℕ) → suc h ≤ℕ i → a i ≤ a (suc h)
a-mono a dec h i sh≤i =
  ≤-trans (≤-reflexive (cong a (sym (NP.m+[n∸m]≡n sh≤i))))
          (mono-tail a dec h (i ∸ suc h))

------------------------------------------------------------------------
-- The pointwise factor bound
--
-- 逐点因子界

-- A product whose indices add up past twice the gap index is bounded by
-- the gap entry times the sum of the two factors.
--
-- 指标之和超过间距下标两倍的两个因子之积，由间距项乘以两因子之和界住。
factor-hi : (a : ℕ → ℚ) (dec : ∀ j → a (suc (suc j)) ≤ a (suc j))
            (0≤a : ∀ j → 0ℚ ≤ a j) (k h i : ℕ) (sh≤i : suc h ≤ℕ i)
          → a i * a (k ∸ i) ≤ a (suc h) * (a i + a (k ∸ i))
factor-hi a dec 0≤a k h i sh≤i =
  ≤-trans
    (mul-mono-l (a i) (a (suc h)) (a (k ∸ i)) (0≤a i) (0≤a (k ∸ i))
      (a-mono a dec h i sh≤i))
    (mul-mono-r (a (suc h)) (a (k ∸ i)) (a i + a (k ∸ i)) (0≤a (suc h)) (0≤a (k ∸ i))
      (≤-trans (le-plus (a (k ∸ i)) (a i) (0≤a i))
        (≤-reflexive (+-comm (a (k ∸ i)) (a i)))))

-- The same bound when the second index is the large one.
--
-- 第二个指标较大时同一界成立。
factor-lo : (a : ℕ → ℚ) (dec : ∀ j → a (suc (suc j)) ≤ a (suc j))
            (0≤a : ∀ j → 0ℚ ≤ a j) (k h i : ℕ)
            (2h≤k : suc h +ℕ suc h ≤ℕ k) (i≤sh : i ≤ℕ suc h)
          → a i * a (k ∸ i) ≤ a (suc h) * (a i + a (k ∸ i))
factor-lo a dec 0≤a k h i 2h≤k i≤sh =
  begin≤
    a i * a (k ∸ i)
  ≤⟨ mul-mono-r (a i) (a (k ∸ i)) (a (suc h)) (0≤a i) (0≤a (k ∸ i))
       (a-mono a dec h (k ∸ i) (gap-in h i k i≤sh 2h≤k)) ⟩
    a i * a (suc h)
  ≤⟨ ≤-reflexive (*-comm (a i) (a (suc h))) ⟩
    a (suc h) * a i
  ≤⟨ mul-mono-r (a (suc h)) (a i) (a i + a (k ∸ i)) (0≤a (suc h)) (0≤a i)
       (le-self-add (0≤a (k ∸ i))) ⟩
    a (suc h) * (a i + a (k ∸ i))
  ≤∎

-- Every pair of indices summing past twice the gap has one large index.
--
-- 指标之和超过间距两倍的每一对指标中总有一个大指标。
factor-le : (a : ℕ → ℚ) (dec : ∀ j → a (suc (suc j)) ≤ a (suc j))
            (0≤a : ∀ j → 0ℚ ≤ a j) (k h i : ℕ)
            (2h≤k : suc h +ℕ suc h ≤ℕ k)
          → a i * a (k ∸ i) ≤ a (suc h) * (a i + a (k ∸ i))
factor-le a dec 0≤a k h i 2h≤k =
  case-⊎ (a i * a (k ∸ i) ≤ a (suc h) * (a i + a (k ∸ i)))
    (λ sh≤i → factor-hi a dec 0≤a k h i sh≤i)
    (λ i≤sh → factor-lo a dec 0≤a k h i 2h≤k i≤sh)
    (NP.≤-total (suc h) i)

------------------------------------------------------------------------
-- The convolution row bound
--
-- 卷积行的界

-- A convolution row is bounded by twice the gap entry times the row sum.
--
-- 卷积行由间距项与行和之积的两倍界住。
conv-row-le : (a : ℕ → ℚ) (dec : ∀ j → a (suc (suc j)) ≤ a (suc j))
              (0≤a : ∀ j → 0ℚ ≤ a j) (k h : ℕ)
              (2h≤k : suc h +ℕ suc h ≤ℕ k)
            → convRow a a k
              ≤ a (suc h) * (nsumQ a (suc k) + nsumQ a (suc k))
conv-row-le a dec 0≤a k h 2h≤k =
  ≤-trans
    (nsumQ-mono-≤ (λ i → a i * a (k ∸ i))
      (λ i → a (suc h) * (a i + a (k ∸ i))) (suc k)
      (λ i _ → factor-le a dec 0≤a k h i 2h≤k))
    (≤-reflexive
      (begin
        nsumQ (λ i → a (suc h) * (a i + a (k ∸ i))) (suc k)
          ≡⟨ nsumQ-mulˡ (a (suc h)) (λ i → a i + a (k ∸ i)) (suc k) ⟩
        a (suc h) * nsumQ (λ i → a i + a (k ∸ i)) (suc k)
          ≡⟨ cong (a (suc h) *_)
               (nsumQ-add (λ i → a i) (λ i → a (k ∸ i)) (suc k)) ⟩
        a (suc h) * (nsumQ a (suc k) + nsumQ (λ i → a (k ∸ i)) (suc k))
          ≡⟨ cong (λ z → a (suc h) * (nsumQ a (suc k) + z))
               (nsumQ-rev a k) ⟩
        a (suc h) * (nsumQ a (suc k) + nsumQ a (suc k))
          ∎))

-- The row bound turns into a bound by any ceiling of the row sum.
--
-- 行和的任一上界都可替代行和本身。
conv-row-le-C : (a : ℕ → ℚ) (dec : ∀ j → a (suc (suc j)) ≤ a (suc j))
                (0≤a : ∀ j → 0ℚ ≤ a j) (k h : ℕ) (C : ℚ) (0≤C : 0ℚ ≤ C)
                (2h≤k : suc h +ℕ suc h ≤ℕ k)
                (row≤ : nsumQ a (suc k) ≤ C)
              → convRow a a k ≤ a (suc h) * (C + C)
conv-row-le-C a dec 0≤a k h C 0≤C 2h≤k row≤ =
  ≤-trans (conv-row-le a dec 0≤a k h 2h≤k)
    (mul-mono-r (a (suc h)) (nsumQ a (suc k) + nsumQ a (suc k)) (C + C)
      (0≤a (suc h))
      (+-mono-≤ (nsumQ-nonNeg a 0≤a (suc k)) (nsumQ-nonNeg a 0≤a (suc k)))
      (+-mono-≤ row≤ row≤))

-- The geometric sum agrees with the finite sum of reciprocal powers.
--
-- 几何和与倒数幂的有限和一致。
geom-nsumQ : (n : ℕ) → geom n ≡ nsumQ recipPow2 n
geom-nsumQ zero = refl
geom-nsumQ (suc n) = cong (λ z → z + recipPow2 n) (geom-nsumQ n)

------------------------------------------------------------------------
-- Monotonicity in the count
--
-- 关于项数的单调性

-- A non-negative row grows by one more term without shrinking.
--
-- 非负行多加一项不会变小。
count-step : (a : ℕ → ℚ) (0≤a : ∀ i → 0ℚ ≤ a i) (k : ℕ)
           → nsumQ a k ≤ nsumQ a (suc k)
count-step a 0≤a k = le-self-add (0≤a k)

-- A non-negative row grows with the count.
--
-- 非负行随项数增大而不减。
count-mono-add : (a : ℕ → ℚ) (0≤a : ∀ i → 0ℚ ≤ a i) (m d : ℕ)
               → nsumQ a m ≤ nsumQ a (m +ℕ d)
count-mono-add a 0≤a m zero =
  ≤-reflexive (cong (nsumQ a) (sym (NP.+-identityʳ m)))
count-mono-add a 0≤a m (suc d) =
  begin≤
    nsumQ a m
  ≤⟨ count-mono-add a 0≤a m d ⟩
    nsumQ a (m +ℕ d)
  ≤⟨ count-step a 0≤a (m +ℕ d) ⟩
    nsumQ a (suc (m +ℕ d))
  ≤⟨ ≤-reflexive (sym (cong (nsumQ a) (NP.+-suc m d))) ⟩
    nsumQ a (m +ℕ suc d)
  ≤∎

-- The count is bounded by any larger count.
--
-- 任一更大项数都给出上界。
count-mono : (a : ℕ → ℚ) (0≤a : ∀ i → 0ℚ ≤ a i) (m n : ℕ)
           → m ≤ℕ n → nsumQ a m ≤ nsumQ a n
count-mono a 0≤a m n m≤n =
  ≤-trans (count-mono-add a 0≤a m (n ∸ m))
    (≤-reflexive (cong (nsumQ a) (NP.m+[n∸m]≡n m≤n)))

------------------------------------------------------------------------
-- Numeric constants
--
-- 数值常数

-- The three head terms and the tail ceiling are the two halves of
-- twenty-three.
--
-- 三个头部项与尾部上界正好拼成二十三。
head-num : ((0ℚ + 1ℚ) + 2ℚ) + 2ℚ ≡ embed 5
head-num = begin
  ((0ℚ + 1ℚ) + 2ℚ) + 2ℚ
    ≡⟨ cong (λ z → (z + 2ℚ) + 2ℚ) (+-identityˡ 1ℚ) ⟩
  (1ℚ + 2ℚ) + 2ℚ
    ≡⟨ cong (λ z → z + 2ℚ) (sym (embed-+-hom 1 2)) ⟩
  embed 3 + 2ℚ
    ≡⟨ sym (embed-+-hom 3 2) ⟩
  embed 5  ∎

-- Twice nine is eighteen.
--
-- 九乘二得十八。
tail-num : embed 9 * 2ℚ ≡ embed 18
tail-num = sym (embed-*-hom 9 2)

-- Five plus eighteen is twenty-three.
--
-- 五加十八得二十三。
sum-num : embed 5 + embed 18 ≡ embed 23
sum-num = sym (embed-+-hom 5 18)

-- Five stays below twenty-three.
--
-- 五不超过二十三。
five≤23 : embed 5 ≤ embed 23
five≤23 = embed-mono-≤ {5} {23} (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))

-- Two stays below three.
--
-- 二不超过三。
two≤3 : 2ℚ ≤ embed 3
two≤3 = embed-mono-≤ {2} {3} (s≤s (s≤s (z≤n {1})))

------------------------------------------------------------------------
-- The head and the tail
--
-- 头部与尾部

-- The first three cosine coefficients stay below five.
--
-- 余弦系数前三项之和不超过五。
cos3-ceil : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ)
          → nsumQ (cosAbs q) 3 ≤ embed 5
cos3-ceil q 0≤q q≤2 =
  begin≤
    nsumQ (cosAbs q) 3
  ≤⟨ +-mono-≤
       (+-mono-≤
         (+-mono-≤ (≤-refl {0ℚ}) (≤-reflexive (cosAbs-zero≡1 q)))
         (cosAbs-one≤two q 0≤q q≤2))
       (≤-trans (cosAbs-tail-dec q 0≤q q≤2 0)
         (cosAbs-one≤two q 0≤q q≤2)) ⟩
    ((0ℚ + 1ℚ) + 2ℚ) + 2ℚ
  ≈⟨ head-num ⟩
    embed 5
  ≤∎

-- The cosine tail from the third index stays below eighteen.
--
-- 自第三下标起的余弦尾部不超过十八。
tail-ceil : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (j : ℕ)
          → nsumQ (λ i → cosAbs q (3 +ℕ i)) (suc j) ≤ embed 18
tail-ceil q 0≤q q≤2 j =
  begin≤
    nsumQ (λ i → cosAbs q (3 +ℕ i)) (suc j)
  ≤⟨ nsumQ-mono-≤ (λ i → cosAbs q (3 +ℕ i))
       (λ i → embed 9 * recipPow2 i) (suc j)
       (λ i _ → cosAbs-geo-three q 0≤q (≤-trans q≤2 two≤3) i) ⟩
    nsumQ (λ i → embed 9 * recipPow2 i) (suc j)
  ≈⟨ nsumQ-mulˡ (embed 9) recipPow2 (suc j) ⟩
    embed 9 * nsumQ recipPow2 (suc j)
  ≈⟨ cong (embed 9 *_) (sym (geom-nsumQ (suc j))) ⟩
    embed 9 * geom (suc j)
  ≤⟨ *-mono-≤-nonNeg {a = embed 9} {a' = embed 9}
       {b = geom (suc j)} {b' = 2ℚ}
       (0≤embed 9) (≤-refl {embed 9}) (geom-nonNeg (suc j))
       (geom-le (suc j)) ⟩
    embed 9 * 2ℚ
  ≈⟨ tail-num ⟩
    embed 18
  ≤∎

------------------------------------------------------------------------
-- The ceiling
--
-- 上界

-- The cosine row sum stays below twenty-three.
--
-- 余弦行和不超过二十三。
cosRow-ceil : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k : ℕ)
            → nsumQ (cosAbs q) (suc k) ≤ embed 23
cosRow-ceil q 0≤q q≤2 zero =
  begin≤
    nsumQ (cosAbs q) 1
  ≤⟨ count-mono (cosAbs q) (cosAbs-nonNeg q 0≤q) 1 3 (s≤s z≤n) ⟩
    nsumQ (cosAbs q) 3
  ≤⟨ cos3-ceil q 0≤q q≤2 ⟩
    embed 5
  ≤⟨ five≤23 ⟩
    embed 23
  ≤∎
cosRow-ceil q 0≤q q≤2 (suc zero) =
  begin≤
    nsumQ (cosAbs q) 2
  ≤⟨ count-mono (cosAbs q) (cosAbs-nonNeg q 0≤q) 2 3 (s≤s (s≤s z≤n)) ⟩
    nsumQ (cosAbs q) 3
  ≤⟨ cos3-ceil q 0≤q q≤2 ⟩
    embed 5
  ≤⟨ five≤23 ⟩
    embed 23
  ≤∎
cosRow-ceil q 0≤q q≤2 (suc (suc zero)) =
  begin≤
    nsumQ (cosAbs q) 3
  ≤⟨ cos3-ceil q 0≤q q≤2 ⟩
    embed 5
  ≤⟨ five≤23 ⟩
    embed 23
  ≤∎
cosRow-ceil q 0≤q q≤2 (suc (suc (suc j))) =
  begin≤
    nsumQ (cosAbs q) (suc (suc (suc (suc j))))
  ≤⟨ ≤-reflexive (nsumQ-prefix (cosAbs q) 2 (suc j)) ⟩
    nsumQ (cosAbs q) 3 + nsumQ (λ i → cosAbs q (3 +ℕ i)) (suc j)
  ≤⟨ +-mono-≤ (cos3-ceil q 0≤q q≤2) (tail-ceil q 0≤q q≤2 j) ⟩
    embed 5 + embed 18
  ≤⟨ ≤-reflexive sum-num ⟩
    embed 23
  ≤∎

-- A term cancels against its negative inside a sum.
--
-- 一项与自身的负数在和中相消。
cancel-step : (A0 T Z : ℚ) → (A0 + T) + (- T + Z) ≡ A0 + Z
cancel-step A0 T Z =
  trans (sym (+-assoc (A0 + T) (- T) Z))
        (cong (_+ Z) (cancel-add A0 T))

-- A sum of two left-zero sums is the sum of the two terms.
--
-- 两个左零和之和即两项之和。
add-zero-left : (x y : ℚ) → (0ℚ + x) + (0ℚ + y) ≡ x + y
add-zero-left x y = cong₂ _+_ (+-identityˡ x) (+-identityˡ y)

-- Zero is the positive unit of the sign.
--
-- 零处的符号取正单位。
sign-zero : sign 0 ≡ 1ℚ
sign-zero = refl

-- Multiplying by the zeroth sign leaves a term unchanged.
--
-- 乘以第零个符号不改变一项。
sign-zero-mul : (x : ℚ) → sign 0 * x ≡ x
sign-zero-mul x = trans (cong (_* x) sign-zero) (*-identityˡ x)

------------------------------------------------------------------------
-- Telescoping a shifted alternating sum
--
-- 平移交错和的望远镜恒等式

-- The alternating sum of a sequence plus that of its shift telescopes.
--
-- 序列的交错和与其平移的交错和相抵。
row-telescope : (A : ℕ → ℚ) (n : ℕ)
              → altSum A (suc n) + altSum (λ k → A (suc k)) (suc n)
                ≡ A 0 + sign n * A (suc n)
row-telescope A zero =
  trans (add-zero-left (sign 0 * A 0) (sign 0 * A (suc zero)))
        (cong (λ z → z + sign 0 * A (suc zero)) (sign-zero-mul (A 0)))
row-telescope A (suc n) = begin
  altSum A (suc (suc n)) + altSum (λ k → A (suc k)) (suc (suc n))
    ≡⟨ cong₂ _+_ (altSum-suc A (suc n))
                 (altSum-suc (λ k → A (suc k)) (suc n)) ⟩
  (altSum A (suc n) + sign (suc n) * A (suc n))
    + (altSum (λ k → A (suc k)) (suc n)
       + sign (suc n) * A (suc (suc n)))
    ≡⟨ +interchange (altSum A (suc n)) (sign (suc n) * A (suc n))
                     (altSum (λ k → A (suc k)) (suc n))
                     (sign (suc n) * A (suc (suc n))) ⟩
  (altSum A (suc n) + altSum (λ k → A (suc k)) (suc n))
    + (sign (suc n) * A (suc n) + sign (suc n) * A (suc (suc n)))
    ≡⟨ cong₂ _+_ (row-telescope A n)
                 (cong (_+ sign (suc n) * A (suc (suc n)))
                       (sym (neg-distribˡ-* (sign n) (A (suc n))))) ⟩
  (A 0 + sign n * A (suc n))
    + (- (sign n * A (suc n)) + sign (suc n) * A (suc (suc n)))
    ≡⟨ cancel-step (A 0) (sign n * A (suc n))
                   (sign (suc n) * A (suc (suc n))) ⟩
  A 0 + sign (suc n) * A (suc (suc n))
    ∎

------------------------------------------------------------------------
-- The zero row entry
--
-- 零行项

-- The zeroth convolution row of the cosine row is one.
--
-- 余弦行的第零个卷积行等于一。
conv-row-zero : (q : ℚ) → convRow (cosAbs q) (cosAbs q) 0 ≡ 1ℚ
conv-row-zero q = trans (+-identityˡ (1ℚ * 1ℚ)) (*-identityˡ 1ℚ)

------------------------------------------------------------------------
-- The row sum identity
--
-- 行和恒等式

-- The cosine rows and the sine rows sum to one plus the signed tail.
--
-- 余弦行与正弦行之和等于一加带号尾项。
cosRow-sinRow-sum : (q : ℚ) (n : ℕ)
                  → altSum (convRow (cosAbs q) (cosAbs q)) (suc n)
                    + altSum (convRow (sinAbs q) (sinAbs q)) (suc n)
                    ≡ 1ℚ + sign n * convRow (cosAbs q) (cosAbs q) (suc n)
cosRow-sinRow-sum q n = begin
  altSum (convRow (cosAbs q) (cosAbs q)) (suc n)
    + altSum (convRow (sinAbs q) (sinAbs q)) (suc n)
    ≡⟨ cong (altSum (convRow (cosAbs q) (cosAbs q)) (suc n) +_)
         (altSum-cong (convRow (sinAbs q) (sinAbs q))
                      (λ k → convRow (cosAbs q) (cosAbs q) (suc k))
                      (rowShift-q q) (suc n)) ⟩
  altSum (convRow (cosAbs q) (cosAbs q)) (suc n)
    + altSum (λ k → convRow (cosAbs q) (cosAbs q) (suc k)) (suc n)
    ≡⟨ row-telescope (convRow (cosAbs q) (cosAbs q)) n ⟩
  convRow (cosAbs q) (cosAbs q) 0
    + sign n * convRow (cosAbs q) (cosAbs q) (suc n)
    ≡⟨ cong (_+ sign n * convRow (cosAbs q) (cosAbs q) (suc n))
            (conv-row-zero q) ⟩
  1ℚ + sign n * convRow (cosAbs q) (cosAbs q) (suc n)
    ∎

------------------------------------------------------------------------
-- The finite Pythagorean error formula
--
-- 有限勾股误差公式

-- The squared partial sums of the cosine and sine rows differ from one by
-- the signed row tail and the two upper triangles.
--
-- 余弦与正弦行的部分和平方与一之差为带号行尾与两个上三角。
sumSqRow : (q : ℚ) (n : ℕ)
         → altSum (cosAbs q) (suc n) * altSum (cosAbs q) (suc n)
           + altSum (sinAbs q) (suc n) * altSum (sinAbs q) (suc n)
           ≡ 1ℚ + sign n * convRow (cosAbs q) (cosAbs q) (suc n)
               + up-term (cosAbs q) (cosAbs q) n
               + up-term (sinAbs q) (sinAbs q) n
sumSqRow q n = begin
  altSum (cosAbs q) (suc n) * altSum (cosAbs q) (suc n)
    + altSum (sinAbs q) (suc n) * altSum (sinAbs q) (suc n)
    ≡⟨ cong₂ _+_ (altSum-mul-diag (cosAbs q) (cosAbs q) n)
                 (altSum-mul-diag (sinAbs q) (sinAbs q) n) ⟩
  (altSum (convRow (cosAbs q) (cosAbs q)) (suc n)
   + up-term (cosAbs q) (cosAbs q) n)
    + (altSum (convRow (sinAbs q) (sinAbs q)) (suc n)
       + up-term (sinAbs q) (sinAbs q) n)
    ≡⟨ +interchange (altSum (convRow (cosAbs q) (cosAbs q)) (suc n))
                     (up-term (cosAbs q) (cosAbs q) n)
                     (altSum (convRow (sinAbs q) (sinAbs q)) (suc n))
                     (up-term (sinAbs q) (sinAbs q) n) ⟩
  (altSum (convRow (cosAbs q) (cosAbs q)) (suc n)
   + altSum (convRow (sinAbs q) (sinAbs q)) (suc n))
    + (up-term (cosAbs q) (cosAbs q) n
       + up-term (sinAbs q) (sinAbs q) n)
    ≡⟨ cong (_+ (up-term (cosAbs q) (cosAbs q) n
                 + up-term (sinAbs q) (sinAbs q) n))
            (cosRow-sinRow-sum q n) ⟩
  (1ℚ + sign n * convRow (cosAbs q) (cosAbs q) (suc n))
    + (up-term (cosAbs q) (cosAbs q) n
       + up-term (sinAbs q) (sinAbs q) n)
    ≡⟨ sym (+-assoc (1ℚ + sign n * convRow (cosAbs q) (cosAbs q) (suc n))
                    (up-term (cosAbs q) (cosAbs q) n)
                    (up-term (sinAbs q) (sinAbs q) n)) ⟩
  ((1ℚ + sign n * convRow (cosAbs q) (cosAbs q) (suc n))
   + up-term (cosAbs q) (cosAbs q) n)
    + up-term (sinAbs q) (sinAbs q) n
    ∎
