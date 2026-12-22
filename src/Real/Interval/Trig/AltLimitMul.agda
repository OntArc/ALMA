------------------------------------------------------------------------
-- Multiplication law and congruence for alternating limits
--
-- 交错极限的乘法律与同余
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.AltLimitMul where

open import Data.Nat using (_≥_; ℕ) renaming (_≤_ to _≤ℕ_)
open import Data.Product using (_,_; proj₁; proj₂; Σ)
open import Data.Rational using (_*_; _-_; _<_; ℚ; ∣_∣)
open import Data.Rational.Properties using
  (<-≤-trans; <⇒≤; ≤-<-trans; ≤-reflexive)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; refl; sym; trans)

open import Real using (CauchySeq; _≈_; ε)
open CauchySeq renaming (f to seq-f; μ to seq-μ; cauchy to seq-cauchy)
open import Real.Archimedean using (ε-archimedean)
open import Real.CauchyToInterval using
  (K; K≥k; M; cauchy→realI; centre-cauchy→realI; centre-point; point; μ≤M)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym)
open import Real.Interval.LimitLaws using (ε-mono)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-comm)
open import Real.Interval.Reasoning.Equiv using (_∎ℝ; _≈ℝ⟨_⟩_; beginℝ_)
open import Real.Interval.RegTendsto using (RegTendsto)
open import Real.Interval.RegularRep using (i; i≥self; reg)
open import Real.Interval.RetractCauchy using (cauchy→realI-cong)
open import Real.Interval.Tendsto using (Tendsto; Tendsto-seq)
open import Real.Interval.TendstoLaws using (Tendsto-mul; Tendsto-unique)
open import Real.Interval.TendstoReg using (Tendsto-of-RegTendsto)
open import Real.Interval.Trig.CauchyProduct using
  (mulSeq; mulSeq-cong; mulSeq-cong-eq)
open import Real.Interval.Trig.Series using (altLimit; altSeq)
open import Real.IntervalEquiv using (centre)
open import Real.PointMul using (point-mul)

------------------------------------------------------------------------
-- Point approximation
--
-- 点逼近

-- A point sequence tracks the completion of its underlying Cauchy
-- sequence layer by layer.
--
-- 点序列逐层跟踪其底层柯西序列的完备化。
point-approx : (x : CauchySeq) (k : ℕ)
             → Σ ℕ (λ N → ∀ n → N ≤ℕ n
                 → ∣ centre (point (seq-f x n)) k
                   - centre (cauchy→realI x) k ∣ < ε k)
point-approx x k = μK , body
  where
  μK : ℕ
  μK = seq-μ x (K k)
  Mk : ℕ
  Mk = M x k
  μK≤Mk : μK ≤ℕ Mk
  μK≤Mk = μ≤M x k

  body : ∀ n → μK ≤ℕ n
    → ∣ centre (point (seq-f x n)) k
        - centre (cauchy→realI x) k ∣ < ε k
  body n n≥ =
    let
      h : ∣ seq-f x n - seq-f x Mk ∣ < ε (K k)
      h = seq-cauchy x (K k) n Mk n≥ μK≤Mk
      eL : centre (point (seq-f x n)) k ≡ seq-f x n
      eL = centre-point (seq-f x n) k
      eR : centre (cauchy→realI x) k ≡ seq-f x Mk
      eR = centre-cauchy→realI x k
      absEq : ∣ centre (point (seq-f x n)) k - centre (cauchy→realI x) k ∣
            ≡ ∣ seq-f x n - seq-f x Mk ∣
      absEq = cong ∣_∣ (cong₂ (λ p r → p - r) eL eR)
      hε : ∣ seq-f x n - seq-f x Mk ∣ < ε k
      hε = <-≤-trans h (ε-mono (K≥k k))
    in ≤-<-trans (≤-reflexive absEq) hε

-- The same reading on regular representatives.
--
-- 同一读法在正则代表上。
point-approx-reg : (x : CauchySeq) →
  RegTendsto (λ n → point (seq-f x n)) (cauchy→realI x)
point-approx-reg x d 0<d =
  t , εt<d , N , λ n n≥N →
    ≤-<-trans (<⇒≤ (close n n≥N)) εt<d
  where
  L = cauchy→realI x
  t = proj₁ (ε-archimedean d 0<d)
  εt<d = proj₂ (ε-archimedean d 0<d)
  k = i L t
  N = proj₁ (point-approx x k)
  tail = proj₂ (point-approx x k)
  εk≤εt = ε-mono (i≥self L t)

  reg-point : (a : ℚ) → reg (point a) t ≡ a
  reg-point a = centre-point a (i (point a) t)

  absEq : ∀ a → ∣ reg (point a) t - reg L t ∣
                ≡ ∣ centre (point a) k - centre L k ∣
  absEq a =
    trans (cong₂ (λ p r → ∣ p - r ∣) (reg-point a) refl)
          (cong (λ z → ∣ z - centre L k ∣) (sym (centre-point a k)))

  close : ∀ n → n ≥ N →
    ∣ reg (point (seq-f x n)) t - reg L t ∣ < ε t
  close n n≥N =
    let
      tail' : ∣ reg (point (seq-f x n)) t - reg L t ∣ < ε k
      tail' = ≤-<-trans (≤-reflexive (absEq (seq-f x n))) (tail n n≥N)
    in <-≤-trans tail' εk≤εt

------------------------------------------------------------------------
-- Product law
--
-- 乘积律

-- The alternating limit of a product sequence is the product of the two
-- alternating limits.
--
-- 乘积序列的交错极限是两个交错极限之积。
altLimit-mul : (a : ℕ → ℚ) (μ : ℕ → ℕ)
             (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
                 → ∣ altSum a n
                   - altSum a m ∣ < ε k)
             (b : ℕ → ℚ) (ν : ℕ → ℕ)
             (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
                 → ∣ altSum b n
                   - altSum b m ∣ < ε k) →
  altLimit a μ pa *ℝ altLimit b ν pb
    ≈ℝ cauchy→realI (mulSeq (altSeq a μ pa) (altSeq b ν pb))
altLimit-mul a μ pa b ν pb =
  let
    x = altSeq a μ pa
    y = altSeq b ν pb
    L = altLimit a μ pa
    M = altLimit b ν pb
    prod = mulSeq x y

    tx : Tendsto (λ n → point (seq-f x n)) L
    tx = Tendsto-of-RegTendsto (point-approx-reg x)
    ty : Tendsto (λ n → point (seq-f y n)) M
    ty = Tendsto-of-RegTendsto (point-approx-reg y)

    tmul : Tendsto (λ n → point (seq-f x n) *ℝ point (seq-f y n)) (L *ℝ M)
    tmul = Tendsto-mul (λ n → point (seq-f x n))
                       (λ n → point (seq-f y n)) L M tx ty

    h : ∀ n → point (seq-f x n) *ℝ point (seq-f y n)
              ≈ℝ point (seq-f x n * seq-f y n)
    h n = point-mul (seq-f x n) (seq-f y n)

    tmul-point : Tendsto (λ n → point (seq-f x n * seq-f y n)) (L *ℝ M)
    tmul-point = Tendsto-seq h tmul

    tprod : Tendsto (λ n → point (seq-f prod n)) (cauchy→realI prod)
    tprod = Tendsto-of-RegTendsto (point-approx-reg prod)
  in ≈ℝ-sym (Tendsto-unique tprod tmul-point)

------------------------------------------------------------------------
-- Product completion commutativity
--
-- 乘积完备化交换律

-- Completion of the pointwise product is invariant under swapping the
-- two alternating sequences.
--
-- 逐点乘积的完备化在两个交错序列互换时不变。
altProd-comm : (a : ℕ → ℚ) (μ : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
      → ∣ altSum a n - altSum a m ∣ < ε k)
  (b : ℕ → ℚ) (ν : ℕ → ℕ)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
      → ∣ altSum b n - altSum b m ∣ < ε k)
  → cauchy→realI (mulSeq (altSeq a μ pa) (altSeq b ν pb))
    ≈ℝ cauchy→realI (mulSeq (altSeq b ν pb) (altSeq a μ pa))
altProd-comm a μ pa b ν pb =
  beginℝ
    cauchy→realI (mulSeq (altSeq a μ pa) (altSeq b ν pb))
  ≈ℝ⟨ ≈ℝ-sym (altLimit-mul a μ pa b ν pb) ⟩
    altLimit a μ pa *ℝ altLimit b ν pb
  ≈ℝ⟨ *ℝ-comm (altLimit a μ pa) (altLimit b ν pb) ⟩
    altLimit b ν pb *ℝ altLimit a μ pa
  ≈ℝ⟨ altLimit-mul b ν pb a μ pa ⟩
    cauchy→realI (mulSeq (altSeq b ν pb) (altSeq a μ pa))
  ∎ℝ

------------------------------------------------------------------------
-- Pointwise congruence of the product
--
-- 乘积的逐点同余

-- Pointwise equal coefficient sequences give equivalent products of
-- their alternating limits.
--
-- 逐点相等的系数序列其交错极限之积等价。
altLimit-mul-cong-eq : (a a' : ℕ → ℚ) (μ μ' : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
      → ∣ altSum a n - altSum a m ∣ < ε k)
  (pa' : (k n m : ℕ) → μ' k ≤ℕ n → μ' k ≤ℕ m
      → ∣ altSum a' n - altSum a' m ∣ < ε k)
  (b b' : ℕ → ℚ) (ν ν' : ℕ → ℕ)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
      → ∣ altSum b n - altSum b m ∣ < ε k)
  (pb' : (k n m : ℕ) → ν' k ≤ℕ n → ν' k ≤ℕ m
      → ∣ altSum b' n - altSum b' m ∣ < ε k)
  (ha : ∀ j → a j ≡ a' j)
  (hb : ∀ j → b j ≡ b' j)
  → altLimit a μ pa *ℝ altLimit b ν pb
    ≈ℝ altLimit a' μ' pa' *ℝ altLimit b' ν' pb'
altLimit-mul-cong-eq a a' μ μ' pa pa' b b' ν ν' pb pb' ha hb =
  beginℝ
    altLimit a μ pa *ℝ altLimit b ν pb
  ≈ℝ⟨ altLimit-mul a μ pa b ν pb ⟩
    cauchy→realI (mulSeq (altSeq a μ pa) (altSeq b ν pb))
  ≈ℝ⟨ cauchy→realI-cong
         (mulSeq-cong-eq (altSeq a μ pa) (altSeq a' μ' pa')
           (altSeq b ν pb) (altSeq b' ν' pb')
           (λ n → altSum-cong a a' ha n)
           (λ n → altSum-cong b b' hb n)) ⟩
    cauchy→realI (mulSeq (altSeq a' μ' pa') (altSeq b' ν' pb'))
  ≈ℝ⟨ ≈ℝ-sym (altLimit-mul a' μ' pa' b' ν' pb') ⟩
    altLimit a' μ' pa' *ℝ altLimit b' ν' pb'
  ∎ℝ

------------------------------------------------------------------------
-- Product congruence
--
-- 乘积同余

-- Equivalent alternating sequences give equivalent products.
--
-- 等价的交错序列给出等价的乘积。
altLimit-mul-cong : (a a' : ℕ → ℚ) (μ μ' : ℕ → ℕ)
  (pa : (k n m : ℕ) → μ k ≤ℕ n → μ k ≤ℕ m
      → ∣ altSum a n - altSum a m ∣ < ε k)
  (pa' : (k n m : ℕ) → μ' k ≤ℕ n → μ' k ≤ℕ m
      → ∣ altSum a' n - altSum a' m ∣ < ε k)
  (b b' : ℕ → ℚ) (ν ν' : ℕ → ℕ)
  (pb : (k n m : ℕ) → ν k ≤ℕ n → ν k ≤ℕ m
      → ∣ altSum b n - altSum b m ∣ < ε k)
  (pb' : (k n m : ℕ) → ν' k ≤ℕ n → ν' k ≤ℕ m
      → ∣ altSum b' n - altSum b' m ∣ < ε k)
  → altSeq a μ pa ≈ altSeq a' μ' pa'
  → altSeq b ν pb ≈ altSeq b' ν' pb'
  → altLimit a μ pa *ℝ altLimit b ν pb
    ≈ℝ altLimit a' μ' pa' *ℝ altLimit b' ν' pb'
altLimit-mul-cong a a' μ μ' pa pa' b b' ν ν' pb pb' hx hy =
  beginℝ
    altLimit a μ pa *ℝ altLimit b ν pb
      ≈ℝ⟨ altLimit-mul a μ pa b ν pb ⟩
    cauchy→realI (mulSeq (altSeq a μ pa) (altSeq b ν pb))
      ≈ℝ⟨ cauchy→realI-cong
             (mulSeq-cong {x = altSeq a μ pa} {x' = altSeq a' μ' pa'}
                          {y = altSeq b ν pb} {y' = altSeq b' ν' pb'} hx hy) ⟩
    cauchy→realI (mulSeq (altSeq a' μ' pa') (altSeq b' ν' pb'))
      ≈ℝ⟨ ≈ℝ-sym (altLimit-mul a' μ' pa' b' ν' pb') ⟩
    altLimit a' μ' pa' *ℝ altLimit b' ν' pb'
  ∎ℝ
