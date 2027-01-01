------------------------------------------------------------------------
-- The diagonal sine under carrier negation
--
-- 载元取负下的对角正弦
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaSinNeg where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _∸_)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_; _*_ to _*ℕ_; _⊔_ to _⊔ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; ∣_∣; _*_; _-_; -_; _<_; _≤_; _+_; _⊔_)
open import Data.Rational.Properties using
  (≤-trans; ≤-refl; ≤-reflexive; ≤-<-trans; <⇒≤; +-mono-≤; 0≤∣p∣; 0≤p⇒∣p∣≡p
  ; ∣p*q∣≡∣p∣*∣q∣; ∣-p∣≡∣p∣; +-identityʳ; *-identityˡ; <-respʳ-≡
  ; <-respˡ-≡; <-≤-trans; <-irrefl; neg-antimono-<; neg-antimono-≤; +-monoˡ-≤
  ; +-inverseʳ; +-inverseˡ; +-identityˡ; ≤-decTotalOrder; +-mono-<; +-mono-<-≤
  ; +-monoʳ-<; +-assoc; +-comm; ≮⇒≥; p≤p⊔q; p≤q⇒p≤r⊔q; ⊔-lub
  ; ∣p+q∣≤∣p∣+∣q∣)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Bundles using (DecTotalOrder)
open DecTotalOrder ≤-decTotalOrder using (≤-respˡ-≈; ≤-respʳ-≈)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; cong₂; refl; module ≡-Reasoning)
open ≡-Reasoning
open import Relation.Nullary using (¬_)

open import Base.RationalRing using (0<1; 0≤1; neg-involutive; neg-0; sub-zero)
open import Real using (2ℚ; 0<ε; ε; half; 2ℚ≡1+1)
open import Real.CauchyToInterval using (M; point; centre-point)
open import Real.Interval using (RealI; δ; δ-pos; embedℚ)
open import Real.Interval.Arith using (0ℝ; negℝ; _+ℝ_)
open import Real.Interval.ArithLaws using (negℝ-negℝ)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.Atan.Order using (l-embedℚ; u-embedℚ)
open import Real.Interval.Embed using (δ0≡half)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Kit using
  (abs-swap; add-self; le-plus; recipPow2-bound; tri-diff; half+half≡1; 0≤half)
open import Real.Interval.Kit using (*-mono-≤-nonNeg)
open import Real.Interval.Mul.Order using (≈-neg)
open import Real.Interval.Node using
  (centre-0ℝ; centre-neg; l-neg; u-neg; l-dyadic; l-hom; u-hom)
open import Real.Interval.OrderLe using (≤ℝ-refl)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Pi.Core using (atan1)
open import Real.Interval.Rational using (mag; mag-≤; mag-shift₂-≤; r≤|r|)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.Bounds using (0≤2ℚ)
open import Real.Interval.Trig.AtanCos using (atan1-l-nonNeg; atan1-u-pos)
open import Real.Interval.Trig.AtanDomain using
  (atan1-mag≤two; one-lt-u-atan1; u-atan1≤mag; atan1-mag≤three-halves
  ; three-halves-form)
open import Real.Interval.Trig.CosDiag using (cosDia)
open import Real.Interval.Trig.CosRead using (half≤1+half)
open import Real.Interval.Trig.CosDiaClose using (three-parts)
open import Real.Interval.Trig.CosDoubleModulus using (1≤2ℚ; M-dom)
open import Real.Interval.Trig.CosTotal using (cosBoundN)
open import Real.Interval.Trig.DiaEven using (sin-dia-term-abs; trunc-add)
open import Real.Interval.Trig.DiaResid using (cos-dia-shift-nn)
open import Real.Interval.Trig.DiaSqCentre using (centre-sinDia)
open import Real.Interval.Trig.Limit using (ε-level; ε-triple)
open import Real.Interval.Trig.RepBound using (abs-centre≤two-mag; centre-abs≤mag)
open import Real.Interval.Trig.SinDiag using
  (sinDiaTail; sinDiaTailConst; 0≤sinDiaTailConst; sinDiaTerm)
open import Real.Interval.Trig.SinDiaReal using
  (sinDia; sinDiaSeq; sinDiaCauchyBound; sinDiaConst; 0≤sinDiaConst
  ; sinDiaMu; sinDiaMu-suc)
open import Real.Interval.Trig.Term using (sinAbs)
open import Real.IntervalEquiv using (centre; recipPow2; l; u; centre-u; l≤u)

------------------------------------------------------------------------
-- The negative carrier's sine truncation differs by a geometric remainder
--
-- 负载元的正弦截断相差一个几何尾项

-- When the negative carrier anchors the longer truncation, extending the
-- shorter one costs only the plain carrier's geometric remainder.
--
-- 负载元截断更长时，延长较短截断只付普通一方常数的几何尾项。
sin-dia-term-trunc-up : (x : RealI) (n : ℕ)
  → cosBoundN x ≤ℕ cosBoundN (negℝ x)
  → ∣ altSum (sinAbs (∣ centre x n ∣)) (3 +ℕ cosBoundN (negℝ x) +ℕ n)
      - altSum (sinAbs (∣ centre x n ∣)) (3 +ℕ cosBoundN x +ℕ n) ∣
    ≤ sinDiaTailConst x * recipPow2 n
sin-dia-term-trunc-up x n b≤b₁ =
  begin≤
    ∣ altSum termF (3 +ℕ bneg +ℕ n) - altSum termF (3 +ℕ bpos +ℕ n) ∣
      ≤⟨ ≤-reflexive (cong (λ z → ∣ altSum termF z - altSum termF (3 +ℕ bpos +ℕ n) ∣)
           (trunc-add bpos bneg n b≤b₁)) ⟩
    ∣ altSum termF ((3 +ℕ bpos +ℕ n) +ℕ dgap) - altSum termF (3 +ℕ bpos +ℕ n) ∣
      ≤⟨ sinDiaTail x n dgap ⟩
    sinDiaTailConst x * recipPow2 n
  ≤∎
  where
  termF : ℕ → ℚ
  termF = sinAbs (∣ centre x n ∣)

  bpos : ℕ
  bpos = cosBoundN x

  bneg : ℕ
  bneg = cosBoundN (negℝ x)

  dgap : ℕ
  dgap = bneg ∸ bpos

-- When the plain carrier anchors the longer truncation, the same extension
-- is paid by the negative carrier, and the two sides are swapped back.
--
-- 普通载元截断更长时，延长由负载元付账，再把两侧换回。
sin-dia-term-trunc-dn : (x : RealI) (n : ℕ)
  → cosBoundN (negℝ x) ≤ℕ cosBoundN x
  → ∣ altSum (sinAbs (∣ centre x n ∣)) (3 +ℕ cosBoundN (negℝ x) +ℕ n)
      - altSum (sinAbs (∣ centre x n ∣)) (3 +ℕ cosBoundN x +ℕ n) ∣
    ≤ sinDiaTailConst (negℝ x) * recipPow2 n
sin-dia-term-trunc-dn x n b₁≤b =
  begin≤
    ∣ altSum termF shortLen - altSum termF longLen ∣
      ≤⟨ ≤-reflexive (cong₂ (λ u v → ∣ u - v ∣) (eqG shortLen) (eqG longLen)) ⟩
    ∣ altSum termG shortLen - altSum termG longLen ∣
      ≤⟨ ≤-reflexive (cong (λ z → ∣ altSum termG shortLen - altSum termG z ∣)
           (trunc-add bneg bpos n b₁≤b)) ⟩
    ∣ altSum termG shortLen - altSum termG (shortLen +ℕ dgap) ∣
      ≤⟨ ≤-reflexive (abs-swap (altSum termG shortLen) (altSum termG (shortLen +ℕ dgap))) ⟩
    ∣ altSum termG (shortLen +ℕ dgap) - altSum termG shortLen ∣
      ≤⟨ sinDiaTail (negℝ x) n dgap ⟩
    sinDiaTailConst (negℝ x) * recipPow2 n
  ≤∎
  where
  termF : ℕ → ℚ
  termF = sinAbs (∣ centre x n ∣)

  termG : ℕ → ℚ
  termG = sinAbs (∣ centre (negℝ x) n ∣)

  eqG : ∀ i → altSum termF i ≡ altSum termG i
  eqG i = altSum-cong termF termG (λ j → sym (sin-dia-term-abs x n j)) i

  bpos : ℕ
  bpos = cosBoundN x

  bneg : ℕ
  bneg = cosBoundN (negℝ x)

  dgap : ℕ
  dgap = bpos ∸ bneg

  shortLen : ℕ
  shortLen = 3 +ℕ bneg +ℕ n

  longLen : ℕ
  longLen = 3 +ℕ bpos +ℕ n

-- The two truncation bounds phrased directly for the diagonal sine terms,
-- so that a call site only spends one rewrite and one bound.
--
-- 把两条截断界直接写成对角正弦项之差，使调用点只花一次改写与一条界。
sin-dia-term-tail-up : (x : RealI) (n : ℕ)
  → cosBoundN x ≤ℕ cosBoundN (negℝ x)
  → ∣ sinDiaTerm (negℝ x) n - sinDiaTerm x n ∣
    ≤ sinDiaTailConst x * recipPow2 n
sin-dia-term-tail-up x n b≤b₁ =
  ≤-trans
    (≤-reflexive (cong (λ z → ∣ z - sinDiaTerm x n ∣) termShift))
    (sin-dia-term-trunc-up x n b≤b₁)
  where
  termShift : sinDiaTerm (negℝ x) n
      ≡ altSum (sinAbs (∣ centre x n ∣)) (3 +ℕ cosBoundN (negℝ x) +ℕ n)
  termShift = altSum-cong (sinAbs (∣ centre (negℝ x) n ∣))
    (sinAbs (∣ centre x n ∣)) (λ j → sin-dia-term-abs x n j)
    (3 +ℕ cosBoundN (negℝ x) +ℕ n)

-- The same for the opposite anchor, paid by the negative carrier.
--
-- 反侧锚点同理，由负载元付账。
sin-dia-term-tail-dn : (x : RealI) (n : ℕ)
  → cosBoundN (negℝ x) ≤ℕ cosBoundN x
  → ∣ sinDiaTerm (negℝ x) n - sinDiaTerm x n ∣
    ≤ sinDiaTailConst (negℝ x) * recipPow2 n
sin-dia-term-tail-dn x n b₁≤b =
  ≤-trans
    (≤-reflexive (cong (λ z → ∣ z - sinDiaTerm x n ∣) termShift))
    (sin-dia-term-trunc-dn x n b₁≤b)
  where
  termShift : sinDiaTerm (negℝ x) n
      ≡ altSum (sinAbs (∣ centre x n ∣)) (3 +ℕ cosBoundN (negℝ x) +ℕ n)
  termShift = altSum-cong (sinAbs (∣ centre (negℝ x) n ∣))
    (sinAbs (∣ centre x n ∣)) (λ j → sin-dia-term-abs x n j)
    (3 +ℕ cosBoundN (negℝ x) +ℕ n)

------------------------------------------------------------------------
-- The negative carrier's diagonal sine terms approach the plain ones
--
-- 负载元的对角正弦项逼近普通载元的对角正弦项

-- The sine term sequence of the negative carrier meets the plain one, with
-- the long anchor paid by whichever carrier anchors it.
--
-- 负载元的正弦项序列与普通载元逐层相合，长锚点由锚定它的那一方付账。
sin-dia-term-neg-close : (x : RealI) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ sinDiaTerm (negℝ x) n - sinDiaTerm x n ∣ < ε k)
sin-dia-term-neg-close x k = let
    R : Set
    R = Σ ℕ (λ N → ∀ n → N ≤ℕ n
          → ∣ sinDiaTerm (negℝ x) n - sinDiaTerm x n ∣ < ε k)

    branch₁ : cosBoundN x ≤ℕ cosBoundN (negℝ x) → R
    branch₁ b≤b₁ = let
        C : ℚ
        C = sinDiaTailConst x
        0≤C : 0ℚ ≤ C
        0≤C = 0≤sinDiaTailConst x
        p : Σ ℕ (λ N → ∀ n → N ≤ℕ n → C * recipPow2 n < ε k)
        p = recipPow2-bound C 0≤C k
        step : ∀ n → proj₁ p ≤ℕ n
            → ∣ sinDiaTerm (negℝ x) n - sinDiaTerm x n ∣ < ε k
        step = λ n N≤n →
          ≤-<-trans (sin-dia-term-tail-up x n b≤b₁) (proj₂ p n N≤n)
      in proj₁ p , step

    branch₂ : cosBoundN (negℝ x) ≤ℕ cosBoundN x → R
    branch₂ b₁≤b = let
        C : ℚ
        C = sinDiaTailConst (negℝ x)
        0≤C : 0ℚ ≤ C
        0≤C = 0≤sinDiaTailConst (negℝ x)
        p : Σ ℕ (λ N → ∀ n → N ≤ℕ n → C * recipPow2 n < ε k)
        p = recipPow2-bound C 0≤C k
        step : ∀ n → proj₁ p ≤ℕ n
            → ∣ sinDiaTerm (negℝ x) n - sinDiaTerm x n ∣ < ε k
        step = λ n N≤n →
          ≤-<-trans (sin-dia-term-tail-dn x n b₁≤b) (proj₂ p n N≤n)
      in proj₁ p , step

    combine : (cosBoundN x ≤ℕ cosBoundN (negℝ x))
            ⊎ (cosBoundN (negℝ x) ≤ℕ cosBoundN x) → R
    combine = λ { (inj₁ h) → branch₁ h ; (inj₂ h) → branch₂ h }

  in combine (NP.≤-total (cosBoundN x) (cosBoundN (negℝ x)))

------------------------------------------------------------------------
-- The diagonal sine is even
--
-- 对角正弦是偶函数

-- The sine sampling modulus grows at least like the identity.
--
-- 正弦采样模数至少按恒等增长。
sinMu-id : (x : RealI) (k : ℕ) → k ≤ℕ sinDiaMu x k
sinMu-id x k = NP.≤-trans (NP.n≤1+n k) (sinDiaMu-suc x k)

-- Negating the carrier leaves the diagonal sine unchanged.
--
-- 载元取负不改变对角正弦。
sin-dia-neg : (x : RealI) → sinDia (negℝ x) ≈ℝ sinDia x
sin-dia-neg x k = let
    j : ℕ
    j = ε-level k
    C₁ : ℚ
    C₁ = sinDiaConst (negℝ x)
    0≤C₁ : 0ℚ ≤ C₁
    0≤C₁ = 0≤sinDiaConst (negℝ x)
    p₁ : Σ ℕ (λ N → ∀ n → N ≤ℕ n → C₁ * recipPow2 n < ε j)
    p₁ = recipPow2-bound C₁ 0≤C₁ j
    p₂ : Σ ℕ (λ N → ∀ n → N ≤ℕ n
        → ∣ sinDiaTerm (negℝ x) n - sinDiaTerm x n ∣ < ε j)
    p₂ = sin-dia-term-neg-close x j
    N : ℕ
    N = proj₁ p₁ ⊔ℕ proj₁ p₂
    first≤n : ∀ n → N ≤ℕ n → proj₁ p₁ ≤ℕ n
    first≤n = λ n N≤n → NP.≤-trans (NP.m≤m⊔n (proj₁ p₁) (proj₁ p₂)) N≤n
    second≤n : ∀ n → N ≤ℕ n → proj₁ p₂ ≤ℕ n
    second≤n = λ n N≤n → NP.≤-trans (NP.m≤n⊔m (proj₁ p₁) (proj₁ p₂)) N≤n
    atSampleNeg : ∀ n → N ≤ℕ n
        → proj₁ p₁ ≤ℕ M (sinDiaSeq (negℝ x)) n
    atSampleNeg = λ n N≤n →
      proj₂ (M-dom (sinDiaSeq (negℝ x)) (sinMu-id (negℝ x)) (proj₁ p₁))
        n (first≤n n N≤n)
    atSample : ∀ n → N ≤ℕ n → proj₁ p₁ ≤ℕ M (sinDiaSeq x) n
    atSample = λ n N≤n →
      proj₂ (M-dom (sinDiaSeq x) (sinMu-id x) (proj₁ p₁)) n (first≤n n N≤n)
    atSample₂ : ∀ n → N ≤ℕ n → proj₁ p₂ ≤ℕ M (sinDiaSeq x) n
    atSample₂ = λ n N≤n →
      proj₂ (M-dom (sinDiaSeq x) (sinMu-id x) (proj₁ p₂)) n (second≤n n N≤n)
    pad : ε j ≤ ε j + ε j
    pad = ≤-trans (≤-reflexive (sym (+-identityʳ (ε j))))
      (+-mono-≤ (≤-refl {ε j}) (<⇒≤ (0<ε j)))
    step : ∀ n → N ≤ℕ n
        → ∣ centre (sinDia (negℝ x)) n - centre (sinDia x) n ∣ < ε k
    step = λ n N≤n → ≤-<-trans
      (begin≤
        ∣ centre (sinDia (negℝ x)) n - centre (sinDia x) n ∣
          ≤⟨ ≤-reflexive (cong₂ (λ p q → ∣ p - q ∣)
               (centre-sinDia (negℝ x) n) (centre-sinDia x n)) ⟩
        ∣ sinDiaTerm (negℝ x) (M (sinDiaSeq (negℝ x)) n)
            - sinDiaTerm x (M (sinDiaSeq x) n) ∣
          ≤⟨ tri-diff (sinDiaTerm (negℝ x) (M (sinDiaSeq (negℝ x)) n))
               (sinDiaTerm (negℝ x) (M (sinDiaSeq x) n))
               (sinDiaTerm x (M (sinDiaSeq x) n)) ⟩
        ∣ sinDiaTerm (negℝ x) (M (sinDiaSeq (negℝ x)) n)
            - sinDiaTerm (negℝ x) (M (sinDiaSeq x) n) ∣
          + ∣ sinDiaTerm (negℝ x) (M (sinDiaSeq x) n)
              - sinDiaTerm x (M (sinDiaSeq x) n) ∣
          ≤⟨ +-mono-≤
               (<⇒≤ (≤-<-trans
                 (sinDiaCauchyBound (negℝ x) (proj₁ p₁)
                   (M (sinDiaSeq (negℝ x)) n) (M (sinDiaSeq x) n)
                   (atSampleNeg n N≤n) (atSample n N≤n))
                 (proj₂ p₁ (proj₁ p₁) (NP.≤-refl))))
               (≤-trans (<⇒≤ (proj₂ p₂ (M (sinDiaSeq x) n) (atSample₂ n N≤n))) pad) ⟩
        ε j + (ε j + ε j)
      ≤∎)
      (three-parts k)
  in N , step

------------------------------------------------------------------------
-- Oddness would collapse the diagonal sine
--
-- 奇性会迫使对角正弦塌缩为零

-- One rational is bounded by its own double in magnitude.
--
-- 一个有理数的量值不超过它自身两倍的量值。
abs≤abs-double : (c : ℚ) → ∣ c ∣ ≤ ∣ c + c ∣
abs≤abs-double c =
  begin≤ ∣ c ∣
    ≤⟨ ≤-reflexive (sym (*-identityˡ ∣ c ∣)) ⟩
    1ℚ * ∣ c ∣
    ≤⟨ *-mono-≤-nonNeg {a = 1ℚ} {a' = 2ℚ} {b = ∣ c ∣} {b' = ∣ c ∣}
         0≤1 1≤2ℚ (0≤∣p∣ c) (≤-refl {∣ c ∣}) ⟩
    2ℚ * ∣ c ∣
    ≤⟨ ≤-reflexive (trans (cong (λ z → z * ∣ c ∣)
           (sym (0≤p⇒∣p∣≡p {2ℚ} 0≤2ℚ)))
         (sym (∣p*q∣≡∣p∣*∣q∣ 2ℚ c))) ⟩
    ∣ 2ℚ * c ∣
    ≤⟨ ≤-reflexive (cong ∣_∣ (sym (add-self c))) ⟩
    ∣ c + c ∣
  ≤∎

-- Differencing against one's own negation doubles the value.
--
-- 减去自身的负值等于把值加倍。
neg-sub-self : (c : ℚ) → c - (- c) ≡ c + c
neg-sub-self c = cong (λ z → c + z) (neg-involutive c)

-- Oddness together with the proven evenness forces the diagonal sine to
-- vanish, so the odd form cannot hold wherever the sine is known non-zero.
--
-- 奇性与已证的偶性合取会迫使对角正弦为零，故在已知正弦非零处奇形式不成立。
sin-dia-odd-collapse
  : ((y : RealI) → sinDia (negℝ y) ≈ℝ negℝ (sinDia y))
  → (x : RealI) → sinDia x ≈ℝ 0ℝ
sin-dia-odd-collapse odd x k = N , step
  where
  j : ℕ
  j = ε-level k

  two-parts : ε j + ε j < ε k
  two-parts =
    ≤-<-trans (le-plus (ε j + ε j) (ε j) (<⇒≤ (0<ε j))) (ε-triple k)

  evenP : Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (sinDia (negℝ x)) n - centre (sinDia x) n ∣ < ε j)
  evenP = sin-dia-neg x j

  oddP : Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (sinDia (negℝ x)) n - centre (negℝ (sinDia x)) n ∣ < ε j)
  oddP = odd x j

  N : ℕ
  N = proj₁ evenP ⊔ℕ proj₁ oddP

  even≤n : ∀ n → N ≤ℕ n → proj₁ evenP ≤ℕ n
  even≤n n N≤n = NP.≤-trans (NP.m≤m⊔n (proj₁ evenP) (proj₁ oddP)) N≤n

  odd≤n : ∀ n → N ≤ℕ n → proj₁ oddP ≤ℕ n
  odd≤n n N≤n = NP.≤-trans (NP.m≤n⊔m (proj₁ evenP) (proj₁ oddP)) N≤n

  step : ∀ n → N ≤ℕ n
      → ∣ centre (sinDia x) n - centre 0ℝ n ∣ < ε k
  step n N≤n =
    ≤-<-trans
      (begin≤
        ∣ b - centre 0ℝ n ∣
          ≤⟨ ≤-reflexive (trans (cong (λ z → ∣ b - z ∣) (centre-0ℝ n))
               (cong ∣_∣ (sub-zero b))) ⟩
        ∣ b ∣
          ≤⟨ abs≤abs-double b ⟩
        ∣ b + b ∣
          ≤⟨ ≤-reflexive (cong ∣_∣ (sym (neg-sub-self b))) ⟩
        ∣ b - (- b) ∣
          ≤⟨ tri-diff b a (- b) ⟩
        ∣ b - a ∣ + ∣ a - (- b) ∣
          ≤⟨ ≤-reflexive (cong₂ _+_
               (abs-swap b a)
               (cong (λ z → ∣ a - z ∣) (sym (centre-neg (sinDia x) n)))) ⟩
        ∣ a - b ∣ + ∣ a - centre (negℝ (sinDia x)) n ∣
          ≤⟨ +-mono-≤ (<⇒≤ (proj₂ evenP n (even≤n n N≤n)))
               (<⇒≤ (proj₂ oddP n (odd≤n n N≤n))) ⟩
        ε j + ε j
      ≤∎)
      two-parts
    where
    a : ℚ
    a = centre (sinDia (negℝ x)) n

    b : ℚ
    b = centre (sinDia x) n

------------------------------------------------------------------------
-- Signed diagonal sine: the sign is carried, not decided
--
-- 有符号对角正弦：符号由携带式给出，不作判定

-- The diagonal sine only sees the absolute value of the carrier, so its sign
-- has to be carried separately. Each branch carries a closed half-line: the
-- carrier sits on or above zero, or on or below zero. The interval is proper,
-- so the two witnesses can never both be available, and no decision is made.
--
-- 对角正弦只看载元的绝对值，故符号须另行携带。两支各携带一条闭半轴：载元不低
-- 于零，或不高出零。区间是真区间，故两个见证不会同时可得，也不作任何判定。
sinSgn : (x : RealI) → (0ℚ ≤ l x 0) ⊎ (u x 0 ≤ 0ℚ) → RealI
sinSgn x (inj₁ _) = sinDia x
sinSgn x (inj₂ _) = negℝ (sinDia x)

-- On a non-negative carrier the signed sine is the plain sine.
--
-- 在非负载元上有符号正弦即无符号正弦。
sinSgn-nn : (x : RealI) (xl : 0ℚ ≤ l x 0) → sinSgn x (inj₁ xl) ≈ℝ sinDia x
sinSgn-nn x xl = ≈ℝ-refl

-- A non-negative lower endpoint forces a positive upper endpoint, because the
-- level-zero interval is proper.
--
-- 非负下端点迫使上端点为正，因为第零层区间是真区间。
0<u-of-nn : (x : RealI) → 0ℚ ≤ l x 0 → 0ℚ < u x 0
0<u-of-nn x p = ≤-<-trans p (RealI.lo x)

-- The two sign witnesses are mutually exclusive.
--
-- 两个符号见证互斥。
sinSgn-sign-exclusive : (x : RealI) → ¬ ((0ℚ ≤ l x 0) × (u x 0 ≤ 0ℚ))
sinSgn-sign-exclusive x (p , q) = <-irrefl refl (<-≤-trans (0<u-of-nn x p) q)

-- Negating a carrier flips its sign witness: the lower endpoint becomes the
-- negated upper endpoint and vice versa.
--
-- 载元取负翻转其符号见证：下端点变为取反的上端点，反之亦然。
sign-flip : (x : RealI) → (0ℚ ≤ l x 0) ⊎ (u x 0 ≤ 0ℚ)
  → (0ℚ ≤ l (negℝ x) 0) ⊎ (u (negℝ x) 0 ≤ 0ℚ)
sign-flip x (inj₁ p) = inj₂ (≤-trans (≤-reflexive (u-neg x 0)) (neg-antimono-≤ p))
sign-flip x (inj₂ q) = inj₁ (≤-trans (neg-antimono-≤ q) (≤-reflexive (sym (l-neg x 0))))

-- The signed sine is odd with respect to the carried witness: negating the
-- carrier negates the value, and the evenness of the plain sine supplies the
-- positive branch while its double negation supplies the negative one.
--
-- 有符号正弦相对携带见证为奇：载元取负即取值取反；正支由无符号正弦的偶性
-- 供给，负支由二重取反供给。
sinSgn-neg : (x : RealI) (s : (0ℚ ≤ l x 0) ⊎ (u x 0 ≤ 0ℚ))
  → sinSgn (negℝ x) (sign-flip x s) ≈ℝ negℝ (sinSgn x s)
sinSgn-neg x (inj₁ p) = ≈-neg (sin-dia-neg x)
sinSgn-neg x (inj₂ q) = ≈ℝ-trans (sin-dia-neg x) (≈ℝ-sym (negℝ-negℝ (sinDia x)))

------------------------------------------------------------------------
-- The non-negative premise has to be kept: a negated point sits below zero
--
-- 非负前提不可省：取负的点落在零下

-- The upper endpoint of the point at one is positive, because the centre is
-- one and it sits below the upper endpoint.
--
-- 在 1 处的点的上端点为正：中心为一且位于上端点之下。
0<u-point : 0ℚ < u (point 1ℚ) 0
0<u-point =
  <-≤-trans (<-respʳ-≡ (sym (centre-point 1ℚ 0)) 0<1) (centre-u (point 1ℚ) 0)

-- Negating flips the endpoints, so the lower endpoint of the negated point is
-- the negated upper endpoint and hence below zero.
--
-- 取负翻转端点，故取负的点的下端点即取反的上端点，因而在零下。
l-neg-point-below : l (negℝ (point 1ℚ)) 0 < 0ℚ
l-neg-point-below =
  ≤-<-trans (≤-reflexive (l-neg (point 1ℚ) 0)) (neg-antimono-< 0<u-point)

-- Hence the non-negative premise is not universally satisfiable; any later use
-- of the shift lemmas must keep it explicitly.
--
-- 因此非负前提并非处处可满足；此后引用平移引理时须显式保留该前提。
sinSgn-premise-not-universal : ¬ ((x : RealI) → 0ℚ ≤ l x 0)
sinSgn-premise-not-universal all =
  <-irrefl refl (≤-<-trans (all (negℝ (point 1ℚ))) l-neg-point-below)

------------------------------------------------------------------------
-- The non-negative premise is not a consequence of the order
--
-- 非负前提不是序关系的推论

-- Zero itself is non-negative as a real, yet its level-zero lower endpoint is
-- the negated dyadic tolerance, so it lies below zero. Hence requiring
-- `0ℝ ≤ℝ x` does not yield `0ℚ ≤ l x 0`: the premise lives at a rational level
-- and no order-theoretic hypothesis can discharge it.
--
-- 零本身作为实数非负，但其第零层下端点即取反的二进容差，故落在零下。因此
-- 「`0ℝ ≤ℝ x`」推不出「`0ℚ ≤ l x 0`」：该前提处在有理层，任何序论假设都无法
-- 消去它。
0ℝ-l≡ : l 0ℝ 0 ≡ (- δ 0) + 0ℚ
0ℝ-l≡ = l-dyadic 0ℚ 0

-- The negated level-zero dyadic tolerance is strictly below zero.
--
-- 第零层取反的二进容差严格小于零。
neg-δ-below : (- δ 0) + 0ℚ < - 0ℚ
neg-δ-below =
  <-respˡ-≡ (sym (+-identityʳ (- δ 0))) (neg-antimono-< (δ-pos 0))

0ℝ-l-below : l 0ℝ 0 < 0ℚ
0ℝ-l-below = <-respˡ-≡ (sym 0ℝ-l≡) (<-respʳ-≡ neg-0 neg-δ-below)

-- No order-theoretic hypothesis yields the level-zero rational lower bound.
--
-- 任何序论假设都推不出第零层的有理下界。
nn-premise-not-from-order : ¬ ((x : RealI) → 0ℝ ≤ℝ x → 0ℚ ≤ l x 0)
nn-premise-not-from-order all =
  <-irrefl refl (≤-<-trans (all 0ℝ ≤ℝ-refl) 0ℝ-l-below)

------------------------------------------------------------------------
-- Basepoints that carry the non-negative lower endpoint
--
-- 自带非负下端点的基点

-- A point whose rational value clears the level-zero radius carries the
-- premise that the shift lemmas ask for.
--
-- 有理值越过第零层半径的点，自带平移引理所需的前提。
xl-of-point : (q : ℚ) → δ 0 ≤ q → 0ℚ ≤ l (point q) 0
xl-of-point q h = ≤-respˡ-≈ (sym (+-inverseʳ (δ 0))) (+-monoˡ-≤ (- δ 0) h)

-- Not every point carries it: the zero point sits half a radius below zero.
--
-- 并非每个点都自带：零点落在零下半个半径处。
xl-not-universal : ¬ ((q : ℚ) → 0ℚ ≤ l (point q) 0)
xl-not-universal all = <-irrefl refl (≤-<-trans (all 0ℚ) 0ℝ-l-below)

------------------------------------------------------------------------
-- Basepoints that carry the non-positive upper endpoint
--
-- 自带非正上端点的基点

-- A point whose rational value keeps half a radius to the left carries the
-- negative branch of the signed sine.
--
-- 有理值留在零左半个半径的基点，自带有符号正弦的负支见证。
u-of-point-nn : (q : ℚ) → q ≤ - δ 0 → u (point q) 0 ≤ 0ℚ
u-of-point-nn q h = ≤-respʳ-≈ (+-inverseˡ (δ 0)) (+-monoˡ-≤ (δ 0) h)

-- Not every point carries it: the zero point ends half a radius above zero.
--
-- 并非每个点都自带：零点的上端点停在零上半个半径处。
u-not-universal : ¬ ((q : ℚ) → u (point q) 0 ≤ 0ℚ)
u-not-universal all =
  <-irrefl refl (<-≤-trans (δ-pos 0) (≤-respˡ-≈ (+-identityˡ (δ 0)) (all 0ℚ)))

------------------------------------------------------------------------
-- The target constant can only take the positive branch
--
-- 目标常数只可能走正支

-- At atan one the upper endpoint stays positive, so the negative branch of the
-- signed sine is unreachable there.
--
-- atan 1 的上端点保持正，故有符号正弦在其上走不到负支。
atan1-u-not-nonpos : ¬ (u atan1 0 ≤ 0ℚ)
atan1-u-not-nonpos q = <-irrefl refl (<-≤-trans atan1-u-pos q)

-- Hence the signed sine at atan one does not depend on the carried witness:
-- the positive branch is the plain sine, and the negative branch is empty.
--
-- 因此在 atan 1 上有符号正弦不依赖所携带的见证：正支即无符号正弦，负支为空。
sinSgn-atan1-nn : (s : (0ℚ ≤ l atan1 0) ⊎ (u atan1 0 ≤ 0ℚ))
  → sinSgn atan1 s ≈ℝ sinDia atan1
sinSgn-atan1-nn (inj₁ p) = sinSgn-nn atan1 p
sinSgn-atan1-nn (inj₂ q) = ⊥-elim (atan1-u-not-nonpos q)

------------------------------------------------------------------------
-- The shift identity at atan one
--
-- atan 1 处的平移恒等式

-- At atan one the two static hypotheses of the shift identity are already in
-- the library: the lower endpoint is non-negative, and the magnitude stays
-- below two. The only surviving hypothesis is the per-level bound on the
-- shifted carrier, so the h-branch of the derivative needs that bound, and not
-- the sign witness.
--
-- 在 atan 1 处，平移恒等式的两条静态前提库里已有：下端点非负、量级不超过二。
-- 仅存的前提是移位后载元的逐层界，故导数的平移支要的是这条界，而不是符号见证。
cos-dia-shift-atan1 :
  (h : ℚ) (0≤h : 0ℚ ≤ h) (h≤2 : h ≤ 2ℚ)
  (cb2 : (m : ℕ) → ∣ centre (atan1 +ℝ embedℚ h) m ∣ ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia (atan1 +ℝ embedℚ h)) (suc n)
          - (centre (cosDia atan1) (suc n) * centre (cosDia (embedℚ h)) (suc n)
             - centre (sinDia atan1) (suc n) * centre (sinDia (embedℚ h)) (suc n)) ∣ < ε k)
cos-dia-shift-atan1 h 0≤h h≤2 cb2 k =
  cos-dia-shift-nn atan1 atan1-l-nonNeg h 0≤h h≤2 atan1-mag≤two cb2 k

-- The per-level bound on the shifted carrier collapses to a single bound on
-- the endpoint magnitude, since the centre never leaves that magnitude.
--
-- 移位载元的逐层界可折成端点量级的一条界，因为中心始终不越出该量级。
cos-dia-shift-mag-atan1 :
  (h : ℚ) (0≤h : 0ℚ ≤ h) (h≤2 : h ≤ 2ℚ)
  (xm : mag (RealI.l (atan1 +ℝ embedℚ h)) (RealI.u (atan1 +ℝ embedℚ h)) ≤ 2ℚ)
  (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia (atan1 +ℝ embedℚ h)) (suc n)
          - (centre (cosDia atan1) (suc n) * centre (cosDia (embedℚ h)) (suc n)
             - centre (sinDia atan1) (suc n) * centre (sinDia (embedℚ h)) (suc n)) ∣ < ε k)
cos-dia-shift-mag-atan1 h 0≤h h≤2 xm k =
  cos-dia-shift-atan1 h 0≤h h≤2
    (λ m → abs-centre≤two-mag (atan1 +ℝ embedℚ h) m xm) k

------------------------------------------------------------------------
-- The magnitude bound fails on the full h window
--
-- 量级界在整段 h 上失败

-- The upper endpoint of a shifted carrier reads off as the old upper endpoint
-- plus the level-zero radius and the shift.
--
-- 移位载元的上端点等于原上端点加上第零层半径与平移量。
u-atan1-shift-form : (q : ℚ) → u (atan1 +ℝ embedℚ q) 0 ≡ u atan1 0 + (δ 0 + q)
u-atan1-shift-form q =
  trans (u-hom atan1 (embedℚ q) 0) (cong (λ z → u atan1 0 + z) (u-embedℚ q 0))

-- The shifted upper endpoint at a shift of two exceeds two, because the upper
-- endpoint of atan one is positive and two radii are added.
--
-- 平移量为二时移位上端点超过二，因为 atan 1 的上端点为正且加了两个半径。
atan1-sum-pos : 0ℚ < u atan1 0 + δ 0
atan1-sum-pos = <-respˡ-≡ (sym (+-identityˡ 0ℚ)) (+-mono-< atan1-u-pos (δ-pos 0))

-- Two radii plus the positive upper endpoint of atan one exceed two.
--
-- 两个半径加上 atan 1 的正上端点超过二。
atan1-sum-two-pos : 2ℚ < u atan1 0 + (δ 0 + 2ℚ)
atan1-sum-two-pos =
  <-respʳ-≡ (+-assoc (u atan1 0) (δ 0) 2ℚ)
    (<-respʳ-≡ (+-comm 2ℚ (u atan1 0 + δ 0))
      (<-respˡ-≡ (sym (+-identityʳ 2ℚ)) (+-monoʳ-< 2ℚ atan1-sum-pos)))

-- For any shift whose shifted upper endpoint sum is non-negative, the shifted
-- upper endpoint itself is non-negative.
--
-- 只要移位上端点之和非负，移位上端点即非负。
atan1-shift-u-nonneg :
  (h : ℚ) → 0ℚ ≤ u atan1 0 + (δ 0 + h) → 0ℚ ≤ u (atan1 +ℝ embedℚ h) 0
atan1-shift-u-nonneg h 0≤s =
  ≤-respʳ-≈ (sym (u-atan1-shift-form h)) 0≤s

-- The shifted upper endpoint lies within the magnitude of its carrier.
--
-- 移位上端点落在其载元的量级之内。
atan1-shift-abs≤mag :
  (h : ℚ) → ∣ u (atan1 +ℝ embedℚ h) 0 ∣
    ≤ mag (l (atan1 +ℝ embedℚ h) 0) (u (atan1 +ℝ embedℚ h) 0)
atan1-shift-abs≤mag h =
  mag-≤ {l = l (atan1 +ℝ embedℚ h) 0} {u = u (atan1 +ℝ embedℚ h) 0}
       {x = u (atan1 +ℝ embedℚ h) 0}
    (l≤u (atan1 +ℝ embedℚ h) 0) (≤-refl)

-- A shifted upper endpoint sum above two makes the shifted upper endpoint
-- larger than two in absolute value.
--
-- 移位上端点之和越过二时，移位上端点的绝对值亦大于二。
atan1-shift-abs-pos :
  (h : ℚ) → 2ℚ < u atan1 0 + (δ 0 + h) → 2ℚ < ∣ u (atan1 +ℝ embedℚ h) 0 ∣
atan1-shift-abs-pos h 2<s =
  <-respʳ-≡ (sym (0≤p⇒∣p∣≡p
    (atan1-shift-u-nonneg h (≤-trans 0≤2ℚ (<⇒≤ 2<s)))))
    (<-respʳ-≡ (sym (u-atan1-shift-form h)) 2<s)

atan1-shift-abs≤two :
  (h : ℚ) → mag (l (atan1 +ℝ embedℚ h) 0) (u (atan1 +ℝ embedℚ h) 0) ≤ 2ℚ
  → ∣ u (atan1 +ℝ embedℚ h) 0 ∣ ≤ 2ℚ
atan1-shift-abs≤two h hm = ≤-trans (atan1-shift-abs≤mag h) hm

-- Hence the magnitude bound of the shift identity fails as soon as the shifted
-- upper endpoint sum passes two: the window carried by the identity cannot be
-- used as a whole.
--
-- 故当移位上端点之和越过二时，平移恒等式的量级界即失败：该恒等式携带的整段窗口不能整段使用。
atan1-shift-mag-impossible-general :
  (h : ℚ) → 2ℚ < u atan1 0 + (δ 0 + h)
  → ¬ (mag (l (atan1 +ℝ embedℚ h) 0) (u (atan1 +ℝ embedℚ h) 0) ≤ 2ℚ)
atan1-shift-mag-impossible-general h 2<s hm =
  <-irrefl refl (<-≤-trans (atan1-shift-abs-pos h 2<s) (atan1-shift-abs≤two h hm))

-- The shift of two is the instance of the general barrier at two.
--
-- 平移量为二是该一般护栏在二处的实例。
atan1-shift-two-mag-impossible :
  ¬ (mag (l (atan1 +ℝ embedℚ 2ℚ) 0) (u (atan1 +ℝ embedℚ 2ℚ) 0) ≤ 2ℚ)
atan1-shift-two-mag-impossible =
  atan1-shift-mag-impossible-general 2ℚ atan1-sum-two-pos

-- The lower endpoint of a shifted carrier reads off as the old lower endpoint
-- plus the negated level-zero radius and the shift.
--
-- 移位载元的下端点等于原下端点加上取负的第零层半径与平移量。
l-atan1-shift-form : (q : ℚ) → l (atan1 +ℝ embedℚ q) 0 ≡ l atan1 0 + (- δ 0 + q)
l-atan1-shift-form q =
  trans (l-hom atan1 (embedℚ q) 0) (cong (λ z → l atan1 0 + z) (l-embedℚ q 0))

-- A shifted lower endpoint is non-positive once its sum lies below minus two.
--
-- 移位下端点之和低于负二时，移位下端点的相反数非负。
atan1-shift-l-neg-nonneg :
  (h : ℚ) → l atan1 0 + (- δ 0 + h) < - 2ℚ → 0ℚ ≤ - l (atan1 +ℝ embedℚ h) 0
atan1-shift-l-neg-nonneg h p =
  ≤-trans 0≤2ℚ
    (≤-respˡ-≈ (neg-involutive 2ℚ)
      (neg-antimono-≤ (<⇒≤ (<-respˡ-≡ (sym (l-atan1-shift-form h)) p))))

-- A shifted lower endpoint sum below minus two makes the shifted lower
-- endpoint larger than two in absolute value.
--
-- 移位下端点之和低于负二时，移位下端点的绝对值亦大于二。
atan1-shift-l-abs-pos :
  (h : ℚ) → l atan1 0 + (- δ 0 + h) < - 2ℚ
  → 2ℚ < ∣ l (atan1 +ℝ embedℚ h) 0 ∣
atan1-shift-l-abs-pos h p =
  <-respʳ-≡
    (sym (trans (sym (∣-p∣≡∣p∣ (l (atan1 +ℝ embedℚ h) 0)))
      (0≤p⇒∣p∣≡p { - l (atan1 +ℝ embedℚ h) 0 } (atan1-shift-l-neg-nonneg h p))))
    (<-respˡ-≡ (neg-involutive 2ℚ)
      (neg-antimono-< (<-respˡ-≡ (sym (l-atan1-shift-form h)) p)))

-- The shifted lower endpoint lies within the magnitude of its carrier.
--
-- 移位下端点落在其载元的量级之内。
atan1-shift-l-abs≤mag :
  (h : ℚ) → ∣ l (atan1 +ℝ embedℚ h) 0 ∣
    ≤ mag (l (atan1 +ℝ embedℚ h) 0) (u (atan1 +ℝ embedℚ h) 0)
atan1-shift-l-abs≤mag h =
  mag-≤ {l = l (atan1 +ℝ embedℚ h) 0} {u = u (atan1 +ℝ embedℚ h) 0}
       {x = l (atan1 +ℝ embedℚ h) 0}
    (≤-refl) (l≤u (atan1 +ℝ embedℚ h) 0)

atan1-shift-l-abs≤two :
  (h : ℚ) → mag (l (atan1 +ℝ embedℚ h) 0) (u (atan1 +ℝ embedℚ h) 0) ≤ 2ℚ
  → ∣ l (atan1 +ℝ embedℚ h) 0 ∣ ≤ 2ℚ
atan1-shift-l-abs≤two h hm = ≤-trans (atan1-shift-l-abs≤mag h) hm

-- The general barrier also holds on the lower side: the window is bounded
-- from below by the same arithmetic reading of the shifted lower endpoint.
--
-- 一般护栏在下端一侧同样成立：窗口由移位下端点的同一算术读法从下方封住。
atan1-shift-mag-impossible-neg :
  (h : ℚ) → l atan1 0 + (- δ 0 + h) < - 2ℚ
  → ¬ (mag (l (atan1 +ℝ embedℚ h) 0) (u (atan1 +ℝ embedℚ h) 0) ≤ 2ℚ)
atan1-shift-mag-impossible-neg h p hm =
  <-irrefl refl (<-≤-trans (atan1-shift-l-abs-pos h p) (atan1-shift-l-abs≤two h hm))

-- The barrier read as a window, upper side: a magnitude bound of two forces
-- the shifted upper endpoint sum back to two at most.
--
-- 护栏的窗口形态·上侧：量级界为二时，移位上端点之和被压回二以下。
atan1-shift-mag-two-h-upper :
  (h : ℚ) → mag (l (atan1 +ℝ embedℚ h) 0) (u (atan1 +ℝ embedℚ h) 0) ≤ 2ℚ
  → u atan1 0 + (δ 0 + h) ≤ 2ℚ
atan1-shift-mag-two-h-upper h hm =
  ≮⇒≥ {x = 2ℚ} {y = u atan1 0 + (δ 0 + h)}
    (λ 2<s → atan1-shift-mag-impossible-general h 2<s hm)

-- The barrier read as a window, lower side: the same bound forces the shifted
-- lower endpoint sum back above minus two.
--
-- 护栏的窗口形态·下侧：同一界把移位下端点之和抬回负二以上。
atan1-shift-mag-two-h-lower :
  (h : ℚ) → mag (l (atan1 +ℝ embedℚ h) 0) (u (atan1 +ℝ embedℚ h) 0) ≤ 2ℚ
  → - 2ℚ ≤ l atan1 0 + (- δ 0 + h)
atan1-shift-mag-two-h-lower h hm =
  ≮⇒≥ {x = l atan1 0 + (- δ 0 + h)} {y = - 2ℚ}
    (λ p → atan1-shift-mag-impossible-neg h p hm)

-- The window, made sufficient: an arithmetic bound on the two shift sizes
-- keeps the magnitude bound of two alive at the shifted point.
--
-- 窗口的充分形：两个平移量的算术界保住了移位点处的量级界二。
atan1-shift-mag≤two-of-window :
  (h : ℚ) → mag (l atan1 0) (u atan1 0) + (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣) ≤ 2ℚ
  → mag (l (atan1 +ℝ embedℚ h) 0) (u (atan1 +ℝ embedℚ h) 0) ≤ 2ℚ
atan1-shift-mag≤two-of-window h win =
  ≤-trans
    (≤-respˡ-≈ (sym (cong₂ mag (l-atan1-shift-form h) (u-atan1-shift-form h)))
      (mag-shift₂-≤ (l atan1 0) (u atan1 0) (- δ 0 + h) (δ 0 + h)))
    win

------------------------------------------------------------------------
-- The window supplies the magnitude bound
--
-- 窗口供应量级界

-- The magnitude bound required by the shifted derivative follows from a purely
-- rational window on the two shift values, so no witness of the bound itself
-- has to be assumed.
--
-- 移位导数所需的量级界可由两个平移量上的一条纯有理窗口给出，故无需预设该界本身的见证。
cos-dia-shift-window :
  (h : ℚ) (0≤h : 0ℚ ≤ h) (h≤2 : h ≤ 2ℚ)
  (win : mag (l atan1 0) (u atan1 0) + (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣) ≤ 2ℚ)
  (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia (atan1 +ℝ embedℚ h)) (suc n)
          - (centre (cosDia atan1) (suc n) * centre (cosDia (embedℚ h)) (suc n)
             - centre (sinDia atan1) (suc n) * centre (sinDia (embedℚ h)) (suc n)) ∣ < ε k)
cos-dia-shift-window h 0≤h h≤2 win k =
  cos-dia-shift-mag-atan1 h 0≤h h≤2
    (atan1-shift-mag≤two-of-window h win) k

------------------------------------------------------------------------
-- The window is bounded above
--
-- 窗口有上界

-- The magnitude of atan one is non-negative, since it dominates a non-negative
-- absolute value of the lower endpoint.
--
-- atan 1 的量级非负，因为它被一个非负有界端点的绝对值压着。
0≤mag-atan1 : 0ℚ ≤ mag (l atan1 0) (u atan1 0)
0≤mag-atan1 =
  ≤-trans (0≤∣p∣ (l atan1 0)) (p≤p⊔q (∣ l atan1 0 ∣) (∣ u atan1 0 ∣))

-- The combined term of the magnitude and the level-zero radius plus the shift
-- exceeds two as soon as the last two exceed two together.
--
-- 只要第零层半径与平移量之和超过二，量级与该和之和也超过二。
atan1-mag-plus-lower :
  (h : ℚ) → 2ℚ < δ 0 + h → 2ℚ < mag (l atan1 0) (u atan1 0) + (δ 0 + h)
atan1-mag-plus-lower h 2<δh =
  <-≤-trans 2<δh
    (≤-respʳ-≈ (+-comm (δ 0 + h) (mag (l atan1 0) (u atan1 0)))
      (le-plus (δ 0 + h) (mag (l atan1 0) (u atan1 0)) 0≤mag-atan1))

-- The level-zero radius plus the shift never exceeds the strategy value of the
-- two shift values.
--
-- 第零层半径与平移量之和不超过两个平移量的策略值。
shift-sum-≤ :
  (h : ℚ) → δ 0 + h ≤ (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣)
shift-sum-≤ h =
  p≤q⇒p≤r⊔q (∣ - δ 0 + h ∣) (r≤|r| (δ 0 + h))

------------------------------------------------------------------------
-- The arithmetic consequence of the window
--
-- 窗口的算术后果

-- The window squeezes the magnitude plus the level-zero radius and the shift,
-- since the strategy value of the two shift terms dominates that sum.  This is
-- the normal form downstream arithmetic consumes.
--
-- 由于两个平移量的策略值压着该和，窗口也就压住了「量级 + 第零层半径 + 平移量」。这是下游算术消费的规范形。
atan1-window-shift-sum :
  (h : ℚ)
  → mag (l atan1 0) (u atan1 0) + (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣) ≤ 2ℚ
  → mag (l atan1 0) (u atan1 0) + (δ 0 + h) ≤ 2ℚ
atan1-window-shift-sum h win =
  ≤-trans
    (+-mono-≤ {mag (l atan1 0) (u atan1 0)} {mag (l atan1 0) (u atan1 0)}
      {δ 0 + h} {(∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣)} ≤-refl (shift-sum-≤ h))
    win

-- The rational window fails as soon as the level-zero radius and the shift add
-- up to more than two, because the magnitude term is non-negative.
--
-- 只要第零层半径与平移量之和超过二，由于量级项非负，该有理窗口不成立。
atan1-window-impossible :
  (h : ℚ) → 2ℚ < δ 0 + h
  → ¬ (mag (l atan1 0) (u atan1 0) + (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣) ≤ 2ℚ)
atan1-window-impossible h 2<δh win =
  <-irrefl refl
    (<-≤-trans (atan1-mag-plus-lower h 2<δh)
      (atan1-window-shift-sum h win))

------------------------------------------------------------------------
-- A strict lower bound on the magnitude
--
-- 量级的一个严格下界

-- The magnitude of atan one exceeds one, since its upper endpoint does and
-- the upper endpoint is dominated by the magnitude.
--
-- atan 1 的量级超过一，因为它的上端点超过一，而上端点被量级控制。
one-lt-mag-atan1 : 1ℚ < mag (l atan1 0) (u atan1 0)
one-lt-mag-atan1 = <-≤-trans one-lt-u-atan1 u-atan1≤mag

------------------------------------------------------------------------
-- The window also fails when the shift term exceeds one
--
-- 平移项超过一时窗口同样失败

-- Since the magnitude already exceeds one, the window fails as soon as the
-- strategy value of the shift terms also exceeds one; no upper bound on the
-- shift itself is needed.
--
-- 由于量级已超过一，只要两个平移量的策略值也超过一，窗口就不成立；无需对平移量本身设上界。
atan1-window-impossible-of-one :
  (h : ℚ) → 1ℚ < (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣)
  → ¬ (mag (l atan1 0) (u atan1 0) + (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣) ≤ 1ℚ + 1ℚ)
atan1-window-impossible-of-one h 1<t win =
  <-irrefl refl
    (<-≤-trans
      (+-mono-< {1ℚ} {mag (l atan1 0) (u atan1 0)} {1ℚ}
        {(∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣)} one-lt-mag-atan1 1<t)
      win)

------------------------------------------------------------------------
-- The window forces the shift to stay below one half
--
-- 窗口迫使平移量停在一半以下

-- The window forces one plus the level-zero radius and the shift to stay
-- below two, since the magnitude alone already exceeds one.  Reading this
-- bound as an upper bound on the shift needs the cancellation law, so the
-- strict inequality is kept as the normal form.
--
-- 窗口迫使「一加第零层半径加平移量」停在二以下，因为量级本身已超过一。要把它读成平移量的上界需消去律，故此处只保留该严格不等式的规范形。
atan1-window-shift-one :
  (h : ℚ)
  → mag (l atan1 0) (u atan1 0) + (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣) ≤ 2ℚ
  → 1ℚ + (δ 0 + h) < 2ℚ
atan1-window-shift-one h win =
  <-≤-trans
    (+-mono-<-≤ {1ℚ} {mag (l atan1 0) (u atan1 0)} {δ 0 + h} {δ 0 + h}
      one-lt-mag-atan1 ≤-refl)
    (atan1-window-shift-sum h win)

------------------------------------------------------------------------
-- The magnitude premise of the window from a bound on the shift value
--
-- 由平移量的界给出窗口的量级前提

-- Three halves plus a half is two, by the three halves form and the two
-- halves identity.
--
-- 二分之三加二分之一等于二，由三半等式与两个一半的恒等式给出。
three-halves-eq : (1ℚ + half) + half ≡ 2ℚ
three-halves-eq = begin
  (1ℚ + half) + half ≡⟨ +-assoc 1ℚ half half ⟩
  1ℚ + (half + half) ≡⟨ cong (1ℚ +_) half+half≡1 ⟩
  1ℚ + 1ℚ ≡⟨ sym 2ℚ≡1+1 ⟩
  2ℚ ∎

-- Three halves plus a half stays below two, by the equality above.
--
-- 二分之三加二分之一不超过二，由上一条等式给出。
three-halves-plus-half : (1ℚ + half) + half ≤ 2ℚ
three-halves-plus-half = ≤-reflexive three-halves-eq

-- If the strategy value of the two shift terms stays within one half, the
-- magnitude premise of the window holds, since the magnitude of atan one
-- stays within three halves.
--
-- 若两个平移量的策略值不超过一半，窗口的量级前提即成立，因为 atan 1 的量级不超过二分之三。
window-of-shift-half :
  (m t : ℚ) → m ≤ 1ℚ + half → t ≤ half → m + t ≤ 2ℚ
window-of-shift-half m t m≤ t≤ =
  ≤-trans (+-mono-≤ m≤ t≤) three-halves-plus-half

-- The atan-one magnitude plus a half-bounded shift stays within two.
--
-- atan 1 的量级加上被一半界住的平移量仍不超过二。
atan1-window-of-shift-half :
  (h : ℚ) → (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣) ≤ half
  → mag (l atan1 0) (u atan1 0) + (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣) ≤ 2ℚ
atan1-window-of-shift-half h t≤half =
  window-of-shift-half (mag (l atan1 0) (u atan1 0))
    (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣)
    (≤-respʳ-≈ three-halves-form atan1-mag≤three-halves) t≤half

------------------------------------------------------------------------
-- The shift value at the zero shift
--
-- 零平移处的平移量

-- The absolute value of delta zero is a half, since delta zero is a half and
-- a half is non-negative.
--
-- δ 0 的绝对值是一半，因为 δ 0 就是一半而非负。
∣δ0∣≡half : ∣ δ 0 ∣ ≡ half
∣δ0∣≡half = trans (cong ∣_∣ δ0≡half) (0≤p⇒∣p∣≡p 0≤half)

-- The upper shift value at the zero shift stays within a half.
--
-- 零平移处的上平移量不超过一半。
t-zero-u : ∣ δ 0 + 0ℚ ∣ ≤ half
t-zero-u = ≤-reflexive (trans (cong ∣_∣ (+-identityʳ (δ 0))) ∣δ0∣≡half)

-- The negated delta zero absorbs the zero, by the right identity.
--
-- 取负的 δ 0 吸收零元，由右单位律给出。
negδ0-plus-zero : - δ 0 + 0ℚ ≡ - δ 0
negδ0-plus-zero = +-identityʳ (- δ 0)

-- The lower shift value at the zero shift stays within a half, by the
-- negation law of the absolute value.
--
-- 零平移处的下平移量不超过一半，由绝对值的取负律给出。
t-zero-l : ∣ - δ 0 + 0ℚ ∣ ≤ half
t-zero-l = ≤-reflexive (begin
  ∣ - δ 0 + 0ℚ ∣ ≡⟨ cong ∣_∣ negδ0-plus-zero ⟩
  ∣ - δ 0 ∣ ≡⟨ ∣-p∣≡∣p∣ (δ 0) ⟩
  ∣ δ 0 ∣ ≡⟨ ∣δ0∣≡half ⟩
  half ∎)

-- Both shift values at the zero shift stay within a half.
--
-- 零平移处的两个平移量都不超过一半。
atan1-window-t-zero : (∣ - δ 0 + 0ℚ ∣ ⊔ ∣ δ 0 + 0ℚ ∣) ≤ half
atan1-window-t-zero = ⊔-lub t-zero-l t-zero-u

-- The magnitude premise of the window holds at the zero shift, by the bound
-- on the two shift values.
--
-- 零平移处的窗口量级前提成立，由两个平移量的界给出。
atan1-window-at-zero :
  mag (l atan1 0) (u atan1 0) + (∣ - δ 0 + 0ℚ ∣ ⊔ ∣ δ 0 + 0ℚ ∣) ≤ 2ℚ
atan1-window-at-zero = atan1-window-of-shift-half 0ℚ atan1-window-t-zero

-- The magnitude bound of two holds at the zero shift, so the window is
-- inhabited at that shift of the point of atan one.
--
-- 零平移处的量级界二成立，故 atan 1 在该平移点上窗口非空。
atan1-shift-mag≤two-zero :
  mag (l (atan1 +ℝ embedℚ 0ℚ) 0) (u (atan1 +ℝ embedℚ 0ℚ) 0) ≤ 2ℚ
atan1-shift-mag≤two-zero = atan1-shift-mag≤two-of-window 0ℚ atan1-window-at-zero

------------------------------------------------------------------------
-- The shift at the zero shift
--
-- 零平移处的平移

-- The cosine shift identity at the zero shift, obtained by instantiating the
-- window at zero; the window premise is discharged by the zero shift bound.
--
-- 零平移处的余弦平移恒等式，由窗口在零处的实例得到；窗口前提由零平移的界消去。
cos-dia-shift-zero :
  (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia (atan1 +ℝ embedℚ 0ℚ)) (suc n)
          - (centre (cosDia atan1) (suc n) * centre (cosDia (embedℚ 0ℚ)) (suc n)
             - centre (sinDia atan1) (suc n) * centre (sinDia (embedℚ 0ℚ)) (suc n)) ∣ < ε k)
cos-dia-shift-zero k =
  cos-dia-shift-window 0ℚ (≤-refl {0ℚ}) 0≤2ℚ atan1-window-at-zero k

------------------------------------------------------------------------
-- The window at the constant three
--
-- 常数三之下的窗口

-- Two copies of one plus a half add up to one plus two, by the two halves
-- identity; the parameter is kept a variable so no concrete reduction fires.
--
-- 两份「一加一半」合起来是一加二，由两个一半的恒等式给出；参数保持变量形，避免具体归约。
sum-two-halves : (h : ℚ) → h + h ≡ 1ℚ → (1ℚ + h) + (1ℚ + h) ≡ 1ℚ + 2ℚ
sum-two-halves h hh = begin
  (1ℚ + h) + (1ℚ + h) ≡⟨ +-assoc 1ℚ h (1ℚ + h) ⟩
  1ℚ + (h + (1ℚ + h)) ≡⟨ cong (1ℚ +_) (sym (+-assoc h 1ℚ h)) ⟩
  1ℚ + ((h + 1ℚ) + h) ≡⟨ cong (1ℚ +_) (cong (_+ h) (+-comm h 1ℚ)) ⟩
  1ℚ + ((1ℚ + h) + h) ≡⟨ cong (1ℚ +_) (+-assoc 1ℚ h h) ⟩
  1ℚ + (1ℚ + (h + h)) ≡⟨ cong (1ℚ +_) (cong (1ℚ +_) hh) ⟩
  1ℚ + (1ℚ + 1ℚ) ≡⟨ cong (1ℚ +_) (sym 2ℚ≡1+1) ⟩
  1ℚ + 2ℚ ∎

-- Two copies of one plus a half stay within one plus two.
--
-- 两份「一加一半」不超过一加二。
three-double≤ : (1ℚ + half) + (1ℚ + half) ≤ 1ℚ + 2ℚ
three-double≤ = ≤-reflexive (sum-two-halves half half+half≡1)

-- The window's magnitude premise at the constant three, from a bound of three
-- halves on the two shift values.
--
-- 常数三之下的窗口量级前提：两个平移量的界取二分之三即可。
window-of-shift-three :
  (m t : ℚ) → m ≤ 1ℚ + half → t ≤ 1ℚ + half → m + t ≤ 1ℚ + 2ℚ
window-of-shift-three m t m≤ t≤ = ≤-trans (+-mono-≤ m≤ t≤) three-double≤

-- The window at the constant three: the same shift bound of three halves now
-- covers a whole segment instead of the single zero shift.
--
-- 常数三之下的窗口：同一条二分之三的平移界，现在覆盖一整段而不只是零这一个点。
atan1-window-of-shift-three :
  (h : ℚ) → (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣) ≤ 1ℚ + half
  → mag (l atan1 0) (u atan1 0) + (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣) ≤ 1ℚ + 2ℚ
atan1-window-of-shift-three h t≤ =
  window-of-shift-three (mag (l atan1 0) (u atan1 0))
    (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣)
    (≤-respʳ-≈ three-halves-form atan1-mag≤three-halves) t≤

-- The constant three window at the zero shift, by the zero shift bound.
--
-- 零平移处的常数三窗口，由零平移的界给出。
atan1-window-three-zero :
  mag (l atan1 0) (u atan1 0) + (∣ - δ 0 + 0ℚ ∣ ⊔ ∣ δ 0 + 0ℚ ∣) ≤ 1ℚ + 2ℚ
atan1-window-three-zero =
  atan1-window-of-shift-three 0ℚ (≤-trans atan1-window-t-zero half≤1+half)

------------------------------------------------------------------------
-- The shift value from a bound on the argument
--
-- 由自变量的界给出平移量

-- A half plus the absolute value of the argument stays within one plus a
-- half, since the absolute value stays within one.
--
-- 一半加自变量的绝对值不超过一加一半，因为该绝对值不超过一。
half-plus-abs : (h : ℚ) → ∣ h ∣ ≤ 1ℚ → half + ∣ h ∣ ≤ 1ℚ + half
half-plus-abs h h≤ =
  ≤-respʳ-≈ (+-comm half 1ℚ) (+-mono-≤ {half} {half} {∣ h ∣} {1ℚ} ≤-refl h≤)

-- The shifted lower value stays within a half plus the absolute value, by the
-- triangle inequality and the absolute value of delta zero.
--
-- 下平移值不超过一半加自变量的绝对值，由三角不等式与 δ 0 的绝对值给出。
shift-abs-of : (p : ℚ) → ∣ p ∣ ≡ half → (h : ℚ) → ∣ p + h ∣ ≤ half + ∣ h ∣
shift-abs-of p p≡half h =
  ≤-respʳ-≈ (cong (_+ ∣ h ∣) p≡half) (∣p+q∣≤∣p∣+∣q∣ p h)

-- The shifted lower value obeys the triangle bound with delta zero.
--
-- 下平移值满足含 δ 0 的三角界。
shift-abs-l : (h : ℚ) → ∣ - δ 0 + h ∣ ≤ half + ∣ h ∣
shift-abs-l h =
  shift-abs-of (- δ 0) (trans (∣-p∣≡∣p∣ (δ 0)) ∣δ0∣≡half) h

-- The shifted upper value stays within a half plus the absolute value, by the
-- triangle inequality and the absolute value of delta zero.
--
-- 上平移值不超过一半加自变量的绝对值，由三角不等式与 δ 0 的绝对值给出。
shift-abs-u : (h : ℚ) → ∣ δ 0 + h ∣ ≤ half + ∣ h ∣
shift-abs-u h = shift-abs-of (δ 0) ∣δ0∣≡half h

-- The shifted lower value stays within one plus a half once the argument is
-- bounded by one.
--
-- 自变量被一界住时，下平移值不超过一加一半。
shift-value-l : (h : ℚ) → ∣ h ∣ ≤ 1ℚ → ∣ - δ 0 + h ∣ ≤ 1ℚ + half
shift-value-l h h≤ = ≤-trans (shift-abs-l h) (half-plus-abs h h≤)

-- The shifted upper value stays within one plus a half once the argument is
-- bounded by one.
--
-- 自变量被一界住时，上平移值不超过一加一半。
shift-value-u : (h : ℚ) → ∣ h ∣ ≤ 1ℚ → ∣ δ 0 + h ∣ ≤ 1ℚ + half
shift-value-u h h≤ = ≤-trans (shift-abs-u h) (half-plus-abs h h≤)

-- The strategy value of the two shift values stays within one plus a half
-- whenever the argument stays within one, so the constant three window covers
-- the whole segment of radius one.
--
-- 只要自变量不超过一，两个平移量的策略值就不超过一加一半；故常数三的窗口覆盖半径为
-- 一的整段。
atan1-shift-value-of-abs :
  (h : ℚ) → ∣ h ∣ ≤ 1ℚ → (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣) ≤ 1ℚ + half
atan1-shift-value-of-abs h h≤ =
  ⊔-lub (shift-value-l h h≤) (shift-value-u h h≤)

------------------------------------------------------------------------
-- The constant three window as a segment
--
-- 常数三窗口的区间形

-- The constant three window holds on the whole segment of radius one: the
-- shift premise is supplied by the argument bound, so downstream only has to
-- consume a single statement.
--
-- 常数三的窗口在半径一的整段上成立：平移前提由自变量界供应，故下游只需消费一条陈述。
atan1-window-three-segment :
  (h : ℚ) → ∣ h ∣ ≤ 1ℚ
  → mag (l atan1 0) (u atan1 0) + (∣ - δ 0 + h ∣ ⊔ ∣ δ 0 + h ∣) ≤ 1ℚ + 2ℚ
atan1-window-three-segment h h≤ =
  atan1-window-of-shift-three h (atan1-shift-value-of-abs h h≤)

------------------------------------------------------------------------
-- The shifted magnitude bound of three
--
-- 移位点的量级界三

-- The constant three window reads at the shifted point: the endpoint forms
-- move the magnitude onto the old one plus the shift, and the segment window
-- then caps the sum.
--
-- 常数三窗口在移位点读出：端点式把量级搬到原点量级加平移量，区间窗口随即给和封顶。
atan1-shift-mag≤three-segment :
  (h : ℚ) → ∣ h ∣ ≤ 1ℚ
  → mag (l (atan1 +ℝ embedℚ h) 0) (u (atan1 +ℝ embedℚ h) 0) ≤ 1ℚ + 2ℚ
atan1-shift-mag≤three-segment h h≤ =
  ≤-trans
    (≤-respˡ-≈ (sym (cong₂ mag (l-atan1-shift-form h) (u-atan1-shift-form h)))
      (mag-shift₂-≤ (l atan1 0) (u atan1 0) (- δ 0 + h) (δ 0 + h)))
    (atan1-window-three-segment h h≤)

------------------------------------------------------------------------
-- The per-level centre bound of three on the segment
--
-- 区间上逐层中心界三

-- The constant three counterpart of the per-level centre bound: the centre
-- never leaves the magnitude, and the magnitude of the shifted carrier is
-- bounded on the whole segment.
--
-- 逐层中心界的常数三对应物：中心不越出量级，而移位载元的量级在整段上有界。
abs-centre≤three-of-segment :
  (h : ℚ) → ∣ h ∣ ≤ 1ℚ
  → ((m : ℕ) → ∣ centre (atan1 +ℝ embedℚ h) m ∣ ≤ 1ℚ + 2ℚ)
abs-centre≤three-of-segment h h≤ m =
  ≤-trans (centre-abs≤mag (atan1 +ℝ embedℚ h) m)
    (atan1-shift-mag≤three-segment h h≤)

------------------------------------------------------------------------
-- The segment bounds at an arbitrary constant
--
-- 区间界在任意常数下

-- The two segment bounds of three lift to any constant above three, so the
-- consumer of the derivative chain can pick its own budget.
--
-- 三条区间界可抬到任何不小于三的常数，导数链的消费方便可自选预算。
atan1-shift-mag≤c-of-segment :
  (c : ℚ) → 1ℚ + 2ℚ ≤ c → (h : ℚ) → ∣ h ∣ ≤ 1ℚ
  → mag (l (atan1 +ℝ embedℚ h) 0) (u (atan1 +ℝ embedℚ h) 0) ≤ c
atan1-shift-mag≤c-of-segment c three≤c h h≤ =
  ≤-trans (atan1-shift-mag≤three-segment h h≤) three≤c

-- The per-level centre bound lifts to the same arbitrary constant, giving the
-- shifted carrier bound in exactly the shape the consumer declares.
--
-- 逐层中心界抬到同一任意常数，给出的移位载元界与消费方声明的形状一致。
abs-centre≤c-of-segment :
  (c : ℚ) → 1ℚ + 2ℚ ≤ c → (h : ℚ) → ∣ h ∣ ≤ 1ℚ
  → ((m : ℕ) → ∣ centre (atan1 +ℝ embedℚ h) m ∣ ≤ c)
abs-centre≤c-of-segment c three≤c h h≤ m =
  ≤-trans (abs-centre≤three-of-segment h h≤ m) three≤c

------------------------------------------------------------------------
-- The constant two consumer is impossible beyond a half shift
--
-- 常数二消费方在半个平移以上不可能

-- Two halves make one, so a shift of at least one half pushes the upper
-- endpoint sum past two once the upper endpoint of atan one is above one.
--
-- 两个二分之一合成一，故一旦 atan 1 的上端点超过一，至少半个的平移就把上端点之和推过二。
half-plus-half≤δ+h :
  (h : ℚ) → half ≤ h → half + half ≤ δ 0 + h
half-plus-half≤δ+h h half≤h =
  ≤-respʳ-≈ (sym (cong (λ z → z + h) δ0≡half))
    (+-mono-≤ (≤-refl {half}) half≤h)

-- The sum sits strictly above two, read as one plus two halves.
--
-- 该和严格位于二之上，按一加两个二分之一读出。
shift-two-lt-u : (h : ℚ) → half ≤ h → 2ℚ < u atan1 0 + (δ 0 + h)
shift-two-lt-u h half≤h =
  <-respˡ-≡ (sym two-form)
    (+-mono-<-≤ one-lt-u-atan1 (half-plus-half≤δ+h h half≤h))
  where
  two-form : 2ℚ ≡ 1ℚ + (half + half)
  two-form = trans 2ℚ≡1+1 (cong (λ z → 1ℚ + z) (sym half+half≡1))

-- Beyond a half shift the magnitude of the shifted carrier exceeds two, so
-- the domain bound of the diagonal cosine series cannot be met: the constant
-- two branch is closed on that whole tail.
--
-- 平移超过半个时移位载元的量级超过二，故对角余弦级数的定义域界无法满足：常数二支在该整段上被关闭。
atan1-shift-mag-over-two :
  (h : ℚ) → half ≤ h
  → ¬ (mag (l (atan1 +ℝ embedℚ h) 0) (u (atan1 +ℝ embedℚ h) 0) ≤ 2ℚ)
atan1-shift-mag-over-two h half≤h =
  atan1-shift-mag-impossible-general h (shift-two-lt-u h half≤h)
