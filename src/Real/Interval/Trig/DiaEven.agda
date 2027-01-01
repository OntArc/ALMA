------------------------------------------------------------------------
-- Evenness and truncation symmetry of the diagonal cosine
--
-- 对角余弦的偶性与截断对称
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaEven where

open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s; _+_; _∸_; _≤_; _⊔_)
  renaming (_*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ∣_∣; _*_; _-_; -_; _<_; _÷_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using
  (≤-trans; ≤-refl; ≤-reflexive; ≤-total; 0≤∣p∣; +-mono-≤; *-assoc; *-zeroˡ
  ; *-zeroʳ; ≤-<-trans; <⇒≤; 0≤p⇒∣p∣≡p; ∣p-q∣≤∣p∣+∣q∣; ∣-p∣≡∣p∣
  ; ∣p+q∣≤∣p∣+∣q∣; <-respˡ-≡; *-comm; ∣p*q∣≡∣p∣*∣q∣; +-assoc
  ; +-identityʳ; *-identityˡ; *-identityʳ; +-identityˡ; +-inverseˡ; +-inverseʳ
  ; *-distribˡ-+; neg-distrib-+; neg-distribʳ-*)
  renaming (+-comm to +-commℚ)
open import Data.Sum using (inj₁; inj₂; _⊎_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (2ℚ; ε; 0<ε; module CauchySeq)
open import Real.CauchyToInterval using (M)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (negℝ)
open import Real.Interval.Atan.Core using (altSum; altSum-cong)
open import Real.Interval.Embed using (centre-embedℚ)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using (abs-swap; recipPow2-bound; tri-diff)
open import Real.Interval.Node using (centre-neg)
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.CosDiaClose using (cosDiaCentre; three-parts)
open import Real.Interval.Trig.CosDiag using
  (cosDia; cosDiaSeq; cosDiaConst; 0≤cosDiaConst; cosDiaCauchyBound)
open import Real.Interval.Trig.CosDoubleModulus using (cosDiaMod-lb; M-dom)
open import Real.Interval.Trig.CosDiagTail using (cosDiaTerm; cosDiaTail)
open import Real.Interval.Trig.CosTotal using
  (cosBoundN; cosGeo-const; 0≤cosGeo-double)
open import Real.Interval.Trig.DiaConst
open import Real.Interval.Trig.DiaGapMod
open import Real.Interval.Trig.DiaTail
open import Real.Interval.Trig.Limit using (ε-level)
open import Real.Interval.Trig.Term using (cosAbs; sinAbs)
open import Real.IntervalEquiv using (centre; realI→cauchy; recipPow2)

------------------------------------------------------------------------
-- Self-approximation of a carrier by its own centre
--
-- 载元用自身中心的自逼近

-- The centre sequence of a carrier is Cauchy with the carrier's own
-- modulus: from some index on, every centre stays within one tolerance of
-- the centre at that index. The Cauchy structure is read off the
-- representative rather than rebuilt.
--
-- 载元的中心序列以其自身的模为柯西：从某个索引起，每个中心与该项处的中心相差不超过
-- 一份容差。柯西结构直接从代表读出，不另重建。
centre-self : (x : RealI) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n → ∣ centre x n - centre x N ∣ < ε k)
centre-self x k = CauchySeq.μ (realI→cauchy x) k , step
  where
  μx : ℕ
  μx = CauchySeq.μ (realI→cauchy x) k

  step : ∀ n → μx ≤ n → ∣ centre x n - centre x μx ∣ < ε k
  step n μx≤n =
    CauchySeq.cauchy (realI→cauchy x) k n μx μx≤n (NP.≤-refl)

-- The carrier is approximated by the rational point of its own centre, to
-- every tolerance, from an index that depends on the tolerance.
--
-- 载元由其自身中心处的有理点逼近，任意容差、从依赖该容差的索引起成立。
centre-embed-close : (x : RealI) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre x n - centre (embedℚ (centre x N)) n ∣ < ε k)
centre-embed-close x k = N , step
  where
  p = centre-self x k

  N : ℕ
  N = proj₁ p

  step : ∀ n → N ≤ n
      → ∣ centre x n - centre (embedℚ (centre x N)) n ∣ < ε k
  step n N≤n =
    ≤-<-trans
      (≤-reflexive (cong (λ z → ∣ centre x n - z ∣)
        (centre-embedℚ (centre x N) n)))
      (proj₂ p n N≤n)

------------------------------------------------------------------------
-- The negative carrier keeps the same magnitude centre
--
-- 载元取负后中心量值不变

-- Negating the carrier negates the centre, and the magnitude forgets the
-- sign.
--
-- 载元取负使中心取负，绝对值不辨正负。
centre-neg-abs : (x : RealI) (n : ℕ)
  → ∣ centre (negℝ x) n ∣ ≡ ∣ centre x n ∣
centre-neg-abs x n =
  trans (cong ∣_∣ (centre-neg x n)) (∣-p∣≡∣p∣ (centre x n))

-- The diagonal term generator cannot tell the carrier's sign, one point at
-- a time.
--
-- 对角项生成核对载元正负不敏感，逐点成立。
cos-dia-term-abs : (x : RealI) (n j : ℕ)
  → cosAbs (∣ centre (negℝ x) n ∣) j ≡ cosAbs (∣ centre x n ∣) j
cos-dia-term-abs x n j =
  trans (cong (λ z → cosAbs ∣ z ∣ j) (centre-neg x n))
    (cong (λ z → cosAbs z j) (∣-p∣≡∣p∣ (centre x n)))

------------------------------------------------------------------------
-- The gap between two truncation lengths is a geometric remainder
--
-- 两种截断长度之差只是一个几何尾项

-- Four Nat summands can be rotated to put the last one at the end.
--
-- 四个自然数加项可轮换，把末项挪到最右。
+-rotate : (a b c e : ℕ) → a + (e + b) + c ≡ (a + b + c) + e
+-rotate a b c e =
  begin
    a + (e + b) + c
      ≡⟨ cong (λ z → z + c) (sym (NP.+-assoc a e b)) ⟩
    (a + e) + b + c
      ≡⟨ NP.+-assoc (a + e) b c ⟩
    (a + e) + (b + c)
      ≡⟨ cong (λ z → z + (b + c)) (NP.+-comm a e) ⟩
    (e + a) + (b + c)
      ≡⟨ NP.+-assoc e a (b + c) ⟩
    e + (a + (b + c))
      ≡⟨ cong (λ z → e + z) (sym (NP.+-assoc a b c)) ⟩
    e + ((a + b) + c)
      ≡⟨ NP.+-comm e ((a + b) + c) ⟩
    (a + b + c) + e
  ∎

-- A longer truncation anchor is the shorter one extended by the difference.
--
-- 较长的截断锚点是较短锚点延长差值。
trunc-add : (a b c : ℕ) → a ≤ b
  → 3 + b + c ≡ (3 + a + c) + (b ∸ a)
trunc-add a b c a≤b =
  trans (cong (λ z → 3 + z + c) (sym (NP.m∸n+n≡m a≤b)))
    (+-rotate 3 a c (b ∸ a))

-- When the negative carrier anchors the longer truncation, extending the
-- shorter one costs only the shorter carrier's geometric remainder.
--
-- 负载元截断更长时，延长较短截断只付较短一方常数的几何尾项。
cos-dia-term-trunc-up : (x : RealI) (n : ℕ)
  → cosBoundN x ≤ cosBoundN (negℝ x)
  → ∣ altSum (cosAbs (∣ centre x n ∣)) (3 + cosBoundN (negℝ x) + n)
      - altSum (cosAbs (∣ centre x n ∣)) (3 + cosBoundN x + n) ∣
    ≤ℚ (cosGeo-const (cosBoundN x) * 2ℚ) * recipPow2 n
cos-dia-term-trunc-up x n b≤b₁ =
  begin≤
    ∣ altSum termF (3 + bneg + n) - altSum termF (3 + bpos + n) ∣
      ≤⟨ ≤-reflexive (cong (λ z → ∣ altSum termF z - altSum termF (3 + bpos + n) ∣)
           (trunc-add bpos bneg n b≤b₁)) ⟩
    ∣ altSum termF ((3 + bpos + n) + dgap) - altSum termF (3 + bpos + n) ∣
      ≤⟨ cosDiaTail x n dgap ⟩
    (cosGeo-const bpos * 2ℚ) * recipPow2 n
  ≤∎
  where
  termF : ℕ → ℚ
  termF = cosAbs (∣ centre x n ∣)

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
cos-dia-term-trunc-dn : (x : RealI) (n : ℕ)
  → cosBoundN (negℝ x) ≤ cosBoundN x
  → ∣ altSum (cosAbs (∣ centre x n ∣)) (3 + cosBoundN (negℝ x) + n)
      - altSum (cosAbs (∣ centre x n ∣)) (3 + cosBoundN x + n) ∣
    ≤ℚ (cosGeo-const (cosBoundN (negℝ x)) * 2ℚ) * recipPow2 n
cos-dia-term-trunc-dn x n b₁≤b =
  begin≤
    ∣ altSum termF shortLen - altSum termF longLen ∣
      ≤⟨ ≤-reflexive (cong₂ (λ u v → ∣ u - v ∣) (eqG shortLen) (eqG longLen)) ⟩
    ∣ altSum termG shortLen - altSum termG longLen ∣
      ≤⟨ ≤-reflexive (cong (λ z → ∣ altSum termG shortLen - altSum termG z ∣)
           (trunc-add bneg bpos n b₁≤b)) ⟩
    ∣ altSum termG shortLen - altSum termG (shortLen + dgap) ∣
      ≤⟨ ≤-reflexive (abs-swap (altSum termG shortLen) (altSum termG (shortLen + dgap))) ⟩
    ∣ altSum termG (shortLen + dgap) - altSum termG shortLen ∣
      ≤⟨ cosDiaTail (negℝ x) n dgap ⟩
    (cosGeo-const bneg * 2ℚ) * recipPow2 n
  ≤∎
  where
  termF : ℕ → ℚ
  termF = cosAbs (∣ centre x n ∣)

  termG : ℕ → ℚ
  termG = cosAbs (∣ centre (negℝ x) n ∣)

  eqG : ∀ i → altSum termF i ≡ altSum termG i
  eqG i = altSum-cong termF termG (λ j → sym (cos-dia-term-abs x n j)) i

  bpos : ℕ
  bpos = cosBoundN x

  bneg : ℕ
  bneg = cosBoundN (negℝ x)

  dgap : ℕ
  dgap = bpos ∸ bneg

  shortLen : ℕ
  shortLen = 3 + bneg + n

  longLen : ℕ
  longLen = 3 + bpos + n

------------------------------------------------------------------------
-- The negative carrier's diagonal terms approach the plain ones
--
-- 负载元的对角项逼近普通载元的对角项

-- The term sequence of the negative carrier meets the plain one, with the
-- long anchor paid by whichever carrier anchors it.
--
-- 负载元的项序列与普通载元逐层相合，长锚点由锚定它的那一方付账。
cos-dia-term-neg-close : (x : RealI) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ cosDiaTerm (negℝ x) n - cosDiaTerm x n ∣ < ε k)
cos-dia-term-neg-close x k = let
    R : Set
    R = Σ ℕ (λ N → ∀ n → N ≤ n
          → ∣ cosDiaTerm (negℝ x) n - cosDiaTerm x n ∣ < ε k)

    branch₁ : cosBoundN x ≤ cosBoundN (negℝ x) → R
    branch₁ b≤b₁ = let
        C : ℚ
        C = cosGeo-const (cosBoundN x) * 2ℚ
        0≤C : 0ℚ ≤ℚ C
        0≤C = 0≤cosGeo-double (cosBoundN x)
        p : Σ ℕ (λ N → ∀ n → N ≤ n → C * recipPow2 n < ε k)
        p = recipPow2-bound C 0≤C k
        termShift : ∀ n → cosDiaTerm (negℝ x) n
            ≡ altSum (cosAbs (∣ centre x n ∣)) (3 + cosBoundN (negℝ x) + n)
        termShift = λ n → altSum-cong
          (cosAbs (∣ centre (negℝ x) n ∣))
          (cosAbs (∣ centre x n ∣))
          (λ j → cos-dia-term-abs x n j)
          (3 + cosBoundN (negℝ x) + n)
        step : ∀ n → proj₁ p ≤ n
            → ∣ cosDiaTerm (negℝ x) n - cosDiaTerm x n ∣ < ε k
        step = λ n N≤n → ≤-<-trans
          (begin≤
            ∣ cosDiaTerm (negℝ x) n - cosDiaTerm x n ∣
              ≤⟨ ≤-reflexive (cong (λ z → ∣ z - cosDiaTerm x n ∣) (termShift n)) ⟩
            ∣ altSum (cosAbs (∣ centre x n ∣)) (3 + cosBoundN (negℝ x) + n)
                - cosDiaTerm x n ∣
              ≤⟨ cos-dia-term-trunc-up x n b≤b₁ ⟩
            (cosGeo-const (cosBoundN x) * 2ℚ) * recipPow2 n
          ≤∎)
          (proj₂ p n N≤n)
      in proj₁ p , step

    branch₂ : cosBoundN (negℝ x) ≤ cosBoundN x → R
    branch₂ b₁≤b = let
        C : ℚ
        C = cosGeo-const (cosBoundN (negℝ x)) * 2ℚ
        0≤C : 0ℚ ≤ℚ C
        0≤C = 0≤cosGeo-double (cosBoundN (negℝ x))
        p : Σ ℕ (λ N → ∀ n → N ≤ n → C * recipPow2 n < ε k)
        p = recipPow2-bound C 0≤C k
        termShift : ∀ n → cosDiaTerm (negℝ x) n
            ≡ altSum (cosAbs (∣ centre x n ∣)) (3 + cosBoundN (negℝ x) + n)
        termShift = λ n → altSum-cong
          (cosAbs (∣ centre (negℝ x) n ∣))
          (cosAbs (∣ centre x n ∣))
          (λ j → cos-dia-term-abs x n j)
          (3 + cosBoundN (negℝ x) + n)
        step : ∀ n → proj₁ p ≤ n
            → ∣ cosDiaTerm (negℝ x) n - cosDiaTerm x n ∣ < ε k
        step = λ n N≤n → ≤-<-trans
          (begin≤
            ∣ cosDiaTerm (negℝ x) n - cosDiaTerm x n ∣
              ≤⟨ ≤-reflexive (cong (λ z → ∣ z - cosDiaTerm x n ∣) (termShift n)) ⟩
            ∣ altSum (cosAbs (∣ centre x n ∣)) (3 + cosBoundN (negℝ x) + n)
                - cosDiaTerm x n ∣
              ≤⟨ cos-dia-term-trunc-dn x n b₁≤b ⟩
            (cosGeo-const (cosBoundN (negℝ x)) * 2ℚ) * recipPow2 n
          ≤∎)
          (proj₂ p n N≤n)
      in proj₁ p , step

    combine : (cosBoundN x ≤ cosBoundN (negℝ x))
            ⊎ (cosBoundN (negℝ x) ≤ cosBoundN x) → R
    combine = λ { (inj₁ h) → branch₁ h ; (inj₂ h) → branch₂ h }

  in combine (NP.≤-total (cosBoundN x) (cosBoundN (negℝ x)))

------------------------------------------------------------------------
-- The diagonal cosine is even
--
-- 对角余弦是偶函数

-- Negating the carrier leaves the diagonal cosine unchanged.
--
-- 载元取负不改变对角余弦。
cos-dia-neg : (x : RealI) → cosDia (negℝ x) ≈ℝ cosDia x
cos-dia-neg x k = let
    j : ℕ
    j = ε-level k
    C₁ : ℚ
    C₁ = cosDiaConst (negℝ x)
    0≤C₁ : 0ℚ ≤ℚ C₁
    0≤C₁ = 0≤cosDiaConst (negℝ x)
    p₁ : Σ ℕ (λ N → ∀ n → N ≤ n → C₁ * recipPow2 n < ε j)
    p₁ = recipPow2-bound C₁ 0≤C₁ j
    p₂ : Σ ℕ (λ N → ∀ n → N ≤ n
        → ∣ cosDiaTerm (negℝ x) n - cosDiaTerm x n ∣ < ε j)
    p₂ = cos-dia-term-neg-close x j
    N : ℕ
    N = proj₁ p₁ ⊔ proj₁ p₂
    first≤n : ∀ n → N ≤ n → proj₁ p₁ ≤ n
    first≤n = λ n N≤n →
      NP.≤-trans (NP.m≤m⊔n (proj₁ p₁) (proj₁ p₂)) N≤n
    second≤n : ∀ n → N ≤ n → proj₁ p₂ ≤ n
    second≤n = λ n N≤n →
      NP.≤-trans (NP.m≤n⊔m (proj₁ p₁) (proj₁ p₂)) N≤n
    atSampleNeg : ∀ n → N ≤ n
        → proj₁ p₁ ≤ M (cosDiaSeq (negℝ x)) n
    atSampleNeg = λ n N≤n →
      proj₂ (M-dom (cosDiaSeq (negℝ x)) (cosDiaMod-lb (negℝ x)) (proj₁ p₁))
        n (first≤n n N≤n)
    atSample : ∀ n → N ≤ n → proj₁ p₁ ≤ M (cosDiaSeq x) n
    atSample = λ n N≤n →
      proj₂ (M-dom (cosDiaSeq x) (cosDiaMod-lb x) (proj₁ p₁))
        n (first≤n n N≤n)
    atSample₂ : ∀ n → N ≤ n → proj₁ p₂ ≤ M (cosDiaSeq x) n
    atSample₂ = λ n N≤n →
      proj₂ (M-dom (cosDiaSeq x) (cosDiaMod-lb x) (proj₁ p₂))
        n (second≤n n N≤n)
    pad : ε j ≤ℚ ε j +ℚ ε j
    pad = ≤-trans (≤-reflexive (sym (+-identityʳ (ε j))))
      (+-mono-≤ (≤-refl {ε j}) (<⇒≤ (0<ε j)))
    step : ∀ n → N ≤ n
        → ∣ centre (cosDia (negℝ x)) n - centre (cosDia x) n ∣ < ε k
    step = λ n N≤n → ≤-<-trans
      (begin≤
        ∣ centre (cosDia (negℝ x)) n - centre (cosDia x) n ∣
          ≤⟨ ≤-reflexive (cong₂ (λ a b → ∣ a - b ∣)
               (cosDiaCentre (negℝ x) n) (cosDiaCentre x n)) ⟩
        ∣ cosDiaTerm (negℝ x) (M (cosDiaSeq (negℝ x)) n)
            - cosDiaTerm x (M (cosDiaSeq x) n) ∣
          ≤⟨ tri-diff (cosDiaTerm (negℝ x) (M (cosDiaSeq (negℝ x)) n))
               (cosDiaTerm (negℝ x) (M (cosDiaSeq x) n))
               (cosDiaTerm x (M (cosDiaSeq x) n)) ⟩
        ∣ cosDiaTerm (negℝ x) (M (cosDiaSeq (negℝ x)) n)
            - cosDiaTerm (negℝ x) (M (cosDiaSeq x) n) ∣
          +ℚ ∣ cosDiaTerm (negℝ x) (M (cosDiaSeq x) n)
              - cosDiaTerm x (M (cosDiaSeq x) n) ∣
          ≤⟨ +-mono-≤
               (<⇒≤ (≤-<-trans
                 (cosDiaCauchyBound (negℝ x) (proj₁ p₁)
                   (M (cosDiaSeq (negℝ x)) n) (M (cosDiaSeq x) n)
                   (atSampleNeg n N≤n) (atSample n N≤n))
                 (proj₂ p₁ (proj₁ p₁) (NP.≤-refl))))
               (≤-trans (<⇒≤ (proj₂ p₂ (M (cosDiaSeq x) n) (atSample₂ n N≤n))) pad) ⟩
        ε j +ℚ (ε j +ℚ ε j)
      ≤∎)
      (three-parts k)
  in N , step

------------------------------------------------------------------------
-- The diagonal sine kernel is blind to the carrier's sign
--
-- 对角正弦核对载元正负不敏感

-- The sine term generator cannot tell the carrier's sign either.
--
-- 正弦项生成核同样不辨载元正负。
sin-dia-term-abs : (x : RealI) (n j : ℕ)
  → sinAbs (∣ centre (negℝ x) n ∣) j ≡ sinAbs (∣ centre x n ∣) j
sin-dia-term-abs x n j =
  trans (cong (λ z → sinAbs ∣ z ∣ j) (centre-neg x n))
    (cong (λ z → sinAbs z j) (∣-p∣≡∣p∣ (centre x n)))
