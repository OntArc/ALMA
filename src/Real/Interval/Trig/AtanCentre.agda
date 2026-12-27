------------------------------------------------------------------------
-- The arctangent centre, and the arctangent of an interval real
--
-- 反正切中心，以及区间实数的反正切
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.AtanCentre where

open import Data.Nat using (ℕ; suc; s≤s; _⊔_) renaming (_≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _<_; _≤_; _-_; _+_; -_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; <⇒≤; ≤-trans; ≤-reflexive; +-mono-≤; +-assoc; +-comm
  ; ∣p+q∣≤∣p∣+∣q∣; ≤-total; 0≤p⇒∣p∣≡p; +-mono-<-≤; +-mono-≤-<; <-respˡ-≡
  ; <-respʳ-≡)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; sym; trans)

open import Real using (CauchySeq; ε)
open import Real.CauchyToInterval using
  (K-dom; M; μ≤M; cauchy→realI; centre-cauchy→realI)
open import Real.Interval using (RealI)
open import Real.Interval.Atan.Core using
  (altSum; atan-pair; atanSeq; atanTerm; atanq)
open import Real.Interval.Atan.Lip using (atanLip-sum)
open import Real.Interval.Atan.Total using (centre-same)
open import Real.Interval.ContinuityProd using (abs-diff-flip)
open import Real.Interval.Kit using (0≤diff)
open import Real.Interval.Rational using (diff-chain)
open import Real.Interval.Reasoning using
  (begin≤_; begin<_; _≤∎; _≈⟨_⟩_; _≤⟨_⟩_; _≤⟨_⟩<⟨_⟩<[_])
open import Real.IntervalEquiv using (centre; realI→cauchy)
open import Real.Interval.Trig.Limit using (ε-level; ε-quad)

------------------------------------------------------------------------
-- The centre of the arctangent at a base
--
-- 单个底数处反正切的中心

-- The centre of the arctangent is the sampled partial sum of its series.
--
-- 反正切的中心是其级数的采样部分和。
centre-atanq : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
  → centre (atanq q 0≤q q≤1) n ≡ altSum (atanTerm q) (M (atanSeq q 0≤q q≤1) n)
centre-atanq q 0≤q q≤1 n = centre-cauchy→realI (atanSeq q 0≤q q≤1) n

-- The sampling index of the arctangent series lies past its layer: the
-- modulus is the successor of its precision, which the sampled index
-- dominates from the layer itself on.
--
-- 反正切级数的采样下标落在其层之后：模数是精度的后继，而采样下标自该层起
-- 即支配它。
M-atan-lb : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (n : ℕ)
  → suc n ≤ℕ M (atanSeq q 0≤q q≤1) n
M-atan-lb q 0≤q q≤1 n =
  NP.≤-trans (s≤s (K-dom n)) (μ≤M (atanSeq q 0≤q q≤1) n)

------------------------------------------------------------------------
-- The two bases, aligned at one layer
--
-- 两个底数在同一层上的对齐

-- The two centres at bases r ≤ q differ by at most the distance of the
-- bases plus two tolerances: the sampled depths of the two sequences are
-- different, so both are carried to the common depth suc k, where the
-- series converges within one tolerance, and the base distance is paid
-- once at that depth.
--
-- 底数 r ≤ q 处的两个中心相差不超过两底数之距加两份容差：两条序列的采样
-- 深度不同，故二者先被搬到共同深度 suc k，级数在该深度上收在一份容差内，
-- 底数之距在同一深度上只付一次。
atanq-gap : (q r : ℚ) (0≤r : 0ℚ ≤ r) (r≤q : r ≤ q) (q≤1 : q ≤ 1ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (atanq q (≤-trans 0≤r r≤q) q≤1) n
          - centre (atanq r 0≤r (≤-trans r≤q q≤1)) n ∣
        ≤ (q - r) + (ε k + ε k))
atanq-gap q r 0≤r r≤q q≤1 k = k , λ n k≤n →
  let
    0≤q : 0ℚ ≤ q
    0≤q = ≤-trans 0≤r r≤q
    r≤1 : r ≤ 1ℚ
    r≤1 = ≤-trans r≤q q≤1
    d : ℕ
    d = suc k
    dq : ℕ
    dq = M (atanSeq q 0≤q q≤1) n
    dr : ℕ
    dr = M (atanSeq r 0≤r r≤1) n
    hdq : suc k ≤ℕ dq
    hdq = NP.≤-trans (s≤s k≤n) (M-atan-lb q 0≤q q≤1 n)
    hdr : suc k ≤ℕ dr
    hdr = NP.≤-trans (s≤s k≤n) (M-atan-lb r 0≤r r≤1 n)
    A : ℚ
    A = altSum (atanTerm q) dq
    B : ℚ
    B = altSum (atanTerm r) dr
    C : ℚ
    C = altSum (atanTerm q) d
    E : ℚ
    E = altSum (atanTerm r) d
    g1 : ∣ A - C ∣ < ε k
    g1 = atan-pair q 0≤q q≤1 k dq d hdq NP.≤-refl
    g3 : ∣ E - B ∣ < ε k
    g3 = atan-pair r 0≤r r≤1 k d dr NP.≤-refl hdr
    hbase : ∣ C - E ∣ ≤ q - r
    hbase = atanLip-sum q r 0≤r r≤q q≤1 d
    s1 : (A - C) + (C - E) ≡ A - E
    s1 = diff-chain A C E
    s2 : (A - E) + (E - B) ≡ A - B
    s2 = diff-chain A E B
    split0 : A - B ≡ ((A - C) + (C - E)) + (E - B)
    split0 = trans (sym s2) (cong (λ t → t + (E - B)) (sym s1))
    split : A - B ≡ (A - C) + ((C - E) + (E - B))
    split = trans split0 (+-assoc (A - C) (C - E) (E - B))
    tri1 : ∣ (A - C) + ((C - E) + (E - B)) ∣
           ≤ ∣ A - C ∣ + ∣ (C - E) + (E - B) ∣
    tri1 = ∣p+q∣≤∣p∣+∣q∣ (A - C) ((C - E) + (E - B))
    tri2 : ∣ A - C ∣ + ∣ (C - E) + (E - B) ∣
           ≤ ∣ A - C ∣ + (∣ C - E ∣ + ∣ E - B ∣)
    tri2 = +-mono-≤ (≤-refl {∣ A - C ∣}) (∣p+q∣≤∣p∣+∣q∣ (C - E) (E - B))
    tri3 : ∣ A - C ∣ + (∣ C - E ∣ + ∣ E - B ∣)
           ≤ ε k + ((q - r) + ε k)
    tri3 = +-mono-≤ (<⇒≤ g1) (+-mono-≤ hbase (<⇒≤ g3))
    reas : ε k + ((q - r) + ε k) ≤ (q - r) + (ε k + ε k)
    reas = ≤-reflexive
      (trans (+-comm (ε k) ((q - r) + ε k))
             (+-assoc (q - r) (ε k) (ε k)))
    core : ∣ A - B ∣ ≤ (q - r) + (ε k + ε k)
    core = begin≤ ∣ A - B ∣
             ≈⟨ cong ∣_∣ split ⟩
             ∣ (A - C) + ((C - E) + (E - B)) ∣
             ≤⟨ tri1 ⟩
             ∣ A - C ∣ + ∣ (C - E) + (E - B) ∣
             ≤⟨ tri2 ⟩
             ∣ A - C ∣ + (∣ C - E ∣ + ∣ E - B ∣)
             ≤⟨ tri3 ⟩
             ε k + ((q - r) + ε k)
             ≤⟨ reas ⟩
             (q - r) + (ε k + ε k)
           ≤∎
    e1 : centre (atanq q 0≤q q≤1) n ≡ A
    e1 = centre-atanq q 0≤q q≤1 n
    e2 : centre (atanq r 0≤r r≤1) n ≡ B
    e2 = centre-atanq r 0≤r r≤1 n
    eneg : (- centre (atanq r 0≤r r≤1) n) ≡ (- B)
    eneg = cong (λ t → - t) e2
    etot : centre (atanq q 0≤q q≤1) n - centre (atanq r 0≤r r≤1) n ≡ A - B
    etot = cong₂ _+_ e1 eneg
  in ≤-trans (≤-reflexive (cong ∣_∣ etot)) core

------------------------------------------------------------------------
-- The two bases, either order
--
-- 两个底数不论次序

-- The two centres at any two bases of the unit interval differ by at most
-- the absolute distance of the bases plus two tolerances, whichever of the
-- two bases is the larger.
--
-- 单位区间内任取两底数，其两中心相差不超过两底数之距的绝对值加两份容差，
-- 与二者孰大无关。
atanq-gap-sym : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ)
  (0≤r : 0ℚ ≤ r) (r≤1 : r ≤ 1ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (atanq q 0≤q q≤1) n - centre (atanq r 0≤r r≤1) n ∣
        ≤ ∣ q - r ∣ + (ε k + ε k))
atanq-gap-sym q r 0≤q q≤1 0≤r r≤1 k = k , λ n k≤n →
  let
    P : ℚ
    P = centre (atanq q 0≤q q≤1) n
    Q : ℚ
    Q = centre (atanq r 0≤r r≤1) n
    X : ℚ
    X = ε k + ε k
    b1 : r ≤ q → ∣ P - Q ∣ ≤ ∣ q - r ∣ + X
    b1 r≤q =
      let
        g : ∣ centre (atanq q (≤-trans 0≤r r≤q) q≤1) n
              - centre (atanq r 0≤r (≤-trans r≤q q≤1)) n ∣
            ≤ (q - r) + X
        g = proj₂ (atanq-gap q r 0≤r r≤q q≤1 k) n k≤n
        ep : P ≡ centre (atanq q (≤-trans 0≤r r≤q) q≤1) n
        ep = sym (centre-same q (≤-trans 0≤r r≤q) 0≤q q≤1 q≤1 n)
        eq : Q ≡ centre (atanq r 0≤r (≤-trans r≤q q≤1)) n
        eq = sym (centre-same r 0≤r 0≤r (≤-trans r≤q q≤1) r≤1 n)
        ed : P - Q ≡ centre (atanq q (≤-trans 0≤r r≤q) q≤1) n
                        - centre (atanq r 0≤r (≤-trans r≤q q≤1)) n
        ed = cong₂ _+_ ep (cong (λ t → - t) eq)
        hq : q - r ≡ ∣ q - r ∣
        hq = sym (0≤p⇒∣p∣≡p {q - r} (0≤diff r≤q))
      in begin≤ ∣ P - Q ∣
           ≈⟨ cong ∣_∣ ed ⟩
           ∣ centre (atanq q (≤-trans 0≤r r≤q) q≤1) n
             - centre (atanq r 0≤r (≤-trans r≤q q≤1)) n ∣
           ≤⟨ g ⟩
           (q - r) + X
           ≤⟨ ≤-reflexive (cong (λ t → t + X) hq) ⟩
           ∣ q - r ∣ + X
         ≤∎
    b2 : q ≤ r → ∣ P - Q ∣ ≤ ∣ q - r ∣ + X
    b2 q≤r =
      let
        g : ∣ centre (atanq r (≤-trans 0≤q q≤r) r≤1) n
              - centre (atanq q 0≤q (≤-trans q≤r r≤1)) n ∣
            ≤ (r - q) + X
        g = proj₂ (atanq-gap r q 0≤q q≤r r≤1 k) n k≤n
        er : Q ≡ centre (atanq r (≤-trans 0≤q q≤r) r≤1) n
        er = sym (centre-same r (≤-trans 0≤q q≤r) 0≤r r≤1 r≤1 n)
        eq : P ≡ centre (atanq q 0≤q (≤-trans q≤r r≤1)) n
        eq = sym (centre-same q 0≤q 0≤q (≤-trans q≤r r≤1) q≤1 n)
        ed : Q - P ≡ centre (atanq r (≤-trans 0≤q q≤r) r≤1) n
                        - centre (atanq q 0≤q (≤-trans q≤r r≤1)) n
        ed = cong₂ _+_ er (cong (λ t → - t) eq)
        hq : r - q ≡ ∣ q - r ∣
        hq = trans (sym (0≤p⇒∣p∣≡p {r - q} (0≤diff q≤r))) (abs-diff-flip q r)
      in begin≤ ∣ P - Q ∣
           ≈⟨ sym (abs-diff-flip P Q) ⟩
           ∣ Q - P ∣
           ≈⟨ cong ∣_∣ ed ⟩
           ∣ centre (atanq r (≤-trans 0≤q q≤r) r≤1) n
             - centre (atanq q 0≤q (≤-trans q≤r r≤1)) n ∣
           ≤⟨ g ⟩
           (r - q) + X
           ≤⟨ ≤-reflexive (cong (λ t → t + X) hq) ⟩
           ∣ q - r ∣ + X
         ≤∎
  in case ≤-total r q of λ { (inj₁ r≤q) → b1 r≤q ; (inj₂ q≤r) → b2 q≤r }

------------------------------------------------------------------------
-- The arctangent at a fixed base is Cauchy
--
-- 固定底数的反正切是 Cauchy 的

-- Two centres of the arctangent at one base lie within one tolerance as
-- soon as both layers pass the tolerance level: both centres are sampled
-- partial sums, and the sampled depths are past the same depth suc k, where
-- the alternating series is within one tolerance of itself.
--
-- 同一底数处反正切的两个中心，只要两层都过容差层就相距一份容差之内：两中心
-- 都是采样部分和，而采样深度都过了同一深度 suc k，级数在该深度上与自身相差
-- 一份容差之内。
atanq-cauchy : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤1 : q ≤ 1ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n m → N ≤ℕ n → N ≤ℕ m
      → ∣ centre (atanq q 0≤q q≤1) n - centre (atanq q 0≤q q≤1) m ∣ < ε k)
atanq-cauchy q 0≤q q≤1 k = k , λ n m k≤n k≤m →
  let
    dq : ℕ
    dq = M (atanSeq q 0≤q q≤1) n
    dr : ℕ
    dr = M (atanSeq q 0≤q q≤1) m
    hq : suc k ≤ℕ dq
    hq = NP.≤-trans (s≤s k≤n) (M-atan-lb q 0≤q q≤1 n)
    hr : suc k ≤ℕ dr
    hr = NP.≤-trans (s≤s k≤m) (M-atan-lb q 0≤q q≤1 m)
    g : ∣ altSum (atanTerm q) dq - altSum (atanTerm q) dr ∣ < ε k
    g = atan-pair q 0≤q q≤1 k dq dr hq hr
    e1 : centre (atanq q 0≤q q≤1) n ≡ altSum (atanTerm q) dq
    e1 = centre-atanq q 0≤q q≤1 n
    e2 : centre (atanq q 0≤q q≤1) m ≡ altSum (atanTerm q) dr
    e2 = centre-atanq q 0≤q q≤1 m
    en : (- centre (atanq q 0≤q q≤1) m) ≡ (- altSum (atanTerm q) dr)
    en = cong (λ t → - t) e2
    ed : centre (atanq q 0≤q q≤1) n - centre (atanq q 0≤q q≤1) m
         ≡ altSum (atanTerm q) dq - altSum (atanTerm q) dr
    ed = cong₂ _+_ e1 en
  in <-respˡ-≡ (sym (cong ∣_∣ ed)) g

------------------------------------------------------------------------
-- The arctangent sampled over a Cauchy sequence
--
-- 在 Cauchy 序列上逐层取样的反正切

-- Sample a Cauchy sequence at each layer, take the arctangent of each
-- sample, and sample that arctangent at the same layer; the resulting
-- rational sequence is again Cauchy. The two samples are carried to one
-- base by the Cauchy property of the arctangent at a fixed base, and the
-- base distance that remains is paid at the shared layer together with the
-- difference of the samples themselves.
--
-- 逐层取 Cauchy 序列的样本、取每个样本的反正切并在同一层取样，所得有理序列
-- 仍为 Cauchy：先以「固定底数的反正切是 Cauchy 的」把两个样本搬到同一底数，
-- 剩下的底数之距与样本自身之差一起在共同层上付清。
atanq-nest-gap : (x : CauchySeq) (0≤c : ∀ n → 0ℚ ≤ CauchySeq.f x n)
  (c≤1 : ∀ n → CauchySeq.f x n ≤ 1ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n m → N ≤ℕ n → N ≤ℕ m
      → ∣ centre (atanq (CauchySeq.f x n) (0≤c n) (c≤1 n)) n
          - centre (atanq (CauchySeq.f x m) (0≤c m) (c≤1 m)) m ∣ < ε k)
atanq-nest-gap x 0≤c c≤1 k =
  CauchySeq.μ x (ε-level k) ⊔ ε-level k , λ n m N≤n N≤m →
  let
    j : ℕ
    j = ε-level k
    cj : CauchySeq.μ x j ≤ℕ n
    cj = NP.≤-trans (NP.m≤m⊔n (CauchySeq.μ x j) j) N≤n
    cm : CauchySeq.μ x j ≤ℕ m
    cm = NP.≤-trans (NP.m≤m⊔n (CauchySeq.μ x j) j) N≤m
    nj : j ≤ℕ n
    nj = NP.≤-trans (NP.m≤n⊔m (CauchySeq.μ x j) j) N≤n
    nm : j ≤ℕ m
    nm = NP.≤-trans (NP.m≤n⊔m (CauchySeq.μ x j) j) N≤m
    A : ℚ
    A = centre (atanq (CauchySeq.f x n) (0≤c n) (c≤1 n)) n
    B : ℚ
    B = centre (atanq (CauchySeq.f x m) (0≤c m) (c≤1 m)) m
    C : ℚ
    C = centre (atanq (CauchySeq.f x n) (0≤c n) (c≤1 n)) m
    s1 : (A - C) + (C - B) ≡ A - B
    s1 = diff-chain A C B
    tri : ∣ A - B ∣ ≤ ∣ A - C ∣ + ∣ C - B ∣
    tri = begin≤ ∣ A - B ∣
            ≈⟨ cong ∣_∣ (sym s1) ⟩
            ∣ (A - C) + (C - B) ∣
            ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (A - C) (C - B) ⟩
            ∣ A - C ∣ + ∣ C - B ∣
          ≤∎
    g1 : ∣ A - C ∣ < ε j
    g1 = proj₂ (atanq-cauchy (CauchySeq.f x n) (0≤c n) (c≤1 n) j) n m nj nm
    g2 : ∣ C - B ∣ ≤ ∣ CauchySeq.f x n - CauchySeq.f x m ∣ + (ε j + ε j)
    g2 = proj₂ (atanq-gap-sym (CauchySeq.f x n) (CauchySeq.f x m) (0≤c n)
                  (c≤1 n) (0≤c m) (c≤1 m) j) m nm
    ca : ∣ CauchySeq.f x n - CauchySeq.f x m ∣ < ε j
    ca = CauchySeq.cauchy x j n m cj cm
    step : ∣ CauchySeq.f x n - CauchySeq.f x m ∣ + (ε j + ε j)
           < ε j + (ε j + ε j)
    step = +-mono-<-≤ ca (≤-refl {ε j + ε j})
    comb : ∣ A - C ∣ + ∣ C - B ∣
           < ε j + (∣ CauchySeq.f x n - CauchySeq.f x m ∣ + (ε j + ε j))
    comb = +-mono-<-≤ g1 g2
    tail1 : ε j + (∣ CauchySeq.f x n - CauchySeq.f x m ∣ + (ε j + ε j))
            < ε j + (ε j + (ε j + ε j))
    tail1 = +-mono-≤-< (≤-refl {ε j}) step
    chain3 : ∣ A - B ∣ < ε j + (ε j + (ε j + ε j))
    chain3 = begin< ∣ A - B ∣
               ≤⟨ tri ⟩<⟨ comb ⟩<[ tail1 ]
    eqk : ε j + (ε j + (ε j + ε j)) ≡ ε k
    eqk = trans (sym (+-assoc (ε j) (ε j) (ε j + ε j))) (ε-quad k)
  in <-respʳ-≡ eqk chain3

------------------------------------------------------------------------
-- The nested arctangent as a Cauchy sequence
--
-- 嵌套反正切作为 Cauchy 序列

-- Sampling the arctangent of a Cauchy sequence layerwise is itself a
-- Cauchy sequence, with the modulus of the nested estimate: the sequence
-- point is the centre of the arctangent at the current sample, and its
-- modulus dominates both the modulus of the original sequence at the
-- tolerance level and that level itself.
--
-- 逐层取 Cauchy 序列的反正切仍是 Cauchy 序列，模数由嵌套估计给出：序列逐点取
-- 当前样本处反正切的中心，模数同时支配原序列在容差层上的模数与该层本身。
atanSeqNest : (x : CauchySeq) (0≤c : ∀ n → 0ℚ ≤ CauchySeq.f x n)
  (c≤1 : ∀ n → CauchySeq.f x n ≤ 1ℚ) → CauchySeq
atanSeqNest x 0≤c c≤1 = record
  { f = λ n → centre (atanq (CauchySeq.f x n) (0≤c n) (c≤1 n)) n
  ; μ = λ k → CauchySeq.μ x (ε-level k) ⊔ ε-level k
  ; cauchy = λ k → proj₂ (atanq-nest-gap x 0≤c c≤1 k)
  }

------------------------------------------------------------------------
-- The arctangent as a function of interval reals
--
-- 作为区间实数的函数的反正切

-- The domain of the arctangent at the level of samples: every centre of the
-- argument lies in the unit interval.
--
-- 反正切在采样层的定义域：自变量的每个中心都落在单位区间内。
AtanDom : RealI → Set
AtanDom x = (∀ n → 0ℚ ≤ centre x n) × (∀ n → centre x n ≤ 1ℚ)

-- The arctangent of an interval real in its domain: the layerwise
-- arctangent of the sampled centres, completed to an interval real.
--
-- 定义域内区间实数的反正切：对采样中心逐层取反正切，再完备化为区间实数。
atanDia : (x : RealI) (dom : AtanDom x) → RealI
atanDia x dom =
  cauchy→realI (atanSeqNest (realI→cauchy x) (proj₁ dom) (proj₂ dom))
