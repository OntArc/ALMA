------------------------------------------------------------------------
-- Pushback: Cauchy convergence reflects to layer-wise convergence
--
-- 回推：柯西收敛反映为逐层收敛
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Pushback where

open import Data.Nat using (ℕ; zero; suc; s≤s; z≤n; _⊔_; _≥_; _*_)
  renaming (_+_ to _+N_; _≤_ to _≤N_; _<_ to _<N_)
open import Data.Nat.Properties as ℕP using
  (≤-refl; ≤-trans; m≤m+n; m≤m⊔n; m≤n⊔m; +-suc)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; _+_; _-_; _<_; ∣_∣)
open import Data.Rational.Properties using (<⇒≤; ≤-<-trans; +-mono-<-≤)
  renaming (<-trans to ℚ<-trans)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; trans; subst; sym; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (CauchySeq; ε; 0<ε; embed; 0<embed; ε-half; embed-mono-<)
open CauchySeq renaming (f to seq-f; cauchy to seq-cauchy)
open import Real.Archimedean using (ε-archimedean)
open import Real.Convergence using (Converges)
open import Real.CauchyToInterval using
  (cauchy→realI; M; K; μ≤M; point; centre-point; centre-cauchy→realI)
open import Real.IntervalEquiv using (node; centre; n<2^n)
open import Real.Interval using (RealI)
open import Real.Interval.Complete using (_⟶_)
open import Real.Interval.Kit using (tri-diff; strict-recip)
open import Real.Interval.RegularRep using (reg; i)
open import Real.Interval.RegTendsto using (RegTendsto)

-- ε is strictly antitone: a strictly larger index gives a strictly
-- smaller tolerance.
--
-- ε 严格反单调：下标严格增大时，容差严格减小。
ε-< : ∀ {i j} → i Data.Nat.< j → ε j < ε i
ε-< {i} {j} i<j = strict-recip (embed (suc i)) (embed (suc j))
                          (0<embed i) (embed-mono-< (s≤s i<j))

-- Bound on the rational sequence from the level `suc (2 * t)` on, combining
-- the Cauchy modulus with the tail bound of the limit.
--
-- 从层 `suc (2 * t)` 起的有理序列界，由柯西模数与极限的尾部界合成。
push-tail : (x : CauchySeq) (l : ℚ) (t N0 : ℕ)
  (w0 : (n : ℕ) → n ≥ N0 → ∣ seq-f x n - l ∣ < ε (suc (2 * t)))
  (j : ℕ) → j ≥ suc (2 * t) → ∣ seq-f x (M x j) - l ∣ < ε t
push-tail x l t N0 w0 j j≥h =
  let h = suc (2 * t)
      mn = M x j ⊔ N0
      M≤mn = ℕP.m≤m⊔n (M x j) N0
      N0≤mn = ℕP.m≤n⊔m (M x j) N0
      μ≤mn = ℕP.≤-trans (μ≤M x j) M≤mn
      h<Kh : h <N K h
      h<Kh = ℕP.<-≤-trans (n<2^n h) (ℕP.^-monoʳ-≤ 2 (ℕP.m≤n+m h 2))
      Kh≤Kj : K h ≤N K j
      Kh≤Kj = ℕP.^-monoʳ-≤ 2 (s≤s (s≤s j≥h))
      h<Kj : h <N K j
      h<Kj = ℕP.<-≤-trans h<Kh Kh≤Kj
      c1 = seq-cauchy x (K j) (M x j) mn (μ≤M x j) μ≤mn
      c1′ = ℚ<-trans c1 (ε-< h<Kj)
      c2 = w0 mn N0≤mn
      sum< = +-mono-<-≤ c1′ (<⇒≤ c2)
      tri≤ = tri-diff (seq-f x (M x j)) (seq-f x mn) l
      bound = ≤-<-trans tri≤ sum<
  in subst (λ z → ∣ seq-f x (M x j) - l ∣ < z) (ε-half t) bound

-- At every precision k there is a layer n whose centre of the
-- nested-interval real lies strictly within ε k of the rational limit.
--
-- 在每个精度下，存在某一层，使该嵌套区间实数的中心落在有理极限的
-- 对应严格邻域之内。
centre-approximates : (x : CauchySeq) (l : ℚ) →
  Converges (seq-f x) l →
  ∀ k → Σ ℕ λ n →
    ∣ centre (cauchy→realI x) n - l ∣ < ε k
centre-approximates x l cv k =
  let h = suc (2 * k)
      N0 , w0 = cv (ε h) (0<ε h)
      b = push-tail x l k N0 w0 h ℕP.≤-refl
      eq = centre-cauchy→realI x h
  in h , subst (λ z → ∣ z - l ∣ < ε k) (sym eq) b

-- Reading a real from layer n shifts the centre index.
--
-- 从第 n 层读取实数，中心指标相应平移。
node-next : (r : RealI) (k : ℕ) →
  node (RealI.next r) k ≡ RealI.next (node r k)
node-next r zero    = refl
node-next r (suc k) = cong RealI.next (node-next r k)

-- Centres of the same real at shifted indices agree.
--
-- 同一实数在平移下标处的中心相同。
centre-shift : (x : RealI) (n k : ℕ) →
  centre (node x n) k ≡ centre x (n +N k)
centre-shift x zero k = refl
centre-shift x (suc n) k =
  begin
    centre (node x (suc n)) k
      ≡⟨ cong (λ r → centre r zero) (node-next (node x n) k) ⟩
    centre (node x n) (suc k)
      ≡⟨ centre-shift x n (suc k) ⟩
    centre x (n +N suc k)
      ≡⟨ cong (centre x) (+-suc n k) ⟩
    centre x (suc n +N k)
      ∎


-- The sequence of deeper-and-deeper nodes of the constructed real.
--
-- 所构造实数逐层深入的节点序列。
tail-seq : CauchySeq → ℕ → RealI
tail-seq x n = node (cauchy→realI x) n

-- Rational convergence of the underlying Cauchy sequence implies the
-- tail sequence converges layer-wise to the constant point l. The regular
-- version of the same statement is `pushback-reg` below.
--
-- 底层柯西序列的有理收敛蕴含其尾序列逐层收敛于常点 l。同一条陈述的
-- 正则版本是下方的 `pushback-reg`。
pushback : (x : CauchySeq) (l : ℚ) →
  Converges (seq-f x) l → tail-seq x ⟶ point l
pushback x l cv k =
  let h = suc (2 * k)
      N0 , w0 = cv (ε h) (0<ε h)
      proof : (n : ℕ) → n ≥ h →
        ∣ centre (tail-seq x n) k - centre (point l) k ∣ < ε k
      proof n n≥h =
        let j = n +N k
            j≥h : j ≥ h
            j≥h = ℕP.≤-trans n≥h (m≤m+n n k)
            cs = centre-shift (cauchy→realI x) n k
            cp = centre-point l k
            eq : centre (tail-seq x n) k ≡ seq-f x (M x j)
            eq = trans cs (centre-cauchy→realI x j)
            b = push-tail x l k N0 w0 j j≥h
        in subst (λ z → ∣ z - centre (point l) k ∣ < ε k) (sym eq)
             (subst (λ z → ∣ seq-f x (M x j) - z ∣ < ε k) (sym cp) b)
  in h , proof

------------------------------------------------------------------------
-- The same statement under the regular notion
--
-- 同一条陈述在正则概念下

-- Under the regular notion the tail sequence converges to the point as
-- well. The regular layer of a tail sits at `centre x (n + i)` by the
-- shift identity, so the argument is the per-layer one with the level
-- moved out to the regular index and the tolerance quantified first.
--
-- 在正则概念下尾序列同样收敛到该点。由平移恒等式，尾部的正则层落在
-- `centre x (n + i)` 上，故论证就是逐层论证：层挪到正则下标，容差先行
-- 量词化。
pushback-reg : (x : CauchySeq) (l : ℚ) →
  Converges (seq-f x) l → RegTendsto (tail-seq x) (point l)
pushback-reg x l cv d 0<d =
  t , εt<d , N , proof
  where
  t = proj₁ (ε-archimedean d 0<d)
  εt<d = proj₂ (ε-archimedean d 0<d)

  h = suc (2 * t)
  cw = cv (ε h) (0<ε h)
  N0 = proj₁ cw
  w0 = proj₂ cw
  N = h ⊔ N0
  N≥h : h ≤N N
  N≥h = m≤m⊔n h N0

  proof : (n : ℕ) → n ≥ N →
    ∣ reg (tail-seq x n) t - reg (point l) t ∣ < d
  proof n n≥N =
    let iN = i (tail-seq x n) t
        j = n +N iN
        n≥h : n ≥ h
        n≥h = ≤-trans N≥h n≥N
        j≥h : j ≥ h
        j≥h = ≤-trans n≥h (m≤m+n n iN)
        cs = centre-shift (cauchy→realI x) n iN
        eq : reg (tail-seq x n) t ≡ seq-f x (M x j)
        eq = trans cs (centre-cauchy→realI x j)
        cp : reg (point l) t ≡ l
        cp = centre-point l (i (point l) t)
        bd : ∣ seq-f x (M x j) - l ∣ < d
        bd = ℚ<-trans (push-tail x l t N0 w0 j j≥h) εt<d
        same : ∣ reg (tail-seq x n) t - reg (point l) t ∣
             ≡ ∣ seq-f x (M x j) - l ∣
        same = cong₂ (λ p q → ∣ p - q ∣) eq cp
    in subst (λ z → z < d) (sym same) bd
