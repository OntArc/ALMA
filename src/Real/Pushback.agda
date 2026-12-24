------------------------------------------------------------------------
-- Pushback: Cauchy convergence reflects to layer-wise convergence
--
-- 回推：柯西收敛反映为逐层收敛
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Pushback where

open import Data.Nat using (ℕ; zero; suc; s≤s; _⊔_; _≥_; _*_; _∸_)
  renaming (_+_ to _+N_; _≤_ to _≤N_; _<_ to _<N_)
open import Data.Nat.Properties as ℕP using
  (≤-refl; ≤-trans; m≤m+n; m≤n+m; m≤m⊔n; +-suc; +-cancelʳ-≤; m∸n+n≡m)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _<_; _≤_; ∣_∣)
open import Data.Rational.Properties using
  (<⇒≤; ≤-<-trans; <-≤-trans; +-mono-<-≤; ≤-reflexive)
  renaming (<-trans to ℚ<-trans; ≤-trans to ℚ≤-trans)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; trans; subst; sym; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (CauchySeq; ε; 0<ε; embed; 0<embed; ε-half; embed-mono-<)
open CauchySeq hiding (μ) renaming (f to seq-f; cauchy to seq-cauchy)
open import Real.Archimedean using (ε-archimedean)
open import Real.Convergence using (Converges)
open import Real.CauchyToInterval using
  (cauchy→realI; M; K; μ≤M; point; centre-point; centre-cauchy→realI)
open import Real.IntervalEquiv using (node; centre; n<2^n; width; centre-diff)
open import Real.Interval using (RealI)
open import Real.Interval.Budget using (0<halveQ)
open import Real.Interval.Complete using (LevelwiseConvergence)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using (tri-diff; strict-recip; two-half; halveQ)
open import Real.Interval.LimitLaws using (ε-mono)
open import Real.Interval.OrderLaws using
  (width-below; width-below-strict; width-dec)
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

-- The centres of a real and of its depth-`n` node differ by at most the
-- width at the shallower level.
--
-- 同一实数与其第 n 层节点的中心之差被较浅层宽度上界。
centre-node-diff : (x : RealI) (n k : ℕ) →
  ∣ centre x k - centre (node x n) k ∣ ≤ width x k
centre-node-diff x n k =
  ℚ≤-trans (≤-reflexive (cong (λ z → ∣ centre x k - z ∣) (centre-shift x n k)))
           (centre-diff x k k (n +N k) ≤-refl (m≤n+m k n))

-- A tail centre is within the shallower width of the original centre.
--
-- 尾节点中心与原中心之差不超过较浅层的宽度。
centre-gap≤width : (x : RealI) (n m k : ℕ) → m ≤N k →
  ∣ centre x k - centre (node x n) k ∣ ≤ width x m
centre-gap≤width x n m k m≤k =
  ℚ≤-trans (centre-node-diff x n k) (width-dec x {m} {k} m≤k)

-- A tail centre is within a tolerance once the shallower width is.
--
-- 一旦较浅层的宽度落在容差内，尾节点中心也随之落在容差内。
tail-centre-bound : (x : RealI) (n j m k : ℕ) → m ≤N k → width x m < ε j →
  ∣ centre x k - centre (node x n) k ∣ < ε j
tail-centre-bound x n j m k m≤k wm =
  ≤-<-trans (centre-gap≤width x n m k m≤k) wm

-- The width witness transports to the centre gap.
--
-- 宽度见证搬运为中心差界。
tail-wit : (x : RealI) (n j : ℕ)
         → Σ ℕ (λ m → width x m < ε j)
         → Σ ℕ (λ m → ∀ k → k ≥ m → ∣ centre x k - centre (node x n) k ∣ < ε j)
tail-wit x n j (m , wm) = m , (λ k k≥m → tail-centre-bound x n j m k k≥m wm)

-- Every real is equivalent to its own tail at any depth.
--
-- 任一实数与其任意深度的尾节点等价。
tail≈self : (x : RealI) (n : ℕ) → x ≈ℝ node x n
tail≈self x n j = tail-wit x n j (width-below x (ε j) (0<ε j))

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
-- The per-layer estimate behind `pushback`, lifted to top level so its
-- inner bindings form a single let layer.
--
-- `pushback` 背后的逐层估计，提为顶层定义使其内层绑定构成单层 let。
pushback-proof : (x : CauchySeq) (l : ℚ) →
  Converges (seq-f x) l → (k n : ℕ) → n ≥ suc (2 * k) →
  ∣ centre (tail-seq x n) k - centre (point l) k ∣ < ε k
pushback-proof x l cv k n n≥h =
  let h = suc (2 * k)
      N0 , w0 = cv (ε h) (0<ε h)
      j = n +N k
      j≥h : j ≥ h
      j≥h = ℕP.≤-trans n≥h (m≤m+n n k)
      cs = centre-shift (cauchy→realI x) n k
      cp = centre-point l k
      eq : centre (tail-seq x n) k ≡ seq-f x (M x j)
      eq = trans cs (centre-cauchy→realI x j)
      b = push-tail x l k N0 w0 j j≥h
  in subst (λ z → ∣ z - centre (point l) k ∣ < ε k) (sym eq)
       (subst (λ z → ∣ seq-f x (M x j) - z ∣ < ε k) (sym cp) b)

pushback : (x : CauchySeq) (l : ℚ) →
  Converges (seq-f x) l → LevelwiseConvergence (tail-seq x) (point l)
pushback x l cv k = suc (2 * k) , pushback-proof x l cv k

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

------------------------------------------------------------------------
-- Convergence on the constructed real
--
-- 构造出的实数上的收敛

-- If the tail sequence of the constructed real converges layer-wise to a
-- real, that constructed real is equivalent to it. The level of the
-- hypothesis is moved out to a level whose own tolerance and whose width
-- of the limit both fall below half of the target; the centre gap then
-- splits into the shifted difference and the internal width of the limit.
--
-- 若构造出的实数的尾序列逐层收敛到某个实数，则该构造出的实数与之等价。
-- 假设所在的层被挪到一个层，其自身容差与极限的宽度都落在目标的一半之下；
-- 中心差于是劈成平移后的差与极限内部宽度两项。
push-≈ : (x : CauchySeq) (L : RealI) →
  LevelwiseConvergence (tail-seq x) L → cauchy→realI x ≈ℝ L
push-≈ x L H k = N , bound
  where
    -- Half of the target tolerance, spent once on each of the two terms.
    --
    -- 目标容差的一半，两项各花一份。
    b : ℚ
    b = halveQ (ε k)

    0<b : 0ℚ < b
    0<b = 0<halveQ (0<ε k)

    -- A level whose own tolerance is already below b.
    --
    -- 自身容差已低于 b 的层。
    m₀ : ℕ
    m₀ = proj₁ (ε-archimedean b 0<b)

    εm₀<b : ε m₀ < b
    εm₀<b = proj₂ (ε-archimedean b 0<b)

    -- A deeper level at which the width of the limit is also below b.
    --
    -- 更深的、极限宽度也低于 b 的层。
    hh : ℕ
    hh = proj₁ (width-below-strict L b m₀ 0<b)

    m₀≤hh : m₀ ≤N hh
    m₀≤hh = proj₁ (proj₂ (width-below-strict L b m₀ 0<b))

    width<h : width L hh < b
    width<h = proj₂ (proj₂ (width-below-strict L b m₀ 0<b))

    εhh<b : ε hh < b
    εhh<b = ≤-<-trans (ε-mono m₀≤hh) εm₀<b

    Nn : ℕ
    Nn = proj₁ (H hh)

    wN : (n : ℕ) → n ≥ Nn → ∣ centre (tail-seq x n) hh - centre L hh ∣ < ε hh
    wN = proj₂ (H hh)

    -- The tail index Nn is consumed at depth hh, so the witness sits one
    -- shift behind: level n is read as a node at depth hh.
    --
    -- 尾指标 Nn 在深度 hh 上消费，故见证落在一个平移之后：第 n 层读作
    -- 深度 hh 处的节点。
    N : ℕ
    N = Nn +N hh

    j : ℕ → ℕ
    j n = n ∸ hh

    hh≤n : (n : ℕ) → n ≥ N → hh ≤N n
    hh≤n n n≥N = ≤-trans (m≤n+m hh Nn) n≥N

    j+hh≡n : (n : ℕ) → n ≥ N → j n +N hh ≡ n
    j+hh≡n n n≥N = m∸n+n≡m {n} {hh} (hh≤n n n≥N)

    j≥Nn : (n : ℕ) → n ≥ N → j n ≥ Nn
    j≥Nn n n≥N =
      +-cancelʳ-≤ hh Nn (j n)
        (≤-trans n≥N (ℕP.≤-reflexive (sym (j+hh≡n n n≥N))))

    eq-c : (n : ℕ) → n ≥ N →
      centre (cauchy→realI x) n ≡ centre (tail-seq x (j n)) hh
    eq-c n n≥N =
      sym (trans (centre-shift (cauchy→realI x) (j n) hh)
                 (cong (centre (cauchy→realI x)) (j+hh≡n n n≥N)))

    -- First term: the shifted difference, below the level's own tolerance.
    --
    -- 第一项：平移后的差，低于该层自身的容差。
    t1a : (n : ℕ) → n ≥ N → ∣ centre (cauchy→realI x) n - centre L hh ∣ < ε hh
    t1a n n≥N =
      ≤-<-trans (≤-reflexive (cong (λ z → ∣ z - centre L hh ∣) (eq-c n n≥N)))
                (wN (j n) (j≥Nn n n≥N))

    t1 : (n : ℕ) → n ≥ N → ∣ centre (cauchy→realI x) n - centre L hh ∣ < b
    t1 n n≥N = ℚ<-trans (t1a n n≥N) εhh<b

    -- Second term: the internal width of the limit at depth hh.
    --
    -- 第二项：极限在深度 hh 处的内部宽度。
    t2 : (n : ℕ) → n ≥ N → ∣ centre L hh - centre L n ∣ ≤ b
    t2 n n≥N = ℚ≤-trans (centre-diff L hh hh n ≤-refl (hh≤n n n≥N)) (<⇒≤ width<h)

    -- The two terms add up to strictly less than the full tolerance.
    --
    -- 两项相加严格小于整个容差。
    end1 : (n : ℕ) → n ≥ N → ∣ centre (cauchy→realI x) n - centre L n ∣ < b + b
    end1 n n≥N =
      ≤-<-trans (tri-diff (centre (cauchy→realI x) n) (centre L hh) (centre L n))
                (+-mono-<-≤ (t1 n n≥N) (t2 n n≥N))

    bound : (n : ℕ) → n ≥ N →
      ∣ centre (cauchy→realI x) n - centre L n ∣ < ε k
    bound n n≥N = <-≤-trans (end1 n n≥N) (≤-reflexive (two-half (ε k)))

-- The limit of the constructed real is the constructed real itself, read
-- through the rational convergence of its underlying sequence.
--
-- 构造出的实数的极限就是它本身，经其底层序列的有理收敛读回。
conv-≈ : (x : CauchySeq) (l : ℚ) → Converges (seq-f x) l → cauchy→realI x ≈ℝ point l
conv-≈ x l cv = push-≈ x (point l) (pushback x l cv)
