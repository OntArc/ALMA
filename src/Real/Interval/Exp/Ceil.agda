------------------------------------------------------------------------
-- Exp: rational ceilings for the exponential of a rational
--
-- Exp：有理指数的有理上界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Exp.Ceil where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _-_; -_)
open import Data.Rational.Properties using
  (≤-reflexive; ≤-trans; <⇒≤; ≤-<-trans; <-irrefl; <-cmp; +-comm)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; subst; subst₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1; pair-double)
open import Real using (CauchySeq)
open import Real.Archimedean using (le-add-right)
open import Real.CauchyToInterval using (cauchy→realI; node-go; a; go; M)
open import Real.IntervalEquiv using (node; l; u; width)
open import Real.Interval using (RealI; δ; δ-pos; embedℚ)
open import Real.Interval.Arith using (0ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym)
open import Real.Interval.Exp.Core using (expq; expSeq; expPartial; sub-le-shift)
open import Real.Interval.Exp.Approx using (expq-pos)
open import Real.Interval.Exp.Full using
  (expq-branch; expq-neg; expq-total; expq-total-nonNeg; expq-total-le-one)
open import Real.Interval.Exp.Lipschitz using (expPartial-bound)
open import Real.Interval.Kit using (neg-of-nonpos)
open import Real.Interval.Node using (u-dyadic)
open import Real.Interval.OrderLe using (≤ℝ-resp-≈)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Recip using (recipℝ; recipCauchy; realI→posCauchy)
open import Real.Interval.Reasoning using (begin<_; _≤⟨_⟩≤⟨_⟩<[_])

------------------------------------------------------------------------
-- Layer endpoints of the completion bridge
--
-- 完备性桥的层端点

-- Shifting to layer zero commutes with taking a node.
--
-- 移到第零层与取节点可交换。
l-node-zero : (r : RealI) (n : ℕ) → l (node r n) 0 ≡ l r n
l-node-zero r n = refl

-- The same shift for upper endpoints.
--
-- 上端点的同一移位。
u-node-zero : (r : RealI) (n : ℕ) → u (node r n) 0 ≡ u r n
u-node-zero r n = refl

-- The lower endpoint of the bridge is the sampled centre minus the
-- dyadic radius.
--
-- 桥的下端点是采样中心减去二进半径。
cauchy-l : (x : CauchySeq) (n : ℕ) →
  l (cauchy→realI x) n ≡ a x n - δ n
cauchy-l x n = begin
  l (cauchy→realI x) n
    ≡⟨ cong RealI.l (node-go x n) ⟩
  RealI.l (go x n)
    ≡⟨⟩
  a x n - δ n
  ∎

-- The upper endpoint of the bridge is the sampled centre plus the
-- dyadic radius.
--
-- 桥的上端点是采样中心加上二进半径。
cauchy-u : (x : CauchySeq) (n : ℕ) →
  u (cauchy→realI x) n ≡ a x n + δ n
cauchy-u x n = begin
  u (cauchy→realI x) n
    ≡⟨ cong RealI.u (node-go x n) ⟩
  RealI.u (go x n)
    ≡⟨⟩
  a x n + δ n
  ∎

-- The completion bracket is exactly two level radii wide at every depth,
-- so its contribution to a padded estimate is known rather than bounded.
--
-- 完备化括号在每一层的宽度恰为两个层半径，因此它在带余量估计中的贡献是
-- 确定的，而不是一个待估的界。
width-cauchy : (x : CauchySeq) (n : ℕ) → width (cauchy→realI x) n ≡ δ n + δ n
width-cauchy x n = begin
  width (cauchy→realI x) n
    ≡⟨ cong₂ (λ p q → p - q) (cauchy-u x n) (cauchy-l x n) ⟩
  (a x n + δ n) - (a x n - δ n)
    ≡⟨ pair-double (a x n) (δ n) ⟩
  δ n + δ n
  ∎

-- Reciprocals are completions too, so their bracket width is the same two
-- level radii regardless of how far the argument stays from zero.
--
-- 倒数同样经由完备化构造，因此无论自变量离零多远，其括号宽度都是同样的
-- 两个层半径。
width-recipℝ : (x : RealI) (0<x : 0ℝ <ℝ x) (n : ℕ)
  → width (recipℝ x 0<x) n ≡ δ n + δ n
width-recipℝ x 0<x n = width-cauchy (recipCauchy (realI→posCauchy x 0<x)) n

-- The negative branch has the same width, being a reciprocal.
--
-- 负分支是倒数，宽度与之相同。
width-expq-neg : (q : ℚ) (q≤0 : q ≤ 0ℚ) (n : ℕ)
  → width (expq-neg q q≤0) n ≡ δ n + δ n
width-expq-neg q q≤0 n =
  width-recipℝ (expq (- q) (neg-of-nonpos {x = q} q≤0))
    (expq-pos (- q) (neg-of-nonpos {x = q} q≤0)) n

-- Hence all three branches of the total exponential share one width.
--
-- 因此全指数的三个分支共享同一个宽度。
width-expq-branch : (q : ℚ) (t : Tri (0ℚ < q) (0ℚ ≡ q) (q < 0ℚ)) (n : ℕ)
  → width (expq-branch q t) n ≡ δ n + δ n
width-expq-branch q (tri< lt _ _) n = width-cauchy (expSeq q (<⇒≤ lt)) n
width-expq-branch q (tri≈ _ eq _) n = width-cauchy (expSeq q (≤-reflexive eq)) n
width-expq-branch q (tri> _ _ gt) n = width-expq-neg q (<⇒≤ gt) n

width-expq-total : (q : ℚ) (n : ℕ) → width (expq-total q) n ≡ δ n + δ n
width-expq-total q n = width-expq-branch q (<-cmp 0ℚ q) n

------------------------------------------------------------------------
-- Ordering a rational against a difference
--
-- 有理数与差的比较

-- The dyadic radius can be added to a bound without shrinking it.
--
-- 二进半径可以加到界上而不缩小它。
le-self-add : (B : ℚ) (n : ℕ) → B ≤ δ n + B
le-self-add B n =
  subst (λ z → B ≤ z) (sym (+-comm (δ n) B))
    (le-add-right B (δ n) (<⇒≤ (δ-pos n)))

-- Subtracting a non-negative rational does not increase a number.
--
-- 减去非负有理数不会增大原数。
sub-self : (p d : ℚ) → 0ℚ ≤ d → p - d ≤ p
sub-self p d 0≤d = sub-le-shift p d p (le-add-right p d 0≤d)

-- Subtracting a non-negative radius keeps a bound.
--
-- 减去非负半径后界仍然成立。
sub-le : (p d B : ℚ) → 0ℚ ≤ d → p ≤ B → p - d ≤ B
sub-le p d B 0≤d h = ≤-trans (sub-self p d 0≤d) h

-- A rational sitting between the two endpoints violates the assumed
-- bound.
--
-- 夹在两端之间的有理数违反所设的上界。
bridge-contra :
  (x : CauchySeq) (B : ℚ) (n : ℕ) (bndn : a x n ≤ B)
  → δ n + B < a x n - δ n → ⊥
bridge-contra x B n bndn lt =
  <-irrefl refl
    (begin< (a x n - δ n)
      ≤⟨ sub-le (a x n) (δ n) B (<⇒≤ (δ-pos n)) bndn ⟩≤⟨ le-self-add B n ⟩<[ lt ])

------------------------------------------------------------------------
-- Ceiling for the exponential series
--
-- 指数级数的上界

-- A sampled branch bounded above by a rational pushes the bridge below
-- that rational.
--
-- 采样支被有理数界住时，桥也在该有理数之下。
cauchy-le-embed :
  (x : CauchySeq) (B : ℚ) (bnd : ∀ n → a x n ≤ B)
  → cauchy→realI x ≤ℝ embedℚ B
cauchy-le-embed x B bnd (n , lt) =
  bridge-contra x B n (bnd n)
    (subst₂ _<_ (u-dyadic B n) (cauchy-l x n) lt)

-- The same statement for the non-negative exponential.
--
-- 非负指数上的同一结论。
expq-le-embed :
  (q : ℚ) (0≤q : 0ℚ ≤ q) (B : ℚ) (bnd : ∀ n → expPartial q n ≤ B)
  → expq q 0≤q ≤ℝ embedℚ B
expq-le-embed q 0≤q B bnd =
  cauchy-le-embed (expSeq q 0≤q) B (λ n → bnd (M (expSeq q 0≤q) n))

-- Adding one to a rational bound keeps it a bound.
--
-- 给有理界加一仍是界。
le-one-add : (B : ℚ) → B ≤ 1ℚ + B
le-one-add B =
  subst (λ z → B ≤ z) (+-comm B 1ℚ) (le-add-right B 1ℚ 0≤1)

-- A rational ceiling for the exponential of a non-negative rational.
--
-- 非负有理数指数的有理上界。
expq-ceil :
  (q : ℚ) (0≤q : 0ℚ ≤ q) (B : ℚ) (pb : ∀ n → expPartial q n ≤ B)
  → Σ ℚ (λ E → expq q 0≤q ≤ℝ embedℚ E)
expq-ceil q 0≤q B pb =
  1ℚ + B , expq-le-embed q 0≤q (1ℚ + B) (λ n → ≤-trans (pb n) (le-one-add B))

-- The ceiling read off from the partial-sum bound.
--
-- 由部分和界读出的上界。
expq-ceil-of :
  (q : ℚ) (0≤q : 0ℚ ≤ q)
  (b : Σ ℚ (λ B → ∀ n → expPartial q n ≤ B))
  → Σ ℚ (λ E → expq q 0≤q ≤ℝ embedℚ E)
expq-ceil-of q 0≤q (B , pb) = expq-ceil q 0≤q B pb

-- The ceiling of the non-negative exponential.
--
-- 非负指数的上界。
expq-ceil-bound :
  (q : ℚ) (0≤q : 0ℚ ≤ q)
  → Σ ℚ (λ E → expq q 0≤q ≤ℝ embedℚ E)
expq-ceil-bound q 0≤q =
  expq-ceil-of q 0≤q (expPartial-bound q 0≤q (δ zero) (δ-pos zero))

------------------------------------------------------------------------
-- Ceiling for the total exponential
--
-- 全指数上的上界

-- A ceiling of a branch transports to the total exponential.
--
-- 支上的上界可搬回全指数。
ceil-transport :
  (q : ℚ) (x : RealI) (x≈ : expq-total q ≈ℝ x)
  (s : Σ ℚ (λ E → x ≤ℝ embedℚ E))
  → Σ ℚ (λ E → expq-total q ≤ℝ embedℚ E)
ceil-transport q x x≈ (E , h) = E , ≤ℝ-resp-≈ (≈ℝ-sym x≈) ≈ℝ-refl h

-- The ceiling on the non-negative branch.
--
-- 非负支上的上界。
expq-total-ceil-nonNeg :
  (q : ℚ) (0≤q : 0ℚ ≤ q)
  → Σ ℚ (λ E → expq-total q ≤ℝ embedℚ E)
expq-total-ceil-nonNeg q 0≤q =
  ceil-transport q (expq q 0≤q) (expq-total-nonNeg q 0≤q) (expq-ceil-bound q 0≤q)

-- The trichotomy dispatch of the ceiling.
--
-- 上界的 trichotomy 分派。
ceil-branch :
  (q : ℚ) → Tri (q < 0ℚ) (q ≡ 0ℚ) (0ℚ < q)
  → Σ ℚ (λ E → expq-total q ≤ℝ embedℚ E)
ceil-branch q (tri< q<0 _ _) = 1ℚ , expq-total-le-one q (<⇒≤ q<0)
ceil-branch q (tri≈ _ q≡0 _) = 1ℚ , expq-total-le-one q (≤-reflexive q≡0)
ceil-branch q (tri> _ _ 0<q) = expq-total-ceil-nonNeg q (<⇒≤ 0<q)

-- Every rational exponential has a rational ceiling.
--
-- 每个有理指数都有有理上界。
expq-total-ceil : (q : ℚ) → Σ ℚ (λ E → expq-total q ≤ℝ embedℚ E)
expq-total-ceil q = ceil-branch q (<-cmp q 0ℚ)
