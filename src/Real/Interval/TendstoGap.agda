------------------------------------------------------------------------
-- Neighbourhood convergence does not imply the per-layer relation
--
-- 邻域收敛不蕴涵逐层关系
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.TendstoGap where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _<_) renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-<-trans; <-trans; +-mono-<; +-mono-≤-<; +-assoc; +-comm
  ; +-identityʳ; neg-distrib-+)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open ≡-Reasoning
open import Relation.Nullary using (¬_)

open import Base.RationalRing using (neg-involutive; lt-shift; lt-sub)
open import Real using (ε)
open import Real.Archimedean using (ε-archimedean)
open import Real.IntervalEquiv using (l; u; node)
open import Real.Interval using (RealI; embedℚ; δ; δs≤δ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.Budget using (0<halveQ)
open import Real.Interval.Complete using (LevelwiseConvergence)
open import Real.Interval.Continuity using (Close)
open import Real.Interval.Countermodel using (shifted)
open import Real.Interval.Kit using (halveQ; two-half)
open import Real.Interval.Mul.Order using (δ≤ε)
open import Real.Interval.Node using (l-dyadic; u-dyadic; l-hom; u-hom; u-neg)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.Separation using (0<ε0; not-converges; node-suc-shift)
open import Real.Interval.Tendsto using (Tendsto)

------------------------------------------------------------------------
-- Three quarters of a tolerance
--
-- 容差的四分之三

-- Four quarter-tolerances give the tolerance back, so three quarters leave
-- exactly one quarter of room.
--
-- 四个四分之一容差还原为容差，故三份恰好留下四分之一的空间。
quarter-sum : (d : ℚ) →
  ((halveQ (halveQ d) + halveQ (halveQ d)) + halveQ (halveQ d)) + halveQ (halveQ d)
    ≡ d
quarter-sum d = begin
  ((halveQ (halveQ d) + halveQ (halveQ d)) + halveQ (halveQ d)) + halveQ (halveQ d)
    ≡⟨ +-assoc (halveQ (halveQ d) + halveQ (halveQ d))
               (halveQ (halveQ d)) (halveQ (halveQ d)) ⟩
  (halveQ (halveQ d) + halveQ (halveQ d))
    + (halveQ (halveQ d) + halveQ (halveQ d))
    ≡⟨ cong₂ _+_ (two-half (halveQ d)) (two-half (halveQ d)) ⟩
  halveQ d + halveQ d
    ≡⟨ two-half d ⟩
  d
  ∎

-- Adding a positive rational increases the sum strictly.
--
-- 加上一个正有理数严格增大和。
add-positive : (x q : ℚ) → 0ℚ < q → x + 0ℚ < x + q
add-positive x q 0<q = +-mono-≤-< (≤-refl {x}) 0<q

-- Three quarters stay below the tolerance itself.
--
-- 四份中的三份仍低于容差本身。
three-quarter : (d : ℚ) → 0ℚ < d →
  ((halveQ (halveQ d) + halveQ (halveQ d)) + halveQ (halveQ d)) < d
three-quarter d 0<d =
  subst₂ (λ a b → a < b)
         (+-identityʳ ((halveQ (halveQ d) + halveQ (halveQ d))
                            + halveQ (halveQ d)))
         (quarter-sum d)
         (add-positive ((halveQ (halveQ d) + halveQ (halveQ d))
                          + halveQ (halveQ d))
                       (halveQ (halveQ d))
                       (0<halveQ (0<halveQ 0<d)))

-- The three-copy sum is strictly monotone in its argument.
--
-- 三份之和关于其变元严格单调。
plus-three : (a b : ℚ) → a < b → ((a + a) + a) < ((b + b) + b)
plus-three a b a<b = +-mono-< (+-mono-< a<b a<b) a<b

------------------------------------------------------------------------
-- A level whose dyadic step is small
--
-- 二进步长足够小的一层

-- A level's dyadic step lies below a bound once its tolerance does.
--
-- 该层的容差低于某界时，其二进步长也低于该界。
δ-tolerance : (q : ℚ) (k : ℕ) → ε k < q → δ k < q
δ-tolerance q k ε<q = ≤-<-trans (δ≤ε k) ε<q

-- Every positive bound has a successor level whose dyadic step lies below
-- it.
--
-- 每个正的界都存在一层，其后继层的二进步长低于该界。
δ-fine : (q : ℚ) → 0ℚ < q → Σ ℕ (λ k → δ (suc k) < q)
δ-fine q 0<q = k , ≤-<-trans (δs≤δ k) (δ-tolerance q k ε<q)
  where
    index = ε-archimedean q 0<q
    k = proj₁ index
    ε<q = proj₂ index

-- Three dyadic steps of one such level stay below the tolerance.
--
-- 该层上的三份二进步长仍低于容差。
three-δ-of : (e : ℚ) (0<e : 0ℚ < e)
  (b : Σ ℕ (λ k → δ (suc k) < halveQ (halveQ e))) →
  Σ ℕ (λ k → ((δ (suc k) + δ (suc k)) + δ (suc k)) < e)
three-δ-of e 0<e (k , δ<q) =
  k , <-trans (plus-three (δ (suc k)) (halveQ (halveQ e)) δ<q)
              (three-quarter e 0<e)

-- A level whose three dyadic steps stay below the tolerance.
--
-- 三份二进步长均低于容差的那一层。
three-δ : (e : ℚ) → 0ℚ < e →
  Σ ℕ (λ k → ((δ (suc k) + δ (suc k)) + δ (suc k)) < e)
three-δ e 0<e =
  three-δ-of e 0<e (δ-fine (halveQ (halveQ e)) (0<halveQ (0<halveQ 0<e)))

------------------------------------------------------------------------
-- Endpoint room from a threefold bound
--
-- 由三份界得到的端点余量

-- Subtraction on the right is addition of the negation on the left.
--
-- 右减等于左加相反数。
sub-neg : (x y : ℚ) → x - y ≡ neg y + x
sub-neg x y = +-comm x (neg y)

-- A bound three steps deep gives room on the lower side.
--
-- 深达三份的界在下侧留出余量。
slack-left : (a e : ℚ) → ((a + a) + a) < e → (a + a) - e < neg a
slack-left a e h =
  lt-sub (a + a) (neg a) e
    (subst (λ z → (a + a) < z) (sub-neg e a) (lt-shift (a + a) e a h))

-- The same bound gives room on the upper side.
--
-- 同一条界在上侧留出余量。
slack-right : (a e : ℚ) → ((a + a) + a) < e → a < e - (a + a)
slack-right a e h =
  lt-shift a e (a + a) (subst (λ z → z < e) (+-comm (a + a) a) h)

------------------------------------------------------------------------
-- The wide representative of zero
--
-- 零的宽代表

-- Zero with its layer-zero interval widened by one full tolerance.
--
-- 第零层区间加宽整整一个容差的零。
wide : RealI
wide = shifted 0ℝ (ε 0) 0<ε0

-- From layer one on the wide representative has the nodes of zero.
--
-- 从第一层起，宽代表与零具有相同的节点。
wide-node : (k : ℕ) → node wide (suc k) ≡ node 0ℝ (suc k)
wide-node k = node-suc-shift 0ℝ (ε 0) 0<ε0 k

-- From layer one on its lower endpoint is the negated dyadic step.
--
-- 从第一层起，其下端点即取反的二进步长。
wide-l : (k : ℕ) → l wide (suc k) ≡ neg (δ (suc k))
wide-l k = begin
  l wide (suc k)
    ≡⟨ cong RealI.l (wide-node k) ⟩
  l 0ℝ (suc k)
    ≡⟨ l-dyadic 0ℚ (suc k) ⟩
  neg (δ (suc k)) + 0ℚ
    ≡⟨ +-identityʳ (neg (δ (suc k))) ⟩
  neg (δ (suc k))
  ∎

-- From layer one on its upper endpoint is the dyadic step.
--
-- 从第一层起，其上端点即二进步长。
wide-u : (k : ℕ) → u wide (suc k) ≡ δ (suc k)
wide-u k = begin
  u wide (suc k)
    ≡⟨ cong RealI.u (wide-node k) ⟩
  u 0ℝ (suc k)
    ≡⟨ u-dyadic 0ℚ (suc k) ⟩
  δ (suc k) + 0ℚ
    ≡⟨ +-identityʳ (δ (suc k)) ⟩
  δ (suc k)
  ∎

------------------------------------------------------------------------
-- The two endpoints of the tolerance neighbourhood
--
-- 容差邻域的两个端点

-- The lower endpoint of the neighbourhood below zero.
--
-- 零下方邻域的下端点。
lower-shape : (e : ℚ) (k : ℕ) →
  u (0ℝ -ℝ embedℚ e) (suc k) ≡ (δ (suc k) + δ (suc k)) - e
lower-shape e k = begin
  u (0ℝ -ℝ embedℚ e) (suc k)
    ≡⟨ u-hom 0ℝ (negℝ (embedℚ e)) (suc k) ⟩
  u 0ℝ (suc k) + u (negℝ (embedℚ e)) (suc k)
    ≡⟨ cong₂ _+_ (u-dyadic 0ℚ (suc k)) (u-neg (embedℚ e) (suc k)) ⟩
  (δ (suc k) + 0ℚ) + neg (l (embedℚ e) (suc k))
    ≡⟨ cong (λ z → (δ (suc k) + 0ℚ) + neg z) (l-dyadic e (suc k)) ⟩
  (δ (suc k) + 0ℚ) + neg (neg (δ (suc k)) + e)
    ≡⟨ cong ((δ (suc k) + 0ℚ) +_ ) (neg-distrib-+ (neg (δ (suc k))) e) ⟩
  (δ (suc k) + 0ℚ) + (neg (neg (δ (suc k))) + neg e)
    ≡⟨ cong₂ _+_ (+-identityʳ (δ (suc k)))
                 (cong₂ _+_ (neg-involutive (δ (suc k))) refl) ⟩
  δ (suc k) + (δ (suc k) + neg e)
    ≡⟨ sym (+-assoc (δ (suc k)) (δ (suc k)) (neg e)) ⟩
  (δ (suc k) + δ (suc k)) + neg e
    ≡⟨⟩
  (δ (suc k) + δ (suc k)) - e
  ∎

-- The upper endpoint of the neighbourhood above zero.
--
-- 零上方邻域的上端点。
upper-shape : (e : ℚ) (k : ℕ) →
  l (0ℝ +ℝ embedℚ e) (suc k) ≡ e - (δ (suc k) + δ (suc k))
upper-shape e k = begin
  l (0ℝ +ℝ embedℚ e) (suc k)
    ≡⟨ l-hom 0ℝ (embedℚ e) (suc k) ⟩
  l 0ℝ (suc k) + l (embedℚ e) (suc k)
    ≡⟨ cong₂ _+_ (l-dyadic 0ℚ (suc k)) (l-dyadic e (suc k)) ⟩
  (neg (δ (suc k)) + 0ℚ) + (neg (δ (suc k)) + e)
    ≡⟨ cong₂ _+_ (+-identityʳ (neg (δ (suc k))) ) refl ⟩
  neg (δ (suc k)) + (neg (δ (suc k)) + e)
    ≡⟨ sym (+-assoc (neg (δ (suc k))) (neg (δ (suc k))) e) ⟩
  (neg (δ (suc k)) + neg (δ (suc k))) + e
    ≡⟨ cong (_+ e) (sym (neg-distrib-+ (δ (suc k)) (δ (suc k)))) ⟩
  neg (δ (suc k) + δ (suc k)) + e
    ≡⟨ +-comm (neg (δ (suc k) + δ (suc k))) e ⟩
  e + neg (δ (suc k) + δ (suc k))
    ≡⟨⟩
  e - (δ (suc k) + δ (suc k))
  ∎

------------------------------------------------------------------------
-- Both neighbourhood bounds at the fine level
--
-- 细层上的两条邻域界

-- The wide representative stays above the lower tolerance line.
--
-- 宽代表仍高于容差下界。
lower-close : (e : ℚ) (k : ℕ) → ((δ (suc k) + δ (suc k)) + δ (suc k)) < e →
  0ℝ -ℝ embedℚ e <ℝ wide
lower-close e k h =
  suc k , subst (λ z → z < l wide (suc k)) (sym (lower-shape e k))
            (subst (λ z → ((δ (suc k) + δ (suc k)) - e) < z) (sym (wide-l k))
                   (slack-left (δ (suc k)) e h))

-- The wide representative stays below the upper tolerance line.
--
-- 宽代表仍低于容差上界。
upper-close : (e : ℚ) (k : ℕ) → ((δ (suc k) + δ (suc k)) + δ (suc k)) < e →
  wide <ℝ 0ℝ +ℝ embedℚ e
upper-close e k h =
  suc k , subst (λ z → z < l (0ℝ +ℝ embedℚ e) (suc k)) (sym (wide-u k))
            (subst (λ z → δ (suc k) < z) (sym (upper-shape e k))
                   (slack-right (δ (suc k)) e h))

------------------------------------------------------------------------
-- Neighbourhood convergence of the wide representative
--
-- 宽代表的邻域收敛

-- At one fine level both bounds hold at once.
--
-- 在同一个细层上两条界同时成立。
close-of-three : (e : ℚ) (0<e : 0ℚ < e)
  (b : Σ ℕ (λ k → ((δ (suc k) + δ (suc k)) + δ (suc k)) < e)) →
  Close e 0ℝ wide
close-of-three e 0<e (k , h) = lower-close e k h , upper-close e k h

-- The wide representative lies in every neighbourhood of zero.
--
-- 宽代表落在零的每一个邻域内。
close-wide : (e : ℚ) → 0ℚ < e → Close e 0ℝ wide
close-wide e 0<e = close-of-three e 0<e (three-δ e 0<e)

-- Its constant sequence converges to zero in the neighbourhood sense.
--
-- 其常序列在邻域意义下收敛到零。
tendsto-wide : Tendsto (λ _ → wide) 0ℝ
tendsto-wide e 0<e = zero , (λ n _ → close-wide e 0<e)

------------------------------------------------------------------------
-- The separation
--
-- 分离

-- Neighbourhood convergence does not imply the per-layer relation, and only
-- this direction is refuted here: the wide representative converges in the
-- neighbourhood sense yet fails the layer relation, while the reverse
-- implication has no proof, since the layer relation fixes the level before
-- any representative enters.
--
-- 邻域收敛不蕴涵逐层关系，且这里只否证这一个方向：宽代表在邻域意义下收敛，
-- 却不满足逐层关系；反向蕴涵没有证明，因为逐层关系先固定层，然后才谈代表。

-- `Tendsto` does not imply convergence for interval-valued sequences; a wide interval is a counterexample.
--
-- `Tendsto` 对区间值序列不蕴含收敛；宽区间即反例。
tendsto-not-layer :
  ¬ ((f : ℕ → RealI) (L : RealI) → Tendsto f L → LevelwiseConvergence f L)
tendsto-not-layer impl = not-converges 0ℝ (impl (λ _ → wide) 0ℝ tendsto-wide)

-- The counterexample pair, stated as one witness.
--
-- 反例对，写成一个见证。
tendsto-without-layer :
  Σ (ℕ → RealI) (λ f → Σ RealI (λ L → Tendsto f L × ¬ (LevelwiseConvergence f L)))
tendsto-without-layer = (λ _ → wide) , 0ℝ , tendsto-wide , not-converges 0ℝ
