------------------------------------------------------------------------
-- From a uniform derivative to monotonicity and constancy
--
-- 由一致导数到单调与常值
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.MonoZero where

open import Data.Nat using (ℕ; zero; suc; _≤_; _+_; z≤n)
open import Data.Nat.Properties using (m≤n⇒∃[o]m+o≡n; +-identityʳ; +-suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_; _*_; 1ℚ)
  renaming (_+_ to _+ℚ_; _≤_ to _≤ℚ_)
open import Data.Rational.Properties using
  (*-identityˡ; *-assoc; *-comm; ≤-reflexive; ≤-<-trans)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; sym; trans; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (ε; embed; embed1≡1; 0<ε; embed-mono-≤)
open import Real.Archimedean using (rat-shrink)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ; 1ℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-identityʳ; sub-add-cancelℝ; +ℝ-assoc; +ℝ-identityˡ; negℝ-0ℝ; negℝ-negℝ
  ; -ℝ-anti; -ℝ-zeroˡ; negℝ-sub-negℝ)
open import Real.Interval.ContinuityRecipBudget using (embed-suc-mul)
open import Real.Interval.DensityArch using (dense; archimedean)
open import Real.Interval.Derivative.Base using (deriv-error)
open import Real.Interval.Derivative.Recip using (neg-sub)
open import Real.Interval.Embed using (embedℚ-+; embedℚ-*; embedℚ-cong)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.Factorial using (embed-ε)
open import Real.Interval.Kit using (embed-suc-eq)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-distribʳ-+; *ℝ-assoc; *ℝ-comm; *ℝ-identityˡ; *ℝ-identityʳ; *ℝ-zeroˡ)
open import Real.Interval.Mul.Order using
  (*ℝ-nonNeg; +ℝ-cong; <-*mono; ≈-<-respʳ; ≈-neg; negℝ-*ℝ)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_; <-irrefl)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans; emb<)
open import Real.Interval.OrderLaws using (≈-<-resp)
open import Real.Interval.OrderLe using
  (<⇒≤ℝ; ≤ℝ-+-mono; ≤ℝ-+-monoˡ; ≤ℝ-resp-≈; ≤ℝ-refl; ≤ℝ-neg; ≤ℝ-<trans
  ; ≤ℝ-antisym; ≈⇒≤ℝ)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using (beginℝ<_; _≈ℝ⟨_⟩<_; _<ℝ⟨_⟩<_)
open import Real.Interval.Series.Alternating using
  (sum-mono-below; telescope-sum)
open import Real.Interval.Series.Core using (sum)
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect)
open import Real.Interval.SubLaws using (sub-zero-eq)
open import Real.Interval.Tendsto using (sub-cong)

------------------------------------------------------------------------
-- The uniform predicate
--
-- 一致谓词

-- A slope function `l` is a uniform right derivative of `f` on the segment
-- from `a` to `b` when one radius per level serves every base point of the
-- segment, and every positive increment that stays inside the segment is
-- covered by the residual bound of that level
-- The pointwise predicate only asks for a radius at each base point, so it
-- cannot be summed over a partition; this one can
--
-- 斜率函数 `l` 是 `f` 在 `a` 到 `b` 这段上的一致右导数，指：每一层级有一个
-- 半径同时服务该段上所有基点，且所有不越出该段的正增量都被该层级的残差界覆盖
-- 逐点谓词只要求每个基点各有一个半径，无法在分割上求和；这一条可以
DerivUnif : (f : RealI → RealI) (l : RealI → RealI) (a b : RealI) → Set
DerivUnif f l a b =
  ∀ k → Σ ℚ (λ d → (0ℚ < d) ×
    ∀ x h → a ≤ℝ x → (x +ℝ h) ≤ℝ b → 0ℝ <ℝ h → h <ℝ embedℚ d →
      (deriv-error f x (l x) h ≤ℝ embedℚ (ε k) *ℝ h)
      × ((0ℝ -ℝ (embedℚ (ε k) *ℝ h)) ≤ℝ deriv-error f x (l x) h))

------------------------------------------------------------------------
-- Reading the predicate
--
-- 读出谓词的内容

-- The radius of a level.
--
-- 某一层级的半径。
derivUnif-radius : (f : RealI → RealI) (l : RealI → RealI) (a b : RealI)
  → DerivUnif f l a b → ℕ → ℚ
derivUnif-radius f l a b D k = proj₁ (D k)

-- The radius is positive.
--
-- 该半径为正。
derivUnif-pos : (f : RealI → RealI) (l : RealI → RealI) (a b : RealI)
  (D : DerivUnif f l a b) (k : ℕ) → 0ℚ < derivUnif-radius f l a b D k
derivUnif-pos f l a b D k = proj₁ (proj₂ (D k))

-- The upper side of the residual bound at any covered base point.
--
-- 任一被覆盖基点处残差界的上侧。
derivUnif-upper : (f : RealI → RealI) (l : RealI → RealI) (a b : RealI)
  (D : DerivUnif f l a b) (k : ℕ) (x h : RealI)
  (ax : a ≤ℝ x) (xb : (x +ℝ h) ≤ℝ b) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ embedℚ (derivUnif-radius f l a b D k))
  → deriv-error f x (l x) h ≤ℝ embedℚ (ε k) *ℝ h
derivUnif-upper f l a b D k x h ax xb 0<h h<d =
  proj₁ (proj₂ (proj₂ (D k)) x h ax xb 0<h h<d)

-- The lower side of the residual bound at any covered base point.
--
-- 任一被覆盖基点处残差界的下侧。
derivUnif-lower : (f : RealI → RealI) (l : RealI → RealI) (a b : RealI)
  (D : DerivUnif f l a b) (k : ℕ) (x h : RealI)
  (ax : a ≤ℝ x) (xb : (x +ℝ h) ≤ℝ b) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ embedℚ (derivUnif-radius f l a b D k))
  → (0ℝ -ℝ (embedℚ (ε k) *ℝ h)) ≤ℝ deriv-error f x (l x) h
derivUnif-lower f l a b D k x h ax xb 0<h h<d =
  proj₂ (proj₂ (proj₂ (D k)) x h ax xb 0<h h<d)

------------------------------------------------------------------------
-- Adding two comparisons
--
-- 两条比较相加

-- Two comparisons add termwise.
--
-- 两条比较可以逐项相加。
add-mono-two : {a b c d : RealI} → a ≤ℝ b → c ≤ℝ d
  → (a +ℝ c) ≤ℝ (b +ℝ d)
add-mono-two {a} {b} {c} {d} a≤b c≤d =
  ≤ℝ-trans (≤ℝ-+-mono {x = a} {y = b} {z = c} a≤b)
    (≤ℝ-+-monoˡ {x = c} {y = d} {z = b} c≤d)

------------------------------------------------------------------------
-- The single step of a nonnegative slope
--
-- 非负斜率的单步

-- On a covered increment, a nonnegative slope keeps the increment of `f`
-- above minus the level tolerance times the increment
-- The residual plus the slope term recovers the increment, and the slope
-- term is nonnegative, so only the lower side of the residual bound is used
--
-- 在被覆盖的增量上，非负斜率使 `f` 的增量不低于「负的层级容差乘增量」
-- 残差加斜率项还原出增量，而斜率项非负，故只用到残差界的下侧
increment-lower : (f : RealI → RealI) (l : RealI → RealI) (a b : RealI)
  (D : DerivUnif f l a b) (k : ℕ) (x h : RealI)
  (ax : a ≤ℝ x) (xb : (x +ℝ h) ≤ℝ b) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ embedℚ (derivUnif-radius f l a b D k))
  (0≤l : 0ℝ ≤ℝ l x)
  → (0ℝ -ℝ (embedℚ (ε k) *ℝ h)) ≤ℝ ((f (x +ℝ h)) -ℝ (f x))
increment-lower f l a b D k x h ax xb 0<h h<d 0≤l =
  ≤ℝ-resp-≈
    (+ℝ-identityʳ (0ℝ -ℝ (embedℚ (ε k) *ℝ h)))
    (sub-add-cancelℝ ((f (x +ℝ h)) -ℝ (f x)) (l x *ℝ h))
    (add-mono-two
      (derivUnif-lower f l a b D k x h ax xb 0<h h<d)
      (*ℝ-nonNeg (l x) h 0≤l (<⇒≤ℝ 0<h)))

------------------------------------------------------------------------
-- The walk
--
-- 走步

-- The point reached after `j` steps of length `h` from `a`
-- Each step is written as an increment, which is exactly the shape the
-- derivative bound consumes
--
-- 自 `a` 起走 `j` 步、每步长 `h` 所到的点
-- 每一步都写成增量形式，这正是导数界所消费的形状
walk : (a h : RealI) → ℕ → RealI
walk a h zero = a
walk a h (suc j) = walk a h j +ℝ h

------------------------------------------------------------------------
-- The walk does not turn back
--
-- 走步不回退

-- A nonnegative step keeps the walk from decreasing in one step
--
-- 非负步长使走步单步不下降
walk-step-mono : (a h : RealI) → 0ℝ ≤ℝ h → (j : ℕ)
  → walk a h j ≤ℝ walk a h (suc j)
walk-step-mono a h 0≤h j =
  ≤ℝ-resp-≈
    (+ℝ-identityʳ (walk a h j))
    ≈ℝ-refl
    (≤ℝ-+-monoˡ {x = 0ℝ} {y = h} {z = walk a h j} 0≤h)

-- A nonnegative step keeps every later point above the starting point
--
-- 非负步长使所有后续点都在起点之上
walk-head-mono : (a h : RealI) → 0ℝ ≤ℝ h → (i : ℕ) → a ≤ℝ walk a h i
walk-head-mono a h 0≤h zero = ≤ℝ-refl
walk-head-mono a h 0≤h (suc i) =
  ≤ℝ-trans (walk-head-mono a h 0≤h i) (walk-step-mono a h 0≤h i)

------------------------------------------------------------------------
-- One step of the walk against the uniform bound
--
-- 走步单步对照一致界

-- On a covered step, a nonnegative slope bounds the drop of `f` between two
-- consecutive walk points below minus the level tolerance times the step
-- The consecutive points are literally an increment apart, so the pointwise
-- step lemma applies without any transport
--
-- 在被覆盖的一步上，非负斜率把 `f` 在相邻走步点之间的落差压在「负的层级容差
-- 乘步长」之下
-- 相邻两点恰好相差一个增量项，故逐点单步引理无需任何搬运即可套用
walk-step-lower : (f : RealI → RealI) (l : RealI → RealI) (a b : RealI)
  (D : DerivUnif f l a b) (k : ℕ) (h : RealI) (j : ℕ)
  (ab : a ≤ℝ b) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ embedℚ (derivUnif-radius f l a b D k))
  (inb : walk a h (suc j) ≤ℝ b)
  (0≤l : 0ℝ ≤ℝ l (walk a h j))
  → (0ℝ -ℝ (embedℚ (ε k) *ℝ h)) ≤ℝ (f (walk a h (suc j)) -ℝ f (walk a h j))
walk-step-lower f l a b D k h j ab 0<h h<d inb 0≤l =
  increment-lower f l a b D k (walk a h j) h
    (walk-head-mono a h (<⇒≤ℝ 0<h) j)
    inb 0<h h<d 0≤l

------------------------------------------------------------------------
-- Interval equality from definitional equality
--
-- 定义相等给出区间相等

-- A definitional equality of interval reals is an equality in the sense of
-- `_≈ℝ_`; this is what lets the ℚ level rewrite of the step budget reach the
-- real level without transporting the points themselves
--
-- 区间实数的定义相等就是 `_≈ℝ_` 意义下的相等；ℚ 层的步预算改写正是靠它
-- 原样落到实数层，无需对点本身作任何搬运
≡⇒≈ℝ : {x y : RealI} → x ≡ y → x ≈ℝ y
≡⇒≈ℝ refl = ≈ℝ-refl

------------------------------------------------------------------------
-- Splitting one budget step
--
-- 拆分一步预算

-- The accumulated tolerance of `suc N` steps is the accumulated tolerance of
-- `N` steps plus one step tolerance; the ℚ factorisation of the step count is
-- carried to the real level by the embedding homomorphism and right
-- distributivity
--
-- `suc N` 步的累积容差等于 `N` 步的累积容差加一步容差；步数的 ℚ 层因子化
-- 由嵌入同态与右分配律运到实数层
tol-step : (N k : ℕ) (h : RealI)
  → embedℚ (embed (suc N) * ε k) *ℝ h
  ≈ℝ (embedℚ (embed N * ε k) *ℝ h) +ℝ (embedℚ (ε k) *ℝ h)
tol-step N k h =
  beginℝ
    embedℚ (embed (suc N) * ε k) *ℝ h
      ≈ℝ⟨ *ℝ-cong (≡⇒≈ℝ (cong embedℚ (embed-suc-mul N (ε k)))) ≈ℝ-refl ⟩
    embedℚ (embed N * ε k +ℚ ε k) *ℝ h
      ≈ℝ⟨ *ℝ-cong (embedℚ-+ (embed N * ε k) (ε k)) ≈ℝ-refl ⟩
    (embedℚ (embed N * ε k) +ℝ embedℚ (ε k)) *ℝ h
      ≈ℝ⟨ *ℝ-distribʳ-+ h (embedℚ (embed N * ε k)) (embedℚ (ε k)) ⟩
    (embedℚ (embed N * ε k) *ℝ h) +ℝ (embedℚ (ε k) *ℝ h)
  ∎ℝ

------------------------------------------------------------------------
-- The budget of a difference splits
--
-- 差的预算可拆

-- The negation budget of a sum splits into the budgets of the summands, so
-- the drift bound of `suc N` steps can be assembled from the bound of `N`
-- steps and the bound of one step
--
-- 和的取负预算拆成各加数的预算，于是 `suc N` 步的漂移界可由 `N` 步的界与
-- 一步的界拼出
minus-split : (x y : RealI)
  → (0ℝ -ℝ (x +ℝ y)) ≈ℝ (0ℝ -ℝ x) +ℝ (0ℝ -ℝ y)
minus-split x y =
  beginℝ
    0ℝ -ℝ (x +ℝ y)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-+-distrib x y) ⟩
    0ℝ +ℝ (negℝ x +ℝ negℝ y)
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc 0ℝ (negℝ x) (negℝ y)) ⟩
    (0ℝ +ℝ negℝ x) +ℝ negℝ y
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (+ℝ-identityˡ (negℝ y))) ⟩
    (0ℝ +ℝ negℝ x) +ℝ (0ℝ +ℝ negℝ y)
  ∎ℝ

------------------------------------------------------------------------
-- The walk is monotone in the step index
--
-- 走步对步数指标单调

-- Monotonicity in the offset form: adding `m` steps never lowers the point.
-- The induction is on `m`, so no proof of `_≤_` is ever matched on, which
-- cubical compatibility would not support
--
-- 偏移形式的单调性：多走 `m` 步不会使点变低
-- 归纳在 `m` 上进行，全程不对 `_≤_` 的证明作模式匹配（立方相容性不支持）
walk-mono-add : (a h : RealI) → 0ℝ ≤ℝ h → (i : ℕ) (m : ℕ)
  → walk a h i ≤ℝ walk a h (i + m)
walk-mono-add a h 0≤h i zero =
  ≤ℝ-resp-≈ ≈ℝ-refl
    (≡⇒≈ℝ (sym (cong (λ n → walk a h n) (+-identityʳ i))))
    ≤ℝ-refl
walk-mono-add a h 0≤h i (suc m) =
  ≤ℝ-resp-≈ ≈ℝ-refl
    (≡⇒≈ℝ (sym (cong (λ n → walk a h n) (+-suc i m))))
    (≤ℝ-trans (walk-mono-add a h 0≤h i m) (walk-step-mono a h 0≤h (i + m)))

-- The offset form transported to an arbitrary upper index
--
-- 把偏移形式搬到任意上指标
walk-mono-at : (a h : RealI) (0≤h : 0ℝ ≤ℝ h) (i k : ℕ) (j : ℕ)
  → i + k ≡ j → walk a h i ≤ℝ walk a h j
walk-mono-at a h 0≤h i k j eq =
  ≤ℝ-resp-≈ ≈ℝ-refl (≡⇒≈ℝ (cong (λ n → walk a h n) eq))
    (walk-mono-add a h 0≤h i k)

-- The offset decomposition of an upper index
--
-- 上指标的偏移分解
walk-mono-of : (a h : RealI) (0≤h : 0ℝ ≤ℝ h) (i j : ℕ)
  → Σ ℕ (λ k → i + k ≡ j) → walk a h i ≤ℝ walk a h j
walk-mono-of a h 0≤h i j (k , eq) = walk-mono-at a h 0≤h i k j eq

-- More steps never give a smaller point
--
-- 多走几步的点不会更小
walk-mono : (a h : RealI) → 0ℝ ≤ℝ h → (i j : ℕ) → i ≤ j
  → walk a h i ≤ℝ walk a h j
walk-mono a h 0≤h i j i≤j =
  walk-mono-of a h 0≤h i j (m≤n⇒∃[o]m+o≡n i≤j)

------------------------------------------------------------------------
-- Any covered intermediate point stays inside the segment
--
-- 被覆盖的中间点仍在段内

-- If the last walk point is below the right end, every earlier one is too
--
-- 若走步的末点不超过右端，则所有在先的点也不超过
walk-cover : (a h : RealI) → 0ℝ ≤ℝ h → (b : RealI) (M : ℕ)
  → walk a h M ≤ℝ b → (j : ℕ) → j ≤ M → walk a h j ≤ℝ b
walk-cover a h 0≤h b M M≤b j j≤M =
  ≤ℝ-trans (walk-mono a h 0≤h j M j≤M) M≤b

------------------------------------------------------------------------
-- The negation of the tolerance deficit of one step is that tolerance
--
-- 一步容差亏空的取负就是该容差
negℝ-0sub : (c : RealI) → negℝ (0ℝ -ℝ c) ≈ℝ c
negℝ-0sub c =
  beginℝ
    negℝ (0ℝ -ℝ c)
      ≈ℝ⟨ negℝ-+-distrib 0ℝ (negℝ c) ⟩
    negℝ 0ℝ +ℝ negℝ (negℝ c)
      ≈ℝ⟨ +ℝ-cong negℝ-0ℝ (negℝ-negℝ c) ⟩
    0ℝ +ℝ c
      ≈ℝ⟨ +ℝ-identityˡ c ⟩
    c
  ∎ℝ

------------------------------------------------------------------------
-- One step in drop form
--
-- 单步的落差形

-- The per-step bound of `Walk` read as a bound on the drop of `f` over that
-- step: the lower bound on the increment becomes an upper bound on the drop
-- after negating both sides
--
-- `Walk` 的单步界改写成该步上 `f` 的落差上界：把增量的下界两侧取负，就得到
-- 落差的上界
drop-le : (f l : RealI → RealI) (a b : RealI) (D : DerivUnif f l a b)
  (k : ℕ) (h : RealI) (j : ℕ)
  (ab : a ≤ℝ b) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ embedℚ (derivUnif-radius f l a b D k))
  (inb : walk a h (suc j) ≤ℝ b)
  (0≤l : 0ℝ ≤ℝ l (walk a h j))
  → (f (walk a h j) -ℝ f (walk a h (suc j))) ≤ℝ (embedℚ (ε k) *ℝ h)
drop-le f l a b D k h j ab 0<h h<d inb 0≤l =
  ≤ℝ-resp-≈
    (neg-sub (f (walk a h (suc j))) (f (walk a h j)))
    (negℝ-0sub (embedℚ (ε k) *ℝ h))
    (≤ℝ-neg (walk-step-lower f l a b D k h j ab 0<h h<d inb 0≤l))

------------------------------------------------------------------------
-- The accumulated tolerance is the sum of the step tolerances
--
-- 累积容差即各步容差之和

-- One step of the ℚ factorisation of the step count
--
-- 步数因子化的一步
one-step-count : (k : ℕ) → embed 1 * ε k ≡ ε k
one-step-count k =
  trans (cong (λ p → p * ε k) embed1≡1) (*-identityˡ (ε k))

-- The drift after `suc N` steps is the sum of `suc N` copies of the step
-- tolerance; the successor index keeps the base case free of any product
-- with zero
--
-- `suc N` 步之后的漂移等于 `suc N` 份步容差之和；用后继下标使基情不需要
-- 任何「零乘」结论
sum-const-drift : (k : ℕ) (h : RealI) (N : ℕ)
  → sum (λ _ → embedℚ (ε k) *ℝ h) (suc N)
  ≈ℝ embedℚ (embed (suc N) * ε k) *ℝ h
sum-const-drift k h zero =
  beginℝ
    sum (λ _ → embedℚ (ε k) *ℝ h) 1
      ≈ℝ⟨ +ℝ-identityˡ (embedℚ (ε k) *ℝ h) ⟩
    embedℚ (ε k) *ℝ h
      ≈ℝ⟨ *ℝ-cong (≈ℝ-sym (≡⇒≈ℝ (cong embedℚ (one-step-count k)))) ≈ℝ-refl ⟩
    embedℚ (embed 1 * ε k) *ℝ h
  ∎ℝ
sum-const-drift k h (suc N) =
  beginℝ
    sum (λ _ → embedℚ (ε k) *ℝ h) (suc (suc N))
      ≈ℝ⟨ +ℝ-cong (sum-const-drift k h N) ≈ℝ-refl ⟩
    embedℚ (embed (suc N) * ε k) *ℝ h +ℝ (embedℚ (ε k) *ℝ h)
      ≈ℝ⟨ ≈ℝ-sym (tol-step (suc N) k h) ⟩
    embedℚ (embed (suc (suc N)) * ε k) *ℝ h
  ∎ℝ

------------------------------------------------------------------------
-- Drift bound over the whole walk
--
-- 整段走步的漂移界

-- Over `suc M` steps of a walk whose last point is still below `b`, the
-- total drop of `f` is at most the accumulated tolerance: the per-step
-- drops telescope against the outer difference, and the tolerance sum is
-- the drift. The coverage hypothesis is the single end point, not a family
-- over all step counts: the intermediate points are covered by `walk-cover`.
--
-- 在末点仍不超过 `b` 的 `suc M` 步走步上，`f` 的总落差不超过累积容差：逐步
-- 落差沿走步伸缩成两端之差，而容差之和就是漂移。覆盖前提只给末点这一处，
-- 不是对全体步数的族；中间各点由 `walk-cover` 覆盖。
walk-drop : (f l : RealI → RealI) (a b : RealI) (D : DerivUnif f l a b)
  (k : ℕ) (h : RealI) (M : ℕ)
  (ab : a ≤ℝ b) (0<h : 0ℝ <ℝ h)
  (h<d : h <ℝ embedℚ (derivUnif-radius f l a b D k))
  (cov : walk a h (suc M) ≤ℝ b)
  (0≤l : (j : ℕ) → 0ℝ ≤ℝ l (walk a h j))
  → f a -ℝ f (walk a h (suc M)) ≤ℝ embedℚ (embed (suc M) * ε k) *ℝ h
walk-drop f l a b D k h M ab 0<h h<d cov 0≤l =
  ≤ℝ-resp-≈
    (telescope-sum (λ j → f (walk a h j)) (suc M))
    (sum-const-drift k h M)
    (sum-mono-below
      (λ j → f (walk a h j) -ℝ f (walk a h (suc j)))
      (λ _ → embedℚ (ε k) *ℝ h)
      (suc M)
      (λ j j<sucM →
        drop-le f l a b D k h j ab 0<h h<d
          (walk-cover a h (<⇒≤ℝ 0<h) b (suc M) cov (suc j) j<sucM)
          (0≤l j)))

------------------------------------------------------------------------
-- Three factors collapse to one
--
-- 三个因子收成一份

-- Three factors collapse to one: the middle precision and the step
-- precision cancel against the successor embedding. The cancellation of
-- one precision is taken from the exponential factorial module, where the
-- same identity already serves the factorial estimate.
--
-- 三个因子收成一份：中间的精度与步长精度一起和后继嵌入相消。单份精度的相消
-- 直接取用指数阶乘模块中的版本，该恒等式在那里已经用于阶乘估计。
drift-eq : (k m : ℕ) → (embed (suc m) * ε k) * ε m ≡ ε k
drift-eq k m = begin
    (embed (suc m) * ε k) * ε m
      ≡⟨ *-assoc (embed (suc m)) (ε k) (ε m) ⟩
    embed (suc m) * (ε k * ε m)
      ≡⟨ cong (embed (suc m) *_) (*-comm (ε k) (ε m)) ⟩
    embed (suc m) * (ε m * ε k)
      ≡⟨ sym (*-assoc (embed (suc m)) (ε m) (ε k)) ⟩
    (embed (suc m) * ε m) * ε k
      ≡⟨ cong (_* ε k) (embed-ε m) ⟩
    1ℚ * ε k
      ≡⟨ *-identityˡ (ε k) ⟩
    ε k
  ∎

------------------------------------------------------------------------
-- Absorbing the mesh step
--
-- 吸收网格步长

-- The accumulated drift of a `suc m` step mesh with step `L * ε m` is the
-- single tolerance `ε k` times the fixed length `L`. The rational collapse
-- is carried to the interval level by multiplicativity of the embedding,
-- and the product is put back in the order that the drop bound produces.
--
-- `suc m` 步、步长 `L * ε m` 的网格上，累积漂移就是单份容差 `ε k` 乘固定长度
-- `L`。有理层的收缩由嵌入的乘法性搬到区间层，乘积再摆回落差界所产生次序。
drift-absorb : (L : RealI) (k m : ℕ)
  → embedℚ (embed (suc m) * ε k) *ℝ (L *ℝ embedℚ (ε m))
    ≈ℝ embedℚ (ε k) *ℝ L
drift-absorb L k m = beginℝ
    embedℚ (embed (suc m) * ε k) *ℝ (L *ℝ E)
  ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (embedℚ (embed (suc m) * ε k)) L E) ⟩
    (embedℚ (embed (suc m) * ε k) *ℝ L) *ℝ E
  ≈ℝ⟨ *ℝ-cong (*ℝ-comm (embedℚ (embed (suc m) * ε k)) L) ≈ℝ-refl ⟩
    (L *ℝ embedℚ (embed (suc m) * ε k)) *ℝ E
  ≈ℝ⟨ *ℝ-assoc L (embedℚ (embed (suc m) * ε k)) E ⟩
    L *ℝ (embedℚ (embed (suc m) * ε k) *ℝ E)
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
        (≈ℝ-sym (embedℚ-* (embed (suc m) * ε k) (ε m))) ⟩
    L *ℝ embedℚ ((embed (suc m) * ε k) * ε m)
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (embedℚ-cong (drift-eq k m)) ⟩
    L *ℝ embedℚ (ε k)
  ≈ℝ⟨ *ℝ-comm L (embedℚ (ε k)) ⟩
    embedℚ (ε k) *ℝ L
  ∎ℝ

  where
  E : RealI
  E = embedℚ (ε m)

------------------------------------------------------------------------
-- The covered drop against one tolerance
--
-- 覆盖段落差对一份容差

-- On a mesh of `suc m` steps of length `L * ε m`, the total drop of `f`
-- from `a` is at most one tolerance `ε k` times `L`. The drop bound of the
-- walk is combined with the absorbing identity, so the mesh step and the
-- mesh count disappear from the estimate.
--
-- 在 `suc m` 步、步长 `L * ε m` 的网格上，`f` 自 `a` 起的总落差不超出一份
-- 容差 `ε k` 乘 `L`。走步的落差界与吸收恒等式合并，步长与步数从估计中消失。
const-cover : (f l : RealI → RealI) (a b L : RealI) (D : DerivUnif f l a b)
  (k m : ℕ) (ab : a ≤ℝ b)
  (0<h : 0ℝ <ℝ (L *ℝ embedℚ (ε m)))
  (h<d : (L *ℝ embedℚ (ε m)) <ℝ embedℚ (derivUnif-radius f l a b D k))
  (cov : walk a (L *ℝ embedℚ (ε m)) (suc m) ≤ℝ b)
  (0≤l : (j : ℕ) → 0ℝ ≤ℝ l (walk a (L *ℝ embedℚ (ε m)) j))
  → f a -ℝ f (walk a (L *ℝ embedℚ (ε m)) (suc m)) ≤ℝ embedℚ (ε k) *ℝ L
const-cover f l a b L D k m ab 0<h h<d cov 0≤l =
  ≤ℝ-resp-≈ ≈ℝ-refl (drift-absorb L k m)
    (walk-drop f l a b D k (L *ℝ embedℚ (ε m)) m ab 0<h h<d cov 0≤l)

------------------------------------------------------------------------
-- A positive lower rational bound
--
-- 正实数的有理下界

-- A positive real admits a positive rational strictly below it. Density
-- supplies a rational between zero and the real, and reflection of the
-- rational embedding converts the strict bound at the interval level into
-- positivity of the rational itself.
--
-- 正实数有一个严格小于它的正有理数。稠密性给出介于零与该实数之间的有理数，
-- 有理嵌入的反射把区间层的严格界转成该有理数自身的正性。
pos-lower-rat : (δ : RealI) → 0ℝ <ℝ δ
              → Σ ℚ (λ t → (0ℚ < t) × (embedℚ t <ℝ δ))
pos-lower-rat δ 0<δ =
  let
    w : Σ ℚ (λ q → (0ℝ <ℝ embedℚ q) × (embedℚ q <ℝ δ))
    w = dense {0ℝ} {δ} 0<δ

    t : ℚ
    t = proj₁ w

    0<emb : 0ℝ <ℝ embedℚ t
    0<emb = proj₁ (proj₂ w)

    emb<δ : embedℚ t <ℝ δ
    emb<δ = proj₂ (proj₂ w)
  in
    t , (embedℚ-reflect 0ℚ t 0<emb , emb<δ)

------------------------------------------------------------------------
-- A nonnegative upper rational bound
--
-- 非负实数的有理上界

-- A nonnegative real sits strictly below the embedding of some rational
-- successor, which is itself nonnegative.
--
-- 非负实数严格落在某个有理性后继的嵌入之下，而该有理数自身非负。
nonneg-upper-rat : (L : RealI) → 0ℝ ≤ℝ L
                 → Σ ℚ (λ A → (0ℚ ≤ℚ A) × (L <ℝ embedℚ A))
nonneg-upper-rat L _ =
  let
    w : Σ ℕ (λ n → L <ℝ embedℚ (embed n))
    w = archimedean L

    n : ℕ
    n = proj₁ w

    L<An : L <ℝ embedℚ (embed n)
    L<An = proj₂ w

    0≤A : 0ℚ ≤ℚ embed n
    0≤A = embed-mono-≤ {zero} {n} z≤n
  in
    embed n , (0≤A , L<An)

------------------------------------------------------------------------
-- The shrinking engine
--
-- 收缩引擎

-- For a fixed length L and a positive target δ there is a precision k
-- whose tolerance times the length is strictly below δ. The rational
-- engine supplies ε k * A < t below the rational bounds, and the product
-- comparison moves to the interval level by monotonicity of the interval
-- product together with the multiplicativity of the rational embedding.
--
-- 对固定长度 L 与正目标 δ，存在精度 k，使该层容差与长度之积严格小于 δ。
-- 有理引擎在有界之下给出 ε k * A < t，再经区间乘积的单调性与有理嵌入的乘法
-- 性把乘积比较搬到区间层。
eps-shrink : (L δ : RealI) → 0ℝ ≤ℝ L → 0ℝ <ℝ δ
           → Σ ℕ (λ k → embedℚ (ε k) *ℝ L <ℝ δ)
eps-shrink L δ 0≤L 0<δ =
  let
    up : Σ ℚ (λ A → (0ℚ ≤ℚ A) × (L <ℝ embedℚ A))
    up = nonneg-upper-rat L 0≤L

    A : ℚ
    A = proj₁ up

    0≤A : 0ℚ ≤ℚ A
    0≤A = proj₁ (proj₂ up)

    L<A : L <ℝ embedℚ A
    L<A = proj₂ (proj₂ up)

    dn : Σ ℚ (λ t → (0ℚ < t) × (embedℚ t <ℝ δ))
    dn = pos-lower-rat δ 0<δ

    t : ℚ
    t = proj₁ dn

    0<t : 0ℚ < t
    0<t = proj₁ (proj₂ dn)

    t<δ : embedℚ t <ℝ δ
    t<δ = proj₂ (proj₂ dn)

    sh : Σ ℕ (λ k → ε k * A < t)
    sh = rat-shrink A 0≤A t 0<t

    k : ℕ
    k = proj₁ sh

    εA<t : ε k * A < t
    εA<t = proj₂ sh

    Aε<t : A * ε k < t
    Aε<t = ≤-<-trans (≤-reflexive (*-comm A (ε k))) εA<t

    0<embε : 0ℝ <ℝ embedℚ (ε k)
    0<embε = emb< (0<ε k)

    step₁ : L *ℝ embedℚ (ε k) <ℝ embedℚ A *ℝ embedℚ (ε k)
    step₁ = <-*mono L (embedℚ A) (embedℚ (ε k)) L<A 0<embε

    step₁' : L *ℝ embedℚ (ε k) <ℝ embedℚ (A * ε k)
    step₁' = ≈-<-respʳ (≈ℝ-sym (embedℚ-* A (ε k))) step₁

    comm : embedℚ (ε k) *ℝ L ≈ℝ L *ℝ embedℚ (ε k)
    comm = ≈ℝ-sym (*ℝ-comm L (embedℚ (ε k)))
  in
    k , (beginℝ< (embedℚ (ε k) *ℝ L)
          ≈ℝ⟨ comm ⟩<
            (_<ℝ⟨_⟩<_ (L *ℝ embedℚ (ε k)) step₁'
              (_<ℝ⟨_⟩<_ (embedℚ (A * ε k)) (emb< Aε<t) t<δ)))

------------------------------------------------------------------------
-- The embedded successor as a shift by one
--
-- 嵌入后继即整体右移一

-- At the interval level a shift of the embedded successor is an addition
-- of the real unit. The rational split `embed-suc-eq` is taken from the
-- kit rather than restated.
--
-- 区间层上嵌入后继的右移就是加实数单位。有理层的拆分 `embed-suc-eq` 直接取用
-- 工具包中的版本，不再重述。
embed-suc-step : (n : ℕ)
  → embedℚ (embed (suc (suc n))) ≈ℝ embedℚ (embed (suc n)) +ℝ 1ℝ
embed-suc-step n = beginℝ
    embedℚ (embed (suc (suc n)))
  ≈ℝ⟨ embedℚ-cong (embed-suc-eq n) ⟩
    embedℚ (embed (suc n) +ℚ 1ℚ)
  ≈ℝ⟨ embedℚ-+ (embed (suc n)) 1ℚ ⟩
    embedℚ (embed (suc n)) +ℝ embedℚ 1ℚ
  ∎ℝ

------------------------------------------------------------------------
-- The walk sums to a length
--
-- 走步累积成一个长度

-- Walking `suc N` steps of length `h` from `a` lands on `a` plus the
-- `suc N`-fold multiple of `h`, written through the rational embedding.
-- The successor index avoids the zero case: the base step only needs the
-- unit embedding, which is the real unit by definition.
--
-- 自 `a` 走 `suc N` 步、每步长 `h`，落在 `a` 加上 `h` 的 `suc N` 倍处，
-- 倍数经有理嵌入写出。后继下标避开零的情形：基步只需要单位嵌入，而它按定义
-- 就是实数单位。
walk-sum : (a h : RealI) (N : ℕ)
         → walk a h (suc N) ≈ℝ a +ℝ embedℚ (embed (suc N)) *ℝ h
walk-sum a h zero = +ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-identityˡ h))
walk-sum a h (suc N) = beginℝ
    walk a h (suc (suc N))
  ≈ℝ⟨ +ℝ-cong (walk-sum a h N) ≈ℝ-refl ⟩
    (a +ℝ P *ℝ h) +ℝ h
  ≈ℝ⟨ +ℝ-assoc a (P *ℝ h) h ⟩
    a +ℝ (P *ℝ h +ℝ h)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym step-mul) ⟩
    a +ℝ Q *ℝ h
  ∎ℝ

  where
  P : RealI
  P = embedℚ (embed (suc N))

  Q : RealI
  Q = embedℚ (embed (suc (suc N)))

  step-mul : Q *ℝ h ≈ℝ P *ℝ h +ℝ h
  step-mul = beginℝ
      Q *ℝ h
    ≈ℝ⟨ *ℝ-cong (embed-suc-step N) ≈ℝ-refl ⟩
      (P +ℝ 1ℝ) *ℝ h
    ≈ℝ⟨ *ℝ-distribʳ-+ h P 1ℝ ⟩
      P *ℝ h +ℝ 1ℝ *ℝ h
    ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (*ℝ-identityˡ h) ⟩
      P *ℝ h +ℝ h
    ∎ℝ

------------------------------------------------------------------------
-- The mesh step absorbs the length
--
-- 网格步长吸收整个长度

-- A step of length `L * ε m` repeated `suc m` times carries exactly the
-- length `L`: the successor embedding cancels against the precision,
-- whose product with its own denominator is one.
--
-- 步长为 `L * ε m` 重复 `suc m` 次，恰好携带长度 `L`：后继嵌入与精度相消，
-- 而精度与自身分母之积为一。
mesh-absorb : (L : RealI) (m : ℕ)
  → embedℚ (embed (suc m)) *ℝ (L *ℝ embedℚ (ε m)) ≈ℝ L
mesh-absorb L m = beginℝ
    P *ℝ (L *ℝ E)
  ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc P L E) ⟩
    (P *ℝ L) *ℝ E
  ≈ℝ⟨ *ℝ-cong (*ℝ-comm P L) ≈ℝ-refl ⟩
    (L *ℝ P) *ℝ E
  ≈ℝ⟨ *ℝ-assoc L P E ⟩
    L *ℝ (P *ℝ E)
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (embedℚ-* (embed (suc m)) (ε m))) ⟩
    L *ℝ embedℚ (embed (suc m) * ε m)
  ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (embedℚ-cong (embed-ε m)) ⟩
    L *ℝ 1ℝ
  ≈ℝ⟨ *ℝ-identityʳ L ⟩
    L
  ∎ℝ

  where
  P : RealI
  P = embedℚ (embed (suc m))

  E : RealI
  E = embedℚ (ε m)

------------------------------------------------------------------------
-- The mesh walk covers the segment exactly
--
-- 网格走步恰好覆盖整段

-- With step `L * ε m`, `suc m` steps from `a` end at `a + L` exactly.
-- This is the joint between the walk drift bound and the shrinking
-- engine: the total drift is then `ε k * L` at a fixed `L`.
--
-- 取步长 `L * ε m`，自 `a` 走 `suc m` 步恰好止于 `a + L`。这一步把走步的漂移
-- 界与收缩引擎接上：此时整段漂移在固定 `L` 上是 `ε k * L`。
mesh-cover : (a L : RealI) (m : ℕ)
  → walk a (L *ℝ embedℚ (ε m)) (suc m) ≈ℝ a +ℝ L
mesh-cover a L m =
  ≈ℝ-trans (walk-sum a (L *ℝ embedℚ (ε m)) m)
           (+ℝ-cong ≈ℝ-refl (mesh-absorb L m))

------------------------------------------------------------------------
-- A segment that ends below `b` is covered by the mesh walk
--
-- 终点不超过 `b` 的线段被网格走步覆盖

-- The non-strict comparison is transported along `mesh-cover`, so the end
-- point of the walk inherits the side condition of the segment. This is
-- the hypothesis shape that `walk-drop` asks for.
--
-- 非严格比较沿 `mesh-cover` 搬过去，走步末点因此继承线段的位置条件。这正是
-- `walk-drop` 所要求的假设形状。
mesh-cov : (a L b : RealI) (m : ℕ)
  → a +ℝ L ≤ℝ b
  → walk a (L *ℝ embedℚ (ε m)) (suc m) ≤ℝ b
mesh-cov a L b m aL≤b =
  ≤ℝ-resp-≈ (≈ℝ-sym (mesh-cover a L m)) ≈ℝ-refl aL≤b

------------------------------------------------------------------------
-- Strictly below every positive tolerance
--
-- 严格低于每个正容差

-- A real that stays strictly below every positive tolerance is
-- nonpositive: the hypothesis applied at the real itself yields a strict
-- self-comparison, which the irreflflexivity of the strict order forbids.
--
-- 一个严格低于每个正容差的实数必非正：把假设用在该实数自身即得自严格比较，
-- 而严格序的非自反性禁止它。
below-all : (x : RealI) → ((δ : RealI) → 0ℝ <ℝ δ → x <ℝ δ) → x ≤ℝ 0ℝ
below-all x hyp 0<x = <-irrefl x (hyp x 0<x)

------------------------------------------------------------------------
-- The covered drop is nonpositive
--
-- 覆盖段落差非正

-- On a mesh of `suc m` steps of length `L * ε m`, the total drop of `f`
-- from `a` is nonpositive: any positive gap would be beaten by the
-- tolerance `ε k * L` of a deep enough level, contradicting the drop
-- bound of the drift module.
--
-- 在 `suc m` 步、步长 `L * ε m` 的网格上，`f` 自 `a` 起的总落差非正：任何正的
-- 间隙都会被足够深层级的容差 `ε k * L` 压过，与漂移模块的落差界矛盾。
const-drop-all : (f l : RealI → RealI) (a b L : RealI) (D : DerivUnif f l a b)
  (m : ℕ) (ab : a ≤ℝ b)
  (0<h : 0ℝ <ℝ (L *ℝ embedℚ (ε m)))
  (0≤L : 0ℝ ≤ℝ L)
  (h<d : (k : ℕ) → (L *ℝ embedℚ (ε m)) <ℝ embedℚ (derivUnif-radius f l a b D k))
  (cov : walk a (L *ℝ embedℚ (ε m)) (suc m) ≤ℝ b)
  (0≤l : (j : ℕ) → 0ℝ ≤ℝ l (walk a (L *ℝ embedℚ (ε m)) j))
  → (f a -ℝ f (walk a (L *ℝ embedℚ (ε m)) (suc m))) ≤ℝ 0ℝ
const-drop-all f l a b L D m ab 0<h 0≤L h<d cov 0≤l 0<x =
  const-cover f l a b L D k m ab 0<h (h<d k) cov 0≤l εL<x

  where
  sh : Σ ℕ (λ k → embedℚ (ε k) *ℝ L <ℝ (f a -ℝ f (walk a (L *ℝ embedℚ (ε m)) (suc m))))
  sh = eps-shrink L (f a -ℝ f (walk a (L *ℝ embedℚ (ε m)) (suc m))) 0≤L 0<x

  k : ℕ
  k = proj₁ sh

  εL<x : embedℚ (ε k) *ℝ L <ℝ (f a -ℝ f (walk a (L *ℝ embedℚ (ε m)) (suc m)))
  εL<x = proj₂ sh

------------------------------------------------------------------------
-- A nonpositive drift on a mesh chosen per tolerance
--
-- 每份容差各选一张网格上的非正漂移

-- The quantifier order matters: for a given tolerance `δ` the level `k` is
-- chosen first and the mesh index `m` second, so the conclusion can only be
-- the existence of a mesh, not a bound at a fixed mesh. The drift bound of
-- `const-cover` is compared strictly with `δ` through the level choice, so
-- that the result can feed the strict hypothesis of `below-all`.
--
-- 量词序是关键：给定容差 `δ` 先选层级 `k` 再选网格指标 `m`，故结论只能是
-- 「存在一张网格」，而不是固定网格上的界。`const-cover` 的漂移界经层级选择
-- 与 `δ` 作严格比较，以便直接投喂 `below-all` 的严格前提。
mesh-nonpos : (f l : RealI → RealI) (a b L : RealI) (D : DerivUnif f l a b)
  (0<L : 0ℝ <ℝ L) (cov₀ : a +ℝ L ≤ℝ b)
  (0≤l : (m j : ℕ) → 0ℝ ≤ℝ l (walk a (L *ℝ embedℚ (ε m)) j))
  (δ : RealI) (0<δ : 0ℝ <ℝ δ)
  → Σ ℕ (λ m → f a -ℝ f (walk a (L *ℝ embedℚ (ε m)) (suc m)) <ℝ δ)
mesh-nonpos f l a b L D 0<L cov₀ 0≤l δ 0<δ = m , le-δ

  where
  0≤L : 0ℝ ≤ℝ L
  0≤L = <⇒≤ℝ 0<L

  -- The level is chosen so that one tolerance times the length is below the
  -- target.
  --
  -- 层级按「一份容差乘长度低于目标」来选。
  sk : Σ ℕ (λ k → embedℚ (ε k) *ℝ L <ℝ δ)
  sk = eps-shrink L δ 0≤L 0<δ

  k : ℕ
  k = proj₁ sk

  εL<δ : embedℚ (ε k) *ℝ L <ℝ δ
  εL<δ = proj₂ sk

  d : ℚ
  d = derivUnif-radius f l a b D k

  0<d : 0ℝ <ℝ embedℚ d
  0<d = emb< (derivUnif-pos f l a b D k)

  -- The mesh index is then chosen so that the mesh step falls inside the
  -- radius of that level.
  --
  -- 网格指标接着按「网格步长落在该层半径内」来选。
  sm : Σ ℕ (λ m → embedℚ (ε m) *ℝ L <ℝ embedℚ d)
  sm = eps-shrink L (embedℚ d) 0≤L 0<d

  m : ℕ
  m = proj₁ sm

  εL<d : embedℚ (ε m) *ℝ L <ℝ embedℚ d
  εL<d = proj₂ sm

  h : RealI
  h = L *ℝ embedℚ (ε m)

  0<e : 0ℝ <ℝ embedℚ (ε m)
  0<e = emb< (0<ε m)

  0<h : 0ℝ <ℝ h
  0<h = ≈-<-resp (*ℝ-zeroˡ (embedℚ (ε m)))
                 (<-*mono 0ℝ L (embedℚ (ε m)) 0<L 0<e)

  h<d : h <ℝ embedℚ d
  h<d = ≈-<-resp (*ℝ-comm (embedℚ (ε m)) L) εL<d

  cov : walk a h (suc m) ≤ℝ b
  cov = mesh-cov a L b m cov₀

  a≤a+L : a ≤ℝ a +ℝ L
  a≤a+L = ≤ℝ-resp-≈ (+ℝ-identityʳ a) ≈ℝ-refl
            (≤ℝ-+-monoˡ {x = 0ℝ} {y = L} {z = a} 0≤L)

  a≤b : a ≤ℝ b
  a≤b = ≤ℝ-trans a≤a+L cov₀

  drift : f a -ℝ f (walk a h (suc m)) ≤ℝ embedℚ (ε k) *ℝ L
  drift = const-cover f l a b L D k m a≤b 0<h h<d cov (0≤l m)

  le-δ : f a -ℝ f (walk a h (suc m)) <ℝ δ
  le-δ = ≤ℝ-<trans drift εL<δ

------------------------------------------------------------------------
-- The drop over the whole segment is below every positive tolerance
--
-- 整段落差低于每一份正容差

-- For a fixed tolerance the mesh of `mesh-nonpos` ends at the segment end
-- only up to `≈ℝ`; congruence of `f` moves the strict bound from the walk
-- end to the literal end point `a + L`, which no longer depends on the
-- tolerance.
--
-- 对固定容差，`mesh-nonpos` 给出的网格末点只到线段末端的 `≈ℝ` 处；用 `f` 的
-- 同余性把严格界从走步末点搬到字面端点 `a + L`，此后这个点与容差无关。
tol-drop : (f l : RealI → RealI) (a L : RealI)
  (D : DerivUnif f l a (a +ℝ L)) (0<L : 0ℝ <ℝ L)
  (f-cong : (x y : RealI) → x ≈ℝ y → f x ≈ℝ f y)
  (0≤l : (m j : ℕ) → 0ℝ ≤ℝ l (walk a (L *ℝ embedℚ (ε m)) j))
  (δ : RealI) (0<δ : 0ℝ <ℝ δ)
  → f a -ℝ f (a +ℝ L) <ℝ δ
tol-drop f l a L D 0<L f-cong 0≤l δ 0<δ = res<δ

  where
  sel : Σ ℕ (λ m → f a -ℝ f (walk a (L *ℝ embedℚ (ε m)) (suc m)) <ℝ δ)
  sel = mesh-nonpos f l a (a +ℝ L) L D 0<L ≤ℝ-refl 0≤l δ 0<δ

  m : ℕ
  m = proj₁ sel

  walk<δ : f a -ℝ f (walk a (L *ℝ embedℚ (ε m)) (suc m)) <ℝ δ
  walk<δ = proj₂ sel

  end≈ : f (walk a (L *ℝ embedℚ (ε m)) (suc m)) ≈ℝ f (a +ℝ L)
  end≈ = f-cong (walk a (L *ℝ embedℚ (ε m)) (suc m)) (a +ℝ L)
                 (mesh-cover a L m)

  moved : (f a -ℝ f (walk a (L *ℝ embedℚ (ε m)) (suc m)))
        ≈ℝ (f a -ℝ f (a +ℝ L))
  moved = sub-cong (f a) (f a) (f (walk a (L *ℝ embedℚ (ε m)) (suc m)))
                   (f (a +ℝ L)) ≈ℝ-refl end≈

  res<δ : f a -ℝ f (a +ℝ L) <ℝ δ
  res<δ = ≈-<-resp moved walk<δ

------------------------------------------------------------------------
-- A nonnegative slope makes the drop nonpositive
--
-- 非负斜率使落差非正

-- Any positive candidate for the drop is beaten by the mesh bound of
-- `tol-drop` at that very tolerance, so `below-all` closes the segment.
--
-- 任何正的落差额都会被该容差处的网格界 `tol-drop` 压过，于是 `below-all`
-- 把整段收成非正。
mono-drop : (f l : RealI → RealI) (a L : RealI)
  (D : DerivUnif f l a (a +ℝ L)) (0<L : 0ℝ <ℝ L)
  (f-cong : (x y : RealI) → x ≈ℝ y → f x ≈ℝ f y)
  (0≤l : (m j : ℕ) → 0ℝ ≤ℝ l (walk a (L *ℝ embedℚ (ε m)) j))
  → f a -ℝ f (a +ℝ L) ≤ℝ 0ℝ
mono-drop f l a L D 0<L f-cong 0≤l =
  below-all (f a -ℝ f (a +ℝ L)) (tol-drop f l a L D 0<L f-cong 0≤l)

------------------------------------------------------------------------
-- The residual of the negated data
--
-- 取负后的残差

-- Negating both `f` and the slope negates the residual. The two differences
-- collapse with `-ℝ-zeroˡ` and `negℝ-sub-negℝ`, the product term with
-- `*ℝ-cong` and `negℝ-*ℝ`, and the outer subtraction is brought into the
-- same shape as the negated residual.
--
-- `f` 与斜率同时取负，残差随之取负。两个差用 `-ℝ-zeroˡ` 与
-- `negℝ-sub-negℝ` 收拢，乘积项用 `*ℝ-cong` 与 `negℝ-*ℝ`，外层减法则化到
-- 与「残差取负」相同的形式。
neg-error : (f : RealI → RealI) (x lx h : RealI)
  → deriv-error (λ y → 0ℝ -ℝ f y) x (0ℝ -ℝ lx) h
  ≈ℝ negℝ (deriv-error f x lx h)
neg-error f x lx h =
  beginℝ
    deriv-error (λ y → 0ℝ -ℝ f y) x (0ℝ -ℝ lx) h
      ≈ℝ⟨ sub-cong ((0ℝ -ℝ A) -ℝ (0ℝ -ℝ B)) (B -ℝ A) prod prod
                   diff≈ ≈ℝ-refl ⟩
    (B -ℝ A) -ℝ prod
      ≈ℝ⟨ sub-cong (B -ℝ A) (B -ℝ A) prod (negℝ C) ≈ℝ-refl prod≈ ⟩
    (B -ℝ A) -ℝ negℝ C
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-negℝ C) ⟩
    (B -ℝ A) +ℝ C
      ≈ℝ⟨ ≈ℝ-sym rhs≈ ⟩
    negℝ (deriv-error f x lx h)
  ∎ℝ

  where
  A : RealI
  A = f (x +ℝ h)

  B : RealI
  B = f x

  C : RealI
  C = lx *ℝ h

  prod : RealI
  prod = (0ℝ -ℝ lx) *ℝ h

  diff≈ : ((0ℝ -ℝ A) -ℝ (0ℝ -ℝ B)) ≈ℝ (B -ℝ A)
  diff≈ = ≈ℝ-trans
            (sub-cong (0ℝ -ℝ A) (negℝ A) (0ℝ -ℝ B) (negℝ B)
                      (-ℝ-zeroˡ A) (-ℝ-zeroˡ B))
            (negℝ-sub-negℝ A B)

  prod≈ : prod ≈ℝ negℝ C
  prod≈ = ≈ℝ-trans (*ℝ-cong (-ℝ-zeroˡ lx) ≈ℝ-refl)
                    (≈ℝ-sym (negℝ-*ℝ lx h))

  rhs≈ : negℝ ((A -ℝ B) -ℝ C) ≈ℝ (B -ℝ A) +ℝ C
  rhs≈ =
    beginℝ
      negℝ ((A -ℝ B) -ℝ C)
        ≈ℝ⟨ negℝ-+-distrib (A -ℝ B) (negℝ C) ⟩
      negℝ (A -ℝ B) +ℝ negℝ (negℝ C)
        ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-negℝ C) ⟩
      negℝ (A -ℝ B) +ℝ C
        ≈ℝ⟨ +ℝ-cong (neg-sub A B) ≈ℝ-refl ⟩
      (B -ℝ A) +ℝ C
    ∎ℝ

------------------------------------------------------------------------
-- The two sides of the residual bound for the negated data
--
-- 取负后残差界的两侧

-- The upper side of the negated residual is the negated lower side of the
-- original one, and `negℝ (0ℝ -ℝ E)` folds back to `E`.
--
-- 取负后残差的上侧就是原残差下侧的取负，再用 `negℝ (0ℝ -ℝ E)` 折回 `E`。
neg-upper : (f : RealI → RealI) (x lx h E : RealI)
  → (deriv-error f x lx h ≤ℝ E) × ((0ℝ -ℝ E) ≤ℝ deriv-error f x lx h)
  → deriv-error (λ y → 0ℝ -ℝ f y) x (0ℝ -ℝ lx) h ≤ℝ E
neg-upper f x lx h E (up , lo) =
  ≤ℝ-resp-≈ (≈ℝ-sym (neg-error f x lx h)) ≈ℝ-refl
    (≤ℝ-trans (≤ℝ-neg lo) (≈⇒≤ℝ (negℝ-0sub E)))

-- The lower side of the negated residual is the negated upper side, and
-- the negated tolerance is the difference from zero.
--
-- 取负后残差的下侧就是原残差上侧的取负，容差的取负即零减容差。
neg-lower : (f : RealI → RealI) (x lx h E : RealI)
  → (deriv-error f x lx h ≤ℝ E) × ((0ℝ -ℝ E) ≤ℝ deriv-error f x lx h)
  → (0ℝ -ℝ E) ≤ℝ deriv-error (λ y → 0ℝ -ℝ f y) x (0ℝ -ℝ lx) h
neg-lower f x lx h E (up , lo) =
  ≤ℝ-resp-≈ (≈ℝ-sym (-ℝ-zeroˡ E)) (≈ℝ-sym (neg-error f x lx h))
    (≤ℝ-neg up)

------------------------------------------------------------------------
-- Uniform derivatives are closed under negation
--
-- 一致导数对取负封闭

-- The level radius is inherited from the original predicate; only the two
-- sides of the residual bound are exchanged.
--
-- 层级半径直接继承原谓词，只把残差界的两侧对换。
derivUnif-neg : (f l : RealI → RealI) (a b : RealI) → DerivUnif f l a b
  → DerivUnif (λ x → 0ℝ -ℝ f x) (λ x → 0ℝ -ℝ l x) a b
derivUnif-neg f l a b D k =
  proj₁ (D k) , proj₁ (proj₂ (D k)) , cover

  where
  cover : (x h : RealI) → a ≤ℝ x → (x +ℝ h) ≤ℝ b → 0ℝ <ℝ h
        → h <ℝ embedℚ (proj₁ (D k))
        → (deriv-error (λ y → 0ℝ -ℝ f y) x (0ℝ -ℝ l x) h
           ≤ℝ embedℚ (ε k) *ℝ h)
        × ((0ℝ -ℝ (embedℚ (ε k) *ℝ h))
           ≤ℝ deriv-error (λ y → 0ℝ -ℝ f y) x (0ℝ -ℝ l x) h)
  cover x h ax xb 0<h h<d =
    neg-upper f x (l x) h (embedℚ (ε k) *ℝ h)
      (proj₂ (proj₂ (D k)) x h ax xb 0<h h<d)
    , neg-lower f x (l x) h (embedℚ (ε k) *ℝ h)
      (proj₂ (proj₂ (D k)) x h ax xb 0<h h<d)

------------------------------------------------------------------------
-- The two one-sided drops close the segment
--
-- 两个单侧落差夹住整段

-- The forward direction gives a nonpositive drop, the negated data give the
-- same for the reversed difference, and antisymmetry turns the pair into a
-- vanishing difference.
--
-- 正向给出落差非正，取负后的数据给出反向差同样非正，反称律把这一对化成
-- 差为零。
const-zero : (f l : RealI → RealI) (a L : RealI)
  (D : DerivUnif f l a (a +ℝ L)) (0<L : 0ℝ <ℝ L)
  (f-cong : (x y : RealI) → x ≈ℝ y → f x ≈ℝ f y)
  (l≈0 : (x : RealI) → l x ≈ℝ 0ℝ)
  → f a ≈ℝ f (a +ℝ L)
const-zero f l a L D 0<L f-cong l≈0 = sub-zero-eq (f a) (f (a +ℝ L)) g≈0

  where
  0≤l : (m j : ℕ) → 0ℝ ≤ℝ l (walk a (L *ℝ embedℚ (ε m)) j)
  0≤l m j = ≈⇒≤ℝ (≈ℝ-sym (l≈0 (walk a (L *ℝ embedℚ (ε m)) j)))

  g : RealI
  g = f a -ℝ f (a +ℝ L)

  g≤0 : g ≤ℝ 0ℝ
  g≤0 = mono-drop f l a L D 0<L f-cong 0≤l

  f-cong' : (x y : RealI) → x ≈ℝ y → (0ℝ -ℝ f x) ≈ℝ (0ℝ -ℝ f y)
  f-cong' x y x≈y = sub-cong 0ℝ 0ℝ (f x) (f y) ≈ℝ-refl (f-cong x y x≈y)

  neg-zero : (z : RealI) → (0ℝ -ℝ l z) ≈ℝ 0ℝ
  neg-zero z = beginℝ
      0ℝ -ℝ l z   ≈ℝ⟨ -ℝ-zeroˡ (l z) ⟩
      negℝ (l z)  ≈ℝ⟨ ≈-neg (l≈0 z) ⟩
      negℝ 0ℝ     ≈ℝ⟨ negℝ-0ℝ ⟩
      0ℝ          ∎ℝ

  zero≤neg-l : (m j : ℕ) → 0ℝ ≤ℝ (0ℝ -ℝ l (walk a (L *ℝ embedℚ (ε m)) j))
  zero≤neg-l m j =
    ≈⇒≤ℝ (≈ℝ-sym (neg-zero (walk a (L *ℝ embedℚ (ε m)) j)))

  mirror : (0ℝ -ℝ f a) -ℝ (0ℝ -ℝ f (a +ℝ L)) ≤ℝ 0ℝ
  mirror = mono-drop (λ x → 0ℝ -ℝ f x) (λ x → 0ℝ -ℝ l x) a L
             (derivUnif-neg f l a (a +ℝ L) D) 0<L f-cong' zero≤neg-l

  h≈ : ((0ℝ -ℝ f a) -ℝ (0ℝ -ℝ f (a +ℝ L))) ≈ℝ (f (a +ℝ L) -ℝ f a)
  h≈ = ≈ℝ-trans
         (sub-cong (0ℝ -ℝ f a) (negℝ (f a))
                   (0ℝ -ℝ f (a +ℝ L)) (negℝ (f (a +ℝ L)))
                   (-ℝ-zeroˡ (f a)) (-ℝ-zeroˡ (f (a +ℝ L))))
         (negℝ-sub-negℝ (f a) (f (a +ℝ L)))

  h≤0 : f (a +ℝ L) -ℝ f a ≤ℝ 0ℝ
  h≤0 = ≤ℝ-resp-≈ h≈ ≈ℝ-refl mirror

  neg-g≤0 : negℝ g ≤ℝ 0ℝ
  neg-g≤0 = ≤ℝ-resp-≈ (-ℝ-anti (f (a +ℝ L)) (f a)) ≈ℝ-refl h≤0

  0≤g : 0ℝ ≤ℝ g
  0≤g = ≤ℝ-resp-≈ negℝ-0ℝ (negℝ-negℝ g) (≤ℝ-neg neg-g≤0)

  g≈0 : g ≈ℝ 0ℝ
  g≈0 = ≤ℝ-antisym g≤0 0≤g
