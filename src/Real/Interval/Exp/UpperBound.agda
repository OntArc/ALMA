------------------------------------------------------------------------
-- Upper bounds for expq, including the quadratic bound near the origin
--
-- expq 的上界，含原点附近的二次界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Exp.UpperBound where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NatP
open import Data.Product using (_,_)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _≤_; _<_; _+_; _*_) renaming (-_ to neg)
open import Data.Rational.Base using (nonNegative)
open import Data.Rational.Properties using
  ( <⇒≤; <-≤-trans; ≤-<-trans; +-monoˡ-≤; +-assoc; +-comm; +-identityʳ
  ; +-inverseˡ; <-irrefl
  ; ≤-refl; ≤-trans; ≤-reflexive; +-identityˡ; +-monoʳ-≤; *-identityʳ
  ; *-comm; *-zeroʳ; *-monoˡ-≤-nonNeg)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; subst; subst₂; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1)
open import Real using (embed; half; 2ℚ; embed-mono-≤)
open import Real.Archimedean using (le-add-right)
open import Real.CauchyToInterval using (M)
open import Real.IntervalEquiv using (l; u)
open import Real.Interval using (RealI; δ; δ-pos; embedℚ)
open import Real.Interval.ContinuityRecipBasic using (l-cauchy→realI)
open import Real.Interval.Exp.Core using
  (expPartial; expSeq; expq; term; term-suc; expPartial-zero; expPartial-suc
  ; sumQ; sumQ-cong; exp-tail-geo; _≤ℕ_)
open import Real.Interval.Exp.Order using (term-one)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; half-drop)
open import Real.Interval.LimitLaws using (add-right-<)
open import Real.Interval.Node using (u-dyadic)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Reasoning using (_≈⟨_⟩_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Series.Bounds using (0≤2ℚ; le-self-add)

------------------------------------------------------------------------
-- Index shift and the two-term split
--
-- 索引平移与两项拆分

-- The index 2 + i is the successor of the successor of i.
--
-- 索引 2 + i 是 i 的二次后继。
two-plus-suc : (i : ℕ) → 2 +ℕ i ≡ suc (suc i)
two-plus-suc zero    = refl
two-plus-suc (suc i) = cong suc (two-plus-suc i)

-- Adding zero on the left leaves the index alone.
--
-- 左加零不改变索引。
zero-plus : (i : ℕ) → 0 +ℕ i ≡ i
zero-plus zero    = refl
zero-plus (suc i) = cong suc (zero-plus i)

-- The first two terms are 1 and h, so a partial sum of length m + 2
-- splits into 1, h, and the tail from index two.
--
-- 前两项是 1 与 h，故长 m + 2 的部分和拆成 1、h 与从索引二起的尾部。
expPartial-split-two : (h : ℚ) (m : ℕ)
                     → expPartial h (suc (suc m))
                       ≡ 1ℚ + h + sumQ (λ i → term h (suc (suc i))) m
expPartial-split-two h zero =
  begin
    expPartial h (suc (suc zero))
      ≡⟨ expPartial-suc h (suc zero) ⟩
    expPartial h (suc zero) + term h (suc zero)
      ≡⟨ cong (λ z → z + term h (suc zero)) (expPartial-suc h zero) ⟩
    (expPartial h zero + term h zero) + term h (suc zero)
      ≡⟨ cong (λ z → (z + term h zero) + term h (suc zero))
               (expPartial-zero h) ⟩
    (0ℚ + term h zero) + term h (suc zero)
      ≡⟨ cong (λ z → (0ℚ + term h zero) + z) (term-one h) ⟩
    (0ℚ + 1ℚ) + h
      ≡⟨ cong (λ z → z + h) (+-identityˡ 1ℚ) ⟩
    1ℚ + h
      ≡⟨ sym (+-identityʳ (1ℚ + h)) ⟩
    1ℚ + h + 0ℚ
  ∎
expPartial-split-two h (suc m) =
  begin
    expPartial h (suc (suc (suc m)))
      ≡⟨ expPartial-suc h (suc (suc m)) ⟩
    expPartial h (suc (suc m)) + term h (suc (suc m))
      ≡⟨ cong (λ z → z + term h (suc (suc m)))
               (expPartial-split-two h m) ⟩
    (1ℚ + h + sumQ (λ i → term h (suc (suc i))) m) + term h (suc (suc m))
      ≡⟨ +-assoc (1ℚ + h) (sumQ (λ i → term h (suc (suc i))) m) (term h (suc (suc m))) ⟩
    1ℚ + h + (sumQ (λ i → term h (suc (suc i))) m + term h (suc (suc m)))
  ∎

------------------------------------------------------------------------
-- Non-negative products
--
-- 非负的积

-- A product of non-negative rationals is non-negative.
--
-- 非负有理数之积非负。
0≤mul : (a b : ℚ) → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
0≤mul a b 0≤a 0≤b =
  subst (λ z → z ≤ a * b) (*-zeroʳ 0ℚ)
    (*-mono-≤-nonNeg {a = 0ℚ} {a' = a} {b = 0ℚ} {b' = b}
      (≤-refl {0ℚ}) 0≤a (≤-refl {0ℚ}) 0≤b)

0≤square : (h : ℚ) → 0ℚ ≤ h → 0ℚ ≤ h * h
0≤square h 0≤h = 0≤mul h h 0≤h 0≤h

------------------------------------------------------------------------
-- The second term against the square
--
-- 第二项与平方的比较

-- One unfolding of the recurrence turns the second term into h * (h *
-- half), and the first term is h.
--
-- 一次递推展开把第二项化为 h * (h * half)，而首项就是 h。
term-two-eq : (h : ℚ) → term h (suc (suc zero)) ≡ h * (h * half)
term-two-eq h =
  trans (term-suc h (suc zero))
    (cong (λ z → z * (h * half)) (term-one h))

-- Half of the square stays below the square itself.
--
-- 平方的一半不超过平方本身。
half-drop-square : (h : ℚ) → 0ℚ ≤ h → h * (h * half) ≤ h * h
half-drop-square h 0≤h =
  *-monoˡ-≤-nonNeg h {{nonNegative 0≤h}}
    (half-drop {a = h} {b = h} 0≤h (≤-refl {h}))

-- Hence the second term is at most the square of the increment.
--
-- 于是第二项不超过增量的平方。
term-two-below-square : (h : ℚ) (0≤h : 0ℚ ≤ h) → term h (suc (suc zero)) ≤ h * h
term-two-below-square h 0≤h =
  ≤-trans (≤-reflexive (term-two-eq h)) (half-drop-square h 0≤h)

------------------------------------------------------------------------
-- The geometric tail from the second term
--
-- 从第二项起的几何尾部

-- Two is the image of the numeral two under the embedding.
--
-- 二是有理数二在嵌入下的像。
two-eq-embed : 2ℚ ≡ embed 2
two-eq-embed = refl

-- For an increment in the unit interval the quotient h/(k+1) is at most
-- a half from index two on, since 2h ≤ 2 ≤ 3 ≤ k + 1.
--
-- 当增量落在单位区间时，从索引二起商 h/(k+1) 不超过一半，因为 2h ≤ 2 ≤ 3 ≤ k + 1。
two-h-below : (h : ℚ) (0≤h : 0ℚ ≤ h) (h≤1 : h ≤ 1ℚ)
            → (k : ℕ) → 2 ≤ℕ k → 2ℚ * h ≤ embed (suc k)
two-h-below h 0≤h h≤1 k 2≤k =
  2ℚ * h ≤⟨ *-mono-≤-nonNeg {a = 2ℚ} {a' = 2ℚ} {b = h} {b' = 1ℚ}
               0≤2ℚ (≤-refl {2ℚ}) 0≤h h≤1 ⟩
    2ℚ * 1ℚ ≈⟨ *-identityʳ 2ℚ ⟩ 2ℚ
    ≈⟨ two-eq-embed ⟩ embed 2
    ≤⟨ embed-mono-≤ {m = 2} {n = suc k} (NatP.m≤n⇒m≤1+n 2≤k) ⟩ embed (suc k) ≤∎

-- The tail from index two is at most twice its first term, however long
-- it is.
--
-- 从索引二起的尾部不论多长都不超过其首项的两倍。
tail-two-geo : (h : ℚ) (0≤h : 0ℚ ≤ h) (h≤1 : h ≤ 1ℚ) (m : ℕ)
             → sumQ (λ i → term h (suc (suc i))) m
               ≤ 2ℚ * term h (suc (suc zero))
tail-two-geo h 0≤h h≤1 m =
  ≤-trans
    (≤-reflexive (sym (sumQ-cong (λ i → term h (2 +ℕ (0 +ℕ i)))
                                 (λ i → term h (suc (suc i)))
                                 (λ i → cong (term h)
                                          (trans (cong (2 +ℕ_) (zero-plus i))
                                                 (two-plus-suc i)))
                                 m)))
    (≤-trans (exp-tail-geo h 0≤h 2 (two-h-below h 0≤h h≤1) 0 m)
             (≤-reflexive (*-identityʳ (2ℚ * term h (suc (suc zero))))))

-- Twice the second term is at most the square of the increment, twice
-- over.
--
-- 第二项的两倍不超过增量平方的两倍。
tail-two-square : (h : ℚ) (0≤h : 0ℚ ≤ h) (h≤1 : h ≤ 1ℚ) (m : ℕ)
                → sumQ (λ i → term h (suc (suc i))) m ≤ (h * h) * 2ℚ
tail-two-square h 0≤h h≤1 m =
  sumQ (λ i → term h (suc (suc i))) m
    ≤⟨ tail-two-geo h 0≤h h≤1 m ⟩ 2ℚ * term h (suc (suc zero))
    ≤⟨ *-monoˡ-≤-nonNeg 2ℚ {{nonNegative 0≤2ℚ}}
                (term-two-below-square h 0≤h) ⟩ 2ℚ * (h * h)
    ≈⟨ sym (*-comm (h * h) 2ℚ) ⟩ (h * h) * 2ℚ ≤∎

------------------------------------------------------------------------
-- The quadratic remainder
--
-- 二次余项

-- The right hand side is non-negative, and one sits below it.
--
-- 右端非负，且一位于其下。
0≤near-zero : (h : ℚ) → 0ℚ ≤ h → 0ℚ ≤ 1ℚ + h + (h * h) * 2ℚ
0≤near-zero h 0≤h =
  0ℚ ≤⟨ 0≤1 ⟩ 1ℚ
    ≤⟨ le-add-right 1ℚ h 0≤h ⟩ 1ℚ + h
    ≤⟨ le-add-right (1ℚ + h) ((h * h) * 2ℚ)
         (0≤mul (h * h) 2ℚ (0≤square h 0≤h) 0≤2ℚ) ⟩
    1ℚ + h + (h * h) * 2ℚ
    ≤∎

one-below-near-zero : (h : ℚ) → 0ℚ ≤ h → 1ℚ ≤ 1ℚ + h + (h * h) * 2ℚ
one-below-near-zero h 0≤h =
  ≤-trans
    (le-add-right 1ℚ (h + (h * h) * 2ℚ)
      (≤-trans 0≤h
        (le-add-right h ((h * h) * 2ℚ)
          (0≤mul (h * h) 2ℚ (0≤square h 0≤h) 0≤2ℚ))))
    (≤-reflexive (sym (+-assoc 1ℚ h ((h * h) * 2ℚ))))

-- For a non-negative increment inside the unit interval the partial sums
-- stay below 1 + h + 2 h², uniformly in their length.
--
-- 当增量非负且落在单位区间内时，部分和不超出 1 + h + 2 h²，且与长度无关。
expPartial-near-zero : (h : ℚ) (0≤h : 0ℚ ≤ h) (h≤1 : h ≤ 1ℚ) (n : ℕ)
                    → expPartial h n ≤ 1ℚ + h + (h * h) * 2ℚ
expPartial-near-zero h 0≤h h≤1 zero =
  ≤-trans (≤-reflexive (expPartial-zero h)) (0≤near-zero h 0≤h)
expPartial-near-zero h 0≤h h≤1 (suc zero) =
  ≤-trans (≤-reflexive (+-identityˡ 1ℚ)) (one-below-near-zero h 0≤h)
expPartial-near-zero h 0≤h h≤1 (suc (suc m)) =
  ≤-trans (≤-reflexive (expPartial-split-two h m))
          (+-monoʳ-≤ (1ℚ + h) (tail-two-square h 0≤h h≤1 m))

------------------------------------------------------------------------
-- The transfer from partial sums
--
-- 从部分和到 expq 的搬运

expq-le-of-partials : (q : ℚ) (0≤q : 0ℚ ≤ q) (C : ℚ)
                    → ((n : ℕ) → expPartial q n ≤ C)
                    → expq q 0≤q ≤ℝ embedℚ C
expq-le-of-partials q 0≤q C bound = λ (k , h) →
  let
    cs = expSeq q 0≤q

    dk : ℚ
    dk = δ k

    ap : ℚ
    ap = expPartial q (M cs k)

    eR : u (embedℚ C) k ≡ δ k + C
    eR = u-dyadic C k

    eL : l (expq q 0≤q) k ≡ ap + neg (δ k)
    eL = l-cauchy→realI cs k

    h' : δ k + C < ap + neg (δ k)
    h' = subst₂ (λ x y → x < y) eR eL h

    ap≤C : ap ≤ C
    ap≤C = bound (M cs k)

    upper : ap + neg dk ≤ C + neg dk
    upper = +-monoˡ-≤ (neg dk) ap≤C

    moved : dk + C < C + neg dk
    moved = <-≤-trans h' upper

    stept : (dk + C) + dk < (C + neg dk) + dk
    stept = add-right-< {x = dk + C} {y = C + neg dk} {z = dk} moved

    cancel : (C + neg dk) + dk ≡ C
    cancel = trans (+-assoc C (neg dk) dk)
               (trans (cong (λ z → C + z) (+-inverseˡ dk)) (+-identityʳ C))

    below : (dk + C) + dk < C
    below = subst (λ z → (dk + C) + dk < z) cancel stept

    grow : dk + C ≤ (dk + C) + dk
    grow = le-self-add {p = dk + C} {q = dk} (<⇒≤ (δ-pos k))

    dk+C<C : dk + C < C
    dk+C<C = ≤-<-trans grow below

    small : C ≤ C + dk
    small = le-self-add {p = C} {q = dk} (<⇒≤ (δ-pos k))

    shifted : C ≤ dk + C
    shifted = subst (λ z → C ≤ z) (+-comm C dk) small

    bad : C < C
    bad = ≤-<-trans shifted dk+C<C
  in
    ⊥-elim (<-irrefl refl bad)

------------------------------------------------------------------------
-- The quadratic bound near the origin
--
-- 原点附近的二次界

expq-near-zero : (h : ℚ) (0≤h : 0ℚ ≤ h) (h≤1 : h ≤ 1ℚ)
               → expq h 0≤h ≤ℝ embedℚ (1ℚ + h + (h * h) * 2ℚ)
expq-near-zero h 0≤h h≤1 =
  expq-le-of-partials h 0≤h (1ℚ + h + (h * h) * 2ℚ)
    (expPartial-near-zero h 0≤h h≤1)
