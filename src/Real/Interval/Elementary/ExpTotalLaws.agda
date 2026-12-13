------------------------------------------------------------------------
-- Laws of the total exponential
--
-- 全域指数的运算法则
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.ExpTotalLaws where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_)

open import Real using (embed)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-assoc; +ℝ-comm)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-cong; expℝ-pos)
open import Real.Interval.Elementary.ExpNeg using (expInv)
open import Real.Interval.Elementary.ExpSigned using
  (expℝ'-add-nonneg; expℝ'-mono; expℝ'-strict-mono)
open import Real.Interval.Elementary.ExpTotal using
  (arch-shift-nonNeg; expT; expT-eq; shift-e-nonNeg; shift-real)
open import Real.Interval.Exp.AddReal using (0≤add)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-assoc; *ℝ-comm; *ℝ-identityˡ; *ℝ-identityʳ)
open import Real.Interval.Mul.Order using (+ℝ-cong; pos*pos; ≈-<-respʳ)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLaws using (≈-<-resp)
open import Real.Interval.OrderLe using (≤ℝ-resp-≈)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-cong; recipℝ-mul)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- The shuffle of two sums
--
-- 两个和的重排

-- A sum of two shifted arguments regroups into the sum of the unshifted
-- arguments plus the two shifts. Only associativity and commutativity are
-- used, so no hypothesis on the signs is needed.
--
-- 两个平移后自变量之和重新结合为未平移的自变量之和加两个平移量。只用结合律
-- 与交换律，故不需要关于符号的任何假设。
sum-shuffle : (x y : RealI) →
  (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
    ≈ℝ (x +ℝ y) +ℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
sum-shuffle x y =
  beginℝ
    (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
      ≈ℝ⟨ +ℝ-assoc x (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) ⟩
    x +ℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl
             (≈ℝ-sym (+ℝ-assoc (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) y (embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))) ⟩
    x +ℝ ((embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ y) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl
             (+ℝ-cong (+ℝ-comm (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) y) ≈ℝ-refl) ⟩
    x +ℝ ((y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl
             (+ℝ-assoc y (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))) ⟩
    x +ℝ (y +ℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc x y (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))) ⟩
    (x +ℝ y) +ℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
  ∎ℝ

------------------------------------------------------------------------
-- The shifted sum regroups onto the sum's own shift
--
-- 平移后之和重新结合到和自身的平移

-- The regrouped shifted sum equals the sum's shift stacked on the sum plus
-- the joined shifts: this is the additive identity the two pairings agree
-- on.
--
-- 重新结合的两个平移后自变量之和，等于和自身的平移叠在和之上再加两个平移量
-- 的合并：这是两种配对方式共用的加法恒等式。
rearrange : (x y : RealI) →
  ((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x))))
    +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))
    ≈ℝ ((x +ℝ y) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))) +ℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))
      +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
rearrange x y =
  beginℝ
    ((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x))))
      +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))
      ≈ℝ⟨ +ℝ-cong (sum-shuffle x y) ≈ℝ-refl ⟩
    ((x +ℝ y) +ℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))
      +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))
      ≈ℝ⟨ +ℝ-assoc (x +ℝ y) (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
             (embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))) ⟩
    (x +ℝ y) +ℝ ((embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
      +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl
             (+ℝ-comm (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))
               +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))) ⟩
    (x +ℝ y) +ℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))) +ℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))
      +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc (x +ℝ y) (embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
             (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))) ⟩
    ((x +ℝ y) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))) +ℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))
      +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
  ∎ℝ

------------------------------------------------------------------------
-- Congruence and cancellations on the product
--
-- 乘积上的同余与消去

-- The two middle factors may be interchanged inside a product of two
-- products.
--
-- 两个内层因子可以在两个乘积之积中互换。
mul-shuffle : (a b c d : RealI) →
  (a *ℝ b) *ℝ (c *ℝ d) ≈ℝ (a *ℝ c) *ℝ (b *ℝ d)
mul-shuffle a b c d =
  beginℝ
    (a *ℝ b) *ℝ (c *ℝ d)
      ≈ℝ⟨ *ℝ-assoc a b (c *ℝ d) ⟩
    a *ℝ (b *ℝ (c *ℝ d))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-assoc b c d)) ⟩
    a *ℝ ((b *ℝ c) *ℝ d)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-cong (*ℝ-comm b c) ≈ℝ-refl) ⟩
    a *ℝ ((c *ℝ b) *ℝ d)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-assoc c b d) ⟩
    a *ℝ (c *ℝ (b *ℝ d))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc a c (b *ℝ d)) ⟩
    (a *ℝ c) *ℝ (b *ℝ d)
  ∎ℝ

-- Cancelling the same factor on both sides of a product identity: a product
-- differing from another by one factor is divided by the other factor.
--
-- 在乘积恒等式两侧消去同一个因子：相差一个因子的两个乘积，除以另一个因子
-- 后仍相等。
div-swap : (A B T E : RealI) (0<T : 0ℝ <ℝ T) (0<E : 0ℝ <ℝ E) →
  A *ℝ T ≈ℝ B *ℝ E →
  A *ℝ recipℝ E 0<E ≈ℝ B *ℝ recipℝ T 0<T
div-swap A B T E 0<T 0<E h =
  beginℝ
    A *ℝ recipℝ E 0<E
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-identityʳ (A *ℝ recipℝ E 0<E)) ⟩
    (A *ℝ recipℝ E 0<E) *ℝ 1ℝ
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-inverse-pos T 0<T)) ⟩
    (A *ℝ recipℝ E 0<E) *ℝ (T *ℝ recipℝ T 0<T)
      ≈ℝ⟨ *ℝ-assoc A (recipℝ E 0<E) (T *ℝ recipℝ T 0<T) ⟩
    A *ℝ (recipℝ E 0<E *ℝ (T *ℝ recipℝ T 0<T))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
             (≈ℝ-sym (*ℝ-assoc (recipℝ E 0<E) T (recipℝ T 0<T))) ⟩
    A *ℝ ((recipℝ E 0<E *ℝ T) *ℝ recipℝ T 0<T)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
             (*ℝ-cong (*ℝ-comm (recipℝ E 0<E) T) ≈ℝ-refl) ⟩
    A *ℝ ((T *ℝ recipℝ E 0<E) *ℝ recipℝ T 0<T)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
             (*ℝ-assoc T (recipℝ E 0<E) (recipℝ T 0<T)) ⟩
    A *ℝ (T *ℝ (recipℝ E 0<E *ℝ recipℝ T 0<T))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc A T (recipℝ E 0<E *ℝ recipℝ T 0<T)) ⟩
    (A *ℝ T) *ℝ (recipℝ E 0<E *ℝ recipℝ T 0<T)
      ≈ℝ⟨ *ℝ-cong h ≈ℝ-refl ⟩
    (B *ℝ E) *ℝ (recipℝ E 0<E *ℝ recipℝ T 0<T)
      ≈ℝ⟨ *ℝ-assoc B E (recipℝ E 0<E *ℝ recipℝ T 0<T) ⟩
    B *ℝ (E *ℝ (recipℝ E 0<E *ℝ recipℝ T 0<T))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
             (≈ℝ-sym (*ℝ-assoc E (recipℝ E 0<E) (recipℝ T 0<T))) ⟩
    B *ℝ ((E *ℝ recipℝ E 0<E) *ℝ recipℝ T 0<T)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-cong (*ℝ-inverse-pos E 0<E) ≈ℝ-refl) ⟩
    B *ℝ (1ℝ *ℝ recipℝ T 0<T)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-identityˡ (recipℝ T 0<T)) ⟩
    B *ℝ recipℝ T 0<T
  ∎ℝ

------------------------------------------------------------------------
-- Multiplication on the non-negative half
--
-- 非负半轴上的乘法

-- The product of two exponentials of non-negative arguments is the
-- exponential of the sum, read backwards.
--
-- 两个非负自变量处指数的乘积是和的指数，反向读出。
nn-mul : (a b : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤b : 0ℝ ≤ℝ b) →
  expℝ a 0≤a *ℝ expℝ b 0≤b
    ≈ℝ expℝ (a +ℝ b) (0≤add a b 0≤a 0≤b)
nn-mul a b 0≤a 0≤b = ≈ℝ-sym (expℝ'-add-nonneg a b 0≤a 0≤b)

------------------------------------------------------------------------
-- The reciprocals of the exponentials of the joined shifts
--
-- 两个合并平移量处指数的倒数

-- The reciprocal at the joined shift is the product of the two
-- reciprocals: the product law for reciprocals applied to the exponential
-- of the shift sum.
--
-- 合并平移量处的倒数是两个倒数之积：把倒数乘法律用在平移量之和的指数上。
recip-add : (x y : RealI) →
  expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
         (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
           (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
    ≈ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x)))
        *ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y)))
recip-add x y =
  ≈ℝ-trans
    (recipℝ-cong (expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
        (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
          (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y)))))
      (expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x)))
        *ℝ expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
      (expℝ-pos (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
        (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
          (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y)))))
      (pos*pos (expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))))
        (expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
        (expℝ-pos (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))))
        (expℝ-pos (embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y)))))
      (≈ℝ-sym (nn-mul (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
        (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))))
    (recipℝ-mul (expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))))
      (expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
      (expℝ-pos (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))))
      (expℝ-pos (embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y)))))

------------------------------------------------------------------------
-- The product of the shifted exponentials
--
-- 平移后指数的乘积

-- Multiplying the exponential of the sum's shift by the exponential of the
-- joined shifts gives the exponential of the regrouped shifted sum times
-- the exponential of the sum's shift.
--
-- 和的平移处指数乘以合并平移量处指数，等于重新结合后的平移和处指数乘以和的
-- 平移处指数。
shift-mul : (x y : RealI) →
  expℝ ((x +ℝ y) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))) (proj₂ (arch-shift-nonNeg (x +ℝ y)))
      *ℝ expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
           (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
             (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
    ≈ℝ expℝ ((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
         (0≤add (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg x)) (proj₂ (arch-shift-nonNeg y)))
       *ℝ expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg (x +ℝ y))))
shift-mul x y =
  beginℝ
    expℝ ((x +ℝ y) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))) (proj₂ (arch-shift-nonNeg (x +ℝ y)))
        *ℝ expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
             (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
               (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
      ≈ℝ⟨ nn-mul ((x +ℝ y) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
             (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
             (proj₂ (arch-shift-nonNeg (x +ℝ y)))
             (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
               (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y)))) ⟩
    expℝ (((x +ℝ y) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
      +ℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
      (0≤add ((x +ℝ y)
        +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))) (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
        (proj₂ (arch-shift-nonNeg (x +ℝ y)))
        (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
          (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y)))))
      ≈ℝ⟨ expℝ-cong
             (((x +ℝ y) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
               +ℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
             (((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x))))
               +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
             (0≤add ((x +ℝ y) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
               (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))
                 +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg (x +ℝ y)))
               (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
                 (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y)))))
             (0≤add ((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x))))
               +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
               (embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
               (0≤add (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
                 (proj₂ (arch-shift-nonNeg x)) (proj₂ (arch-shift-nonNeg y)))
               (shift-e-nonNeg (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
             (≈ℝ-sym (rearrange x y)) ⟩
    expℝ (((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
      +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
      (0≤add ((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x))))
        +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))) (embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
        (0≤add (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg x)) (proj₂ (arch-shift-nonNeg y)))
        (shift-e-nonNeg (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
      ≈ℝ⟨ ≈ℝ-sym (nn-mul ((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
             (embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
             (0≤add (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg x)) (proj₂ (arch-shift-nonNeg y)))
             (shift-e-nonNeg (proj₁ (arch-shift-nonNeg (x +ℝ y))))) ⟩
    expℝ ((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
         (0≤add (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg x)) (proj₂ (arch-shift-nonNeg y)))
      *ℝ expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg (x +ℝ y))))
  ∎ℝ

------------------------------------------------------------------------
-- The total exponential at its own shift
--
-- 全域指数在自己的平移处

-- At any supplied datum the shifted value is the exponential of the shifted
-- argument times the reciprocal of the shift's exponential: the pattern
-- match of the definition is read as an identity, with the datum kept
-- abstract.
--
-- 在任给数据处平移值就是平移自变量的指数乘以平移量指数的倒数：把定义的模式
-- 匹配读成恒等式，数据保持抽象。
shift-real-self : (x : RealI)
  (b : Σ ℕ (λ n → 0ℝ ≤ℝ (x +ℝ embedℚ (embed n)))) →
  shift-real x b
    ≈ℝ expℝ (x +ℝ embedℚ (embed (proj₁ b))) (proj₂ b)
        *ℝ expInv (embedℚ (embed (proj₁ b))) (shift-e-nonNeg (proj₁ b))
shift-real-self x (n , 0≤s) = ≈ℝ-refl

-- The total value at an argument is the flat product of the exponential of
-- the shifted argument and the reciprocal of the shift's exponential: the
-- archimedean datum is named once, and the two readings of the definition
-- meet word for word.
--
-- 自变量处的全域值是平移自变量的指数与平移量指数倒数之扁平乘积：阿基米德
-- 数据只命名一次，定义的两读在此逐字会合。
exp-shift : (x : RealI) →
  expT x
    ≈ℝ expℝ (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x))))
             (proj₂ (arch-shift-nonNeg x))
        *ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg x))))
                   (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x)))
exp-shift x = ≈ℝ-trans (≈ℝ-refl {expT x}) (shift-real-self x (arch-shift-nonNeg x))

------------------------------------------------------------------------
-- The product of the two shifted representations
--
-- 两个平移表示的乘积

-- The product of the two shifted representations regroups onto the
-- regrouped shifted sum and the joined shift.
--
-- 两个平移表示的乘积重新结合为重新结合后的平移和与合并平移量。
exp-mul : (x y : RealI) →
  (expℝ (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (proj₂ (arch-shift-nonNeg x))
     *ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))))
  *ℝ (expℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg y))
     *ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
    ≈ℝ expℝ ((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
         (0≤add (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg x)) (proj₂ (arch-shift-nonNeg y)))
       *ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
            (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
              (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
exp-mul x y =
  beginℝ
    (expℝ (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (proj₂ (arch-shift-nonNeg x))
       *ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))))
    *ℝ (expℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg y))
       *ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
      ≈ℝ⟨ mul-shuffle (expℝ (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (proj₂ (arch-shift-nonNeg x)))
             (expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))))
             (expℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg y)))
             (expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y)))) ⟩
    (expℝ (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (proj₂ (arch-shift-nonNeg x))
     *ℝ expℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg y)))
    *ℝ (expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x)))
       *ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
      ≈ℝ⟨ *ℝ-cong (nn-mul (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
               (proj₂ (arch-shift-nonNeg x)) (proj₂ (arch-shift-nonNeg y))) ≈ℝ-refl ⟩
    expℝ ((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
         (0≤add (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg x)) (proj₂ (arch-shift-nonNeg y)))
    *ℝ (expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x)))
       *ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (recip-add x y)) ⟩
    expℝ ((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
         (0≤add (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg x)) (proj₂ (arch-shift-nonNeg y)))
    *ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
         (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
           (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
  ∎ℝ

------------------------------------------------------------------------
-- The addition law of the total exponential
--
-- 全域指数的加法律

-- The total exponential turns sums into products: both sides are carried to
-- the same shifted pair, the sum's own shift on one side and the regrouped
-- shifted sum on the other, and the division cancels the difference.
--
-- 全域指数把和变成积：两侧都化到同一个平移配对，一侧是和的自身平移，另一侧
-- 是重新结合后的平移和，除法把两者之差消掉。
expT-add : (x y : RealI) → expT (x +ℝ y) ≈ℝ expT x *ℝ expT y
expT-add x y =
  ≈ℝ-trans
    (beginℝ
       expT (x +ℝ y)
         ≈ℝ⟨ exp-shift (x +ℝ y) ⟩
       expℝ ((x +ℝ y) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))) (proj₂ (arch-shift-nonNeg (x +ℝ y)))
       *ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg (x +ℝ y))))
         ≈ℝ⟨ div-swap
               (expℝ ((x +ℝ y)
                 +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))) (proj₂ (arch-shift-nonNeg (x +ℝ y))))
               (expℝ ((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x))))
                 +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
                 (0≤add (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
                   (proj₂ (arch-shift-nonNeg x)) (proj₂ (arch-shift-nonNeg y))))
               (expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
                 (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
                   (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y)))))
               (expℝ (embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y))))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
               (expℝ-pos (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
                 (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
                   (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y)))))
               (expℝ-pos (embedℚ (embed (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
                 (shift-e-nonNeg (proj₁ (arch-shift-nonNeg (x +ℝ y)))))
               (shift-mul x y) ⟩
       expℝ ((x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) +ℝ (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))))
            (0≤add (x +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (y +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y)))) (proj₂ (arch-shift-nonNeg x)) (proj₂ (arch-shift-nonNeg y)))
       *ℝ expInv (embedℚ (embed (proj₁ (arch-shift-nonNeg x))) +ℝ embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
            (0≤add (embedℚ (embed (proj₁ (arch-shift-nonNeg x)))) (embedℚ (embed (proj₁ (arch-shift-nonNeg y))))
              (shift-e-nonNeg (proj₁ (arch-shift-nonNeg x))) (shift-e-nonNeg (proj₁ (arch-shift-nonNeg y))))
     ∎ℝ)
    (≈ℝ-sym (exp-mul x y))

------------------------------------------------------------------------
-- Monotonicity of the total exponential
--
-- 全域指数的单调性

-- The total exponential is monotone under any pair of sign data: both values
-- are replaced by the signed exponential at the supplied signs, and the
-- monotonicity of the signed exponential closes the comparison.
--
-- 对任意一对符号数据，全域指数单调：两个值都换成所给符号处的带符号指数，
-- 再由带符号指数的单调性收口。
expT-mono :
  (x y : RealI) (sx : (0ℝ ≤ℝ x) ⊎ (x <ℝ 0ℝ))
  (sy : (0ℝ ≤ℝ y) ⊎ (y <ℝ 0ℝ)) → x ≤ℝ y →
  expT x ≤ℝ expT y
expT-mono x y sx sy x≤y =
  ≤ℝ-resp-≈
    (≈ℝ-sym (expT-eq x sx))
    (≈ℝ-sym (expT-eq y sy))
    (expℝ'-mono x y sx sy x≤y)

-- Strict monotonicity follows the same replacement on both sides, the
-- strict order being moved across the two equalities.
--
-- 严格单调性在两侧做同样的替换，严格序跨过两个等式。
expT-strict-mono :
  (x y : RealI) (sx : (0ℝ ≤ℝ x) ⊎ (x <ℝ 0ℝ))
  (sy : (0ℝ ≤ℝ y) ⊎ (y <ℝ 0ℝ)) → x <ℝ y →
  expT x <ℝ expT y
expT-strict-mono x y sx sy x<y =
  ≈-<-resp
    (≈ℝ-sym (expT-eq x sx))
    (≈-<-respʳ (≈ℝ-sym (expT-eq y sy)) (expℝ'-strict-mono x y sx sy x<y))
