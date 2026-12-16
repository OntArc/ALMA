------------------------------------------------------------------------
-- Cancellation laws for sums and differences
--
-- 和与差的消去律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.SubLaws where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (sub-add-cancelℝ; +ℝ-identityˡ; +ℝ-identityʳ; +ℝ-comm; negℝ-negℝ; +ℝ-assoc
  ; x-ℝx; negℝ-0ℝ; -ℝ-zeroˡ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Mul.Order using (+ℝ-cong)
open import Real.Interval.NegLaws using (negℝ-cong; negℝ-+-distrib)
open import Real.Interval.OrderLe using (+-cancelʳ)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

-- A common subtrahend on the right can be cancelled.
-- Both sides are re-attached to the subtrahend and fold back.
--
-- 右侧的公共减项可以消去。两侧各自补回减项再折回。
-ℝ-cancel : (x y z : RealI) → x -ℝ z ≈ℝ y -ℝ z → x ≈ℝ y
-ℝ-cancel x y z h =
  beginℝ
    x
  ≈ℝ⟨ ≈ℝ-sym (sub-add-cancelℝ x z) ⟩
    (x -ℝ z) +ℝ z
  ≈ℝ⟨ +ℝ-cong h ≈ℝ-refl ⟩
    (y -ℝ z) +ℝ z
  ≈ℝ⟨ sub-add-cancelℝ y z ⟩
    y
  ∎ℝ

-- A summand common to both sides cancels, on the right.
-- Both sides drop the summand through `+-cancelʳ`.
--
-- 两侧共有的加数在右侧消去。两侧经 `+-cancelʳ` 去掉该加数。
+ℝ-cancelʳ : (x y z : RealI) → x +ℝ z ≈ℝ y +ℝ z → x ≈ℝ y
+ℝ-cancelʳ x y z h =
  beginℝ
    x
  ≈ℝ⟨ ≈ℝ-sym (+-cancelʳ x z) ⟩
    (x +ℝ z) -ℝ z
  ≈ℝ⟨ +ℝ-cong h ≈ℝ-refl ⟩
    (y +ℝ z) -ℝ z
  ≈ℝ⟨ +-cancelʳ y z ⟩
    y
  ∎ℝ

-- A vanishing difference forces equality with the subtrahend.
--
-- 差为零迫使被减项与减项相等。
sub-zero-eq : (x z : RealI) → x -ℝ z ≈ℝ 0ℝ → x ≈ℝ z
sub-zero-eq x z h =
  beginℝ
    x
  ≈ℝ⟨ ≈ℝ-sym (sub-add-cancelℝ x z) ⟩
    (x -ℝ z) +ℝ z
  ≈ℝ⟨ +ℝ-cong h ≈ℝ-refl ⟩
    0ℝ +ℝ z
  ≈ℝ⟨ +ℝ-identityˡ z ⟩
    z
  ∎ℝ

-- Taking negatives is injective up to the equivalence.
-- Both sides are negated again and fold back through double negation.
--
-- 取负在等价意义下是单射。两侧再取一次负，经双重否定折回。
neg-inj : (x y : RealI) → negℝ x ≈ℝ negℝ y → x ≈ℝ y
neg-inj x y h =
  beginℝ
    x
  ≈ℝ⟨ ≈ℝ-sym (negℝ-negℝ x) ⟩
    negℝ (negℝ x)
  ≈ℝ⟨ negℝ-cong h ⟩
    negℝ (negℝ y)
  ≈ℝ⟨ negℝ-negℝ y ⟩
    y
  ∎ℝ

-- Equality makes the difference vanish.
-- The right side is carried onto `z` itself and lands on `z -ℝ z`.
--
-- 相等使差为零。右端搬到 `z` 自身上，落到 `z -ℝ z`。
sub-eq-zero : (x z : RealI) → x ≈ℝ z → x -ℝ z ≈ℝ 0ℝ
sub-eq-zero x z h =
  beginℝ
    x -ℝ z
  ≈ℝ⟨ +ℝ-cong h ≈ℝ-refl ⟩
    z -ℝ z
  ≈ℝ⟨ x-ℝx z ⟩
    0ℝ
  ∎ℝ

-- A negated real that vanishes is itself zero.
--
-- 取负后为零的实数本身为零。
negℝ-zero-eq : (x : RealI) → negℝ x ≈ℝ 0ℝ → x ≈ℝ 0ℝ
negℝ-zero-eq x h =
  neg-inj x 0ℝ (≈ℝ-trans h (≈ℝ-sym (negℝ-0ℝ)))

-- Two subtractions in a row equal one subtraction of the sum.
-- Both centres unfold into the same three term sum; regrouping uses rational
-- associativity, and the two negations collapse into one negated centre.
--
-- 两次相减等于减去两者之和。两侧中心展开成同一个三项和；换组用有理侧结合律，
-- 两处取负合并成单次取负的中心。
sub-sub : (x y z : RealI) → (x -ℝ y) -ℝ z ≈ℝ x -ℝ (y +ℝ z)
sub-sub x y z =
  beginℝ
    (x -ℝ y) -ℝ z
  ≈ℝ⟨ +ℝ-assoc x (negℝ y) (negℝ z) ⟩
    x +ℝ (negℝ y +ℝ negℝ z)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (≈ℝ-sym (negℝ-+-distrib y z)) ⟩
    x +ℝ negℝ (y +ℝ z)
  ∎ℝ

-- Adding a difference on the right equals subtracting on the right after the
-- addition. The centres of both sides are the same left nested sum of three
-- terms, reached by regrouping the association of the addition.
--
-- 右侧加一个差等于先加后减。两侧中心是同一个三项左嵌套和，只是加法结合方式不同。
add-sub-assoc : (x y z : RealI) → x +ℝ (y -ℝ z) ≈ℝ (x +ℝ y) -ℝ z
add-sub-assoc x y z = ≈ℝ-sym (+ℝ-assoc x y (negℝ z))

-- Adding a right operand after a subtraction equals adding that operand before
-- subtracting the same right operand. Both centres are the same three terms, only
-- the association and the order of the last two differ.
--
-- 先减再加 z 等于先加 z 再减同一个右操作数。两侧中心是同样三项，只是结合与末两项
-- 次序不同。
sub-add-shift : (x y z : RealI) → (x -ℝ y) +ℝ z ≈ℝ x +ℝ (z -ℝ y)
sub-add-shift x y z =
  beginℝ
    (x -ℝ y) +ℝ z
  ≈ℝ⟨ +ℝ-assoc x (negℝ y) z ⟩
    x +ℝ (negℝ y +ℝ z)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-comm (negℝ y) z) ⟩
    x +ℝ (z +ℝ negℝ y)
  ∎ℝ

-- Subtracting the negation of a real equals adding it.
-- The two sides differ only in one double negation, so the step is congruence
-- of the addition along the involution of negation.
--
-- 减去一个实数的相反数等于加上它本身。两侧只差一次双重取负，该步即沿取负对合
-- 的加法同余。
sub-neg-add : (x y : RealI) → x -ℝ negℝ y ≈ℝ x +ℝ y
sub-neg-add x y = +ℝ-cong ≈ℝ-refl (negℝ-negℝ y)

-- Subtracting two sums with a common second summand cancels that summand.
-- The negation of the right sum splits, the two shifted centres cancel against
-- each other, and what remains is the difference of the two leading centres.
--
-- 两个含相同第二加数的和相减，该加数消去。右侧和之取负被分配，两个平移的中心互相
-- 抵消，留下两个首项中心之差。
sub-cancel-common : (x y z : RealI) → (x +ℝ z) -ℝ (y +ℝ z) ≈ℝ x -ℝ y
sub-cancel-common x y z =
  beginℝ
    (x +ℝ z) -ℝ (y +ℝ z)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-+-distrib y z) ⟩
    (x +ℝ z) +ℝ (negℝ y +ℝ negℝ z)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-comm (negℝ y) (negℝ z)) ⟩
    (x +ℝ z) +ℝ (negℝ z +ℝ negℝ y)
  ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc (x +ℝ z) (negℝ z) (negℝ y)) ⟩
    ((x +ℝ z) +ℝ negℝ z) +ℝ negℝ y
  ≈ℝ⟨ +ℝ-cong (+ℝ-assoc x z (negℝ z)) ≈ℝ-refl ⟩
    (x +ℝ (z +ℝ negℝ z)) +ℝ negℝ y
  ≈ℝ⟨ +ℝ-cong (+ℝ-cong ≈ℝ-refl (x-ℝx z)) ≈ℝ-refl ⟩
    (x +ℝ 0ℝ) +ℝ negℝ y
  ≈ℝ⟨ +ℝ-cong (+ℝ-identityʳ x) ≈ℝ-refl ⟩
    x +ℝ negℝ y
  ∎ℝ

-- Adding a difference on the right equals subtracting on the right and then
-- adding the middle term. Both centres are the same three terms, only their
-- order differs.
--
-- 右侧加一个差等于先减再补上中间项。两侧中心是同样三项，只是次序不同。
add-sub-perm : (x y z : RealI) → x +ℝ (y -ℝ z) ≈ℝ (x -ℝ z) +ℝ y
add-sub-perm x y z =
  beginℝ
    x +ℝ (y -ℝ z)
  ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc x y (negℝ z)) ⟩
    (x +ℝ y) +ℝ negℝ z
  ≈ℝ⟨ +ℝ-cong (+ℝ-comm x y) ≈ℝ-refl ⟩
    (y +ℝ x) +ℝ negℝ z
  ≈ℝ⟨ +ℝ-assoc y x (negℝ z) ⟩
    y +ℝ (x +ℝ negℝ z)
  ≈ℝ⟨ +ℝ-comm y (x +ℝ negℝ z) ⟩
    (x +ℝ negℝ z) +ℝ y
  ∎ℝ

-- Subtracting a sum that starts with the minuend leaves the negated other
-- summand: first the two subtractions are regrouped, then the cancelled pair
-- turns into zero, and zero minus the other summand is its negation.
--
-- 从自身减去以自己开头的和，剩下另一加数的相反数：先换组两次相减，再让相消的
-- 一对变成零，最后由零减另一加数得到其相反数。
sub-self-add : (x y : RealI) → x -ℝ (x +ℝ y) ≈ℝ negℝ y
sub-self-add x y =
  beginℝ
    x -ℝ (x +ℝ y)
  ≈ℝ⟨ ≈ℝ-sym (sub-sub x x y) ⟩
    (x -ℝ x) -ℝ y
  ≈ℝ⟨ +ℝ-cong (x-ℝx x) ≈ℝ-refl ⟩
    0ℝ -ℝ y
  ≈ℝ⟨ -ℝ-zeroˡ y ⟩
    negℝ y
  ∎ℝ

-- Nested subtraction at the minuend returns the subtrahend. The inner negated
-- sum distributes, the double negation cancels, and the outer pair folds away.
--
-- 被减数处再减一次即还原减项。内层取负先分配，双重取负消去，外层对偶折去。
sub-sub-self : (x y : RealI) → x -ℝ (x -ℝ y) ≈ℝ y
sub-sub-self x y =
  beginℝ
    x -ℝ (x -ℝ y)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-+-distrib x (negℝ y)) ⟩
    x +ℝ (negℝ x +ℝ negℝ (negℝ y))
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-cong ≈ℝ-refl (negℝ-negℝ y)) ⟩
    x +ℝ (negℝ x +ℝ y)
  ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc x (negℝ x) y) ⟩
    (x +ℝ negℝ x) +ℝ y
  ≈ℝ⟨ +ℝ-cong (x-ℝx x) ≈ℝ-refl ⟩
    0ℝ +ℝ y
  ≈ℝ⟨ +ℝ-identityˡ y ⟩
    y
  ∎ℝ

-- Subtraction distributes over a sum in the subtrahend. The negated sum is
-- split by distributivity, and the two summands are re-associated.
--
-- 减法对减项中的和可分配。取负先按分配律拆开，两个加项再重新结合。
sub-distrib-sum : (x y z : RealI) → x -ℝ (y +ℝ z) ≈ℝ (x -ℝ y) -ℝ z
sub-distrib-sum x y z =
  beginℝ
    x -ℝ (y +ℝ z)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-+-distrib y z) ⟩
    x +ℝ (negℝ y +ℝ negℝ z)
  ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc x (negℝ y) (negℝ z)) ⟩
    (x +ℝ negℝ y) +ℝ negℝ z
  ∎ℝ

-- Subtraction of a difference restores the inner subtrahend. The double
-- negation cancels before the outer pair is re-associated.
--
-- 减去一个差即还原内层减项。双重取负先消去，再把两个外层加项重新结合。
sub-neg-sub : (x y z : RealI) → x -ℝ (y -ℝ z) ≈ℝ (x -ℝ y) +ℝ z
sub-neg-sub x y z =
  beginℝ
    x -ℝ (y -ℝ z)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-+-distrib y (negℝ z)) ⟩
    x +ℝ (negℝ y +ℝ negℝ (negℝ z))
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-cong ≈ℝ-refl (negℝ-negℝ z)) ⟩
    x +ℝ (negℝ y +ℝ z)
  ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc x (negℝ y) z) ⟩
    (x +ℝ negℝ y) +ℝ z
  ∎ℝ

-- An equivalence of a difference names the missing summand: the subtrahend
-- added back on the other side. The comparison is read off by adding back.
--
-- 差与某数等价，则该数就是补回的减项。把减项加回另一侧即读出比较式。
sub-eq-add : (x y z : RealI) → x -ℝ y ≈ℝ z → x ≈ℝ y +ℝ z
sub-eq-add x y z h =
  beginℝ
    x
  ≈ℝ⟨ ≈ℝ-sym (sub-add-cancelℝ x y) ⟩
    (x -ℝ y) +ℝ y
  ≈ℝ⟨ +ℝ-cong h ≈ℝ-refl ⟩
    z +ℝ y
  ≈ℝ⟨ +ℝ-comm z y ⟩
    y +ℝ z
  ∎ℝ

-- An equivalence with a difference names the minuend after the subtrahend is
-- added back on the same side. The sum and the difference cancel by
-- associativity of the addition.
--
-- 与一个差等价，把减项加回同侧即读回被减数。和与差经加法结合相消。
sub-eq-add-right : (x y z : RealI) → x ≈ℝ y -ℝ z → x +ℝ z ≈ℝ y
sub-eq-add-right x y z h =
  beginℝ
    x +ℝ z
  ≈ℝ⟨ +ℝ-cong h ≈ℝ-refl ⟩
    (y -ℝ z) +ℝ z
  ≈ℝ⟨ sub-add-cancelℝ y z ⟩
    y
  ∎ℝ

-- Negation of a difference keeps the minuend negated and frees the
-- subtrahend. The double negation inside distributivity cancels.
--
-- 差的取负保留被减数的负号而释放减项。分配律内的双重取负消去。
neg-sub-split : (x y : RealI) → negℝ (x -ℝ y) ≈ℝ negℝ x +ℝ y
neg-sub-split x y =
  beginℝ
    negℝ (x -ℝ y)
  ≈ℝ⟨ negℝ-+-distrib x (negℝ y) ⟩
    negℝ x +ℝ negℝ (negℝ y)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-negℝ y) ⟩
    negℝ x +ℝ y
  ∎ℝ
