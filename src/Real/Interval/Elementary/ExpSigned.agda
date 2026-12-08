------------------------------------------------------------------------
-- The exponential on both halves of the line
--
-- 指数在两半直线上的取值
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.ExpSigned where

open import Data.Empty using (⊥-elim)
open import Data.Product using (_,_)
open import Data.Rational using (ℚ; _<_)
open import Data.Rational.Base using (-_)
open import Data.Rational.Properties using (neg-antimono-<)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (subst₂)

open import Base.RationalRing using (neg-involutive)
open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; negℝ; _+ℝ_)
open import Real.Interval.ArithLaws using (negℝ-0ℝ; negℝ-negℝ)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using
  (expℝ-cong; expℝ-mono; expℝ-zero; expℝ-pos; expℝ-ge-one; expℝ-strict-mono)
open import Real.Interval.Elementary.ExpNeg using (expInv; nonNeg-neg)
open import Real.Interval.Exp.AddReal using (0≤add; expℝ-add-real)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Order using (pos*pos; ≈-<-respʳ)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Node using (l-neg; u-neg)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderLaws using (≈-<-resp; <-neg)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLe using
  (≤ℝ-refl; <⇒≤ℝ; ≤ℝ-resp-≈; <-≤ℝ-trans; ≤ℝ-self-add)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using
  (recipℝ-cong; recipℝ-mul; recipℝ-pos; recipℝ-1)
open import Real.Interval.RecipOrder using
  (recipℝ-antitone; recipℝ-≤-1; recipℝ-pos-irr; recipℝ-strict-antitone-of)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Negation reverses the non-strict order
--
-- 取负反转非严格序

-- Negation on the rationals is applied backwards: from -a < -b one reads
-- b < a, because two negations cancel.
--
-- 有理数上的取负要反过来用：由 -a < -b 读出 b < a，因为两次取负相消。
neg-lt-neg : {a b : ℚ} → - a < - b → b < a
neg-lt-neg {a} {b} h =
  subst₂ _<_ (neg-involutive b) (neg-involutive a) (neg-antimono-< h)

-- Negation reverses the non-strict order of reals. A witness that negℝ x
-- lies below negℝ y unwinds at a level to a witness that y lies below x,
-- the endpoints being the lower and upper bounds of the negated cuts.
--
-- 取负反转实数的非严格序。negℝ x 低于 negℝ y 的见证在某层展开，即为 y 低于
-- x 的见证，两个端点分别是取负之后割的下界与上界。
negℝ-antitone : (x y : RealI) → x ≤ℝ y → negℝ y ≤ℝ negℝ x
negℝ-antitone x y x≤y (n , h) =
  x≤y (n , neg-lt-neg (subst₂ _<_ (u-neg x n) (l-neg y n) h))

------------------------------------------------------------------------
-- The reciprocal of the exponential
--
-- 指数之倒数

-- An exponential of at least one has a reciprocal of at most one, stated
-- with the positivity witness that the library corollary produces.
--
-- 不小于一的指数，其倒数不大于一；正性见证取库中该推论所产出的那一个。
expInv-≤-one-raw :
  (a : RealI) (0≤a : 0ℝ ≤ℝ a) (1≤a : 1ℝ ≤ℝ expℝ a 0≤a) →
  recipℝ (expℝ a 0≤a) (<-≤ℝ-trans 0ℝ<ℝ1ℝ 1≤a) ≤ℝ 1ℝ
expInv-≤-one-raw a 0≤a 1≤a = recipℝ-≤-1 (expℝ a 0≤a) 1≤a

-- An exponential of at least one has a reciprocal of at most one.
--
-- 不小于一的指数，其倒数不大于一。
expInv-≤-one :
  (a : RealI) (0≤a : 0ℝ ≤ℝ a) (1≤a : 1ℝ ≤ℝ expℝ a 0≤a) →
  expInv a 0≤a ≤ℝ 1ℝ
expInv-≤-one a 0≤a 1≤a =
  ≤ℝ-resp-≈
    (≈ℝ-sym (recipℝ-pos-irr (expℝ a 0≤a) (expℝ-pos a 0≤a)
      (<-≤ℝ-trans 0ℝ<ℝ1ℝ 1≤a)))
    ≈ℝ-refl
    (expInv-≤-one-raw a 0≤a 1≤a)

-- The reciprocal of the exponential is antitone on the non-negative half,
-- stated with the positivity witness that the library lemma produces.
--
-- 指数之倒数在非负半轴上反单调；正性见证取库中该引理所产出的那一个。
expInv-mono-raw :
  (a b : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤b : 0ℝ ≤ℝ b) (a≤b : a ≤ℝ b) →
  recipℝ (expℝ b 0≤b)
    (<-≤ℝ-trans (expℝ-pos a 0≤a) (expℝ-mono a b 0≤a 0≤b a≤b))
    ≤ℝ recipℝ (expℝ a 0≤a) (expℝ-pos a 0≤a)
expInv-mono-raw a b 0≤a 0≤b a≤b =
  recipℝ-antitone (expℝ a 0≤a) (expℝ b 0≤b)
    (expℝ-pos a 0≤a) (expℝ-mono a b 0≤a 0≤b a≤b)

-- The reciprocal of the exponential is antitone on the non-negative
-- half: a larger exponent means a smaller reciprocal.
--
-- 指数之倒数在非负半轴上反单调：指数越大，倒数越小。
expInv-mono :
  (a b : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤b : 0ℝ ≤ℝ b) → a ≤ℝ b →
  expInv b 0≤b ≤ℝ expInv a 0≤a
expInv-mono a b 0≤a 0≤b a≤b =
  ≤ℝ-resp-≈
    (≈ℝ-sym (recipℝ-pos-irr (expℝ b 0≤b) (expℝ-pos b 0≤b)
      (<-≤ℝ-trans (expℝ-pos a 0≤a) (expℝ-mono a b 0≤a 0≤b a≤b))))
    ≈ℝ-refl
    (expInv-mono-raw a b 0≤a 0≤b a≤b)

------------------------------------------------------------------------
-- The signed exponential
--
-- 带符号的指数

-- The exponential of a real, given the sign of the argument: on the
-- non-negative half it is the cut, on the negative half it is the
-- reciprocal of the cut at the negated argument. The sign is data rather
-- than a test, as for the signed reciprocal, because the order of the
-- reals is not decidable.
--
-- 给定自变量符号的指数：非负半轴取割，负半轴取取负之后割的倒数。符号作为数据
-- 传入而不是被判定的条件，与带符号倒数一致，因为实数序不可判定。
expℝ' : (x : RealI) → (0ℝ ≤ℝ x) ⊎ (x <ℝ 0ℝ) → RealI
expℝ' x (inj₁ 0≤x) = expℝ x 0≤x
expℝ' x (inj₂ x<0) = expInv (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))

-- The signed exponential is positive on either half.
--
-- 带符号的指数在两支上皆为正。
expℝ'-pos : (x : RealI) (s : (0ℝ ≤ℝ x) ⊎ (x <ℝ 0ℝ)) →
  0ℝ <ℝ expℝ' x s
expℝ'-pos x (inj₁ 0≤x) = expℝ-pos x 0≤x
expℝ'-pos x (inj₂ x<0) =
  recipℝ-pos (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))
    (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))

-- The signed exponential is non-negative on either half.
--
-- 带符号的指数在两支上皆非负。
expℝ'-nonneg : (x : RealI) (s : (0ℝ ≤ℝ x) ⊎ (x <ℝ 0ℝ)) →
  0ℝ ≤ℝ expℝ' x s
expℝ'-nonneg x s = <⇒≤ℝ (expℝ'-pos x s)

-- The cut at the negated zero is one, whatever witness of negativity it is
-- handed; the only such witness is the one at zero, which is absurd, so
-- the statement is proved by transporting zero across the negation.
--
-- 取负之零处的割为一，无论交给它哪个负性见证。
expNeg-zero :
  (h : 0ℝ <ℝ 0ℝ) →
  expℝ (negℝ 0ℝ) (nonNeg-neg 0ℝ (<⇒≤ℝ h)) ≈ℝ 1ℝ
expNeg-zero h =
  ≈ℝ-trans
    (expℝ-cong (negℝ 0ℝ) 0ℝ (nonNeg-neg 0ℝ (<⇒≤ℝ h)) (≤ℝ-refl {0ℝ})
      negℝ-0ℝ)
    expℝ-zero

-- The signed exponential at zero is one on either half.
--
-- 带符号的指数在零处为一，两支皆是。
expℝ'-zero : (s : (0ℝ ≤ℝ 0ℝ) ⊎ (0ℝ <ℝ 0ℝ)) → expℝ' 0ℝ s ≈ℝ 1ℝ
expℝ'-zero (inj₁ 0≤0) =
  ≈ℝ-trans (expℝ-cong 0ℝ 0ℝ 0≤0 (≤ℝ-refl {0ℝ}) ≈ℝ-refl) expℝ-zero
expℝ'-zero (inj₂ 0<0) =
  beginℝ
    expInv (negℝ 0ℝ) (nonNeg-neg 0ℝ (<⇒≤ℝ 0<0))
      ≈ℝ⟨ recipℝ-cong (expℝ (negℝ 0ℝ) (nonNeg-neg 0ℝ (<⇒≤ℝ 0<0)))
             (expℝ 0ℝ (≤ℝ-refl {0ℝ}))
             (expℝ-pos (negℝ 0ℝ) (nonNeg-neg 0ℝ (<⇒≤ℝ 0<0)))
             (expℝ-pos 0ℝ (≤ℝ-refl {0ℝ}))
             (≈ℝ-trans (expNeg-zero 0<0) (≈ℝ-sym expℝ-zero)) ⟩
    recipℝ (expℝ 0ℝ (≤ℝ-refl {0ℝ})) (expℝ-pos 0ℝ (≤ℝ-refl {0ℝ}))
      ≈ℝ⟨ recipℝ-cong (expℝ 0ℝ (≤ℝ-refl {0ℝ})) 1ℝ
             (expℝ-pos 0ℝ (≤ℝ-refl {0ℝ})) 0ℝ<ℝ1ℝ expℝ-zero ⟩
    recipℝ 1ℝ 0ℝ<ℝ1ℝ
      ≈ℝ⟨ recipℝ-1 ⟩
    1ℝ ∎ℝ

------------------------------------------------------------------------
-- The order witness does not change the value
--
-- 序见证不影响取值

-- Two witnesses of the same non-negativity give the same cut: the cut is
-- built from the point, the witness only restricts the partial sums.
--
-- 同一非负性的两个见证给出同一个割：割由点构造，见证只限制部分和。
expℝ-same : (a : RealI) (p q : 0ℝ ≤ℝ a) → expℝ a p ≈ℝ expℝ a q
expℝ-same a p q = expℝ-cong a a p q ≈ℝ-refl

-- The same on the negative half, where the value is the reciprocal of the
-- cut at the negated point.
--
-- 负半轴上的同一性：该处的值是取负后割的倒数。
expInv-same : (a : RealI) (p q : 0ℝ ≤ℝ a) → expInv a p ≈ℝ expInv a q
expInv-same a p q =
  recipℝ-cong (expℝ a p) (expℝ a q) (expℝ-pos a p) (expℝ-pos a q)
    (expℝ-same a p q)

------------------------------------------------------------------------
-- Monotonicity across both halves
--
-- 跨两半的单调性

-- The signed exponential is monotone: on the non-negative half this is
-- monotonicity of the cut, on the negative half the reciprocal reverses
-- the order of the negated arguments and the two reversals cancel. A
-- non-negative left end against a negative right end is excluded by the
-- assumed order, and the remaining mixed case has one side at most one
-- and the other at least one.
--
-- 带符号的指数单调：非负半轴上即割的单调性；负半轴上倒数反转取负后的序，两次
-- 反转相消。非负的左端对负的右端为所设之序所排除，剩下的混合情形一支不超出一、
-- 另一支不小于一。
expℝ'-mono :
  (x y : RealI) (sx : (0ℝ ≤ℝ x) ⊎ (x <ℝ 0ℝ))
  (sy : (0ℝ ≤ℝ y) ⊎ (y <ℝ 0ℝ)) → x ≤ℝ y →
  expℝ' x sx ≤ℝ expℝ' y sy
expℝ'-mono x y (inj₁ 0≤x) (inj₁ 0≤y) x≤y =
  expℝ-mono x y 0≤x 0≤y x≤y
expℝ'-mono x y (inj₁ 0≤x) (inj₂ y<0) x≤y _ =
  x≤y (<-≤ℝ-trans y<0 0≤x)
expℝ'-mono x y (inj₂ x<0) (inj₁ 0≤y) x≤y =
  ≤ℝ-trans
    (expInv-≤-one (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))
      (expℝ-ge-one (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))))
    (expℝ-ge-one y 0≤y)
expℝ'-mono x y (inj₂ x<0) (inj₂ y<0) x≤y =
  expInv-mono (negℝ y) (negℝ x)
    (nonNeg-neg y (<⇒≤ℝ y<0))
    (nonNeg-neg x (<⇒≤ℝ x<0))
    (negℝ-antitone x y x≤y)

------------------------------------------------------------------------
-- Additivity on the negative half
--
-- 负半轴上的加法律

-- A negative argument has a positive negation: negation reverses the
-- strict order and the negated zero is zero.
--
-- 负的自变量其取负为正：取负反转严格序，取负之零即为零。
0<-negℝ : (x : RealI) → x <ℝ 0ℝ → 0ℝ <ℝ negℝ x
0<-negℝ x x<0 = ≈-<-resp negℝ-0ℝ (<-neg x 0ℝ x<0)

-- Two negative arguments have a negative sum: the negation of the sum is
-- the sum of the negations, which is positive, and negation reverses the
-- strict order.
--
-- 两个负的自变量之和为负：和的取负等于取负之和，后者为正，而取负反转严格序。
sum-neg : (x y : RealI) → x <ℝ 0ℝ → y <ℝ 0ℝ → x +ℝ y <ℝ 0ℝ
sum-neg x y x<0 y<0 =
  ≈-<-resp (negℝ-negℝ (x +ℝ y))
    (≈-<-respʳ negℝ-0ℝ
      (<-neg 0ℝ (negℝ (x +ℝ y))
        (≈-<-respʳ (≈ℝ-sym (negℝ-+-distrib x y))
          (<-≤ℝ-trans (0<-negℝ x x<0)
            (≤ℝ-self-add (negℝ x) (negℝ y)
              (<⇒≤ℝ (0<-negℝ y y<0)))))))

-- The reciprocal of the exponential of a sum of non-negative arguments
-- splits into a product of reciprocals: additivity on the non-negative
-- half turns the cut of the sum into a product of cuts, and the reciprocal
-- of a product is the product of the reciprocals.
--
-- 非负自变量之和处指数的倒数分成倒数之积：非负半轴上的加法律把和处的割变成割之
-- 积，而乘积的倒数等于倒数之积。
recipℝ-exp-add :
  (a b : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤b : 0ℝ ≤ℝ b) →
  recipℝ (expℝ (a +ℝ b) (0≤add a b 0≤a 0≤b))
    (expℝ-pos (a +ℝ b) (0≤add a b 0≤a 0≤b))
  ≈ℝ recipℝ (expℝ a 0≤a) (expℝ-pos a 0≤a)
     *ℝ recipℝ (expℝ b 0≤b) (expℝ-pos b 0≤b)
recipℝ-exp-add a b 0≤a 0≤b =
  beginℝ
    recipℝ (expℝ (a +ℝ b) (0≤add a b 0≤a 0≤b))
      (expℝ-pos (a +ℝ b) (0≤add a b 0≤a 0≤b))
      ≈ℝ⟨ recipℝ-cong (expℝ (a +ℝ b) (0≤add a b 0≤a 0≤b))
             (expℝ a 0≤a *ℝ expℝ b 0≤b)
             (expℝ-pos (a +ℝ b) (0≤add a b 0≤a 0≤b))
             (pos*pos (expℝ a 0≤a) (expℝ b 0≤b)
               (expℝ-pos a 0≤a) (expℝ-pos b 0≤b))
             (expℝ-add-real a 0≤a b 0≤b) ⟩
    recipℝ (expℝ a 0≤a *ℝ expℝ b 0≤b)
      (pos*pos (expℝ a 0≤a) (expℝ b 0≤b)
        (expℝ-pos a 0≤a) (expℝ-pos b 0≤b))
      ≈ℝ⟨ recipℝ-mul (expℝ a 0≤a) (expℝ b 0≤b)
             (expℝ-pos a 0≤a) (expℝ-pos b 0≤b) ⟩
    recipℝ (expℝ a 0≤a) (expℝ-pos a 0≤a)
      *ℝ recipℝ (expℝ b 0≤b) (expℝ-pos b 0≤b) ∎ℝ

-- The exponential is multiplicative on the non-negative half: this is
-- additivity of the cut, read at the signed interface.
--
-- 指数在非负半轴上乘性成立：这就是割的加法律在读作带符号接口时的样子。
expℝ'-add-nonneg :
  (x y : RealI) (0≤x : 0ℝ ≤ℝ x) (0≤y : 0ℝ ≤ℝ y) →
  expℝ' (x +ℝ y) (inj₁ (0≤add x y 0≤x 0≤y)) ≈ℝ
  expℝ' x (inj₁ 0≤x) *ℝ expℝ' y (inj₁ 0≤y)
expℝ'-add-nonneg x y 0≤x 0≤y = expℝ-add-real x 0≤x y 0≤y

-- The exponential is multiplicative on the negative half: both arguments
-- are negated, additivity applies to the non-negative negations, and the
-- two reciprocals involved are the values of the exponential at the
-- original arguments.
--
-- 指数在负半轴上乘性成立：两个自变量取负后为非负，加法律施于取负后的和，所涉的
-- 两个倒数正是指数在原自变量处的取值。
expℝ'-add-neg :
  (x y : RealI) (x<0 : x <ℝ 0ℝ) (y<0 : y <ℝ 0ℝ) →
  expℝ' (x +ℝ y) (inj₂ (sum-neg x y x<0 y<0)) ≈ℝ
  expℝ' x (inj₂ x<0) *ℝ expℝ' y (inj₂ y<0)
expℝ'-add-neg x y x<0 y<0 =
  beginℝ
    expInv (negℝ (x +ℝ y))
      (nonNeg-neg (x +ℝ y) (<⇒≤ℝ (sum-neg x y x<0 y<0)))
      ≈ℝ⟨ recipℝ-cong
             (expℝ (negℝ (x +ℝ y))
               (nonNeg-neg (x +ℝ y) (<⇒≤ℝ (sum-neg x y x<0 y<0))))
             (expℝ (negℝ x +ℝ negℝ y)
               (0≤add (negℝ x) (negℝ y)
                 (nonNeg-neg x (<⇒≤ℝ x<0))
                 (nonNeg-neg y (<⇒≤ℝ y<0))))
             (expℝ-pos (negℝ (x +ℝ y))
               (nonNeg-neg (x +ℝ y) (<⇒≤ℝ (sum-neg x y x<0 y<0))))
             (expℝ-pos (negℝ x +ℝ negℝ y)
               (0≤add (negℝ x) (negℝ y)
                 (nonNeg-neg x (<⇒≤ℝ x<0))
                 (nonNeg-neg y (<⇒≤ℝ y<0))))
             (expℝ-cong (negℝ (x +ℝ y)) (negℝ x +ℝ negℝ y)
               (nonNeg-neg (x +ℝ y) (<⇒≤ℝ (sum-neg x y x<0 y<0)))
               (0≤add (negℝ x) (negℝ y)
                 (nonNeg-neg x (<⇒≤ℝ x<0))
                 (nonNeg-neg y (<⇒≤ℝ y<0)))
               (negℝ-+-distrib x y)) ⟩
    expInv (negℝ x +ℝ negℝ y)
      (0≤add (negℝ x) (negℝ y)
        (nonNeg-neg x (<⇒≤ℝ x<0))
        (nonNeg-neg y (<⇒≤ℝ y<0)))
      ≈ℝ⟨ recipℝ-exp-add (negℝ x) (negℝ y)
             (nonNeg-neg x (<⇒≤ℝ x<0))
             (nonNeg-neg y (<⇒≤ℝ y<0)) ⟩
    expInv (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0))
      *ℝ expInv (negℝ y) (nonNeg-neg y (<⇒≤ℝ y<0)) ∎ℝ

------------------------------------------------------------------------
-- Strict monotonicity on the whole line
--
-- 全直线上的严格单调

-- The exponential is strictly increasing on the whole line: the two
-- non-negative halves use strict monotonicity of the cut and of the
-- reciprocal, the non-negative-left-negative-right case is excluded by
-- the assumed order, and the remaining mixed case puts a value below one
-- against a value of at least one.
--
-- 指数在全直线上严格递增：两个非负半轴分别用割与倒数的严格单调性，非负的左端对
-- 负的右端为所设之序所排除，剩下的混合情形是一支小于一、另一支不小于一。
expℝ'-strict-mono :
  (x y : RealI) (sx : (0ℝ ≤ℝ x) ⊎ (x <ℝ 0ℝ))
  (sy : (0ℝ ≤ℝ y) ⊎ (y <ℝ 0ℝ)) → x <ℝ y →
  expℝ' x sx <ℝ expℝ' y sy
expℝ'-strict-mono x y (inj₁ 0≤x) (inj₁ 0≤y) x<y =
  expℝ-strict-mono x y 0≤x 0≤y x<y
expℝ'-strict-mono x y (inj₁ 0≤x) (inj₂ y<0) x<y =
  ⊥-elim (0≤x (<-trans x<y y<0))
expℝ'-strict-mono x y (inj₂ x<0) (inj₁ 0≤y) x<y =
  <-≤ℝ-trans
    (≈-<-respʳ recipℝ-1
      (recipℝ-strict-antitone-of 1ℝ
        (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))
        0ℝ<ℝ1ℝ
        (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))
        (≈-<-resp expℝ-zero
          (expℝ-strict-mono 0ℝ (negℝ x) (≤ℝ-refl {0ℝ})
            (nonNeg-neg x (<⇒≤ℝ x<0))
            (0<-negℝ x x<0)))))
    (expℝ-ge-one y 0≤y)
expℝ'-strict-mono x y (inj₂ x<0) (inj₂ y<0) x<y =
  recipℝ-strict-antitone-of
    (expℝ (negℝ y) (nonNeg-neg y (<⇒≤ℝ y<0)))
    (expℝ (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))
    (expℝ-pos (negℝ y) (nonNeg-neg y (<⇒≤ℝ y<0)))
    (expℝ-pos (negℝ x) (nonNeg-neg x (<⇒≤ℝ x<0)))
    (expℝ-strict-mono (negℝ y) (negℝ x)
      (nonNeg-neg y (<⇒≤ℝ y<0))
      (nonNeg-neg x (<⇒≤ℝ x<0))
      (<-neg x y x<y))
