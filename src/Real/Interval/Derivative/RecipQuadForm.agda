------------------------------------------------------------------------
-- The closed form of the quadratic reciprocal's second derivative
--
-- 二次式倒数二阶导数的闭式
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.RecipQuadForm where

open import Real.Interval using (RealI)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; +ℝ-identityˡ; negℝ-negℝ; x-ℝx)
open import Real.Interval.Derivative.Pow using (nℝ; nℝ-add; nℝ-mul; pslope)
open import Real.Interval.Derivative.RecipQuad using
  (quad-inv; quad-inv-pow; quad-recip-body; quad-second-value;
   quad-g-pos; recip-quad-has-deriv; recip-quad-second)
open import Real.Interval.Derivative.Laws using (deriv-cong)
open import Real.Interval.Derivative.Second using
  (HasDeriv; second-deriv-of; two-sum)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using
  (*ℝ-assoc; *ℝ-comm; *ℝ-identityˡ; *ℝ-identityʳ; *ℝ-distribˡ-+; *ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using (+ℝ-cong; *ℝ-neg; negℝ-*ℝ; ≈-neg)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.Pow using (_^ℝ_; ^ℝ-one; ^ℝ-two)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Products the closed form reads
--
-- 闭式所读的乘积

-- The reciprocal times the quadratic is one at the point.
--
-- 倒数与二次式在一点处的乘积为 1。
quad-inv-g :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  quad-inv c 0<c x 0≤x *ℝ (x ^ℝ 2 +ℝ c) ≈ℝ 1ℝ
quad-inv-g c 0<c x 0≤x =
  ≈ℝ-trans (*ℝ-comm (quad-inv c 0<c x 0≤x) (x ^ℝ 2 +ℝ c))
    (*ℝ-inverse-pos (x ^ℝ 2 +ℝ c) (quad-g-pos c x 0<c 0≤x))

-- Three reciprocal factors against the quadratic collapse to the squared
-- reciprocal.
--
-- 三个倒数因子乘上二次式收为倒数平方。
quad-cube-fold :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  quad-inv c 0<c x 0≤x
    *ℝ (quad-inv c 0<c x 0≤x
          *ℝ (quad-inv c 0<c x 0≤x *ℝ (x ^ℝ 2 +ℝ c)))
  ≈ℝ quad-inv-pow c 0<c 1 x 0≤x
quad-cube-fold c 0<c x 0≤x =
  beginℝ
    quad-inv c 0<c x 0≤x
      *ℝ (quad-inv c 0<c x 0≤x
            *ℝ (quad-inv c 0<c x 0≤x *ℝ (x ^ℝ 2 +ℝ c)))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-cong ≈ℝ-refl (quad-inv-g c 0<c x 0≤x)) ⟩
    quad-inv c 0<c x 0≤x *ℝ (quad-inv c 0<c x 0≤x *ℝ 1ℝ)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-identityʳ (quad-inv c 0<c x 0≤x)) ⟩
    quad-inv c 0<c x 0≤x *ℝ quad-inv c 0<c x 0≤x
    ∎ℝ

-- Doubling a term is multiplying it by two.
--
-- 一个项加倍即乘以二。
quad-double : (z : RealI) → z +ℝ z ≈ℝ nℝ 2 *ℝ z
quad-double z =
  beginℝ
    z +ℝ z
      ≈ℝ⟨ +ℝ-cong (≈ℝ-sym (*ℝ-identityˡ z)) (≈ℝ-sym (*ℝ-identityˡ z)) ⟩
    (1ℝ *ℝ z) +ℝ (1ℝ *ℝ z)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribʳ-+ z 1ℝ 1ℝ) ⟩
    (1ℝ +ℝ 1ℝ) *ℝ z
      ≈ℝ⟨ *ℝ-cong two-sum ≈ℝ-refl ⟩
    nℝ 2 *ℝ z
    ∎ℝ

-- Pulling a factor out of a product keeps the product.
--
-- 把因子提到乘积之外，乘积不变。
quad-pull : (w n z : RealI) → w *ℝ (n *ℝ z) ≈ℝ n *ℝ (w *ℝ z)
quad-pull w n z =
  beginℝ
    w *ℝ (n *ℝ z)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc w n z) ⟩
    (w *ℝ n) *ℝ z
      ≈ℝ⟨ *ℝ-cong (*ℝ-comm w n) ≈ℝ-refl ⟩
    (n *ℝ w) *ℝ z
      ≈ℝ⟨ *ℝ-assoc n w z ⟩
    n *ℝ (w *ℝ z)
    ∎ℝ

-- Two negated products merge into one negation.
--
-- 两个取负的乘积合并为一个负号。
quad-neg-pair : (u v : RealI) →
  u *ℝ negℝ v +ℝ u *ℝ negℝ v ≈ℝ negℝ (u *ℝ v +ℝ u *ℝ v)
quad-neg-pair u v =
  ≈ℝ-trans (+ℝ-cong (*ℝ-neg u v) (*ℝ-neg u v))
    (≈ℝ-sym (negℝ-+-distrib (u *ℝ v) (u *ℝ v)))

-- The slope's square is four times the square.
--
-- 斜率的平方是平方的四倍。
quad-slope-sq : (x : RealI) →
  pslope x 1 *ℝ pslope x 1 ≈ℝ nℝ 4 *ℝ (x ^ℝ 2)
quad-slope-sq x =
  beginℝ
    (nℝ 2 *ℝ (x ^ℝ 1)) *ℝ (nℝ 2 *ℝ (x ^ℝ 1))
      ≈ℝ⟨ *ℝ-cong (*ℝ-cong ≈ℝ-refl (^ℝ-one x)) (*ℝ-cong ≈ℝ-refl (^ℝ-one x)) ⟩
    (nℝ 2 *ℝ x) *ℝ (nℝ 2 *ℝ x)
      ≈ℝ⟨ *ℝ-assoc (nℝ 2) x (nℝ 2 *ℝ x) ⟩
    nℝ 2 *ℝ (x *ℝ (nℝ 2 *ℝ x))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (≈ℝ-sym (*ℝ-assoc x (nℝ 2) x)) ⟩
    nℝ 2 *ℝ ((x *ℝ nℝ 2) *ℝ x)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-cong (*ℝ-comm x (nℝ 2)) ≈ℝ-refl) ⟩
    nℝ 2 *ℝ ((nℝ 2 *ℝ x) *ℝ x)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-assoc (nℝ 2) x x) ⟩
    nℝ 2 *ℝ (nℝ 2 *ℝ (x *ℝ x))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (nℝ 2) (nℝ 2) (x *ℝ x)) ⟩
    (nℝ 2 *ℝ nℝ 2) *ℝ (x *ℝ x)
      ≈ℝ⟨ *ℝ-cong (≈ℝ-sym (nℝ-mul 2 2)) (≈ℝ-sym (^ℝ-two x)) ⟩
    nℝ 4 *ℝ (x ^ℝ 2)
    ∎ℝ

-- The reciprocal times its own slope body is the slope times the cube.
--
-- 倒数乘自身的斜率体，得斜率乘立方。
quad-body-shift :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  pslope x 1 *ℝ (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
  ≈ℝ pslope x 1 *ℝ (pslope x 1 *ℝ quad-inv-pow c 0<c 2 x 0≤x)
quad-body-shift c 0<c x 0≤x =
  *ℝ-cong ≈ℝ-refl
    (beginℝ
       quad-inv c 0<c x 0≤x
         *ℝ (pslope x 1 *ℝ quad-inv-pow c 0<c 1 x 0≤x)
         ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (quad-inv c 0<c x 0≤x) (pslope x 1)
               (quad-inv-pow c 0<c 1 x 0≤x)) ⟩
       (quad-inv c 0<c x 0≤x *ℝ pslope x 1) *ℝ quad-inv-pow c 0<c 1 x 0≤x
         ≈ℝ⟨ *ℝ-cong (*ℝ-comm (quad-inv c 0<c x 0≤x) (pslope x 1)) ≈ℝ-refl ⟩
       (pslope x 1 *ℝ quad-inv c 0<c x 0≤x) *ℝ quad-inv-pow c 0<c 1 x 0≤x
         ≈ℝ⟨ *ℝ-assoc (pslope x 1) (quad-inv c 0<c x 0≤x)
               (quad-inv-pow c 0<c 1 x 0≤x) ⟩
       pslope x 1 *ℝ (quad-inv c 0<c x 0≤x *ℝ quad-inv-pow c 0<c 1 x 0≤x)
       ∎ℝ)

------------------------------------------------------------------------
-- The natural form of the value
--
-- 取值的自然形态

-- The value is twice the slope's square against the cube, less twice the
-- squared reciprocal.
--
-- 取值为两倍斜率平方乘立方，减去两倍倒数平方。
quad-value-natural :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  quad-second-value c 0<c x 0≤x
  ≈ℝ nℝ 2 *ℝ (pslope x 1 *ℝ (pslope x 1 *ℝ quad-inv-pow c 0<c 2 x 0≤x))
     -ℝ nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x
quad-value-natural c 0<c x 0≤x =
  beginℝ
    negℝ (pslope x 1
            *ℝ (quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x))
                +ℝ quad-inv c 0<c x 0≤x *ℝ (negℝ (quad-recip-body c 0<c x 0≤x)))
          +ℝ quad-inv-pow c 0<c 1 x 0≤x *ℝ nℝ 2)
      ≈ℝ⟨ ≈-neg
            (+ℝ-cong
              (≈ℝ-trans
                (*ℝ-cong ≈ℝ-refl
                  (quad-neg-pair (quad-inv c 0<c x 0≤x)
                    (quad-recip-body c 0<c x 0≤x)))
                (*ℝ-neg (pslope x 1)
                  (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x
                   +ℝ quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)))
              ≈ℝ-refl) ⟩
    negℝ (negℝ (pslope x 1
                  *ℝ (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x
                      +ℝ quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x))
            +ℝ quad-inv-pow c 0<c 1 x 0≤x *ℝ nℝ 2)
      ≈ℝ⟨ negℝ-+-distrib
            (negℝ (pslope x 1
                     *ℝ (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x
                         +ℝ quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)))
            (quad-inv-pow c 0<c 1 x 0≤x *ℝ nℝ 2) ⟩
    negℝ (negℝ (pslope x 1
                  *ℝ (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x
                      +ℝ quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)))
      +ℝ negℝ (quad-inv-pow c 0<c 1 x 0≤x *ℝ nℝ 2)
      ≈ℝ⟨ +ℝ-cong
            (negℝ-negℝ (pslope x 1
              *ℝ (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x
                  +ℝ quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)))
            (≈-neg (*ℝ-comm (quad-inv-pow c 0<c 1 x 0≤x) (nℝ 2))) ⟩
    pslope x 1
      *ℝ (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x
          +ℝ quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)
      +ℝ negℝ (nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x)
      ≈ℝ⟨ +ℝ-cong
            (≈ℝ-trans
              (*ℝ-cong ≈ℝ-refl
                (quad-double (quad-inv c 0<c x 0≤x
                  *ℝ quad-recip-body c 0<c x 0≤x)))
              (quad-pull (pslope x 1) (nℝ 2)
                (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x)))
            ≈ℝ-refl ⟩
    nℝ 2 *ℝ (pslope x 1
               *ℝ (quad-inv c 0<c x 0≤x *ℝ quad-recip-body c 0<c x 0≤x))
      +ℝ negℝ (nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x)
      ≈ℝ⟨ +ℝ-cong (*ℝ-cong ≈ℝ-refl (quad-body-shift c 0<c x 0≤x)) ≈ℝ-refl ⟩
    nℝ 2 *ℝ (pslope x 1 *ℝ (pslope x 1 *ℝ quad-inv-pow c 0<c 2 x 0≤x))
      +ℝ negℝ (nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x)
    ∎ℝ

-- Twice the slope's square against the cube is eight squares against it.
--
-- 两倍斜率平方乘立方，即八倍平方乘立方。
quad-mag-shift :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  nℝ 2 *ℝ (pslope x 1 *ℝ (pslope x 1 *ℝ quad-inv-pow c 0<c 2 x 0≤x))
  ≈ℝ (nℝ 8 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
quad-mag-shift c 0<c x 0≤x =
  beginℝ
    nℝ 2 *ℝ (pslope x 1 *ℝ (pslope x 1 *ℝ quad-inv-pow c 0<c 2 x 0≤x))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (≈ℝ-sym (*ℝ-assoc (pslope x 1) (pslope x 1)
              (quad-inv-pow c 0<c 2 x 0≤x))) ⟩
    nℝ 2 *ℝ ((pslope x 1 *ℝ pslope x 1) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (*ℝ-cong (quad-slope-sq x) ≈ℝ-refl) ⟩
    nℝ 2 *ℝ ((nℝ 4 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc (nℝ 2) (nℝ 4 *ℝ (x ^ℝ 2))
            (quad-inv-pow c 0<c 2 x 0≤x)) ⟩
    (nℝ 2 *ℝ (nℝ 4 *ℝ (x ^ℝ 2))) *ℝ quad-inv-pow c 0<c 2 x 0≤x
      ≈ℝ⟨ *ℝ-cong (≈ℝ-sym (*ℝ-assoc (nℝ 2) (nℝ 4) (x ^ℝ 2))) ≈ℝ-refl ⟩
    ((nℝ 2 *ℝ nℝ 4) *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
      ≈ℝ⟨ *ℝ-cong (*ℝ-cong (≈ℝ-sym (nℝ-mul 2 4)) ≈ℝ-refl) ≈ℝ-refl ⟩
    (nℝ 8 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
    ∎ℝ

------------------------------------------------------------------------
-- Splitting the numeral eight
--
-- 拆分数字八

-- Eight is six plus two, also against a factor.
--
-- 八等于六加二，乘以因子亦然。
quad-eight-split : (x : RealI) →
  nℝ 8 *ℝ (x ^ℝ 2) ≈ℝ nℝ 6 *ℝ (x ^ℝ 2) +ℝ nℝ 2 *ℝ (x ^ℝ 2)
quad-eight-split x =
  beginℝ
    nℝ 8 *ℝ (x ^ℝ 2)
      ≈ℝ⟨ *ℝ-cong (nℝ-add 6 2) ≈ℝ-refl ⟩
    (nℝ 6 +ℝ nℝ 2) *ℝ (x ^ℝ 2)
      ≈ℝ⟨ *ℝ-distribʳ-+ (x ^ℝ 2) (nℝ 6) (nℝ 2) ⟩
    nℝ 6 *ℝ (x ^ℝ 2) +ℝ nℝ 2 *ℝ (x ^ℝ 2)
    ∎ℝ

-- The cube times the quadratic is the squared reciprocal.
--
-- 立方乘二次式即倒数平方。
quad-cube-g :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  quad-inv-pow c 0<c 2 x 0≤x *ℝ (x ^ℝ 2 +ℝ c)
  ≈ℝ quad-inv-pow c 0<c 1 x 0≤x
quad-cube-g c 0<c x 0≤x =
  beginℝ
    quad-inv-pow c 0<c 2 x 0≤x *ℝ (x ^ℝ 2 +ℝ c)
      ≈ℝ⟨ *ℝ-assoc (quad-inv c 0<c x 0≤x) (quad-inv-pow c 0<c 1 x 0≤x)
            (x ^ℝ 2 +ℝ c) ⟩
    quad-inv c 0<c x 0≤x
      *ℝ (quad-inv-pow c 0<c 1 x 0≤x *ℝ (x ^ℝ 2 +ℝ c))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
            (*ℝ-assoc (quad-inv c 0<c x 0≤x) (quad-inv c 0<c x 0≤x)
              (x ^ℝ 2 +ℝ c)) ⟩
    quad-inv c 0<c x 0≤x
      *ℝ (quad-inv c 0<c x 0≤x
            *ℝ (quad-inv c 0<c x 0≤x *ℝ (x ^ℝ 2 +ℝ c)))
      ≈ℝ⟨ quad-cube-fold c 0<c x 0≤x ⟩
    quad-inv-pow c 0<c 1 x 0≤x
    ∎ℝ

-- The square and the constant times the cube add up to the squared
-- reciprocal.
--
-- 平方与常数乘立方相加得倒数平方。
quad-sq-plus :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  (x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x
    +ℝ c *ℝ quad-inv-pow c 0<c 2 x 0≤x
  ≈ℝ quad-inv-pow c 0<c 1 x 0≤x
quad-sq-plus c 0<c x 0≤x =
  beginℝ
    (x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x
      +ℝ c *ℝ quad-inv-pow c 0<c 2 x 0≤x
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribʳ-+ (quad-inv-pow c 0<c 2 x 0≤x)
            (x ^ℝ 2) c) ⟩
    (x ^ℝ 2 +ℝ c) *ℝ quad-inv-pow c 0<c 2 x 0≤x
      ≈ℝ⟨ *ℝ-comm (x ^ℝ 2 +ℝ c) (quad-inv-pow c 0<c 2 x 0≤x) ⟩
    quad-inv-pow c 0<c 2 x 0≤x *ℝ (x ^ℝ 2 +ℝ c)
      ≈ℝ⟨ quad-cube-g c 0<c x 0≤x ⟩
    quad-inv-pow c 0<c 1 x 0≤x
    ∎ℝ

-- Twice the two products is twice the squared reciprocal.
--
-- 两倍那两个乘积，即两倍倒数平方。
quad-two-fold :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
    +ℝ nℝ 2 *ℝ (c *ℝ quad-inv-pow c 0<c 2 x 0≤x)
  ≈ℝ nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x
quad-two-fold c 0<c x 0≤x =
  beginℝ
    nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
      +ℝ nℝ 2 *ℝ (c *ℝ quad-inv-pow c 0<c 2 x 0≤x)
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribˡ-+ (nℝ 2)
            ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
            (c *ℝ quad-inv-pow c 0<c 2 x 0≤x)) ⟩
    nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x
             +ℝ c *ℝ quad-inv-pow c 0<c 2 x 0≤x)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (quad-sq-plus c 0<c x 0≤x) ⟩
    nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x
    ∎ℝ

-- The square's share cancels the squared reciprocal, leaving the constant's.
--
-- 平方那一份消去倒数平方，剩下常数那一份。
quad-cancel :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
    -ℝ nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x
  ≈ℝ negℝ (nℝ 2 *ℝ (c *ℝ quad-inv-pow c 0<c 2 x 0≤x))
quad-cancel c 0<c x 0≤x =
  beginℝ
    nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
      -ℝ nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl
            (≈-neg (≈ℝ-sym (quad-two-fold c 0<c x 0≤x))) ⟩
    nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
      +ℝ negℝ (nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
               +ℝ nℝ 2 *ℝ (c *ℝ quad-inv-pow c 0<c 2 x 0≤x))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl
            (negℝ-+-distrib
              (nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x))
              (nℝ 2 *ℝ (c *ℝ quad-inv-pow c 0<c 2 x 0≤x))) ⟩
    nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
      +ℝ (negℝ (nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x))
          +ℝ negℝ (nℝ 2 *ℝ (c *ℝ quad-inv-pow c 0<c 2 x 0≤x)))
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc
            (nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x))
            (negℝ (nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x)))
            (negℝ (nℝ 2 *ℝ (c *ℝ quad-inv-pow c 0<c 2 x 0≤x)))) ⟩
    (nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
       +ℝ negℝ (nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x)))
      +ℝ negℝ (nℝ 2 *ℝ (c *ℝ quad-inv-pow c 0<c 2 x 0≤x))
      ≈ℝ⟨ +ℝ-cong
            (x-ℝx (nℝ 2 *ℝ ((x ^ℝ 2) *ℝ quad-inv-pow c 0<c 2 x 0≤x)))
            ≈ℝ-refl ⟩
    0ℝ +ℝ negℝ (nℝ 2 *ℝ (c *ℝ quad-inv-pow c 0<c 2 x 0≤x))
      ≈ℝ⟨ +ℝ-identityˡ (negℝ (nℝ 2 *ℝ (c *ℝ quad-inv-pow c 0<c 2 x 0≤x))) ⟩
    negℝ (nℝ 2 *ℝ (c *ℝ quad-inv-pow c 0<c 2 x 0≤x))
    ∎ℝ

------------------------------------------------------------------------
-- The closed form
--
-- 闭式

-- Eight squares against the cube, less twice the squared reciprocal, is six
-- squares less twice the constant, all against the cube.
--
-- 八倍平方乘立方减去两倍倒数平方，即六倍平方减去两倍常数，再乘立方。
quad-mag-diff :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  (nℝ 8 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
    -ℝ nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x
  ≈ℝ (nℝ 6 *ℝ (x ^ℝ 2) -ℝ nℝ 2 *ℝ c) *ℝ quad-inv-pow c 0<c 2 x 0≤x
quad-mag-diff c 0<c x 0≤x =
  beginℝ
    (nℝ 8 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
      -ℝ nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x
      ≈ℝ⟨ +ℝ-cong (*ℝ-cong (quad-eight-split x) ≈ℝ-refl) ≈ℝ-refl ⟩
    ((nℝ 6 *ℝ (x ^ℝ 2) +ℝ nℝ 2 *ℝ (x ^ℝ 2))
       *ℝ quad-inv-pow c 0<c 2 x 0≤x)
      +ℝ negℝ (nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x)
      ≈ℝ⟨ +ℝ-cong
            (*ℝ-distribʳ-+ (quad-inv-pow c 0<c 2 x 0≤x)
              (nℝ 6 *ℝ (x ^ℝ 2)) (nℝ 2 *ℝ (x ^ℝ 2)))
            ≈ℝ-refl ⟩
    ((nℝ 6 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
       +ℝ (nℝ 2 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
      +ℝ negℝ (nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x)
      ≈ℝ⟨ +ℝ-assoc ((nℝ 6 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
            ((nℝ 2 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
            (negℝ (nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x)) ⟩
    (nℝ 6 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
      +ℝ ((nℝ 2 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
           +ℝ negℝ (nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl
            (≈ℝ-trans
              (+ℝ-cong
                (*ℝ-assoc (nℝ 2) (x ^ℝ 2)
                  (quad-inv-pow c 0<c 2 x 0≤x))
                ≈ℝ-refl)
              (quad-cancel c 0<c x 0≤x)) ⟩
    (nℝ 6 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
      +ℝ negℝ (nℝ 2 *ℝ (c *ℝ quad-inv-pow c 0<c 2 x 0≤x))
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl
            (≈-neg (≈ℝ-sym (*ℝ-assoc (nℝ 2) c
              (quad-inv-pow c 0<c 2 x 0≤x)))) ⟩
    (nℝ 6 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
      +ℝ negℝ ((nℝ 2 *ℝ c) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
      ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-*ℝ (nℝ 2 *ℝ c) (quad-inv-pow c 0<c 2 x 0≤x)) ⟩
    (nℝ 6 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
      +ℝ (negℝ (nℝ 2 *ℝ c)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribʳ-+ (quad-inv-pow c 0<c 2 x 0≤x)
            (nℝ 6 *ℝ (x ^ℝ 2)) (negℝ (nℝ 2 *ℝ c))) ⟩
    (nℝ 6 *ℝ (x ^ℝ 2) +ℝ negℝ (nℝ 2 *ℝ c)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
    ∎ℝ

-- The second derivative's value is the closed form.
--
-- 二阶导数取值为闭式。
quad-second-closed :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  quad-second-value c 0<c x 0≤x
  ≈ℝ (nℝ 6 *ℝ (x ^ℝ 2) -ℝ nℝ 2 *ℝ c) *ℝ quad-inv-pow c 0<c 2 x 0≤x
quad-second-closed c 0<c x 0≤x =
  beginℝ
    quad-second-value c 0<c x 0≤x
      ≈ℝ⟨ quad-value-natural c 0<c x 0≤x ⟩
    nℝ 2 *ℝ (pslope x 1 *ℝ (pslope x 1 *ℝ quad-inv-pow c 0<c 2 x 0≤x))
      -ℝ nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x
      ≈ℝ⟨ +ℝ-cong (quad-mag-shift c 0<c x 0≤x) ≈ℝ-refl ⟩
    (nℝ 8 *ℝ (x ^ℝ 2)) *ℝ quad-inv-pow c 0<c 2 x 0≤x
      -ℝ nℝ 2 *ℝ quad-inv-pow c 0<c 1 x 0≤x
      ≈ℝ⟨ quad-mag-diff c 0<c x 0≤x ⟩
    (nℝ 6 *ℝ (x ^ℝ 2) -ℝ nℝ 2 *ℝ c) *ℝ quad-inv-pow c 0<c 2 x 0≤x
    ∎ℝ

-- The reciprocal of the shifted quadratic has the closed second derivative
-- six squares less twice the constant over the cube of the quadratic.
--
-- 平移二次式的倒数，其二阶导数为二次式立方分之六倍平方减去两倍常数。
recip-quad-second-closed :
  (c : RealI) (0<c : 0ℝ <ℝ c) (x : RealI) (0≤x : 0ℝ ≤ℝ x) →
  second-deriv-of (recip-quad-has-deriv c 0<c) x 0≤x
    ((nℝ 6 *ℝ (x ^ℝ 2) -ℝ nℝ 2 *ℝ c) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
recip-quad-second-closed c 0<c x 0≤x =
  deriv-cong (HasDeriv.slope (recip-quad-has-deriv c 0<c)) x 0≤x
    (quad-second-value c 0<c x 0≤x)
    ((nℝ 6 *ℝ (x ^ℝ 2) -ℝ nℝ 2 *ℝ c) *ℝ quad-inv-pow c 0<c 2 x 0≤x)
    (quad-second-closed c 0<c x 0≤x)
    (recip-quad-second c 0<c x 0≤x)
