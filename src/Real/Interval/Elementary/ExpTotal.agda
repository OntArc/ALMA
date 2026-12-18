------------------------------------------------------------------------
-- The exponential as a single total function
--
-- 指数作为单一全域函数
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.ExpTotal where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (0ℚ)
open import Data.Sum.Base using (_⊎_; inj₁)

open import Real using (embed; 0≤embed)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; negℝ; _+ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-comm; +ℝ-inverseˡ)
open import Real.Interval.DensityArch using (archimedean)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-trans)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-pos)
open import Real.Interval.Elementary.ExpNeg using (expInv)
open import Real.Interval.Elementary.ExpSigned using (expℝ'; expℝ'-zero)
open import Real.Interval.Exp.AddMixed using (expℝ'-add)
open import Real.Interval.Inverse using (*ℝ-inverse-pos)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-assoc; *ℝ-identityʳ)
open import Real.Interval.Mul.Order using (pos*pos)
open import Real.Interval.Order using (_<ℝ_)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (≤ℝ-resp-≈; ≤ℝ-refl; <⇒≤ℝ; ≤ℝ-+-mono)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.RecipLaws using (recipℝ-pos)
open import Real.Interval.Sqrt.Bounds using (embedℚ-≤)

------------------------------------------------------------------------
-- Shifting an argument into the non-negative half
--
-- 把自变量平移进非负半轴

-- Archimedes bounds the negation of the argument by the embedding of a
-- natural number, so adding that number to the argument makes the sum
-- non-negative; monotonicity of addition carries the bound across, and
-- both the inverse law and commutativity align the two shapes.
--
-- 阿基米德性用某个自然数的嵌入上界该自变量的相反数，故把该数加到自变量上
-- 和便非负；加法单调性把界搬过去，反演律与交换律再把两边的形状对齐。
arch-shift-nonNeg : (x : RealI) → Σ ℕ (λ n → 0ℝ ≤ℝ (x +ℝ embedℚ (embed n)))
arch-shift-nonNeg x = n , goal
  where
    n : ℕ
    n = proj₁ (archimedean (negℝ x))

    nx<e : negℝ x <ℝ embedℚ (embed n)
    nx<e = proj₂ (archimedean (negℝ x))

    step : negℝ x +ℝ x ≤ℝ embedℚ (embed n) +ℝ x
    step = ≤ℝ-+-mono (<⇒≤ℝ nx<e)

    goal : 0ℝ ≤ℝ (x +ℝ embedℚ (embed n))
    goal = ≤ℝ-resp-≈ (+ℝ-inverseˡ x) (+ℝ-comm (embedℚ (embed n)) x) step

------------------------------------------------------------------------
-- The shifted value and the cancelling pair
--
-- 平移值与相抵对

-- The embedding of a natural number is non-negative.
--
-- 自然数的嵌入非负。
shift-e-nonNeg : (n : ℕ) → 0ℝ ≤ℝ embedℚ (embed n)
shift-e-nonNeg n = embedℚ-≤ 0ℚ (embed n) (0≤embed n)

-- The level is taken together with its witness, so that the witness enters
-- the definition as a component of one datum rather than as a separate
-- argument; the shift's own sign datum is the canonical one.
--
-- 层数与其见证一并接收，故见证作为单一数据的分量进入定义而不是独立参数；
-- 平移量自身的符号数据取典范的那一份。
shift-real : (x : RealI) (b : Σ ℕ (λ n → 0ℝ ≤ℝ (x +ℝ embedℚ (embed n)))) → RealI
shift-real x (n , 0≤s) =
  expℝ (x +ℝ embedℚ (embed n)) 0≤s
    *ℝ expInv (embedℚ (embed n)) (shift-e-nonNeg n)

-- The exponential of a non-negative value times the reciprocal of its own
-- exponential is one; the inverse law is read with the positivity datum the
-- reciprocal already carries.
--
-- 非负值的指数与其自身指数的倒数之积等于一；反演律连同倒数本就携带的正性
-- 数据一并读出。
exp-inv-pair : (b : RealI) (0≤b : 0ℝ ≤ℝ b) →
  expℝ b 0≤b *ℝ expInv b 0≤b ≈ℝ 1ℝ
exp-inv-pair b 0≤b =
  *ℝ-inverse-pos (expℝ b 0≤b) (expℝ-pos b 0≤b)

-- At any supplied level the shifted value agrees with the signed
-- exponential: the multiplication law splits the shift into the argument's
-- own factor and the shift's factor, those two are reassociated, and the
-- shift's factor cancels against its reciprocal before the unit law closes
-- the chain.
--
-- 在任给层数处平移值都与该带符号指数一致：乘法律把平移量拆成自变量自身的因子
-- 与平移量的因子，两因子重新结合，平移量的因子与其倒数相抵，最后由单位律收链。
shift-agree :
  (x : RealI) (b : Σ ℕ (λ n → 0ℝ ≤ℝ (x +ℝ embedℚ (embed n))))
  (s : (0ℝ ≤ℝ x) ⊎ (x <ℝ 0ℝ)) →
  shift-real x b ≈ℝ expℝ' x s
shift-agree x (n , 0≤s) s =
  beginℝ
    shift-real x (n , 0≤s)
      ≈ℝ⟨ *ℝ-cong (expℝ'-add x (embedℚ (embed n)) s
                     (inj₁ (shift-e-nonNeg n)) (inj₁ 0≤s)) ≈ℝ-refl ⟩
    (expℝ' x s *ℝ expℝ (embedℚ (embed n)) (shift-e-nonNeg n))
      *ℝ expInv (embedℚ (embed n)) (shift-e-nonNeg n)
      ≈ℝ⟨ *ℝ-assoc (expℝ' x s) (expℝ (embedℚ (embed n)) (shift-e-nonNeg n))
             (expInv (embedℚ (embed n)) (shift-e-nonNeg n)) ⟩
    expℝ' x s
      *ℝ (expℝ (embedℚ (embed n)) (shift-e-nonNeg n)
          *ℝ expInv (embedℚ (embed n)) (shift-e-nonNeg n))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
             (exp-inv-pair (embedℚ (embed n)) (shift-e-nonNeg n)) ⟩
    expℝ' x s *ℝ 1ℝ
      ≈ℝ⟨ *ℝ-identityʳ (expℝ' x s) ⟩
    expℝ' x s
  ∎ℝ

-- The shifted value is positive, since the exponential of the non-negative
-- shifted argument and the reciprocal of the shift's exponential both are.
--
-- 平移值为正，因为非负平移自变量的指数与平移量指数的倒数都为正。
shift-pos : (x : RealI) (b : Σ ℕ (λ n → 0ℝ ≤ℝ (x +ℝ embedℚ (embed n)))) →
  0ℝ <ℝ shift-real x b
shift-pos x (n , 0≤s) =
  pos*pos (expℝ (x +ℝ embedℚ (embed n)) 0≤s)
    (expInv (embedℚ (embed n)) (shift-e-nonNeg n))
    (expℝ-pos (x +ℝ embedℚ (embed n)) 0≤s)
    (recipℝ-pos (expℝ (embedℚ (embed n)) (shift-e-nonNeg n))
      (expℝ-pos (embedℚ (embed n)) (shift-e-nonNeg n)))

------------------------------------------------------------------------
-- The total exponential
--
-- 全域指数

-- The value at an argument is the shifted value at the level Archimedes
-- supplies, and the non-negativity witness is carried by that same datum, so
-- no sign datum of the argument enters the definition.
--
-- 自变量处的取值就是阿基米德性所给层数处的平移值，非负性的见证由同一份数据
-- 携带，故定义中不出现自变量的符号数据。
expT : RealI → RealI
expT x = shift-real x (arch-shift-nonNeg x)

-- The total value agrees with the signed exponential, whatever sign datum
-- is supplied for the argument.
--
-- 无论给自变量配上哪一份符号数据，全域值都与带符号指数一致。
expT-eq : (x : RealI) (s : (0ℝ ≤ℝ x) ⊎ (x <ℝ 0ℝ)) → expT x ≈ℝ expℝ' x s
expT-eq x s = shift-agree x (arch-shift-nonNeg x) s

-- The total exponential is positive everywhere.
--
-- 全域指数处处为正。
expT-pos : (x : RealI) → 0ℝ <ℝ expT x
expT-pos x = shift-pos x (arch-shift-nonNeg x)

------------------------------------------------------------------------
-- Value at zero
--
-- 零处的值

-- The total exponential at zero equals one.
--
-- 全域指数在零点等于一。
expT-zero : expT 0ℝ ≈ℝ 1ℝ
expT-zero =
  ≈ℝ-trans (expT-eq 0ℝ (inj₁ (≤ℝ-refl {0ℝ})))
    (expℝ'-zero (inj₁ (≤ℝ-refl {0ℝ})))
