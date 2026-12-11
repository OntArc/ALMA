------------------------------------------------------------------------
-- Points multiply as rationals
--
-- 有理点按有理数相乘
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.PointMul where

open import Data.Nat using (ℕ; _≥_)
open import Data.Rational using (ℚ; _*_; _-_; _<_; ∣_∣)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym)

open import Real using (CauchySeq; ε)
open import Real.Convergence using (Converges)
open import Real.ConvergenceLaws using (mul-converges)
open import Real.CauchyConvergence using (conv-mod; conv-cauchy)
open import Real.CauchyToInterval using (point; centre-point; cauchy→realI)
open import Real.Pushback using (conv-≈)
open import Real.Interval using (dyadic)
open import Real.Interval.Embed using (centre-embedℚ; embedℚ-*)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-trans; ≈ℝ-sym)
open import Real.Interval.Kit using (≈ℝ-of-eq)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)

------------------------------------------------------------------------
-- The constructed point and the dyadic embed coincide
--
-- 构造出的点与二进嵌入一致

-- Both representations have the rational itself as centre at every depth,
-- so their centre difference is zero.
--
-- 两种表示在每一层的中心都恰为该有理数，故中心差恒为零。
point≈dyadic : (r : ℚ) → point r ≈ℝ dyadic r 0
point≈dyadic r =
  ≈ℝ-of-eq (point r) (dyadic r 0)
    (λ n → trans (centre-point r n) (sym (centre-embedℚ r n)))

------------------------------------------------------------------------
-- Products of points
--
-- 点之积

-- The dyadic embeds multiply into the embed of the product; this is the
-- field-homomorphism half of `embedℚ-*`, read in the other direction.
--
-- 二进嵌入相乘得到乘积的嵌入；这是 `embedℚ-*` 的域同态一半，按相反方向读。
dyadic-mul : (p q : ℚ) → dyadic p 0 *ℝ dyadic q 0 ≈ℝ dyadic (p * q) 0
dyadic-mul p q = ≈ℝ-sym (embedℚ-* p q)

-- Congruence carries both factors over to the constructed points.
--
-- 同余把两个因子搬到构造出的点上。
point-mul-a : (p q : ℚ) → point p *ℝ point q ≈ℝ dyadic p 0 *ℝ dyadic q 0
point-mul-a p q =
  *ℝ-cong (point≈dyadic p) (point≈dyadic q)

-- Chaining the congruence with the homomorphism lands on the product
-- embed.
--
-- 把同余与同态接起来，落到乘积的嵌入上。
point-mul-b : (p q : ℚ) → point p *ℝ point q ≈ℝ dyadic (p * q) 0
point-mul-b p q = ≈ℝ-trans (point-mul-a p q) (dyadic-mul p q)

-- Finally the product embed is the constructed point of the product.
--
-- 最后，乘积的嵌入就是乘积所构造的点。
point-mul : (p q : ℚ) → point p *ℝ point q ≈ℝ point (p * q)
point-mul p q = ≈ℝ-trans (point-mul-b p q) (≈ℝ-sym (point≈dyadic (p * q)))

------------------------------------------------------------------------
-- Product sequences go back to the product point
--
-- 乘积序列回到乘积点

-- A convergent sequence can be read as a Cauchy sequence, so the product
-- of two limits compares with the point built from the product.
--
-- 收敛序列可读作柯西序列，故两个极限之积与由该积造出的点可比。
prod-seq : (s t : ℕ → ℚ) → ℕ → ℚ
prod-seq s t n = s n * t n

-- The product sequence inherits the convergence law of the factors.
--
-- 乘积序列继承两因子的收敛律。
prod-conv : ∀ (s t : ℕ → ℚ) (l m : ℚ)
  (cs : Converges s l) (ct : Converges t m) → Converges (prod-seq s t) (l * m)
prod-conv s t l m cs ct = mul-converges {g = s} {h = t} {l = l} {m = m} cs ct

-- The modulus is read from the product sequence at the halved precision.
--
-- 模数取自乘积序列在折半精度处的见证。
prod-mod : ∀ (s t : ℕ → ℚ) (l m : ℚ)
  (cs : Converges s l) (ct : Converges t m) → ℕ → ℕ
prod-mod s t l m cs ct = conv-mod {g = prod-seq s t} {l = l * m} (prod-conv s t l m cs ct)

-- The Cauchy condition is the gap bound transported to the product.
--
-- 柯西条件即搬到乘积上的间距界。
prod-law : ∀ (s t : ℕ → ℚ) (l m : ℚ) (cs : Converges s l) (ct : Converges t m)
  (k n m′ : ℕ) → n ≥ prod-mod s t l m cs ct k → m′ ≥ prod-mod s t l m cs ct k →
  ∣ prod-seq s t n - prod-seq s t m′ ∣ < ε k
prod-law s t l m cs ct = conv-cauchy {g = prod-seq s t} {l = l * m} (prod-conv s t l m cs ct)

-- The product sequence, spelled with its own modulus and gap bound.
--
-- 乘积序列，以其自身模数与间距界陈出。
prod-cauchy : ∀ (s t : ℕ → ℚ) (l m : ℚ)
  (cs : Converges s l) (ct : Converges t m) → CauchySeq
prod-cauchy s t l m cs ct = record
  { f      = prod-seq s t
  ; μ      = prod-mod s t l m cs ct
  ; cauchy = prod-law s t l m cs ct
  }

-- Reading the product as a Cauchy sequence lands on the product point.
--
-- 把乘积读作柯西序列即落在乘积点上。
mul-point≈ : ∀ (s t : ℕ → ℚ) (l m : ℚ)
  (cs : Converges s l) (ct : Converges t m) →
  cauchy→realI (prod-cauchy s t l m cs ct) ≈ℝ point (l * m)
mul-point≈ s t l m cs ct =
  conv-≈ (prod-cauchy s t l m cs ct) (l * m) (prod-conv s t l m cs ct)
