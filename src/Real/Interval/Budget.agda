------------------------------------------------------------------------
-- Tolerance budget arithmetic for layer-wise gap arguments
--
-- 逐层间隙论证所用的容差预算算术
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Budget where

open import Data.Nat renaming
  (_*_ to _*ℕ_; _≤_ to _≤ℕ_; _+_ to _+ℕ_; _<_ to _<ℕ_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; _+_; _*_; _<_; _≤_)
open import Data.Rational.Base using (positive)
open import Data.Rational.Properties using
  (≤-refl; <⇒≤; ≤-<-trans; +-mono-<; +-mono-≤-<; *-monoʳ-≤-nonNeg
  ; pos*pos⇒pos; pos⇒nonNeg; positive⁻¹)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; subst; cong)

open import Real using (half; ε; 0<ε; ε-half; embed)
open import Real.Archimedean using (rat-under-nat; ε-scale)
open import Real.Interval.Kit using
  (halveQ; two-half; 0<half; recipPow2-bound)
open import Real.Interval.Reasoning using (begin<_; _<⟨_⟩≈[_])
open import Real.IntervalEquiv using (recipPow2)

------------------------------------------------------------------------
-- Eight copies of a tolerance
--
-- 容差的八份

-- Doubling, the basic budget block.
--
-- 二倍，基本预算块。
double : ℚ → ℚ
double x = x + x

-- Eight is three doublings.
--
-- 八是三次二倍。
eight : ℚ → ℚ
eight x = double (double (double x))

------------------------------------------------------------------------
-- Regrouping an assembled budget
--
-- 重排组装好的预算

-- Eight is the fully associated double sum.
--
-- 八是完全结合的二次和。
eight-form : (e : ℚ) →
  eight e ≡ ((e + e) + (e + e)) + ((e + e) + (e + e))
eight-form e = refl

-- Two unequal regroupings of eight copies agree.
--
-- 八份容差的两种不同重排相等。
shape-8 : (e : ℚ) →
  ((e + e) + (e + e)) + ((e + (e + e)) + e)
    ≡ ((e + e) + (e + e)) + ((e + e) + (e + e))
shape-8 e = solve 1 (λ e → ((e :+ e) :+ (e :+ e)) :+ ((e :+ (e :+ e)) :+ e)
                          := ((e :+ e) :+ (e :+ e)) :+ ((e :+ e) :+ (e :+ e)))
                   refl e

-- The assembled budget regroups to a symmetric shape.
--
-- 组装预算重排为对称形状。
regroup : (a b e d : ℚ) →
  ((b + ((b + (e + (e + e))) + a)) + a) + d
    ≡ ((b + b) + (a + a)) + ((e + (e + e)) + d)
regroup a b e d =
  solve 4 (λ a b e d → (((b :+ ((b :+ (e :+ (e :+ e))) :+ a)) :+ a) :+ d)
                     := (((b :+ b) :+ (a :+ a)) :+ ((e :+ (e :+ e)) :+ d)))
          refl a b e d

------------------------------------------------------------------------
-- The assembled budget and its bound
--
-- 组装好的预算与其界

-- The budget that a pointwise gap argument spends: two widths of one
-- representative, the tolerance of the gap, one width of the other
-- representative, and the dyadic step of the joint level.
--
-- 逐点间隙论证所花的预算：一个代表的两份宽度、间隙的容差、另一个代表的
-- 一份宽度，以及合流层的二进步长。
budget-of : (wl wf g dd : ℚ) → ℚ
budget-of wl wf g dd = ((wf + ((wf + g) + wl)) + wl) + dd

-- Two small pieces double up below a doubled tolerance.
--
-- 两个小量加倍后低于加倍的容差。
two-below : (a b e : ℚ) → a < e → b < e →
  (b + b) + (a + a) < (e + e) + (e + e)
two-below a b e a<e b<e =
  +-mono-< {b + b} {e + e} {a + a} {e + e}
           (+-mono-< b<e b<e) (+-mono-< a<e a<e)

-- A budget built from four small pieces stays below eight copies of the
-- tolerance.
--
-- 由四个小量搭成的预算低于容差的八份。
budget-8 : (a b e d : ℚ) → 0ℚ < e → a < e → b < e → d < e →
  budget-of a b (e + (e + e)) d < eight e
budget-8 a b e d 0<e a<e b<e d<e =
  subst (λ z → z < eight e) (sym (regroup a b e d))
    (begin<
       ((b + b) + (a + a)) + ((e + (e + e)) + d)
         <⟨ +-mono-≤-< (<⇒≤ (two-below a b e a<e b<e))
                       (+-mono-≤-< (≤-refl {x = e + (e + e)}) d<e)
          ⟩≈[ trans (shape-8 e) (sym (eight-form e)) ])

------------------------------------------------------------------------
-- Halving a tolerance back
--
-- 容差的逐级还原

-- Four quarter-tolerances give the tolerance back, so a budget of four
-- equal quarters closes against the tolerance itself.
--
-- 四个四分之一容差还原为容差，四等份的预算因此可以直接对容差本身收口。
four-halve : (d : ℚ) → double (double (halveQ (halveQ d))) ≡ d
four-halve d = trans (cong double (two-half (halveQ d))) (two-half d)

-- Eight eighth-tolerances give the tolerance back.
--
-- 八个八分之一容差还原为容差。
eight-eighth : (d : ℚ) →
  eight (halveQ (halveQ (halveQ d))) ≡ d
eight-eighth d =
  trans (cong double (cong double (two-half (halveQ (halveQ d))))) (four-halve d)

-- A positive rational stays positive after halving.
--
-- 正有理数取半仍为正。
0<halveQ : {x : ℚ} → 0ℚ < x → 0ℚ < halveQ x
0<halveQ {x} 0<x =
  positive⁻¹ (x * half) {{pos*pos⇒pos x {{positive 0<x}} half {{positive 0<half}}}}

------------------------------------------------------------------------
-- Precision budget for a linear gap bound
--
-- 线性差界的精度预算

-- For a linear gap bound C·2^{-n} + S·w, pick a positive width w and a
-- depth N so that the bound stays below ε k from N on.
--
-- 对线性差界 C·2^{-n} + S·w，选取正宽度 w 与深度 N，使自 N 起该界低于 ε k。
gapBudget : (C S : ℚ) (0≤C : 0ℚ ≤ C) (0≤S : 0ℚ ≤ S) (k : ℕ)
  → Σ (ℚ × ℕ) (λ (w , N) → (0ℚ < w)
      × ((n : ℕ) → N ≤ℕ n → C * recipPow2 n + S * w < ε k))
gapBudget C S 0≤C 0≤S k =
  let j = suc (2 *ℕ k)
      N₁ , bound₁ = recipPow2-bound C 0≤C j
      N₂ , S≤e = rat-under-nat S 0≤S
      m , key = ε-scale N₂ j
      w = ε m
      0<w = 0<ε m
      S*w≤ : S * w ≤ embed (suc N₂) * w
      S*w≤ = *-monoʳ-≤-nonNeg w {{pos⇒nonNeg w {{positive 0<w}}}} S≤e
      S*w< = ≤-<-trans S*w≤ key
  in (w , N₁) , 0<w ,
     λ n N₁≤n →
       begin< C * recipPow2 n + S * w
       <⟨ +-mono-< (bound₁ n N₁≤n) S*w< ⟩≈[ ε-half k ]
