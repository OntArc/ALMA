------------------------------------------------------------------------
-- Second-order remainder of power differences: identities, bounds, scaling
--
-- 幂差二阶余项：恒等式、界与缩放
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.Rem2 where

open import Data.Nat using (ℕ; zero; suc; _∸_) renaming
  (_≤_ to _≤ℕ_; _+_ to _+ℕ_; _<_ to _<ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; ∣_∣; nonNegative)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; +-mono-≤; +-assoc; *-assoc; *-comm; *-identityˡ
  ; *-identityʳ; *-monoˡ-≤-nonNeg; *-monoʳ-≤-nonNeg; *-zeroʳ; *-distribˡ-+
  ; neg-distrib-+; 0≤p⇒∣p∣≡p)
open import Data.Rational.Solver
open +-*-Solver using (solve; con; _:+_; _:*_; _:-_; _:=_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (embed; embed-succ; 0≤embed)
open import Real.Interval.Atan.Core using
  (qpow; idx; atanInv; atanInv-nonNeg; atanTerm; altSum; altSum-suc; altSum-cong
  ; altSum-diff; sign)
open import Real.Interval.Atan.Series using (qpow-mono)
open import Real.Interval.Atan.DiffDec using (diff-rhs; geomDiff)
open import Real.Interval.Kit using (0≤diff; *-mono-≤-nonNeg)
open import Real.Interval.Mul.Near using (mul-sub-left)
open import Real.Interval.Node using (mul-nonNeg)
open import Real.Interval.Rational using (suc∸1)
open import Real.Interval.Reasoning using (begin≤_; _≈⟨_⟩_; _≤⟨_⟩_; _≤∎)

------------------------------------------------------------------------
-- Basic identities
--
-- 基本恒等式

-- The first power is the base itself.
--
-- 一次幂即底数本身。
qpow-one : (x : ℚ) → qpow x 1 ≡ x
qpow-one x = *-identityˡ x

------------------------------------------------------------------------
-- First-order upper bound
--
-- 一阶上界

-- The difference of the powers is bounded by the increment times the depth
-- times the upper power: every term of the geometric sum is below the top
-- one.
--
-- 幂差被增量乘深度再乘上端幂所界：几何和的每一项都在最高项之下。
pow-diff-le : (q x : ℚ) (0≤q : 0ℚ ≤ q) (q≤x : q ≤ x) (n : ℕ)
            → qpow x (suc n) - qpow q (suc n)
              ≤ (x - q) * (embed (suc n) * qpow x n)
pow-diff-le q x 0≤q q≤x zero = ≤-reflexive (begin
    qpow x 1 - qpow q 1
      ≡⟨ cong₂ _-_ (qpow-one x) (qpow-one q) ⟩
    x - q
      ≡⟨ sym unit ⟩
    (x - q) * (embed 1 * qpow x 0)
      ∎)
  where
  unit : (x - q) * (embed 1 * qpow x 0) ≡ x - q
  unit = begin
      (x - q) * (embed 1 * qpow x 0)
        ≡⟨ cong ((x - q) *_) (*-identityˡ 1ℚ) ⟩
      (x - q) * 1ℚ
        ≡⟨ *-identityʳ (x - q) ⟩
      x - q
      ∎
pow-diff-le q x 0≤q q≤x (suc n) = begin≤
    qpow x (suc (suc n)) - qpow q (suc (suc n))
      ≈⟨ solve 4 (λ a b c e → c :* a :- e :* b
                     := (c :- e) :* a :+ (a :- b) :* e)
           refl x q (qpow x (suc n)) (qpow q (suc n)) ⟩
    (qpow x (suc n) - qpow q (suc n)) * x + (x - q) * qpow q (suc n)
      ≤⟨ +-mono-≤ grow (≤-refl {x = (x - q) * qpow q (suc n)}) ⟩
    ((x - q) * (embed (suc n) * qpow x n)) * x
      + (x - q) * qpow q (suc n)
      ≈⟨ solve 5 (λ a b e y f → ((a :- b) :* (e :* y)) :* a :+ (a :- b) :* f
                     := (a :- b) :* ((e :* (y :* a)) :+ f))
           refl x q (embed (suc n)) (qpow x n) (qpow q (suc n)) ⟩
    (x - q) * (embed (suc n) * qpow x (suc n) + qpow q (suc n))
      ≤⟨ *-monoˡ-≤-nonNeg (x - q) {{nonNegative d≥0}}
           (+-mono-≤ (≤-refl {x = embed (suc n) * qpow x (suc n)})
             (qpow-mono q x 0≤q q≤x (suc n))) ⟩
    (x - q) * (embed (suc n) * qpow x (suc n) + qpow x (suc n))
      ≈⟨ cong ((x - q) *_) fold ⟩
    (x - q) * (embed (suc (suc n)) * qpow x (suc n))
    ≤∎
  where
  0≤x : 0ℚ ≤ x
  0≤x = ≤-trans 0≤q q≤x

  d≥0 : 0ℚ ≤ x - q
  d≥0 = 0≤diff q≤x

  le : qpow x (suc n) - qpow q (suc n)
     ≤ (x - q) * (embed (suc n) * qpow x n)
  le = pow-diff-le q x 0≤q q≤x n

  0≤le : 0ℚ ≤ qpow x (suc n) - qpow q (suc n)
  0≤le = 0≤diff (qpow-mono q x 0≤q q≤x (suc n))

  grow : (qpow x (suc n) - qpow q (suc n)) * x
       ≤ ((x - q) * (embed (suc n) * qpow x n)) * x
  grow = *-mono-≤-nonNeg {a = qpow x (suc n) - qpow q (suc n)}
           {a' = (x - q) * (embed (suc n) * qpow x n)}
           {b = x} {b' = x}
           0≤le le 0≤x (≤-refl {x = x})

  fold : embed (suc n) * qpow x (suc n) + qpow x (suc n)
       ≡ embed (suc (suc n)) * qpow x (suc n)
  fold = trans
    (solve 2 (λ e c → e :* c :+ c := (e :+ con 1ℚ) :* c)
       refl (embed (suc n)) (qpow x (suc n)))
    (cong (λ e → e * qpow x (suc n)) (sym (embed-succ (suc n))))

------------------------------------------------------------------------
-- First-order lower bound
--
-- 一阶下界

-- The upper power exceeds the lower one plus the increment times the depth
-- times the lower power: the same geometric sum, each term now above the
-- bottom one.
--
-- 上端幂超过下端幂加增量乘深度再乘下端幂：同一个几何和，每一项都在最低项之上。
pow-diff-ge : (q x : ℚ) (0≤q : 0ℚ ≤ q) (q≤x : q ≤ x) (n : ℕ)
            → qpow q (suc n) + (x - q) * (embed (suc n) * qpow q n)
              ≤ qpow x (suc n)
pow-diff-ge q x 0≤q q≤x zero = ≤-reflexive (begin
    qpow q 1 + (x - q) * (embed 1 * qpow q 0)
      ≡⟨ solve 2 (λ a b → con 1ℚ :* b :+ (a :- b) :* (con 1ℚ :* con 1ℚ)
                     := a)
           refl x q ⟩
    x
      ≡⟨ sym (qpow-one x) ⟩
    qpow x 1
      ∎)
pow-diff-ge q x 0≤q q≤x (suc n) = begin≤
    qpow q (suc (suc n)) + (x - q) * (embed (suc (suc n)) * qpow q (suc n))
      ≈⟨ cong ((qpow q (suc (suc n))) +_)
           (cong ((x - q) *_) (cong (λ e → e * qpow q (suc n))
             (embed-succ (suc n)))) ⟩
    qpow q (suc (suc n))
      + (x - q) * ((embed (suc n) + 1ℚ) * qpow q (suc n))
      ≈⟨ split ⟩
    (qpow q (suc (suc n)) + (x - q) * (embed (suc n) * qpow q (suc n)))
      + (x - q) * qpow q (suc n)
      ≤⟨ +-mono-≤ scaled (≤-refl {x = (x - q) * qpow q (suc n)}) ⟩
    qpow x (suc n) * q + (x - q) * qpow q (suc n)
      ≤⟨ +-mono-≤ (≤-refl {x = qpow x (suc n) * q}) extra ⟩
    qpow x (suc n) * q + qpow x (suc n) * (x - q)
      ≈⟨ solve 3 (λ c b a → c :* b :+ c :* (a :- b) := c :* a)
           refl (qpow x (suc n)) q x ⟩
    qpow x (suc (suc n))
    ≤∎
  where
  d≥0 : 0ℚ ≤ x - q
  d≥0 = 0≤diff q≤x

  ih : qpow q (suc n) + (x - q) * (embed (suc n) * qpow q n)
     ≤ qpow x (suc n)
  ih = pow-diff-ge q x 0≤q q≤x n

  split : qpow q (suc (suc n))
            + (x - q) * ((embed (suc n) + 1ℚ) * qpow q (suc n))
        ≡ (qpow q (suc (suc n))
            + (x - q) * (embed (suc n) * qpow q (suc n)))
          + (x - q) * qpow q (suc n)
  split = solve 4 (λ a b e f → f :* b :+ (a :- b) :* ((e :+ con 1ℚ) :* f)
                     := (f :* b :+ (a :- b) :* (e :* f)) :+ (a :- b) :* f)
            refl x q (embed (suc n)) (qpow q (suc n))

  foldq : (qpow q (suc n) + (x - q) * (embed (suc n) * qpow q n)) * q
        ≡ qpow q (suc (suc n))
          + (x - q) * (embed (suc n) * qpow q (suc n))
  foldq = solve 5 (λ a b e y f → (f :+ (a :- b) :* (e :* y)) :* b
                      := f :* b :+ (a :- b) :* (e :* (y :* b)))
            refl x q (embed (suc n)) (qpow q n) (qpow q (suc n))

  mulq : (qpow q (suc n) + (x - q) * (embed (suc n) * qpow q n)) * q
       ≤ qpow x (suc n) * q
  mulq = *-monoʳ-≤-nonNeg q {{nonNegative 0≤q}} ih

  scaled : qpow q (suc (suc n))
             + (x - q) * (embed (suc n) * qpow q (suc n))
         ≤ qpow x (suc n) * q
  scaled = ≤-trans (≤-reflexive (sym foldq)) mulq

  extra : (x - q) * qpow q (suc n) ≤ qpow x (suc n) * (x - q)
  extra = begin≤
      (x - q) * qpow q (suc n)
        ≤⟨ *-monoˡ-≤-nonNeg (x - q) {{nonNegative d≥0}}
             (qpow-mono q x 0≤q q≤x (suc n)) ⟩
      (x - q) * qpow x (suc n)
        ≈⟨ *-comm (x - q) (qpow x (suc n)) ⟩
      qpow x (suc n) * (x - q)
      ≤∎

------------------------------------------------------------------------
-- Second-order remainder
--
-- 二阶余项

-- The remainder of the power difference over the linear term is bounded by
-- the square of the increment times the depth squared times the lower
-- power: this is the sharp form that stays uniform when the depth grows.
--
-- 幂差减去线性项后的余项被增量平方乘深度平方再乘低端幂所界：这是深度增长时
-- 仍然一致的尖锐形式。
pow-rem2 : (q x : ℚ) (0≤q : 0ℚ ≤ q) (q≤x : q ≤ x) (n : ℕ)
         → qpow x (suc (suc n)) - qpow q (suc (suc n))
           - (x - q) * (embed (suc (suc n)) * qpow q (suc n))
           ≤ (embed (suc n) * embed (suc n))
             * ((x - q) * ((x - q) * qpow x n))
pow-rem2 q x 0≤q q≤x n = begin≤
    qpow x (suc (suc n)) - qpow q (suc (suc n))
      - (x - q) * (embed (suc (suc n)) * qpow q (suc n))
      ≈⟨ cut ⟩
    (qpow x (suc n) - qpow q (suc n)) * x
      - embed (suc n) * ((x - q) * qpow q (suc n))
      ≤⟨ +-mono-≤ grown
           (≤-refl {x = - (embed (suc n) * ((x - q) * qpow q (suc n)))}) ⟩
    ((x - q) * (embed (suc n) * qpow x n)) * x
      - embed (suc n) * ((x - q) * qpow q (suc n))
      ≈⟨ gather ⟩
    (x - q) * (embed (suc n) * (qpow x (suc n) - qpow q (suc n)))
      ≤⟨ *-monoˡ-≤-nonNeg (x - q) {{nonNegative d≥0}} widenE ⟩
    (x - q) * (embed (suc n)
      * ((x - q) * (embed (suc n) * qpow x n)))
      ≈⟨ solve 4 (λ a b e y → (a :- b) :* (e :* ((a :- b) :* (e :* y)))
                     := (e :* e) :* ((a :- b) :* ((a :- b) :* y)))
           refl x q (embed (suc n)) (qpow x n) ⟩
    (embed (suc n) * embed (suc n)) * ((x - q) * ((x - q) * qpow x n))
    ≤∎
  where
  0≤x : 0ℚ ≤ x
  0≤x = ≤-trans 0≤q q≤x

  d≥0 : 0ℚ ≤ x - q
  d≥0 = 0≤diff q≤x

  le : qpow x (suc n) - qpow q (suc n)
     ≤ (x - q) * (embed (suc n) * qpow x n)
  le = pow-diff-le q x 0≤q q≤x n

  0≤le : 0ℚ ≤ qpow x (suc n) - qpow q (suc n)
  0≤le = 0≤diff (qpow-mono q x 0≤q q≤x (suc n))

  grown : (qpow x (suc n) - qpow q (suc n)) * x
        ≤ ((x - q) * (embed (suc n) * qpow x n)) * x
  grown = *-mono-≤-nonNeg {a = qpow x (suc n) - qpow q (suc n)}
            {a' = (x - q) * (embed (suc n) * qpow x n)}
            {b = x} {b' = x}
            0≤le le 0≤x (≤-refl {x = x})

  widen : qpow x (suc n) - qpow q (suc n)
        ≤ (x - q) * (embed (suc n) * qpow x n)
  widenE : embed (suc n) * (qpow x (suc n) - qpow q (suc n))
         ≤ embed (suc n) * ((x - q) * (embed (suc n) * qpow x n))
  widenE = *-monoˡ-≤-nonNeg (embed (suc n)) {{nonNegative (0≤embed (suc n))}} widen

  widen = le

  cut : qpow x (suc (suc n)) - qpow q (suc (suc n))
          - (x - q) * (embed (suc (suc n)) * qpow q (suc n))
        ≡ (qpow x (suc n) - qpow q (suc n)) * x
          - embed (suc n) * ((x - q) * qpow q (suc n))
  cut = trans
    (cong (λ g → (qpow x (suc (suc n)) - qpow q (suc (suc n)))
              - (x - q) * (g * qpow q (suc n)))
      (embed-succ (suc n)))
    (solve 5 (λ a b c e f →
       c :* a :- e :* b :- (a :- b) :* ((f :+ con 1ℚ) :* e)
       := (c :- e) :* a :- f :* ((a :- b) :* e))
     refl x q (qpow x (suc n)) (qpow q (suc n)) (embed (suc n)))

  gather : ((x - q) * (embed (suc n) * qpow x n)) * x
             - embed (suc n) * ((x - q) * qpow q (suc n))
           ≡ (x - q) * (embed (suc n) * (qpow x (suc n) - qpow q (suc n)))
  gather = solve 5 (λ a b e y f →
             ((a :- b) :* (e :* y)) :* a :- e :* ((a :- b) :* f)
             := (a :- b) :* (e :* ((y :* a) :- f)))
           refl x q (embed (suc n)) (qpow x n) (qpow q (suc n))

------------------------------------------------------------------------
-- Named forms of the remainder, of its bound and of the linear part
--
-- 余项、其界与线性部的有名形

-- The second-order remainder of the power difference two layers above the
-- exponent `n`, with the two subtrahends gathered into one sum.
--
-- 幂差在指数 `n` 之上两层的二阶余项，两个减项收成一个和。
rem2 : ℚ → ℚ → ℕ → ℚ
rem2 q x n =
  qpow x (suc (suc n))
    - (qpow q (suc (suc n)) + (x - q) * (embed (suc (suc n)) * qpow q (suc n)))

-- The depth-uniform bound of that remainder: the squared layer count times
-- the increment twice times the top power.
--
-- 该余项的深度一致界：层数平方乘两次增量再乘上端幂。
bound2 : ℚ → ℚ → ℕ → ℚ
bound2 q x n =
  (embed (suc n) * embed (suc n)) * ((x - q) * ((x - q) * qpow x n))

-- The linear coefficient of the arctangent term at layer `j`, without the
-- reciprocal of the odd index.
--
-- 反正切第 `j` 层项的线性系数，不含奇下标的倒数。
lin2 : ℚ → ℚ → ℕ → ℚ
lin2 q x j = (x - q) * (embed (idx j) * qpow q (j +ℕ j))

------------------------------------------------------------------------
-- Rewriting the nesting of the subtrahends
--
-- 减项嵌套的重排

-- Nesting the second subtrahend into the first keeps the difference.
--
-- 把第二个减项收进第一个，差不变。
diff-shift : (a b y : ℚ) → (a - b) - y ≡ a - (b + y)
diff-shift a b y = begin
    (a - b) - y
      ≡⟨ +-assoc a (- b) (- y) ⟩
    a + (- b + - y)
      ≡⟨ cong (a +_) (sym (neg-distrib-+ b y)) ⟩
    a - (b + y)
    ∎

------------------------------------------------------------------------
-- Non-negativity of the remainder
--
-- 余项非负

-- The remainder is nonnegative once the increment is the subtraction of a
-- smaller base from a larger one.
--
-- 增量是小数被大数相减时，余项非负。
0≤rem2 : (q x : ℚ) (0≤q : 0ℚ ≤ q) (q≤x : q ≤ x) (n : ℕ)
       → 0ℚ ≤ rem2 q x n
0≤rem2 q x 0≤q q≤x n = 0≤diff (pow-diff-ge q x 0≤q q≤x (suc n))

------------------------------------------------------------------------
-- The grouped remainder against the expanded one
--
-- 收拢形与展开形的对接

-- Gathering the two subtrahends into one sum gives the named remainder.
--
-- 把两个减项收成一个和，即得有名余项。
ungroup2 : (q x : ℚ) (n : ℕ)
         → (qpow x (suc (suc n)) - qpow q (suc (suc n)))
             - (x - q) * (embed (suc (suc n)) * qpow q (suc n))
           ≡ rem2 q x n
ungroup2 q x n =
  diff-shift (qpow x (suc (suc n))) (qpow q (suc (suc n)))
    ((x - q) * (embed (suc (suc n)) * qpow q (suc n)))

------------------------------------------------------------------------
-- The bound holds for the named remainder
--
-- 界对有名余项成立

-- The remainder is bounded by its depth-uniform bound.
--
-- 余项被其深度一致界界住。
rem2≤bound2 : (q x : ℚ) (0≤q : 0ℚ ≤ q) (q≤x : q ≤ x) (n : ℕ)
            → rem2 q x n ≤ bound2 q x n
rem2≤bound2 q x 0≤q q≤x n =
  ≤-trans (≤-reflexive (sym (ungroup2 q x n)))
          (pow-rem2 q x 0≤q q≤x n)

------------------------------------------------------------------------
-- Scaling by a non-negative factor
--
-- 非负因子下的缩放

-- The remainder scaled by a nonnegative factor stays below the bound scaled
-- by the same factor.
--
-- 余项乘非负因子后仍不超过界乘同一因子。
rem2-scaled : (c q x : ℚ) (0≤c : 0ℚ ≤ c)
              (0≤q : 0ℚ ≤ q) (q≤x : q ≤ x) (n : ℕ)
            → ∣ rem2 q x n * c ∣ ≤ bound2 q x n * c
rem2-scaled c q x 0≤c 0≤q q≤x n =
  ≤-trans (≤-reflexive (0≤p⇒∣p∣≡p {rem2 q x n * c}
               (mul-nonNeg (0≤rem2 q x 0≤q q≤x n) 0≤c)))
          (*-mono-≤-nonNeg (0≤rem2 q x 0≤q q≤x n) (rem2≤bound2 q x 0≤q q≤x n)
            0≤c (≤-refl {c}))

------------------------------------------------------------------------
-- Merging two differences that share a right factor
--
-- 合并共享右因子的两个差

-- Two differences sharing a right factor merge into one difference of that
-- factor.
--
-- 共享右因子的两个差合并成该因子的一个差。
rem2-open : (c a b y : ℚ) → (a - b) * c - y * c ≡ (a - (b + y)) * c
rem2-open c a b y = begin
    (a - b) * c - y * c
      ≡⟨ mul-sub-left (a - b) y c ⟩
    ((a - b) - y) * c
      ≡⟨ cong (_* c) (diff-shift a b y) ⟩
    (a - (b + y)) * c
    ∎

------------------------------------------------------------------------
-- The remainder of one arctangent term
--
-- 反正切单项的余项

-- One arctangent term differs from its linear part by at most the scaled
-- second-order bound, the odd index being recovered from `j + j + 1`.
--
-- 反正切单项与其线性部之差不超过缩放后的二阶界，奇下标由 `j + j + 1` 取回。
atanTerm-rem2 : (q x : ℚ) (0≤q : 0ℚ ≤ q) (q≤x : q ≤ x)
                (j : ℕ) (1≤j : 1 ≤ℕ j)
              → ∣ (atanTerm x j - atanTerm q j) - lin2 q x j * atanInv j ∣
                ≤ bound2 q x ((j +ℕ j) ∸ 1) * atanInv j
atanTerm-rem2 q x 0≤q q≤x j 1≤j =
  ≤-trans (≤-reflexive (cong ∣_∣ (shift-step)))
          (rem2-scaled (atanInv j) q x (atanInv-nonNeg j) 0≤q q≤x d2)
  where
  -- The layer count one below twice the index, which the term order uses.
  --
  -- 下标两倍减一层，即项序所用的层数。
  d2 : ℕ
  d2 = (j +ℕ j) ∸ 1

  -- Doubling a positive index is positive.
  --
  -- 正下标的两倍仍是正数。
  0<2j : 0 <ℕ (j +ℕ j)
  0<2j = NP.≤-trans 1≤j (NP.m≤m+n j j)

  -- Stepping back from the predecessor of `j + j` returns `j + j`.
  --
  -- 由 `j + j` 的前驱再进一步即回到 `j + j`。
  step-suc : suc d2 ≡ j +ℕ j
  step-suc = suc∸1 {j +ℕ j} 0<2j

  -- Two steps above that predecessor is the odd index.
  --
  -- 该前驱之上两层即奇下标。
  step-idx : suc (suc d2) ≡ idx j
  step-idx = cong suc step-suc

  -- The upper power at the odd index equals the one two layers above `d2`.
  --
  -- 奇下标处的上端幂等于 `d2` 之上两层的幂。
  step-x : qpow x (idx j) ≡ qpow x (suc (suc d2))
  step-x = cong (qpow x) (sym step-idx)

  -- The lower power at the odd index equals the one two layers above `d2`.
  --
  -- 奇下标处的下端幂等于 `d2` 之上两层的幂。
  step-q : qpow q (idx j) ≡ qpow q (suc (suc d2))
  step-q = cong (qpow q) (sym step-idx)

  -- The embedded odd index equals the one two layers above `d2`.
  --
  -- 奇下标的嵌入等于 `d2` 之上两层的嵌入。
  step-e : embed (idx j) ≡ embed (suc (suc d2))
  step-e = cong embed (sym step-idx)

  -- The even power at `j + j` is the one one layer above `d2`.
  --
  -- `j + j` 处的偶次幂即 `d2` 之上二层的幂指数低下的一层。
  step-p : qpow q (j +ℕ j) ≡ qpow q (suc d2)
  step-p = cong (qpow q) (sym step-suc)

  -- The linear part rewritten at the shifted indices.
  --
  -- 线性部在下标平移后的写法。
  step-lin : lin2 q x j ≡ (x - q) * (embed (suc (suc d2)) * qpow q (suc d2))
  step-lin =
    trans (cong (λ z → (x - q) * (z * qpow q (j +ℕ j))) step-e)
          (cong (λ z → (x - q) * (embed (suc (suc d2)) * z)) step-p)

  -- The bracket of the remainder rewritten at the shifted indices.
  --
  -- 余项的括号在下标平移后的写法。
  step-bracket :
      qpow x (idx j) - (qpow q (idx j) + lin2 q x j)
    ≡ qpow x (suc (suc d2))
        - (qpow q (suc (suc d2)) + (x - q) * (embed (suc (suc d2)) * qpow q (suc d2)))
  step-bracket = begin
      qpow x (idx j) - (qpow q (idx j) + lin2 q x j)
        ≡⟨ cong (λ z → z - (qpow q (idx j) + lin2 q x j)) step-x ⟩
      qpow x (suc (suc d2)) - (qpow q (idx j) + lin2 q x j)
        ≡⟨ cong (λ z → qpow x (suc (suc d2)) - (z + lin2 q x j)) step-q ⟩
      qpow x (suc (suc d2)) - (qpow q (suc (suc d2)) + lin2 q x j)
        ≡⟨ cong (λ z → qpow x (suc (suc d2)) - (qpow q (suc (suc d2)) + z))
             step-lin ⟩
      qpow x (suc (suc d2))
        - (qpow q (suc (suc d2)) + (x - q) * (embed (suc (suc d2)) * qpow q (suc d2)))
      ∎

  -- The whole difference rewritten as the scaled remainder.
  --
  -- 整个差改写为缩放后的余项。
  shift-step :
      (atanTerm x j - atanTerm q j) - lin2 q x j * atanInv j
    ≡ rem2 q x d2 * atanInv j
  shift-step = begin
      (atanTerm x j - atanTerm q j) - lin2 q x j * atanInv j
        ≡⟨ cong (λ z → z - lin2 q x j * atanInv j)
             (mul-sub-left (qpow x (idx j)) (qpow q (idx j)) (atanInv j)) ⟩
      ((qpow x (idx j) - qpow q (idx j)) * atanInv j) - lin2 q x j * atanInv j
        ≡⟨ rem2-open (atanInv j) (qpow x (idx j)) (qpow q (idx j)) (lin2 q x j) ⟩
      (qpow x (idx j) - (qpow q (idx j) + lin2 q x j)) * atanInv j
        ≡⟨ cong (_* atanInv j) step-bracket ⟩
      (qpow x (suc (suc d2))
         - (qpow q (suc (suc d2))
              + (x - q) * (embed (suc (suc d2)) * qpow q (suc d2))))
        * atanInv j
        ≡⟨⟩
      rem2 q x d2 * atanInv j
      ∎

------------------------------------------------------------------------
-- Scaling an alternating sum
--
-- 交错和的数乘

-- A constant may be pulled out of an alternating partial sum, signs
-- included, because the signed accumulation commutes with scaling.
--
-- 常数可以提出交错部分和，符号一并提出，因为带符号累加与数乘可交换。
altSum-scale : (c : ℚ) (a : ℕ → ℚ) (N : ℕ)
             → altSum (λ n → c * a n) N ≡ c * altSum a N
altSum-scale c a zero = sym (*-zeroʳ c)
altSum-scale c a (suc N) = begin
  altSum (λ n → c * a n) (suc N)
    ≡⟨⟩
  altSum (λ n → c * a n) N + sign N * (c * a N)
    ≡⟨ cong₂ _+_ (altSum-scale c a N) (slip c N (a N)) ⟩
  c * altSum a N + c * (sign N * a N)
    ≡⟨ sym (*-distribˡ-+ c (altSum a N) (sign N * a N)) ⟩
  c * (altSum a N + sign N * a N)
    ≡⟨ cong (c *_) (sym (altSum-suc a N)) ⟩
  c * altSum a (suc N)
  ∎
  where
  -- The sign passes across the scaling constant.
  --
  -- 符号可穿过数乘常数。
  slip : (c : ℚ) (n : ℕ) (b : ℚ) → sign n * (c * b) ≡ c * (sign n * b)
  slip c n b = begin
    sign n * (c * b)
      ≡⟨ sym (*-assoc (sign n) c b) ⟩
    (sign n * c) * b
      ≡⟨ cong (_* b) (*-comm (sign n) c) ⟩
    (c * sign n) * b
      ≡⟨ *-assoc c (sign n) b ⟩
    c * (sign n * b)
    ∎

------------------------------------------------------------------------
-- The difference quotient of the arctangent series
--
-- 反正切级数的差商

-- The gap of two partial sums at bases q and q' factors as the gap of
-- the bases times a bracket series, whose terms sit between the two
-- geometric powers. This is the identity every estimate of the
-- difference quotient starts from.
--
-- 底数 q 与 q' 处两个部分和之差，等于底数之差乘以一个括号级数，其通项夹在
-- 两个几何幂之间。这是差商的每个估计的出发点。
atanq-diff-factor : (q q' : ℚ) (N : ℕ)
                  → altSum (atanTerm q') N - altSum (atanTerm q) N
                    ≡ (q' - q)
                      * altSum (λ k → geomDiff q' q (idx k) * atanInv k) N
atanq-diff-factor q q' N = begin
  altSum (atanTerm q') N - altSum (atanTerm q) N
    ≡⟨ altSum-diff (atanTerm q') (atanTerm q) N ⟩
  altSum (λ n → atanTerm q' n - atanTerm q n) N
    ≡⟨ altSum-cong (λ n → atanTerm q' n - atanTerm q n)
         (λ n → (q' - q) * (geomDiff q' q (idx n) * atanInv n))
         (λ n → trans (diff-rhs q q' n)
                  (*-assoc (q' - q) (geomDiff q' q (idx n)) (atanInv n))) N ⟩
  altSum (λ n → (q' - q) * (geomDiff q' q (idx n) * atanInv n)) N
    ≡⟨ altSum-scale (q' - q)
         (λ k → geomDiff q' q (idx k) * atanInv k) N ⟩
  (q' - q) * altSum (λ k → geomDiff q' q (idx k) * atanInv k) N
  ∎
