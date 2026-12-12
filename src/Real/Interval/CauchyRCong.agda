------------------------------------------------------------------------
-- Cauchy condition is invariant under pointwise equivalence
--
-- 柯西条件在逐点等价下不变
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.CauchyRCong where

open import Data.Nat using (ℕ; suc; _⊔_; _≥_) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m)
  renaming (≤-trans to ≤ℕ-trans; ≤-refl to ≤ℕ-refl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _<_; _≤_; ∣_∣)
open import Data.Rational.Properties using
  (≤-refl; ≤-reflexive; ≤-trans; <-trans; ≤-<-trans; +-mono-<; +-mono-≤-<)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Real using (ε; 0<ε)
open import Real.IntervalEquiv using (centre; width; centre-diff)
open import Real.Interval using (RealI)
open import Real.Interval.Budget using (eight; eight-eighth; 0<halveQ)
open import Real.Interval.Complete using (CauchyR)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym)
open import Real.Interval.Kit using
  (halveQ; 0<half; pos-lt-double; tri-diff; abs-swap)
open import Real.Interval.RegTendsto using (ε-suc<)
open import Real.Interval.RegularRep using (reg; i; width-i)
open import Real.Interval.Reasoning using
  (begin<_; _≤⟨_⟩<[_]; _≤⟨_⟩<⟨_⟩<[_]; _<⟨_⟩<[_]; _<⟨_⟩≈[_])

------------------------------------------------------------------------
-- Three halves of a tolerance
--
-- 容差的三次取半

-- The tolerance is spent on one level plus two endpoint widths, so the
-- doubling budget needs a third of the target in each slot and an eighth
-- left over. Three halves keep the arithmetic in one name.
--
-- 预算花在一层容差与两份端点宽度上，故每个槽位取目标的八分之一，收尾还
-- 留一份八分之一。三次取半把它收进一个名字。
third-half : ℚ → ℚ
third-half d = halveQ (halveQ (halveQ d))

-- Three halves of a positive tolerance stay positive.
--
-- 正容差的三次取半仍为正。
third-half-pos : (d : ℚ) → 0ℚ < d → 0ℚ < third-half d
third-half-pos d 0<d = 0<halveQ (0<halveQ (0<halveQ 0<d))

-- Eight copies of three halves give back the tolerance.
--
-- 三次取半的八份还原为容差。
third-half-eight : (d : ℚ) → eight (third-half d) ≡ d
third-half-eight d = eight-eighth d

------------------------------------------------------------------------
-- A single regular endpoint gap
--
-- 单一正则层上的端点间隙

-- The middle read is compared with the source at the same index: one side
-- pays a regular width, the other the agreement tolerance.
--
-- 中间读数与源在同一下标处比较：一侧付一份正则宽度，另一侧付一致容差。
endpoint-mid : (x y : RealI) (t ix N M : ℕ) (e : ℚ)
  → 0ℚ < e → ε t < e → width x ix < ε (suc t) → ix ≤ℕ M → N ≤ℕ M
  → (∀ n → n ≥ N → ∣ centre x n - centre y n ∣ < ε t)
  → ∣ centre x ix - centre y M ∣ < ε (suc t) + ε t
endpoint-mid x y t ix N M e 0<e εt<e wx hix hN agree =
  begin<
    ∣ centre x ix - centre y M ∣
  ≤⟨ tri-diff (centre x ix) (centre x M) (centre y M) ⟩<[
    +-mono-< (≤-<-trans (centre-diff x ix ix M (≤ℕ-refl) hix) wx)
             (agree M hN) ]

-- Both representatives are read at their own regular indices, so each read
-- sits inside its own layer: one width below, the agreement tolerance in
-- the middle, one width above. The middle index lies past both regular
-- indices and past the agreement depth, so neither side hangs free.
--
-- 两个代表各自在自己的正则下标处读出，故每个读数都落在自己的层内：下方
-- 一份宽度、中间一致容差、上方一份宽度。中间下标位于两个正则下标与一致
-- 深度之后，两侧都不悬空。
endpoint-at : (x y : RealI) (t ix iy N M : ℕ) (e : ℚ)
  → 0ℚ < e → ε t < e
  → width x ix < ε (suc t) → width y iy < ε (suc t)
  → ix ≤ℕ M → iy ≤ℕ M → N ≤ℕ M
  → (∀ n → n ≥ N → ∣ centre x n - centre y n ∣ < ε t)
  → ∣ centre x ix - centre y iy ∣ < (e + e) + e
endpoint-at x y t ix iy N M e 0<e εt<e wx wy hix hiy hN agree =
  begin<
    ∣ centre x ix - centre y iy ∣
  ≤⟨ tri-diff (centre x ix) (centre y M) (centre y iy) ⟩<⟨
    +-mono-< (endpoint-mid x y t ix N M e 0<e εt<e wx hix hN agree)
             (≤-<-trans (centre-diff y iy M iy hiy (≤ℕ-refl)) wy) ⟩<[
    +-mono-< (+-mono-< (ε-suc< t e εt<e) εt<e) (ε-suc< t e εt<e) ]

------------------------------------------------------------------------
-- The three-way maximum
--
-- 三路取大

-- The middle index must pass two regular indices and one agreement depth;
-- folding the maximum into one name pins its three bounds.
--
-- 中间下标须越过两个正则下标与一个一致深度；把最大值收进一个名字，它的
-- 三条界即可分别陈述。
max3 : ℕ → ℕ → ℕ → ℕ
max3 a b c = (a ⊔ b) ⊔ c

-- The first argument lies below the three-way maximum.
--
-- 第一个变元低于三路最大值。
max3-ˡ : ∀ a b c → a ≤ℕ max3 a b c
max3-ˡ a b c = ≤ℕ-trans (m≤m⊔n a b) (m≤m⊔n (a ⊔ b) c)

-- The second argument lies below the three-way maximum.
--
-- 第二个变元低于三路最大值。
max3-ᵐ : ∀ a b c → b ≤ℕ max3 a b c
max3-ᵐ a b c = ≤ℕ-trans (m≤n⊔m a b) (m≤m⊔n (a ⊔ b) c)

-- The third argument lies below the three-way maximum.
--
-- 第三个变元低于三路最大值。
max3-ʳ : ∀ a b c → c ≤ℕ max3 a b c
max3-ʳ a b c = m≤n⊔m (a ⊔ b) c

-- The middle index is built and the two regular widths are read off the
-- record, so the caller only supplies the agreement depth and its witness.
--
-- 中间下标在此组装、两份正则宽度由记录读出，调用方只交一致深度与其见证。
endpoint-aux : (x y : RealI) (t N : ℕ) (e : ℚ)
  → 0ℚ < e → ε t < e
  → (∀ n → n ≥ N → ∣ centre x n - centre y n ∣ < ε t)
  → ∣ reg x t - reg y t ∣ < (e + e) + e
endpoint-aux x y t N e 0<e εt<e agree =
  endpoint-at x y t (i x t) (i y t) N (max3 (i x t) (i y t) N) e 0<e εt<e
    (width-i x t) (width-i y t)
    (max3-ˡ (i x t) (i y t) N)
    (max3-ᵐ (i x t) (i y t) N)
    (max3-ʳ (i x t) (i y t) N)
    agree

-- The agreement depth and the middle index are read off the equivalence.
--
-- 一致深度与中间下标由等价关系读出。
endpoint : (x y : RealI) (t : ℕ) (e : ℚ)
  → 0ℚ < e → ε t < e → x ≈ℝ y
  → ∣ reg x t - reg y t ∣ < (e + e) + e
endpoint x y t e 0<e εt<e x≈y =
  endpoint-aux x y t (proj₁ (x≈y t)) e 0<e εt<e (proj₂ (x≈y t))

------------------------------------------------------------------------
-- Ending below the target
--
-- 收尾低于目标

-- A positive tolerance has a positive double.
--
-- 正容差的两倍仍正。
0<double : (e : ℚ) → 0ℚ < e → 0ℚ < e + e
0<double e 0<e = <-trans 0<e (pos-lt-double e 0<e)

-- A tolerance sits below four times itself.
--
-- 容差低于其自身的四份。
e-under-four : (e : ℚ) → 0ℚ < e → e < (e + e) + (e + e)
e-under-four e 0<e =
  begin<
    e
  <⟨ pos-lt-double e 0<e ⟩<[
    pos-lt-double (e + e) (0<double e 0<e) ]

-- A tolerance sits below its own eight copies, so the level tolerance also
-- sits below the target.
--
-- 容差低于其自身的八份，故层容差也低于目标。
e-under-eight : (e : ℚ) → 0ℚ < e → e < eight e
e-under-eight e 0<e =
  <-trans (e-under-four e 0<e)
    (pos-lt-double ((e + e) + (e + e))
      (0<double (e + e) (0<double e 0<e)))

-- Seven copies regroup to a symmetric shape.
--
-- 七份容差重排为对称形状。
seven-shape : (e : ℚ) →
  ((e + e) + e) + (e + ((e + e) + e))
    ≡ ((e + e) + (e + e)) + ((e + e) + e)
seven-shape e =
  solve 1 (λ e → (((e :+ e) :+ e) :+ (e :+ ((e :+ e) :+ e)))
                := (((e :+ e) :+ (e :+ e)) :+ ((e :+ e) :+ e)))
          refl e

-- Seven copies stay below eight copies.
--
-- 七份容差低于八份容差。
seven-under-eight : (e : ℚ) → 0ℚ < e →
  ((e + e) + (e + e)) + ((e + e) + e)
    < ((e + e) + (e + e)) + ((e + e) + (e + e))
seven-under-eight e 0<e =
  +-mono-≤-< (≤-refl {((e + e) + (e + e))})
    (+-mono-≤-< (≤-refl {e + e}) (pos-lt-double e 0<e))

-- The assembled seven-piece budget closes below the target.
--
-- 组装好的七份预算对目标收口。
budget-seven : (d e : ℚ) → 0ℚ < e → eight e ≡ d
  → ((e + e) + e) + (e + ((e + e) + e)) < d
budget-seven d e 0<e e8 =
  ≤-<-trans (≤-reflexive (seven-shape e))
    ((((e + e) + (e + e)) + ((e + e) + e)) <⟨ seven-under-eight e 0<e ⟩≈[ e8 ])

------------------------------------------------------------------------
-- The tail of the transported family
--
-- 搬运后族的尾部

-- The cross gap between one transported representative and the source read
-- of its partner: one step at the source tail and one at the partner's own
-- equivalence.
--
-- 一个搬运后的代表与其伙伴的源读数之间的跨间隙：先在源尾部走一步，再在
-- 伙伴自身的等价处走一步。
tail-mid : (f g : ℕ → RealI) (h : ∀ n → f n ≈ℝ g n) (e : ℚ) (e-pos : 0ℚ < e)
  (t N : ℕ) (εt<e : ε t < e)
  (tf : ∀ n m → n ≥ N → m ≥ N → ∣ reg (f n) t - reg (f m) t ∣ < e)
  (n m : ℕ) (n≥N : n ≥ N) (m≥N : m ≥ N)
  → ∣ reg (f n) t - reg (g m) t ∣ < e + ((e + e) + e)
tail-mid f g h e e-pos t N εt<e tf n m n≥N m≥N =
  begin<
    ∣ reg (f n) t - reg (g m) t ∣
  ≤⟨ tri-diff (reg (f n) t) (reg (f m) t) (reg (g m) t) ⟩<[
    +-mono-< (tf n m n≥N m≥N)
      (≤-<-trans (≤-reflexive (abs-swap (reg (f m) t) (reg (g m) t)))
        (endpoint (g m) (f m) t e e-pos εt<e (≈ℝ-sym (h m)))) ]

-- Every pair of transported representatives splits at the source pair, so
-- the two endpoint gaps are paid at each own's equivalence and the source
-- gap stays below the level tolerance.
--
-- 搬运后的每一对代表都在源对上分流，故两个端点间隙各按各自的等价付费，
-- 源间隙留在层容差以下。
tail-g : (f g : ℕ → RealI) (h : ∀ n → f n ≈ℝ g n) (e : ℚ) (e-pos : 0ℚ < e)
  (t N : ℕ) (εt<e : ε t < e)
  (tf : ∀ n m → n ≥ N → m ≥ N → ∣ reg (f n) t - reg (f m) t ∣ < e)
  (d : ℚ) (e8 : eight e ≡ d) (n m : ℕ) (n≥N : n ≥ N) (m≥N : m ≥ N)
  → ∣ reg (g n) t - reg (g m) t ∣ < d
tail-g f g h e e-pos t N εt<e tf d e8 n m n≥N m≥N =
  begin<
    ∣ reg (g n) t - reg (g m) t ∣
  ≤⟨ tri-diff (reg (g n) t) (reg (f n) t) (reg (g m) t) ⟩<⟨
    +-mono-< (endpoint (g n) (f n) t e e-pos εt<e (≈ℝ-sym (h n)))
             (tail-mid f g h e e-pos t N εt<e tf n m n≥N m≥N) ⟩<[
    budget-seven d e e-pos e8 ]

------------------------------------------------------------------------
-- Transporting a Cauchy witness
--
-- 搬运柯西见证

-- A source witness at the eighth tolerance transports piecewise: the level
-- survives, the index survives, and only the tail is rebuilt.
--
-- 八分之一容差处的源见证逐段搬运：层与指标原样保留，只重建尾部。
cong-body : (f g : ℕ → RealI) (h : ∀ n → f n ≈ℝ g n) (e d : ℚ)
  (e-pos : 0ℚ < e) (e8 : eight e ≡ d)
  → Σ ℕ (λ t → (ε t < e) ×
      Σ ℕ (λ N → ∀ n m → n ≥ N → m ≥ N →
        ∣ reg (f n) t - reg (f m) t ∣ < e))
  → Σ ℕ (λ t → (ε t < d) ×
      Σ ℕ (λ N → ∀ n m → n ≥ N → m ≥ N →
        ∣ reg (g n) t - reg (g m) t ∣ < d))
cong-body f g h e d e-pos e8 =
  λ { (t , εt<e , N , tf) →
      t , <-trans εt<e (e <⟨ e-under-eight e e-pos ⟩≈[ e8 ])
        , N , λ n m n≥N m≥N →
            tail-g f g h e e-pos t N εt<e tf d e8 n m n≥N m≥N }

-- The Cauchy condition is invariant under pointwise equivalence.
--
-- 柯西条件在逐点等价下不变。
CauchyR-cong : (f g : ℕ → RealI) → (∀ n → f n ≈ℝ g n) → CauchyR f → CauchyR g
CauchyR-cong f g h cf d d-pos =
  cong-body f g h (third-half d) d (third-half-pos d d-pos) (third-half-eight d)
    (cf (third-half d) (third-half-pos d d-pos))
