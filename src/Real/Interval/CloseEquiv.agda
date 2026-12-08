------------------------------------------------------------------------
-- The neighbourhood relation and representative equivalence agree
--
-- 邻域关系与代表等价一致
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.CloseEquiv where

open import Data.Nat as Nat using (ℕ; _≥_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m)
  renaming (≤-trans to ≤N-trans)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _*_; _<_; _≤_; ∣_∣; -_)
open import Data.Rational.Properties using
  (≤-<-trans; <-≤-trans; ≤-trans; <-trans; +-mono-<; +-mono-≤; +-monoˡ-<
  ; +-monoʳ-<; +-assoc; +-comm; +-identityʳ; +-inverseʳ; ≤-refl; <⇒≤
  ; neg-antimono-<)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; subst; cong; trans; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (neg-involutive)
open import Real using (ε; half; 0<ε)
open import Real.Archimedean using (ε-archimedean)
open import Real.IntervalEquiv using (l; u; centre; width; centre-l; centre-u)
open import Real.Interval using (RealI; embedℚ; δ; δ-pos)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_)
open import Real.Interval.Budget using (four-halve; 0<halveQ)
open import Real.Interval.Continuity using (Close; sub-add-cancel)
open import Real.Interval.ContinuityClose using (abs-from)
open import Real.Interval.ContinuityMul using
  (u-sub-emb; l-add-emb; shift-inside; sub-left-<)
open import Real.Interval.Equiv using (_≈ℝ_)
open import Real.Interval.Kit using (halveQ; abs-swap)
open import Real.Interval.Mul.Order using (δ≤ε; δ-mono)
open import Real.Interval.Order using (_<ℝ_; l-mono'; u-mono')
open import Real.Interval.OrderLaws using
  (u≤c+w; centre-width≤l; width-below; width-dec; halved-tolerance-below)
open import Real.Interval.Rational using (r≤|r|; negsub)
open import Real.Interval.Reasoning using
  (begin<_; _≤⟨_⟩<_; _<⟨_⟩≤[_]; _≤⟨_⟩≤⟨_⟩<[_]; _<⟨_⟩≤⟨_⟩<[_])
open import Real.Interval.Reasoning.Nat using (beginℕ≤_; _≤ℕ⟨_⟩_; _≤ℕ∎)

------------------------------------------------------------------------
-- One-sided bounds from a strict modulus
--
-- 由严格模数得到两侧的界

-- A strict bound on an absolute value bounds the value from above.
--
-- 绝对值上的严格界给出数值本身的上界。
abs-lt-right : (a C : ℚ) → ∣ a ∣ < C → a < C
abs-lt-right a C h = ≤-<-trans (r≤|r| a) h

-- Moving a leading subtraction to the other side of a strict bound.
--
-- 把左侧的减项移到严格界的另一侧。
lt-of-diff : (a b c : ℚ) → a - b < c → a < c + b
lt-of-diff a b c h =
  subst (λ z → z < c + b) (sub-add-cancel a b) (+-monoˡ-< b h)

-- Moving a trailing addition off a strict bound.
--
-- 把右侧的加项从严格界上移走。
add-cancel : (a s : ℚ) → (a + s) + - s ≡ a
add-cancel a s = begin
    (a + s) + - s
      ≡⟨ +-assoc a s (- s) ⟩
    a + (s + - s)
      ≡⟨ cong (a +_) (+-inverseʳ s) ⟩
    a + 0ℚ
      ≡⟨ +-identityʳ a ⟩
    a
    ∎

lt-sub-right : (a b s : ℚ) → a + s < b → a < b - s
lt-sub-right a b s h =
  subst (λ z → z < b - s) (add-cancel a s) (+-monoˡ-< (- s) h)

-- Adding back a step that a bound already paid for restores the bound.
--
-- 把界里已经付掉的步长加回去，界回到原形。
add-back : (b s d : ℚ) → ((b - s) + d) + s ≡ b + d
add-back b s d = begin
    ((b - s) + d) + s
      ≡⟨ +-assoc (b - s) d s ⟩
    (b - s) + (d + s)
      ≡⟨ cong ((b - s) +_) (+-comm d s) ⟩
    (b - s) + (s + d)
      ≡⟨ sym (+-assoc (b - s) s d) ⟩
    ((b - s) + s) + d
      ≡⟨ cong (_+ d) (sub-add-cancel b s) ⟩
    b + d
    ∎

-- Four quarters minus one quarter sits one quarter above the base, so
-- the assembled budget closes against the base plus three quarters.
--
-- 四份四分之一减去一份，比基数高出三份四分之一；拼好的预算因此对基数
-- 加三份四分之一收口。
gap-shape : (b e : ℚ) → (b - e) + ((e + e) + (e + e)) ≡ b + (e + (e + e))
gap-shape b e = begin
    (b - e) + ((e + e) + (e + e))
      ≡⟨ cong ((b - e) +_) (+-assoc e e (e + e)) ⟩
    (b - e) + (e + (e + (e + e)))
      ≡⟨ sym (+-assoc (b - e) e (e + (e + e))) ⟩
    ((b - e) + e) + (e + (e + e))
      ≡⟨ cong (_+ (e + (e + e))) (sub-add-cancel b e) ⟩
    b + (e + (e + e))
    ∎

-- A narrow upper endpoint stays below a lower endpoint once the widths,
-- the centre gap and the dyadic step are paid out of four quarters.
--
-- 宽度、中心间隙与二进步长都从四份四分之一里支付后，窄的上端点落在
-- 下端点之下。
step-lt :
  (a cx cy ly w1 w2 s e εk d : ℚ) →
  a ≤ cx + w1 → w1 < e →
  s < e →
  cx < cy + εk → εk < e →
  cy - w2 ≤ ly → w2 < e →
  (e + e) + (e + e) ≡ d →
  a + s < ly + d
step-lt a cx cy ly w1 w2 s e εk d
  a≤ w1<e s<e cx< εk<e cyw≤ w2<e E4 =
  begin< a + s <⟨ first ⟩≤⟨ <⇒≤ second ⟩<[ third ]
  where
  first : a + s < cx + (e + e)
  first =
    subst (λ z → a + s < z) (+-assoc cx e e)
      (+-mono-< (≤-<-trans a≤ (+-monoʳ-< cx w1<e)) s<e)

  second : cx + (e + e) < cy + (e + (e + e))
  second =
    <-trans (+-monoˡ-< (e + e) cx<)
      (subst (λ z → (cy + εk) + (e + e) < z) (+-assoc cy e (e + e))
        (+-monoˡ-< (e + e) (+-monoʳ-< cy εk<e)))

  third : cy + (e + (e + e)) < ly + d
  third =
    subst (λ z → z < ly + d) (gap-shape cy e)
      (subst (λ z → (cy - e) + z < ly + d) (sym E4)
        (+-monoˡ-< d
          (<-≤-trans (+-monoʳ-< cy (neg-antimono-< w2<e)) cyw≤)))

------------------------------------------------------------------------
-- Neighbourhood gives equivalence
--
-- 由邻近得到等价

-- The shared ordering step: a small dyadic slack lifts an upper centre
-- past the lower centre at every finer level.
--
-- 共用的排序步骤：一份小的二进余量把上层中心顶到下层中心之上，并在
-- 更细的层上保持。
centre-tail : (d : ℚ) (x y : RealI) (m : ℕ) →
  u x m + δ m < l y m + d →
  ∀ n → n ≥ m → centre x n < centre y n + d
centre-tail d x y m u< n m≤n =
  begin< centre x n
    ≤⟨ step1 ⟩<
  u x m
    ≤⟨ step2 ⟩<
  u x m + δ m
    <⟨ u< ⟩≤[
  center-d ]
  where
  step1 : centre x n ≤ u x m
  step1 = ≤-trans (centre-u x n) (u-mono' x {m} {n} m≤n)

  step2 : u x m ≤ u x m + δ m
  step2 = subst (λ z → z ≤ u x m + δ m) (+-identityʳ (u x m))
            (+-mono-≤ (≤-refl {x = u x m}) (<⇒≤ (δ-pos m)))

  center-d : l y m + d ≤ centre y n + d
  center-d = +-mono-≤ (≤-trans (l-mono' y {m} {n} m≤n) (centre-l y n)) (≤-refl {x = d})

-- One close direction orders the centres at every finer level.
--
-- 一个邻域方向在更细的层上给出中心的序。
centre-lt : (d : ℚ) (x y : RealI) → x -ℝ embedℚ d <ℝ y →
  Σ ℕ (λ m → ∀ n → n ≥ m → centre x n < centre y n + d)
centre-lt d x y (m , h) = m , centre-tail d x y m u<
  where
  u< : u x m + δ m < l y m + d
  u< = lt-of-diff (u x m + δ m) d (l y m)
         (subst (λ z → z < l y m) (u-sub-emb x d m) h)

-- The same ordering, read off a shifted right endpoint.
--
-- 同一序关系，从右端点的平移形式读出。
centre-lt-add : (d : ℚ) (x y : RealI) → x <ℝ y +ℝ embedℚ d →
  Σ ℕ (λ m → ∀ n → n ≥ m → centre x n < centre y n + d)
centre-lt-add d x y (m , h) = m , centre-tail d x y m u<
  where
  u< : u x m + δ m < l y m + d
  u< = subst (λ z → u x m + δ m < z) (add-back (l y m) (δ m) d)
         (+-monoˡ-< (δ m) (subst (λ z → u x m < z) (l-add-emb y d m) h))

-- A two-sided strict bound on a difference bounds its absolute value.
--
-- 差值的两侧严格界给出其绝对值的界。
abs-of-lt : (d : ℚ) (a b : ℚ) → a < b + d → b < a + d → ∣ a - b ∣ ≤ d
abs-of-lt d a b a< b< = abs-from (a - b) d (<⇒≤ lo) (<⇒≤ hi)
  where
  hi : a - b < d
  hi = sub-left-< a b d a<

  swapped : b - a < d
  swapped = sub-left-< b a d b<

  lo : - d < a - b
  lo = subst (λ z → - d < z) (neg-involutive (a - b))
         (neg-antimono-<
           (subst (λ z → z < d) (sym (negsub a b)) swapped))

-- Two one-sided centre bounds give an absolute bound past both witnesses.
--
-- 两个单侧中心界在两条见证之后给出绝对值的界。
abs-gap : (d : ℚ) (x y : RealI) →
  (Σ ℕ (λ m → ∀ n → n ≥ m → centre x n < centre y n + d)) →
  (Σ ℕ (λ m → ∀ n → n ≥ m → centre y n < centre x n + d)) →
  Σ ℕ (λ N → ∀ n → n ≥ N → ∣ centre x n - centre y n ∣ ≤ d)
abs-gap d x y left right = n , bound
  where
  n : ℕ
  n = Nat._⊔_ (proj₁ left) (proj₁ right)

  n₁ : n ≥ proj₁ left
  n₁ = m≤m⊔n (proj₁ left) (proj₁ right)

  n₂ : n ≥ proj₁ right
  n₂ = m≤n⊔m (proj₁ left) (proj₁ right)

  bound : ∀ j → j ≥ n → ∣ centre x j - centre y j ∣ ≤ d
  bound j j≥n = abs-of-lt d (centre x j) (centre y j)
    (proj₂ left j (≤N-trans n₁ j≥n)) (proj₂ right j (≤N-trans n₂ j≥n))

-- Closing at every positive radius is representative equivalence, so the
-- neighbourhood form loses nothing against `_≈ℝ_`.
--
-- 在每个正半径上都邻近即代表等价，邻域形式相对 `_≈ℝ_` 没有损失。
equiv-of-close : (x y : RealI) → (∀ d → 0ℚ < d → Close d x y) → x ≈ℝ y
equiv-of-close x y H k = proj₁ gap , step
  where
  d : ℚ
  d = ε k * half

  0<d : 0ℚ < d
  0<d = 0<halveQ (0<ε k)

  cl = H d 0<d

  gap : Σ ℕ (λ N → ∀ n → n ≥ N → ∣ centre x n - centre y n ∣ ≤ d)
  gap = abs-gap d x y (centre-lt d x y (proj₁ cl)) (centre-lt-add d y x (proj₂ cl))

  step : ∀ n → n ≥ proj₁ gap → ∣ centre x n - centre y n ∣ < ε k
  step n n≥ = ≤-<-trans (proj₂ gap n n≥) (halved-tolerance-below (ε k) (0<ε k))

------------------------------------------------------------------------
-- Equivalence gives neighbourhood
--
-- 由等价得到邻近

-- Equivalence at every level gives the two strict endpoint bounds of the
-- open ball of radius `d`.
--
-- 逐层等价给出半径 `d` 的开球所需的两个严格端点界。
close-of-equiv : (x y : RealI) → x ≈ℝ y → (d : ℚ) → 0ℚ < d → Close d x y
close-of-equiv x y x≈y d 0<d = (n , left) , (n , right)
  where
  e : ℚ
  e = halveQ (halveQ d)

  0<e : 0ℚ < e
  0<e = 0<halveQ (0<halveQ 0<d)

  E4 : (e + e) + (e + e) ≡ d
  E4 = four-halve d

  ek : Σ ℕ (λ k → ε k < e)
  ek = ε-archimedean e 0<e

  k : ℕ
  k = proj₁ ek

  εk<e : ε k < e
  εk<e = proj₂ ek

  gx : Σ ℕ (λ N → ∀ n → n ≥ N → ∣ centre x n - centre y n ∣ < ε k)
  gx = x≈y k

  bx : Σ ℕ (λ m → width x m < e)
  bx = width-below x e 0<e

  by : Σ ℕ (λ m → width y m < e)
  by = width-below y e 0<e

  n₁ : ℕ
  n₁ = Nat._⊔_ (proj₁ gx) (proj₁ bx)

  n₂ : ℕ
  n₂ = Nat._⊔_ n₁ (proj₁ by)

  n : ℕ
  n = Nat._⊔_ n₂ k

  N≤n : n ≥ proj₁ gx
  N≤n = beginℕ≤ proj₁ gx
          ≤ℕ⟨ m≤m⊔n (proj₁ gx) (proj₁ bx) ⟩
        n₁
          ≤ℕ⟨ m≤m⊔n n₁ (proj₁ by) ⟩
        n₂
          ≤ℕ⟨ m≤m⊔n n₂ k ⟩
        n ≤ℕ∎

  mx≤n : n ≥ proj₁ bx
  mx≤n = beginℕ≤ proj₁ bx
           ≤ℕ⟨ m≤n⊔m (proj₁ gx) (proj₁ bx) ⟩
         n₁
           ≤ℕ⟨ m≤m⊔n n₁ (proj₁ by) ⟩
         n₂
           ≤ℕ⟨ m≤m⊔n n₂ k ⟩
         n ≤ℕ∎

  my≤n : n ≥ proj₁ by
  my≤n = ≤N-trans (m≤n⊔m n₁ (proj₁ by)) (m≤m⊔n n₂ k)

  k≤n : n ≥ k
  k≤n = m≤n⊔m n₂ k

  gapx : ∣ centre x n - centre y n ∣ < ε k
  gapx = proj₂ gx n N≤n

  gapy : ∣ centre y n - centre x n ∣ < ε k
  gapy = subst (λ z → z < ε k) (abs-swap (centre x n) (centre y n)) gapx

  wxn : width x n < e
  wxn = ≤-<-trans (width-dec x {proj₁ bx} {n} mx≤n) (proj₂ bx)

  wyn : width y n < e
  wyn = ≤-<-trans (width-dec y {proj₁ by} {n} my≤n) (proj₂ by)

  δn : δ n < e
  δn = begin< δ n ≤⟨ δ-mono {k} {n} k≤n ⟩≤⟨ δ≤ε k ⟩<[ εk<e ]

  cx< : centre x n < centre y n + ε k
  cx< = subst (λ z → centre x n < z) (+-comm (ε k) (centre y n))
          (lt-of-diff (centre x n) (centre y n) (ε k)
            (abs-lt-right (centre x n - centre y n) (ε k) gapx))

  cy< : centre y n < centre x n + ε k
  cy< = subst (λ z → centre y n < z) (+-comm (ε k) (centre x n))
          (lt-of-diff (centre y n) (centre x n) (ε k)
            (abs-lt-right (centre y n - centre x n) (ε k) gapy))

  sumx : u x n + δ n < l y n + d
  sumx = step-lt (u x n) (centre x n) (centre y n) (l y n)
           (width x n) (width y n) (δ n) e (ε k) d
           (u≤c+w x n) wxn δn cx< εk<e (centre-width≤l y n) wyn E4

  sumy : u y n + δ n < l x n + d
  sumy = step-lt (u y n) (centre y n) (centre x n) (l x n)
           (width y n) (width x n) (δ n) e (ε k) d
           (u≤c+w y n) wyn δn cy< εk<e (centre-width≤l x n) wxn E4

  left : u (x -ℝ embedℚ d) n < l y n
  left = subst (λ z → z < l y n) (sym (u-sub-emb x d n))
           (sub-left-< (u x n + δ n) d (l y n)
             (subst (λ z → u x n + δ n < z) (sym (+-comm d (l y n))) sumx))

  right : u y n < l (x +ℝ embedℚ d) n
  right = subst (λ z → u y n < z) (sym (l-add-emb x d n))
            (subst (λ z → u y n < z) (sym (shift-inside (l x n) d (δ n)))
              (lt-sub-right (u y n) (l x n + d) (δ n) sumy))
