------------------------------------------------------------------------
-- The total exponential is congruent in its argument
--
-- 全域指数在自变量上同余
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.ExpTCong where

open import Data.Nat using (ℕ; _+_; _∸_; _≤_)
open import Data.Nat.Properties using (≤-total; m+[n∸m]≡n)
open import Data.Product using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Morphism.Bundles using (SetoidHomomorphism)
open import Relation.Binary.PropositionalEquality using (cong)

open import Real using (embed; embed-+-hom)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_)
open import Real.Interval.ArithLaws using (+ℝ-assoc)
open import Real.Interval.Embed using (embedℚ-+; embedℚ-cong)
open import Real.Interval.Equiv using
  (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans; RealSetoid)
open import Real.Interval.Elementary.Exp using (expℝ)
open import Real.Interval.Elementary.ExpLaws using (expℝ-cong; expℝ-pos)
open import Real.Interval.Elementary.ExpNeg using (expInv)
open import Real.Interval.Elementary.ExpTotal using
  (arch-shift-nonNeg; shift-real; shift-e-nonNeg; exp-inv-pair; expT)
open import Real.Interval.Exp.AddReal using (0≤add; expℝ-add-real)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-assoc; *ℝ-comm; *ℝ-identityʳ)
open import Real.Interval.Mul.Order using (+ℝ-cong; pos*pos)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (≤ℝ-resp-≈)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.RecipLaws using (recipℝ-cong; recipℝ-mul)

------------------------------------------------------------------------
-- Layer arithmetic
--
-- 层数算术

-- One layer of the embedded index adds to the other.
--
-- 嵌入下标的一层与另一层相加。
emb-add : (n k : ℕ) →
  embedℚ (embed (n + k)) ≈ℝ embedℚ (embed n) +ℝ embedℚ (embed k)
emb-add n k =
  ≈ℝ-trans (embedℚ-cong (embed-+-hom n k)) (embedℚ-+ (embed n) (embed k))

-- Adding a layer to the argument equals adding the two layers separately.
--
-- 给自变量加一层等于把两层分别相加。
arg-shift-up : (x : RealI) (n k : ℕ) →
  x +ℝ embedℚ (embed (n + k)) ≈ℝ
    (x +ℝ embedℚ (embed n)) +ℝ embedℚ (embed k)
arg-shift-up x n k =
  ≈ℝ-trans (+ℝ-cong ≈ℝ-refl (emb-add n k))
    (≈ℝ-sym (+ℝ-assoc x (embedℚ (embed n)) (embedℚ (embed k))))

-- A non-negative shifted argument stays non-negative one layer higher.
--
-- 非负的平移自变量再升一层仍然非负。
shift-witness-up : (x : RealI) (n k : ℕ)
  (wn : 0ℝ ≤ℝ (x +ℝ embedℚ (embed n))) →
  0ℝ ≤ℝ (x +ℝ embedℚ (embed (n + k)))
shift-witness-up x n k wn =
  ≤ℝ-resp-≈ ≈ℝ-refl (≈ℝ-sym (arg-shift-up x n k))
    (0≤add (x +ℝ embedℚ (embed n)) (embedℚ (embed k)) wn
      (shift-e-nonNeg k))

------------------------------------------------------------------------
-- The inverse of the exponential
--
-- 指数的倒数

-- The inverse of the exponential is congruent in its argument.
--
-- 指数的倒数在自变量上同余。
expInv-cong : (a a' : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤a' : 0ℝ ≤ℝ a') →
  a ≈ℝ a' → expInv a 0≤a ≈ℝ expInv a' 0≤a'
expInv-cong a a' 0≤a 0≤a' a≈a' =
  recipℝ-cong (expℝ a 0≤a) (expℝ a' 0≤a')
    (expℝ-pos a 0≤a) (expℝ-pos a' 0≤a')
    (expℝ-cong a a' 0≤a 0≤a' a≈a')

-- The inverse of the exponential turns an argument sum into a product.
--
-- 指数的倒数把自变量之和化成乘积。
expInv-add : (a b : RealI) (0≤a : 0ℝ ≤ℝ a) (0≤b : 0ℝ ≤ℝ b) →
  expInv (a +ℝ b) (0≤add a b 0≤a 0≤b) ≈ℝ
    expInv a 0≤a *ℝ expInv b 0≤b
expInv-add a b 0≤a 0≤b =
  ≈ℝ-trans
    (recipℝ-cong (expℝ (a +ℝ b) (0≤add a b 0≤a 0≤b))
      (expℝ a 0≤a *ℝ expℝ b 0≤b)
      (expℝ-pos (a +ℝ b) (0≤add a b 0≤a 0≤b))
      (pos*pos (expℝ a 0≤a) (expℝ b 0≤b)
        (expℝ-pos a 0≤a) (expℝ-pos b 0≤b))
      (expℝ-add-real a 0≤a b 0≤b))
    (recipℝ-mul (expℝ a 0≤a) (expℝ b 0≤b)
      (expℝ-pos a 0≤a) (expℝ-pos b 0≤b))

-- Two layers of the shift combine into one inverse.
--
-- 平移的两层合成一个倒数。
expInv-layer : (n k : ℕ) →
  expInv (embedℚ (embed (n + k))) (shift-e-nonNeg (n + k)) ≈ℝ
    expInv (embedℚ (embed n)) (shift-e-nonNeg n)
      *ℝ expInv (embedℚ (embed k)) (shift-e-nonNeg k)
expInv-layer n k =
  ≈ℝ-trans
    (expInv-cong (embedℚ (embed (n + k)))
      (embedℚ (embed n) +ℝ embedℚ (embed k))
      (shift-e-nonNeg (n + k))
      (0≤add (embedℚ (embed n)) (embedℚ (embed k))
        (shift-e-nonNeg n) (shift-e-nonNeg k))
      (emb-add n k))
    (expInv-add (embedℚ (embed n)) (embedℚ (embed k))
      (shift-e-nonNeg n) (shift-e-nonNeg k))

------------------------------------------------------------------------
-- One layer cancelled
--
-- 抵消一层

-- The exponential of a shifted argument, multiplied by the layer's inverse,
-- returns the exponential of the lower layer.
--
-- 平移自变量的指数乘以该层的倒数，回到低一层的指数。
exp-descend : (p r : RealI) (0≤p : 0ℝ ≤ℝ p) (0≤r : 0ℝ ≤ℝ r) →
  expℝ (p +ℝ r) (0≤add p r 0≤p 0≤r) *ℝ expInv r 0≤r ≈ℝ expℝ p 0≤p
exp-descend p r 0≤p 0≤r =
  beginℝ
    expℝ (p +ℝ r) (0≤add p r 0≤p 0≤r) *ℝ expInv r 0≤r
      ≈ℝ⟨ *ℝ-cong (expℝ-add-real p 0≤p r 0≤r) ≈ℝ-refl ⟩
    (expℝ p 0≤p *ℝ expℝ r 0≤r) *ℝ expInv r 0≤r
      ≈ℝ⟨ *ℝ-assoc (expℝ p 0≤p) (expℝ r 0≤r) (expInv r 0≤r) ⟩
    expℝ p 0≤p *ℝ (expℝ r 0≤r *ℝ expInv r 0≤r)
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (exp-inv-pair r 0≤r) ⟩
    expℝ p 0≤p *ℝ 1ℝ
      ≈ℝ⟨ *ℝ-identityʳ (expℝ p 0≤p) ⟩
    expℝ p 0≤p
  ∎ℝ

------------------------------------------------------------------------
-- The shifted value at a higher layer
--
-- 高一层的平移值

-- Raising the layer by a non-negative index keeps the shifted value.
--
-- 把层数升高一个非负下标，平移值不变。
shift-layer-up : (x : RealI) (n k : ℕ)
  (wn : 0ℝ ≤ℝ (x +ℝ embedℚ (embed n)))
  (wnk : 0ℝ ≤ℝ (x +ℝ embedℚ (embed (n + k)))) →
  shift-real x (n + k , wnk) ≈ℝ shift-real x (n , wn)
shift-layer-up x n k wn wnk =
  beginℝ
    shift-real x (n + k , wnk)
      ≈ℝ⟨ *ℝ-cong
             (expℝ-cong (x +ℝ embedℚ (embed (n + k)))
               ((x +ℝ embedℚ (embed n)) +ℝ embedℚ (embed k))
               wnk
               (0≤add (x +ℝ embedℚ (embed n)) (embedℚ (embed k)) wn
                 (shift-e-nonNeg k))
               (arg-shift-up x n k))
             ≈ℝ-refl ⟩
    expℝ ((x +ℝ embedℚ (embed n)) +ℝ embedℚ (embed k))
           (0≤add (x +ℝ embedℚ (embed n)) (embedℚ (embed k)) wn
             (shift-e-nonNeg k))
      *ℝ expInv (embedℚ (embed (n + k))) (shift-e-nonNeg (n + k))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl (expInv-layer n k) ⟩
    expℝ ((x +ℝ embedℚ (embed n)) +ℝ embedℚ (embed k))
           (0≤add (x +ℝ embedℚ (embed n)) (embedℚ (embed k)) wn
             (shift-e-nonNeg k))
      *ℝ (expInv (embedℚ (embed n)) (shift-e-nonNeg n)
          *ℝ expInv (embedℚ (embed k)) (shift-e-nonNeg k))
      ≈ℝ⟨ *ℝ-cong ≈ℝ-refl
             (*ℝ-comm (expInv (embedℚ (embed n)) (shift-e-nonNeg n))
               (expInv (embedℚ (embed k)) (shift-e-nonNeg k))) ⟩
    expℝ ((x +ℝ embedℚ (embed n)) +ℝ embedℚ (embed k))
           (0≤add (x +ℝ embedℚ (embed n)) (embedℚ (embed k)) wn
             (shift-e-nonNeg k))
      *ℝ (expInv (embedℚ (embed k)) (shift-e-nonNeg k)
          *ℝ expInv (embedℚ (embed n)) (shift-e-nonNeg n))
      ≈ℝ⟨ ≈ℝ-sym (*ℝ-assoc
             (expℝ ((x +ℝ embedℚ (embed n)) +ℝ embedℚ (embed k))
               (0≤add (x +ℝ embedℚ (embed n)) (embedℚ (embed k)) wn
                 (shift-e-nonNeg k)))
             (expInv (embedℚ (embed k)) (shift-e-nonNeg k))
             (expInv (embedℚ (embed n)) (shift-e-nonNeg n))) ⟩
    (expℝ ((x +ℝ embedℚ (embed n)) +ℝ embedℚ (embed k))
            (0≤add (x +ℝ embedℚ (embed n)) (embedℚ (embed k)) wn
              (shift-e-nonNeg k))
      *ℝ expInv (embedℚ (embed k)) (shift-e-nonNeg k))
      *ℝ expInv (embedℚ (embed n)) (shift-e-nonNeg n)
      ≈ℝ⟨ *ℝ-cong
             (exp-descend (x +ℝ embedℚ (embed n)) (embedℚ (embed k)) wn
               (shift-e-nonNeg k))
             ≈ℝ-refl ⟩
    expℝ (x +ℝ embedℚ (embed n)) wn
      *ℝ expInv (embedℚ (embed n)) (shift-e-nonNeg n)
  ∎ℝ

------------------------------------------------------------------------
-- Congruence at comparable layers
--
-- 可比层数上的同余

-- Arguments that are congruent make the shifted arguments congruent.
--
-- 同余的自变量使平移自变量同余。
arg-shift-cong : (x y : RealI) (n m : ℕ) →
  x ≈ℝ y → embedℚ (embed n) ≈ℝ embedℚ (embed m) →
  x +ℝ embedℚ (embed n) ≈ℝ y +ℝ embedℚ (embed m)
arg-shift-cong x y n m x≈y e≈ =
  ≈ℝ-trans (+ℝ-cong x≈y ≈ℝ-refl) (+ℝ-cong ≈ℝ-refl e≈)

-- Shifted values at two layers agree as soon as the arguments do.
--
-- 只要自变量同余，两个层数处的平移值就一致。
shift-cong-at : (x y : RealI) (n m : ℕ)
  (wx : 0ℝ ≤ℝ (x +ℝ embedℚ (embed n)))
  (wy : 0ℝ ≤ℝ (y +ℝ embedℚ (embed m))) →
  x ≈ℝ y → embedℚ (embed n) ≈ℝ embedℚ (embed m) →
  shift-real x (n , wx) ≈ℝ shift-real y (m , wy)
shift-cong-at x y n m wx wy x≈y e≈ =
  *ℝ-cong
    (expℝ-cong (x +ℝ embedℚ (embed n)) (y +ℝ embedℚ (embed m)) wx wy
      (arg-shift-cong x y n m x≈y e≈))
    (expInv-cong (embedℚ (embed n)) (embedℚ (embed m))
      (shift-e-nonNeg n) (shift-e-nonNeg m) e≈)

-- The layers of two shifted values are compared by raising the lower one.
--
-- 两个平移值的层数通过升高较低的一层来比较。
shift-level-cong : (x y : RealI) (n m : ℕ)
  (wn : 0ℝ ≤ℝ (x +ℝ embedℚ (embed n)))
  (wm : 0ℝ ≤ℝ (y +ℝ embedℚ (embed m))) →
  x ≈ℝ y → (m ≤ n) ⊎ (n ≤ m) →
  shift-real x (n , wn) ≈ℝ shift-real y (m , wm)
shift-level-cong x y n m wn wm x≈y (inj₁ m≤n) =
  ≈ℝ-trans
    (shift-cong-at x y n (m + (n ∸ m)) wn
      (shift-witness-up y m (n ∸ m) wm) x≈y
      (≈ℝ-sym (embedℚ-cong (cong embed
        (m+[n∸m]≡n {m = m} {n = n} m≤n)))))
    (shift-layer-up y m (n ∸ m) wm
      (shift-witness-up y m (n ∸ m) wm))
shift-level-cong x y n m wn wm x≈y (inj₂ n≤m) =
  ≈ℝ-trans
    (≈ℝ-sym (shift-layer-up x n (m ∸ n) wn
      (shift-witness-up x n (m ∸ n) wn)))
    (shift-cong-at x y (n + (m ∸ n)) m
      (shift-witness-up x n (m ∸ n) wn) wm x≈y
      (embedℚ-cong (cong embed
        (m+[n∸m]≡n {m = n} {n = m} n≤m))))

-- Shifted values at arbitrary layers are congruent in the argument.
--
-- 任意层数处的平移值在自变量上同余。
shift-cong : (x y : RealI)
  (b : Σ ℕ (λ n → 0ℝ ≤ℝ (x +ℝ embedℚ (embed n))))
  (c : Σ ℕ (λ m → 0ℝ ≤ℝ (y +ℝ embedℚ (embed m)))) →
  x ≈ℝ y → shift-real x b ≈ℝ shift-real y c
shift-cong x y (n , wn) (m , wm) x≈y =
  shift-level-cong x y n m wn wm x≈y (≤-total m n)

------------------------------------------------------------------------
-- The total exponential
--
-- 全域指数

-- The total exponential is congruent in its argument.
--
-- 全域指数在自变量上同余。
expT-cong : (x y : RealI) → x ≈ℝ y → expT x ≈ℝ expT y
expT-cong x y x≈y =
  shift-cong x y (arch-shift-nonNeg x) (arch-shift-nonNeg y) x≈y

------------------------------------------------------------------------
-- The total exponential as a setoid endomorphism
--
-- 全域指数作为 setoid 自同态

-- The total exponential, packaged with its compatibility proof as a
-- standard setoid homomorphism. The bare function is not a morphism of
-- the real setoid.
--
-- 全域指数连同其相容性证明打包为标准 setoid 同态。
-- 裸函数不是实数 setoid 的态射。
expOp : SetoidHomomorphism RealSetoid RealSetoid
expOp = record
  { ⟦_⟧ = expT
  ; isRelHomomorphism = record { cong = λ {x} {y} → expT-cong x y }
  }
