------------------------------------------------------------------------
-- Node-level structural lemmas for RealI
--
-- RealI 的节点层结构引理
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Node where

open import Data.Nat using (ℕ; zero; suc) renaming (_*_ to _ℕ*_; _+_ to _+ℕ_)
open import Data.Nat.Properties using (*-suc; +-suc)
  renaming (+-identityʳ to +-identityʳℕ)
open import Data.Rational using
  (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; nonNegative) renaming (-_ to neg)
open import Data.Rational.Properties using
  (+-identityˡ; +-identityʳ; +-inverseˡ; +-comm; *-identityʳ; *-zeroˡ; *-assoc
  ; *-comm; *-distribʳ-+; neg-distrib-+; neg-distribˡ-*; ≤-refl; <⇒≤
  ; +-mono-≤; *-inverseʳ; *-monoˡ-≤-nonNeg)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; cong; cong₂; sym; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (+interchange; shift-double)
open import Real using (embed; 2ℚ; 2ℚ≡1+1; embed2-nonZero; half)
open import Real.IntervalEquiv using
  (node; l; u; centre; width; width-n; 0<width; recipPow2)
open import Real.Interval using (RealI; dyadic; δ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_; negℝ; div-add)
open import Real.Interval.Kit using
  (recipPow2-mono; n≤2n; n≤4n; *-mono-≤-nonNeg; 0≤recipPow2; recipPow2-n≤1)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Rational using (sub-add; 0≤sum)
open import Real.Interval.Reasoning

------------------------------------------------------------------------
-- node commutes with dyadic
--
-- node 与 dyadic 交换

-- node of a dyadic interval, at general depth.
--
-- dyadic 区间的一般深度节点。
node-dyadic : (q : ℚ) (k n : ℕ) →
  node (dyadic q k) n ≡ dyadic q (k +ℕ n)
node-dyadic q k zero    = cong (dyadic q) (sym (+-identityʳℕ k))
node-dyadic q k (suc n) =
  begin
    node (dyadic q k) (suc n)
  ≡⟨ refl ⟩
    RealI.next (node (dyadic q k) n)
  ≡⟨ cong RealI.next (node-dyadic q k n) ⟩
    RealI.next (dyadic q (k +ℕ n))
  ≡⟨ refl ⟩
    dyadic q (suc (k +ℕ n))
  ≡⟨ cong (dyadic q) (sym (+-suc k n)) ⟩
    dyadic q (k +ℕ suc n)
  ∎

-- node of a dyadic interval at general depth, lower endpoint.
--
-- dyadic 区间一般深度节点的下端点。
l-dyadic-k : (q : ℚ) (k n : ℕ) → l (dyadic q k) n ≡ neg (δ (k +ℕ n)) + q
l-dyadic-k q k n = cong RealI.l (node-dyadic q k n)

-- Lower endpoint, the depth-zero case of l-dyadic-k.
--
-- 下端点，即 l-dyadic-k 的零深度特例。
l-dyadic : (q : ℚ) (n : ℕ) → l (dyadic q 0) n ≡ neg (δ n) + q
l-dyadic q n = l-dyadic-k q 0 n

-- node of a dyadic interval at general depth, upper endpoint.
--
-- dyadic 区间一般深度节点的上端点。
u-dyadic-k : (q : ℚ) (k n : ℕ) → u (dyadic q k) n ≡ δ (k +ℕ n) + q
u-dyadic-k q k n = cong RealI.u (node-dyadic q k n)

-- Upper endpoint, the depth-zero case of u-dyadic-k.
--
-- 上端点，即 u-dyadic-k 的零深度特例。
u-dyadic : (q : ℚ) (n : ℕ) → u (dyadic q 0) n ≡ δ n + q
u-dyadic q n = u-dyadic-k q 0 n

-- The upper endpoint of the unit interval at a level is exactly the
-- dyadic radius.
--
-- 某层单位区间的上端点恰为二进半径。
u-zero : (n : ℕ) → u 0ℝ n ≡ δ n
u-zero n = begin
  u (dyadic 0ℚ 0) n ≡⟨ u-dyadic 0ℚ n ⟩
  δ n + 0ℚ          ≡⟨ +-identityʳ (δ n) ⟩
  δ n               ∎

-- The two dyadic endpoints differ by exactly two level radii, whatever the
-- centre is.
--
-- 两个 dyadic 端点之差恰为两个层半径，与中心无关。
width-dyadic : (q : ℚ) (n : ℕ) → width (dyadic q 0) n ≡ δ n + δ n
width-dyadic q n = begin
  width (dyadic q 0) n
    ≡⟨ cong₂ (λ a b → a - b) (u-dyadic q n) (l-dyadic q n) ⟩
  (δ n + q) - (neg (δ n) + q)
    ≡⟨ shift-double (δ n) q ⟩
  δ n + δ n
  ∎

------------------------------------------------------------------------
-- node commutes with +ℝ
--
-- node 与 +ℝ 交换

node-+ℝ : (x y : RealI) (n : ℕ) →
  node (x +ℝ y) n ≡ node x n +ℝ node y n
node-+ℝ x y zero    = refl
node-+ℝ x y (suc n) = cong RealI.next (node-+ℝ x y n)

-- The lower endpoint is additive in the sum.
--
-- 下端点对加法可加。
l-hom : (x y : RealI) (n : ℕ) → l (x +ℝ y) n ≡ l x n + l y n
l-hom x y n = cong RealI.l (node-+ℝ x y n)

-- The upper endpoint is additive in the sum.
--
-- 上端点对加法可加。
u-hom : (x y : RealI) (n : ℕ) → u (x +ℝ y) n ≡ u x n + u y n
u-hom x y n = cong RealI.u (node-+ℝ x y n)

------------------------------------------------------------------------
-- centre linearity for +
--
-- + 的中心线性

-- The centre of a sum is the sum of the centres.
--
-- 和的中心等于中心之和。
centre-add : (x y : RealI) (n : ℕ) →
  centre (x +ℝ y) n ≡ centre x n + centre y n
centre-add x y n =
  let
    lx = l x n; ux = u x n
    ly = l y n; uy = u y n
  in begin
    centre (x +ℝ y) n
      ≡⟨ cong₂ (λ a b → (a + b) * half) (l-hom x y n) (u-hom x y n) ⟩
    ((lx + ly) + (ux + uy)) * half
      ≡⟨ cong (_* half) (+interchange lx ly ux uy) ⟩
    ((lx + ux) + (ly + uy)) * half
      ≡⟨ div-add (lx + ux) (ly + uy) ⟩
    ((lx + ux) * half) + ((ly + uy) * half)
      ≡⟨ refl ⟩
    centre x n + centre y n
      ∎

------------------------------------------------------------------------
-- node commutes with negℝ
--
-- node 与 negℝ 交换

-- The node of a negation is the negation of the node.
--
-- 取负的节点等于节点的取负。
node-negℝ : (x : RealI) (n : ℕ) → node (negℝ x) n ≡ negℝ (node x n)
node-negℝ x zero    = refl
node-negℝ x (suc n) = cong RealI.next (node-negℝ x n)

-- The lower endpoint of a negation is the negated upper endpoint.
--
-- 取负的下端点是原上端点的取负。
l-neg : (x : RealI) (n : ℕ) → l (negℝ x) n ≡ neg (u x n)
l-neg x n = cong RealI.l (node-negℝ x n)

-- The upper endpoint of a negation is the negated lower endpoint.
--
-- 取负的上端点是原下端点的取负。
u-neg : (x : RealI) (n : ℕ) → u (negℝ x) n ≡ neg (l x n)
u-neg x n = cong RealI.u (node-negℝ x n)

-- Negation flips the sign of the centre.
--
-- 取负使中心变号。
centre-neg : (x : RealI) (n : ℕ) →
  centre (negℝ x) n ≡ neg (centre x n)
centre-neg x n =
  let
    lx = l x n
    ux = u x n
  in begin
    centre (negℝ x) n
      ≡⟨ cong₂ (λ a b → (a + b) * half) (l-neg x n) (u-neg x n) ⟩
    (neg ux + neg lx) * half
      ≡⟨ cong (_* half) (+-comm (neg ux) (neg lx)) ⟩
    (neg lx + neg ux) * half
      ≡⟨ cong (_* half) (sym (neg-distrib-+ lx ux)) ⟩
    neg (lx + ux) * half
      ≡⟨ sym (neg-distribˡ-* (lx + ux) half) ⟩
    neg ((lx + ux) * half)
      ≡⟨ refl ⟩
    neg (centre x n)
      ∎

-- The centre of a difference is the difference of the centres.
--
-- 差式的中心是中心的差。
centre-sub : (x y : RealI) (n : ℕ) →
  centre (x -ℝ y) n ≡ centre x n - centre y n
centre-sub x y n = begin
  centre (x -ℝ y) n
    ≡⟨ centre-add x (negℝ y) n ⟩
  centre x n + centre (negℝ y) n
    ≡⟨ cong (centre x n +_) (centre-neg y n) ⟩
  centre x n + neg (centre y n)
    ∎

------------------------------------------------------------------------
-- centre of 0ℝ and 1ℝ
--
-- 0ℝ 与 1ℝ 的中心

-- The n-th centre of zero is zero.
--
-- 零的第 n 层中心为零。
centre-0ℝ : (n : ℕ) → centre 0ℝ n ≡ 0ℚ
centre-0ℝ n =
  let
    dn = δ n
    l0 : l 0ℝ n ≡ neg dn
    l0 = begin
      l 0ℝ n
        ≡⟨ l-dyadic 0ℚ n ⟩
      neg dn + 0ℚ
        ≡⟨ +-identityʳ (neg dn) ⟩
      neg dn
        ∎
    u0 : u 0ℝ n ≡ dn
    u0 = begin
      u 0ℝ n
        ≡⟨ u-dyadic 0ℚ n ⟩
      dn + 0ℚ
        ≡⟨ +-identityʳ dn ⟩
      dn
        ∎
  in begin
    centre 0ℝ n
      ≡⟨ cong₂ (λ a b → (a + b) * half) l0 u0 ⟩
    (neg dn + dn) * half
      ≡⟨ cong (_* half) (+-inverseˡ dn) ⟩
    0ℚ * half
      ≡⟨ *-zeroˡ half ⟩
    0ℚ
      ∎

-- The centre of one is one at every level.
--
-- 一的中心在每一层都是一。
centre-1ℝ : (n : ℕ) → centre 1ℝ n ≡ 1ℚ
centre-1ℝ n =
  let
    dn = δ n
  in begin
    centre 1ℝ n
      ≡⟨ cong₂ (λ a b → (a + b) * half)
               (l-dyadic 1ℚ n) (u-dyadic 1ℚ n) ⟩
    ((neg dn + 1ℚ) + (dn + 1ℚ)) * half
      ≡⟨ cong (_* half) (+interchange (neg dn) 1ℚ dn 1ℚ) ⟩
    ((neg dn + dn) + (1ℚ + 1ℚ)) * half
      ≡⟨ cong (λ z → (z + (1ℚ + 1ℚ)) * half) (+-inverseˡ dn) ⟩
    (0ℚ + (1ℚ + 1ℚ)) * half
      ≡⟨ cong (_* half) (+-identityˡ (1ℚ + 1ℚ)) ⟩
    (1ℚ + 1ℚ) * half
      ≡⟨ cong (_* half) (sym 2ℚ≡1+1) ⟩
    2ℚ * half
      ≡⟨ *-inverseʳ (embed 2) {{embed2-nonZero}} ⟩
    1ℚ
      ∎

------------------------------------------------------------------------
-- node commutes with *ℝ
--
-- Two-level jump: node (x *ℝ y) n = node x (2n) *ℝ node y (2n).
--
-- node 与 *ℝ 交换
--
-- 两级跳跃。

node-*ℝ : (x y : RealI) (n : ℕ) →
  node (x *ℝ y) n ≡ node x (2 ℕ* n) *ℝ node y (2 ℕ* n)
node-*ℝ x y zero    = refl
node-*ℝ x y (suc n) =
  let
    eq : suc (suc (2 ℕ* n)) ≡ 2 ℕ* suc n
    eq = sym (*-suc 2 n)
  in begin
    node (x *ℝ y) (suc n)
      ≡⟨ cong RealI.next (node-*ℝ x y n) ⟩
    node x (suc (suc (2 ℕ* n))) *ℝ node y (suc (suc (2 ℕ* n)))
      ≡⟨ cong₂ (λ a b → node x a *ℝ node y b) eq eq ⟩
    node x (2 ℕ* suc n) *ℝ node y (2 ℕ* suc n)
      ∎

------------------------------------------------------------------------
-- Algebraic helpers
--
-- 代数辅助引理

-- Regrouping the product of two scaled factors.
--
-- 两个缩放因子之积的重组。
mul-pair : ∀ a b h → (a * h) * (b * h) ≡ (a * b) * (h * h)
mul-pair a b h = begin
  (a * h) * (b * h)
    ≡⟨ *-assoc a h (b * h) ⟩
  a * (h * (b * h))
    ≡⟨ cong (a *_) (begin
          h * (b * h)
            ≡⟨ sym (*-assoc h b h) ⟩
          (h * b) * h
            ≡⟨ cong (_* h) (*-comm h b) ⟩
          (b * h) * h
            ≡⟨ *-assoc b h h ⟩
          b * (h * h)
            ∎) ⟩
  a * (b * (h * h))
    ≡⟨ sym (*-assoc a b (h * h)) ⟩
  (a * b) * (h * h)
    ∎

-- The product of two non-negative rationals is non-negative.
--
-- 两个非负有理数之积非负。
mul-nonNeg : ∀ {p q : ℚ} → 0ℚ ≤ p → 0ℚ ≤ q → 0ℚ ≤ p * q
mul-nonNeg {p} {q} 0≤p 0≤q =
  subst (λ z → z ≤ p * q) (*-zeroˡ 0ℚ)
        (*-mono-≤-nonNeg (≤-refl {0ℚ}) 0≤p (≤-refl {0ℚ}) 0≤q)

0≤width-n : (r : RealI) (n : ℕ) → 0ℚ ≤ width r n
0≤width-n r n = <⇒≤ (0<width (node r n))

-- A rational in the unit interval is not increased by squaring.
--
-- 单位区间内的有理数平方后不增。
rr≤r : ∀ {r : ℚ} → 0ℚ ≤ r → r ≤ 1ℚ → r * r ≤ r
rr≤r {r} 0≤r r≤1 =
  begin≤
    r * r
      ≤⟨ *-monoˡ-≤-nonNeg r {{nonNegative 0≤r}} r≤1 ⟩
    r * 1ℚ
      ≈⟨ *-identityʳ r ⟩
    r
  ≤∎

-- Products of contracted factors stay contracted: if a ≤ a′·r and b ≤ b′·r
-- with r in the unit interval, then a·b ≤ (a′·b′)·r.
--
-- 收缩因子的乘积仍收缩：若 a ≤ a′·r 且 b ≤ b′·r，r 在单位区间内，
-- 则 a·b ≤ (a′·b′)·r。
prod-rec : ∀ {a a' b b' r : ℚ} → 0ℚ ≤ r → r ≤ 1ℚ →
            a ≤ a' * r → b ≤ b' * r →
            0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a' → 0ℚ ≤ b' →
            a * b ≤ (a' * b') * r
prod-rec {a} {a'} {b} {b'} {r} 0≤r r≤1 ha hb 0≤a 0≤b 0≤a' 0≤b' =
  begin≤
    a * b
      ≤⟨ *-mono-≤-nonNeg 0≤a ha 0≤b hb ⟩
    (a' * r) * (b' * r)
      ≈⟨ mul-pair a' b' r ⟩
    (a' * b') * (r * r)
      ≤⟨ *-monoˡ-≤-nonNeg (a' * b')
            {{nonNegative (mul-nonNeg 0≤a' 0≤b')}} (rr≤r 0≤r r≤1) ⟩
    (a' * b') * r
  ≤∎

------------------------------------------------------------------------
-- Width estimates
--
-- 宽度估计

width-+ : (x y : RealI) (n : ℕ) → width (x +ℝ y) n ≡ width x n + width y n
width-+ x y n = begin
  width (x +ℝ y) n
    ≡⟨ cong₂ _-_ (u-hom x y n) (l-hom x y n) ⟩
  (u x n + u y n) - (l x n + l y n)
    ≡⟨ sub-add (u x n) (u y n) (l x n) (l y n) ⟩
  (u x n - l x n) + (u y n - l y n)
    ≡⟨ refl ⟩
  width x n + width y n
    ∎

-- Doubling the level shrinks the width to the initial width times 2^{-n}.
--
-- 层数加倍后宽度收缩为初始宽度乘以 2^{-n}。
width-rec : (x : RealI) (n : ℕ) → width x (2 ℕ* n) ≤ width x 0 * recipPow2 n
width-rec x n =
  begin≤
    width x (2 ℕ* n)
      ≤⟨ width-n x (2 ℕ* n) ⟩
    width x 0 * recipPow2 (2 ℕ* n)
      ≤⟨ *-monoˡ-≤-nonNeg (width x 0) {{nonNegative (0≤width-n x 0)}}
                            (recipPow2-mono (n≤2n n)) ⟩
    width x 0 * recipPow2 n
  ≤∎

-- The same estimate at level 4n, using 2^{-4n} ≤ 2^{-n}.
--
-- 第 4n 层的同样估计，利用 2^{-4n} ≤ 2^{-n}。
width-rec4 : (x : RealI) (n : ℕ) → width x (4 ℕ* n) ≤ width x 0 * recipPow2 n
width-rec4 x n =
  begin≤
    width x (4 ℕ* n)
      ≤⟨ width-n x (4 ℕ* n) ⟩
    width x 0 * recipPow2 (4 ℕ* n)
      ≤⟨ *-monoˡ-≤-nonNeg (width x 0) {{nonNegative (0≤width-n x 0)}}
                            (recipPow2-mono (n≤4n n)) ⟩
    width x 0 * recipPow2 n
  ≤∎

-- The width of a sum at level 2n is bounded by the sum of the initial widths
-- times 2^{-n}.
--
-- 和式在第 2n 层的宽度不超过初始宽度之和乘以 2^{-n}。
width-sum-rec : (x y : RealI) (n : ℕ) →
  width (x +ℝ y) (2 ℕ* n) ≤ (width x 0 + width y 0) * recipPow2 n
width-sum-rec x y n =
  begin≤
    width (x +ℝ y) (2 ℕ* n)
      ≈⟨ width-+ x y (2 ℕ* n) ⟩
    width x (2 ℕ* n) + width y (2 ℕ* n)
      ≤⟨ +-mono-≤ (width-rec x n) (width-rec y n) ⟩
    width x 0 * recipPow2 n + width y 0 * recipPow2 n
      ≈⟨ sym (*-distribʳ-+ (recipPow2 n) (width x 0) (width y 0)) ⟩
    (width x 0 + width y 0) * recipPow2 n
  ≤∎

-- The product of the widths at level 2n is bounded by the product of the
-- initial widths times 2^{-n}.
--
-- 第 2n 层两个宽度的乘积不超过初始宽度之积乘以 2^{-n}。
width-prod : (x y : RealI) (n : ℕ) →
  width x (2 ℕ* n) * width y (2 ℕ* n)
    ≤ (width x 0 * width y 0) * recipPow2 n
width-prod x y n =
  begin≤
    width x (2 ℕ* n) * width y (2 ℕ* n)
      ≤⟨ prod-rec (0≤recipPow2 n) (recipPow2-n≤1 n)
                   (width-rec x n) (width-rec y n)
                   (0≤width-n x (2 ℕ* n)) (0≤width-n y (2 ℕ* n))
                   (0≤width-n x 0) (0≤width-n y 0) ⟩
    (width x 0 * width y 0) * recipPow2 n
  ≤∎

-- The width of one factor times the width of a sum obeys the same bound.
--
-- 一个因子与和式宽度之积服从同样的界。
width-x-sum : (x y z : RealI) (n : ℕ) →
  width x (2 ℕ* n) * width (y +ℝ z) (2 ℕ* n)
    ≤ (width x 0 * (width y 0 + width z 0)) * recipPow2 n
width-x-sum x y z n =
  begin≤
    width x (2 ℕ* n) * width (y +ℝ z) (2 ℕ* n)
      ≤⟨ prod-rec (0≤recipPow2 n) (recipPow2-n≤1 n)
                   (width-rec x n) (width-sum-rec y z n)
                   (0≤width-n x (2 ℕ* n)) (0≤width-n (y +ℝ z) (2 ℕ* n))
                   (0≤width-n x 0)
                   (0≤sum (width y 0) (width z 0) (0≤width-n y 0) (0≤width-n z 0)) ⟩
    (width x 0 * (width y 0 + width z 0)) * recipPow2 n
  ≤∎
