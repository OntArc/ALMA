------------------------------------------------------------------------
-- Uniqueness of right derivatives
--
-- 右导数的唯一性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.Uniq where

open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_)
open import Data.Rational.Properties using (<-≤-trans)

open import Real using (ε)
open import Real.Archimedean using (ε-archimedean)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-comm; +ℝ-identityˡ; x-ℝx; negℝ-negℝ)
open import Real.Interval.Budget using (0<halveQ)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.DensityArch using (dense)
open import Real.Interval.Derivative.Band using (swap-mid)
open import Real.Interval.Derivative.Bounds using (rat-min)
open import Real.Interval.Derivative.Core using (DerivAtʳ; deriv-error)
open import Real.Interval.Derivative.Precision using (k1; halve-two)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Kit using (halveQ)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using (+ℝ-cong; negℝ-*ℝ; <-*mono)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_; <-irrefl; <-trans)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using
  (≤ℝ-neg; ≤ℝ-<trans; <-≤ℝ-trans; <⇒≤ℝ; ≤ℝ-resp-≈; ≤ℝ-+-mono; ≤ℝ-+-monoˡ
  ; ≤ℝ-antisym)
open import Real.Interval.OrderLaws using
  (halved-tolerance-below; ≈-<-resp; <-sub)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)
open import Real.Interval.Reasoning.Order using
  (beginℝ≤_; _≤ℝ⟨_⟩_; _≈ℝ⟨_⟩≤_; _≤ℝ∎)
open import Real.Interval.Sqrt.Bounds using (embedℚ-reflect)

------------------------------------------------------------------------
-- The residual difference is the slope difference times the increment
--
-- 残差之差是斜率之差乘以增量

-- The residual of one slope minus the residual of the other is the
-- difference of the two predictions, because the increments of `f`
-- cancel; transposing the two negated products then turns that
-- difference into `(l₂ - l₁) * h`.
--
-- 一个斜率的残差减去另一个斜率的残差，等于两个预测之差：`f` 的增量相消；
-- 再把两个被取负的乘积转置，该差即为 `(l₂ - l₁) * h`。
err-diff : (f : RealI → RealI) (x l₁ l₂ h : RealI) →
  deriv-error f x l₁ h -ℝ deriv-error f x l₂ h
  ≈ℝ (l₂ -ℝ l₁) *ℝ h
err-diff f x l₁ l₂ h =
  let
    A = f (x +ℝ h) -ℝ f x
    p = l₁ *ℝ h
    q = l₂ *ℝ h
  in
  beginℝ
    (A -ℝ p) -ℝ (A -ℝ q)
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-+-distrib A (negℝ q)) ⟩
    (A -ℝ p) +ℝ (negℝ A +ℝ negℝ (negℝ q))
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (+ℝ-cong ≈ℝ-refl (negℝ-negℝ q)) ⟩
    (A -ℝ p) +ℝ (negℝ A +ℝ q)
  ≈ℝ⟨ swap-mid A (negℝ p) (negℝ A) q ⟩
    (A +ℝ negℝ A) +ℝ (negℝ p +ℝ q)
  ≈ℝ⟨ +ℝ-cong (x-ℝx A) ≈ℝ-refl ⟩
    0ℝ +ℝ (negℝ p +ℝ q)
  ≈ℝ⟨ +ℝ-identityˡ (negℝ p +ℝ q) ⟩
    negℝ p +ℝ q
  ≈ℝ⟨ +ℝ-cong (negℝ-*ℝ l₁ h) ≈ℝ-refl ⟩
    negℝ l₁ *ℝ h +ℝ q
  ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribʳ-+ h (negℝ l₁) l₂) ⟩
    (negℝ l₁ +ℝ l₂) *ℝ h
  ≈ℝ⟨ *ℝ-cong (+ℝ-comm (negℝ l₁) l₂) ≈ℝ-refl ⟩
    (l₂ -ℝ l₁) *ℝ h
  ∎ℝ

------------------------------------------------------------------------
-- Two certified residuals bound their difference
--
-- 两个已认证的残差界定二者之差

-- The upper bound of one residual and the lower bound of the other put
-- the difference below twice the tolerance
-- The two copies of the tolerance are folded into the level's own
-- tolerance, so the difference is bounded by `ε k * h` at the shallow
-- level `k`.
--
-- 一个残差的上界与另一个残差的下界把二者之差压在两份容差之下
-- 两份容差折成该层级自身的容差，故差在较浅的层级 `k` 上被 `ε k * h` 界定。
pair-bound : (k : ℕ) (h fr gr : RealI) →
  fr ≤ℝ embedℚ (ε (k1 k)) *ℝ h →
  (0ℝ -ℝ (embedℚ (ε (k1 k)) *ℝ h)) ≤ℝ gr →
  fr -ℝ gr ≤ℝ embedℚ (ε k) *ℝ h
pair-bound k h fr gr fr≤ gr≥ =
  let
    E = embedℚ (ε (k1 k))
    x = E *ℝ h

    neg≥ : negℝ x ≤ℝ gr
    neg≥ = ≤ℝ-resp-≈ (+ℝ-identityˡ (negℝ x)) ≈ℝ-refl gr≥

    flipped : negℝ gr ≤ℝ negℝ (negℝ x)
    flipped = ≤ℝ-neg neg≥

    step1 : fr +ℝ negℝ gr ≤ℝ x +ℝ negℝ gr
    step1 = ≤ℝ-+-mono {x = fr} {y = x} {z = negℝ gr} fr≤

    step2 : x +ℝ negℝ gr ≤ℝ x +ℝ negℝ (negℝ x)
    step2 = ≤ℝ-+-monoˡ {x = negℝ gr} {y = negℝ (negℝ x)} {z = x} flipped

    step3 : x +ℝ negℝ (negℝ x) ≈ℝ x +ℝ x
    step3 = +ℝ-cong ≈ℝ-refl (negℝ-negℝ x)

    step4 : x +ℝ x ≈ℝ embedℚ (ε k) *ℝ h
    step4 = ≈ℝ-trans (≈ℝ-sym (*ℝ-distribʳ-+ h E E))
              (*ℝ-cong (halve-two k) ≈ℝ-refl)
  in
  beginℝ≤ fr -ℝ gr
    ≤ℝ⟨ step1 ⟩
      x +ℝ negℝ gr
    ≤ℝ⟨ step2 ⟩
      x +ℝ negℝ (negℝ x)
    ≈ℝ⟨ step3 ⟩≤
      x +ℝ x
    ≈ℝ⟨ step4 ⟩≤
      embedℚ (ε k) *ℝ h
  ≤ℝ∎

------------------------------------------------------------------------
-- Cancelling a positive factor
--
-- 消去正因子

-- A common positive factor may be dropped from a non-strict comparison:
-- a strict comparison survives multiplication by the factor, so the
-- non-strict one forces the two factors themselves to be ordered
--
-- 非严格比较两侧的公共正因子可以消去：严格比较经该因子相乘仍然成立，
-- 故非严格比较迫使两个因子本身按同序排列
cancel-≤ : (a b h : RealI) → 0ℝ <ℝ h → a *ℝ h ≤ℝ b *ℝ h → a ≤ℝ b
cancel-≤ a b h 0<h le b<a = le (<-*mono b a h b<a 0<h)

------------------------------------------------------------------------
-- The slope difference is bounded at every level
--
-- 斜率之差在每个层级上都有界

-- At level `k` both derivatives are consulted one level deeper, and the
-- increment is the half of the smaller of their two radii
-- The residual difference is then bounded by `ε k * h`, and the common
-- increment cancels to leave `l₂ - l₁ ≤ ε k`.
--
-- 在第 `k` 层，两个导数都在深一层的层级上取值，增量取二者半径中较小者的一半
-- 残差之差随即被 `ε k * h` 界定，公共增量消去后剩下 `l₂ - l₁ ≤ ε k`。
slope-gap-upper : (f : RealI → RealI) (x l₁ l₂ : RealI) →
  DerivAtʳ f x l₁ → DerivAtʳ f x l₂ → (k : ℕ) → l₂ -ℝ l₁ ≤ℝ embedℚ (ε k)
slope-gap-upper f x l₁ l₂ D₁ D₂ k =
  let
    d₁ = proj₁ (D₁ (k1 k))
    d₂ = proj₁ (D₂ (k1 k))

    0<d₁ = proj₁ (proj₂ (D₁ (k1 k)))
    0<d₂ = proj₁ (proj₂ (D₂ (k1 k)))

    r , (0<r , r≤d₁) , r≤d₂ = rat-min d₁ d₂ 0<d₁ 0<d₂

    q = halveQ r
    0<q = 0<halveQ 0<r
    q<r = halved-tolerance-below r 0<r
    q<d₁ = <-≤-trans q<r r≤d₁
    q<d₂ = <-≤-trans q<r r≤d₂

    h = embedℚ q
    0<h = 0<embedℚ q 0<q
    h<d₁ = embedℚ-mono q d₁ q<d₁
    h<d₂ = embedℚ-mono q d₂ q<d₂

    fr = deriv-error f x l₁ h
    gr = deriv-error f x l₂ h

    b₁ = proj₂ (proj₂ (D₁ (k1 k))) h 0<h h<d₁
    b₂ = proj₂ (proj₂ (D₂ (k1 k))) h 0<h h<d₂

    bound : (l₂ -ℝ l₁) *ℝ h ≤ℝ embedℚ (ε k) *ℝ h
    bound = ≤ℝ-resp-≈ (err-diff f x l₁ l₂ h) ≈ℝ-refl
              (pair-bound k h fr gr (proj₁ b₁) (proj₂ b₂))
  in
  cancel-≤ (l₂ -ℝ l₁) (embedℚ (ε k)) h 0<h bound

------------------------------------------------------------------------
-- A point below every tolerance is non-positive
--
-- 低于每个容差的点非正

-- A point that lies below the tolerance of every level cannot be
-- positive: density would put a positive rational between zero and it,
-- and a sufficiently deep tolerance would then fall below that rational.
--
-- 在每个层级的容差之下的点不可能为正：稠密性会在零与该点之间放一个正有理数，
-- 足够深的一层容差随即落于该有理数之下。
diff-nonpos : (d : RealI) → ((k : ℕ) → d ≤ℝ embedℚ (ε k)) → d ≤ℝ 0ℝ
diff-nonpos d bound 0<d =
  let
    q , (0<emb-q , emb-q<d) = dense {x = 0ℝ} {y = d} 0<d

    0<q : 0ℚ < q
    0<q = embedℚ-reflect 0ℚ q 0<emb-q

    k , εk<q = ε-archimedean q 0<q

    emb-εk<emb-q : embedℚ (ε k) <ℝ embedℚ q
    emb-εk<emb-q = embedℚ-mono (ε k) q εk<q

    d<emb-q : d <ℝ embedℚ q
    d<emb-q = ≤ℝ-<trans (bound k) emb-εk<emb-q
  in
  <-irrefl (embedℚ q) (<-trans emb-q<d d<emb-q)

------------------------------------------------------------------------
-- The second slope cannot exceed the first
--
-- 第二个斜率不能超过第一个

-- A strictly larger second slope would make the difference `l₂ - l₁`
-- positive, which the level-wise bound forbids
-- The strict positivity of that difference is the difference of the
-- comparison `l₁ < l₂` against `l₁ - l₁`.
--
-- 第二个斜率严格更大时差不大于零的结论会给出正的 `l₂ - l₁`，与逐层界冲突
-- 该差的正性来自把比较 `l₁ < l₂` 与 `l₁ - l₁` 相减。
slope-gap-nonpos : (f : RealI → RealI) (x l₁ l₂ : RealI) →
  DerivAtʳ f x l₁ → DerivAtʳ f x l₂ → l₂ ≤ℝ l₁
slope-gap-nonpos f x l₁ l₂ D₁ D₂ l₁<l₂ =
  let
    0<diff : 0ℝ <ℝ l₂ -ℝ l₁
    0<diff = ≈-<-resp (x-ℝx l₁) (<-sub l₁ l₂ l₁ l₁<l₂)
  in
  diff-nonpos (l₂ -ℝ l₁) (slope-gap-upper f x l₁ l₂ D₁ D₂) 0<diff

------------------------------------------------------------------------
-- Uniqueness
--
-- 唯一性

-- Two right derivatives of the same map at the same point are equal
-- Each slope is below the other by the previous lemma, and antisymmetry
-- of the non-strict order turns the two comparisons into equality.
--
-- 同一个映射在同一点的两个右导数相等
-- 由前一条引理，两个斜率互不超出对方，非严格序的反对称性把两个比较收成相等。
deriv-uniq : (f : RealI → RealI) (x l₁ l₂ : RealI) →
  DerivAtʳ f x l₁ → DerivAtʳ f x l₂ → l₁ ≈ℝ l₂
deriv-uniq f x l₁ l₂ D₁ D₂ =
  ≤ℝ-antisym (slope-gap-nonpos f x l₂ l₁ D₂ D₁)
             (slope-gap-nonpos f x l₁ l₂ D₁ D₂)
