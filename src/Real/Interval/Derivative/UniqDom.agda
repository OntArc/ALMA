------------------------------------------------------------------------
-- Uniqueness of two-sided derivatives inside a domain
--
-- 定义域内双侧导数的唯一性
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Derivative.UniqDom where

open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_)
open import Data.Rational.Properties using (<-≤-trans)
open import Data.Sum.Base using (_⊎_; inj₂)

open import Real using (ε)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; _+ℝ_; _-ℝ_; negℝ)
open import Real.Interval.ArithLaws using
  (+ℝ-comm; +ℝ-identityˡ; x-ℝx; negℝ-negℝ; negℝ-0ℝ)
open import Real.Interval.Budget using (0<halveQ)
open import Real.Interval.Continuity using (0<embedℚ; embedℚ-mono)
open import Real.Interval.Derivative.Band using (swap-mid)
open import Real.Interval.Derivative.Bounds using (rat-min)
open import Real.Interval.Derivative.Domain using (DerivAt-dom)
open import Real.Interval.Derivative.Precision using (k1)
open import Real.Interval.Derivative.Uniq using (cancel-≤; pair-bound; diff-nonpos)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Kit using (halveQ)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Cong using (*ℝ-cong)
open import Real.Interval.Mul.Laws using (*ℝ-distribʳ-+)
open import Real.Interval.Mul.Order using (+ℝ-cong; negℝ-*ℝ; <-*mono; ≈-<-respʳ)
open import Real.Interval.NegLaws using (negℝ-+-distrib)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_)
open import Real.Interval.OrderLe using (≤ℝ-resp-≈; ≤ℝ-antisym)
open import Real.Interval.OrderLaws using
  (halved-tolerance-below; ≈-<-resp; <-sub; <-neg)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Subtracting one and the same term cancels it
--
-- 同一个项两次相减即相消

-- Two differences sharing the same minuend cancel to the reversed difference.
--
-- 共享同一被减数的两个差抵消为反向差。
sub-sub-cancel : (A p q : RealI) → (A -ℝ p) -ℝ (A -ℝ q) ≈ℝ q -ℝ p
sub-sub-cancel A p q =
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
  ≈ℝ⟨ +ℝ-comm (negℝ p) q ⟩
    q +ℝ negℝ p
  ∎ℝ

------------------------------------------------------------------------
-- The two products differ by the slope difference
--
-- 两个乘积之差等于斜率之差之积

-- The difference of two slope products factors out the slope difference.
--
-- 两个斜率乘积之差提出斜率差。
slope-diff : (l₁ l₂ h : RealI) → l₂ *ℝ h -ℝ l₁ *ℝ h ≈ℝ (l₂ -ℝ l₁) *ℝ h
slope-diff l₁ l₂ h =
  beginℝ
    l₂ *ℝ h -ℝ l₁ *ℝ h
  ≈ℝ⟨ +ℝ-cong ≈ℝ-refl (negℝ-*ℝ l₁ h) ⟩
    l₂ *ℝ h +ℝ negℝ l₁ *ℝ h
  ≈ℝ⟨ +ℝ-comm (l₂ *ℝ h) (negℝ l₁ *ℝ h) ⟩
    negℝ l₁ *ℝ h +ℝ l₂ *ℝ h
  ≈ℝ⟨ ≈ℝ-sym (*ℝ-distribʳ-+ h (negℝ l₁) l₂) ⟩
    (negℝ l₁ +ℝ l₂) *ℝ h
  ≈ℝ⟨ *ℝ-cong (+ℝ-comm (negℝ l₁) l₂) ≈ℝ-refl ⟩
    (l₂ -ℝ l₁) *ℝ h
  ∎ℝ

------------------------------------------------------------------------
-- The negative increment bound from a positive one
--
-- 正性给出另一侧的增量界

-- A positive increment is already inside the lower radius, because its
-- negation is below zero and zero is below any positive radius.
--
-- 正增量的取负低于零，而零低于任何正半径，故正增量已落在下半径之内。
neg-inside : (h : RealI) (posh : 0ℝ <ℝ h) (d : ℚ) (posd : 0ℚ < d) →
  negℝ h <ℝ embedℚ d
neg-inside h posh d posd =
  <-trans (≈-<-respʳ negℝ-0ℝ (<-neg 0ℝ h posh)) (0<embedℚ d posd)

------------------------------------------------------------------------
-- The slope difference is bounded at every level
--
-- 斜率之差在每个层级上都有界

-- The two-way reading is consulted one level deeper, the increment is
-- half of the smaller radius, and the positive sign is supplied as data.
-- The residual difference is bounded by `ε k * h`, and the common
-- increment cancels.
--
-- 双侧读法在深一层的层级上取值，增量取较小半径的一半，正号作为数据传入。
-- 残差之差被 `ε k * h` 界定，公共增量随即消去。
slope-gap-upper-dom :
  (f : (h : RealI) → (h <ℝ 0ℝ) ⊎ (0ℝ <ℝ h) → RealI)
  (c l₁ l₂ : RealI) →
  DerivAt-dom f c l₁ → DerivAt-dom f c l₂ → (k : ℕ) →
  l₂ -ℝ l₁ ≤ℝ embedℚ (ε k)
slope-gap-upper-dom f c l₁ l₂ D₁ D₂ k =
  let
    d₁ = proj₁ (D₁ (k1 k))
    d₂ = proj₁ (D₂ (k1 k))

    posd₁ = proj₁ (proj₂ (D₁ (k1 k)))
    posd₂ = proj₁ (proj₂ (D₂ (k1 k)))

    r , (posr , rled₁) , rled₂ = rat-min d₁ d₂ posd₁ posd₂

    q = halveQ r
    posq = 0<halveQ posr
    qltr = halved-tolerance-below r posr
    qltd₁ = <-≤-trans qltr rled₁
    qltd₂ = <-≤-trans qltr rled₂

    h = embedℚ q
    posh = 0<embedℚ q posq
    hltd₁ = embedℚ-mono q d₁ qltd₁
    hltd₂ = embedℚ-mono q d₂ qltd₂
    hneg₁ = neg-inside h posh d₁ posd₁
    hneg₂ = neg-inside h posh d₂ posd₂

    s = inj₂ posh

    A = f h s -ℝ c
    fr = A -ℝ (l₁ *ℝ h)
    gr = A -ℝ (l₂ *ℝ h)

    b₁ = proj₂ (proj₂ (D₁ (k1 k))) h hltd₁ hneg₁ s
    b₂ = proj₂ (proj₂ (D₂ (k1 k))) h hltd₂ hneg₂ s

    gap : (l₂ -ℝ l₁) *ℝ h ≤ℝ embedℚ (ε k) *ℝ h
    gap = ≤ℝ-resp-≈ (≈ℝ-trans (sub-sub-cancel A (l₁ *ℝ h) (l₂ *ℝ h))
                               (slope-diff l₁ l₂ h))
                    ≈ℝ-refl
                    (pair-bound k h fr gr (proj₁ b₁) (proj₂ b₂))
  in
  cancel-≤ (l₂ -ℝ l₁) (embedℚ (ε k)) h posh gap

------------------------------------------------------------------------
-- The second slope cannot exceed the first
--
-- 第二个斜率不能超过第一个

-- A strictly larger second slope makes the difference positive, which
-- the level-wise bound forbids.
--
-- 第二个斜率严格更大时差为正，与逐层界冲突。
slope-gap-nonpos-dom :
  (f : (h : RealI) → (h <ℝ 0ℝ) ⊎ (0ℝ <ℝ h) → RealI)
  (c l₁ l₂ : RealI) →
  DerivAt-dom f c l₁ → DerivAt-dom f c l₂ → l₂ ≤ℝ l₁
slope-gap-nonpos-dom f c l₁ l₂ D₁ D₂ l₁<l₂ =
  let
    posdiff : 0ℝ <ℝ l₂ -ℝ l₁
    posdiff = ≈-<-resp (x-ℝx l₁) (<-sub l₁ l₂ l₁ l₁<l₂)
  in
  diff-nonpos (l₂ -ℝ l₁) (slope-gap-upper-dom f c l₁ l₂ D₁ D₂) posdiff

------------------------------------------------------------------------
-- Uniqueness
--
-- 唯一性

-- Two two-sided derivatives of the same split map at the same point are
-- equal: each slope is below the other, and antisymmetry closes the two
-- comparisons.
--
-- 同一个按符号分域的映射在同一点的两个双侧导数相等：两个斜率互不超出
-- 对方，反对称性把两个比较收成相等。
deriv-uniq-dom :
  (f : (h : RealI) → (h <ℝ 0ℝ) ⊎ (0ℝ <ℝ h) → RealI)
  (c l₁ l₂ : RealI) →
  DerivAt-dom f c l₁ → DerivAt-dom f c l₂ → l₁ ≈ℝ l₂
deriv-uniq-dom f c l₁ l₂ D₁ D₂ =
  ≤ℝ-antisym (slope-gap-nonpos-dom f c l₂ l₁ D₂ D₁)
             (slope-gap-nonpos-dom f c l₁ l₂ D₁ D₂)
