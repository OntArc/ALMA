------------------------------------------------------------------------
-- Point-layer addition of the shifted diagonal carriers
--
-- 平移对角载元的点层加法
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.DiaPoint where

open import Data.Nat using (ℕ; z≤n; _≤_)
import Data.Nat.Properties as NP
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; ∣_∣; _*_; _-_; -_; _<_)
  renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_)
open import Data.Rational.Properties using
  (0≤∣p∣; +-mono-≤; 0≤p⇒∣p∣≡p; <-respˡ-≡)
open import Relation.Binary.PropositionalEquality using
  (_≡_; sym; trans; cong; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (2ℚ; ε; module CauchySeq)
open import Real.CauchyToInterval using (M; point; centre-point)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (_+ℝ_; _-ℝ_)
open import Real.Interval.Continuity using (centre-add-emb)
open import Real.Interval.Embed using (centre-embedℚ)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Kit using (≈ℝ-of-eq)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Order using (l-mono')
open import Real.Interval.Reasoning using (begin≤_; _≤⟨_⟩_; _≤∎)
open import Real.Interval.Trig.CosDiaClose using
  (cosDia-gap-centre-c; cosqWAt-centre-c)
open import Real.Interval.Trig.CosDiag using (cosDia; cosDiaSeq)
open import Real.Interval.Trig.CosDiagCong using (cosDia-cong)
open import Real.Interval.Trig.CosWideAddWide using (point-add)
open import Real.Interval.Trig.DiaAddPoint using
  (cosDia-add-point; sinDia-add-point)
open import Real.Interval.Trig.Order using (cosqW)
open import Real.Interval.Trig.SinDiaClose using
  (sinDia-gap-centre-c; sinqWAt-centre-c)
open import Real.Interval.Trig.SinDiaCong using (sinDia-cong)
open import Real.Interval.Trig.SinDiaReal using (sinDia; sinDiaSeq)
open import Real.Interval.Trig.SinWide using (sinqW)
open import Real.IntervalEquiv using (centre; centre-l; l)

------------------------------------------------------------------------
-- Non-negative centres from a non-negative zeroth lower endpoint
--
-- 第零层下端点非负则中心非负

-- Lower endpoints do not decrease along the nodes and a centre sits above
-- the lower endpoint of its own node, so a non-negative zeroth lower
-- endpoint keeps every centre non-negative.
--
-- 下端点沿节点不减，而中心位于本层下端点之上，故第零层下端点非负即令每个
-- 中心非负。
0≤centre-of-l : (x : RealI) (xl : 0ℚ ≤ℚ l x 0) (n : ℕ) → 0ℚ ≤ℚ centre x n
0≤centre-of-l x xl n =
  begin≤ 0ℚ
  ≤⟨ xl ⟩
    l x 0
  ≤⟨ l-mono' x {0} {n} z≤n ⟩
    l x n
  ≤⟨ centre-l x n ⟩
    centre x n
  ≤∎

------------------------------------------------------------------------
-- The absolute value of a non-negatively shifted sample
--
-- 非负平移样本的绝对值

-- The shifted sample is read at the point carrier of the shifted centre,
-- and a non-negative sum is its own absolute value, so the shifted sample
-- drops its bars.
--
-- 平移样本读在平移中心处的点载元上，非负之和即其自身绝对值，故平移样本可脱去
-- 绝对值号。
shift-abs-of-l : (x : RealI) (h : ℚ) (xl : 0ℚ ≤ℚ l x 0)
  (0≤h : 0ℚ ≤ℚ h) (m : ℕ)
  → ∣ centre (x +ℝ embedℚ h) m ∣ ≡ centre x m +ℚ h
shift-abs-of-l x h xl 0≤h m =
  trans (cong ∣_∣ (centre-add-emb x h m))
    (0≤p⇒∣p∣≡p (+-mono-≤ (0≤centre-of-l x xl m) 0≤h))

------------------------------------------------------------------------
-- The shifted carrier reaches the wide cosine layer
--
-- 平移载元抵达宽域余弦层

-- The centres of the shifted carrier's diagonal cosine agree, past a
-- computable level, with the centres of the wide cosine read at the
-- carrier's own sample. Only the frozen bridge and the renaming of the
-- frozen prefix to the wide truncation take part.
--
-- 平移载元的对角余弦中心，在某个可算层数之后与宽域余弦在同一采样上的中心
-- 一致；此处只用到冻结桥与冻结前缀到宽域截断的改名。
cosDia-gap-shift-c : (x : RealI) (h : ℚ)
  (cb : (m : ℕ) → ∣ centre (x +ℝ embedℚ h) m ∣ ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (cosDia (x +ℝ embedℚ h)) n
          - centre (cosqW
              ∣ centre (x +ℝ embedℚ h) (M (cosDiaSeq (x +ℝ embedℚ h)) n) ∣
              (0≤∣p∣ (centre (x +ℝ embedℚ h) (M (cosDiaSeq (x +ℝ embedℚ h)) n)))
              (cb (M (cosDiaSeq (x +ℝ embedℚ h)) n))) n ∣
        < ε k)
cosDia-gap-shift-c x h cb k =
  proj₁ gap , λ n N≤n →
    <-respˡ-≡
      (cong (λ z → ∣ centre (cosDia (x +ℝ embedℚ h)) n - z ∣)
        (cosqWAt-centre-c (x +ℝ embedℚ h) cb n))
      (proj₂ gap n N≤n)
  where
  gap = cosDia-gap-centre-c (x +ℝ embedℚ h) cb k

------------------------------------------------------------------------
-- The shifted carrier reaches the wide sine layer
--
-- 平移载元抵达宽域正弦层

-- The sine side is the same bridge: the frozen prefix of the shifted
-- carrier is renamed to the wide sine truncation of the same sample.
--
-- 正弦一侧同构：把平移载元的冻结前缀改名为同一采样上的宽域正弦截断。
sinDia-gap-shift-c : (x : RealI) (h : ℚ)
  (cb : (m : ℕ) → ∣ centre (x +ℝ embedℚ h) m ∣ ≤ℚ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ n
      → ∣ centre (sinDia (x +ℝ embedℚ h)) n
          - centre (sinqW
              ∣ centre (x +ℝ embedℚ h) (M (sinDiaSeq (x +ℝ embedℚ h)) n) ∣
              (0≤∣p∣ (centre (x +ℝ embedℚ h) (M (sinDiaSeq (x +ℝ embedℚ h)) n)))
              (cb (M (sinDiaSeq (x +ℝ embedℚ h)) n))) n ∣
        < ε k)
sinDia-gap-shift-c x h cb k =
  proj₁ gap , λ n N≤n →
    <-respˡ-≡
      (cong (λ z → ∣ centre (sinDia (x +ℝ embedℚ h)) n - z ∣)
        (sinqWAt-centre-c (x +ℝ embedℚ h) cb n))
      (proj₂ gap n N≤n)
  where
  gap = sinDia-gap-centre-c (x +ℝ embedℚ h) cb k

------------------------------------------------------------------------
-- The embedded rational is its own point carrier
--
-- 嵌入有理数就是它自己的点载元

-- Every centre of the embedded rational is that rational, and every
-- centre of the rational point is too, so the two carriers are
-- equivalent.
--
-- 嵌入有理数的每个中心都是该有理数，有理点的每个中心也是，故两个载元等价。
embedℚ≈point : (q : ℚ) → embedℚ q ≈ℝ point q
embedℚ≈point q =
  ≈ℝ-of-eq (embedℚ q) (point q)
    (λ n → trans (centre-embedℚ q n) (sym (centre-point q n)))

------------------------------------------------------------------------
-- The point layer of the shift: cosine
--
-- 平移的点层：余弦

-- On rational points of the width-two window the cosine of the point sum
-- is known; carrying that sum along the point addition turns it into the
-- cosine of one point.
--
-- 在宽度二窗口的有理点上，点之和处的余弦已知；把该和沿点加法搬运，即得单个
-- 点上的余弦。
cos-dia-point-add : (q h : ℚ)
  (0≤q : 0ℚ ≤ℚ q) (q≤2 : q ≤ℚ 2ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤2 : h ≤ℚ 2ℚ)
  (0≤qh : 0ℚ ≤ℚ q +ℚ h) (qh≤2 : q +ℚ h ≤ℚ 2ℚ)
  → cosDia (point (q +ℚ h))
    ≈ℝ (cosDia (point q) *ℝ cosDia (point h))
      -ℝ (sinDia (point q) *ℝ sinDia (point h))
cos-dia-point-add q h 0≤q q≤2 0≤h h≤2 0≤qh qh≤2 =
  ≈ℝ-trans
    (≈ℝ-sym (cosDia-cong (point q +ℝ point h) (point (q +ℚ h)) (point-add q h)))
    (cosDia-add-point q h 0≤q q≤2 0≤h h≤2 0≤qh qh≤2)

------------------------------------------------------------------------
-- The point layer of the shift: sine
--
-- 平移的点层：正弦

-- The sine side of the same statement, on the unit window that the point
-- layer requires.
--
-- 同一命题的正弦一侧，取点层所要求的单位窗口。
sin-dia-point-add : (q h : ℚ)
  (0≤q : 0ℚ ≤ℚ q) (q≤1 : q ≤ℚ 1ℚ)
  (0≤h : 0ℚ ≤ℚ h) (h≤1 : h ≤ℚ 1ℚ)
  (0≤qh : 0ℚ ≤ℚ q +ℚ h) (qh≤2 : q +ℚ h ≤ℚ 2ℚ)
  → sinDia (point (q +ℚ h))
    ≈ℝ sinDia (point q) *ℝ cosDia (point h)
      +ℝ cosDia (point q) *ℝ sinDia (point h)
sin-dia-point-add q h 0≤q q≤1 0≤h h≤1 0≤qh qh≤2 =
  ≈ℝ-trans
    (≈ℝ-sym (sinDia-cong (point q +ℝ point h) (point (q +ℚ h)) (point-add q h)))
    (sinDia-add-point q h 0≤q q≤1 0≤h h≤1 0≤qh qh≤2)
