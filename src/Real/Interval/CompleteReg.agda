------------------------------------------------------------------------
-- The metric Cauchy condition and its regular readout
--
-- 度量柯西条件及其正则读出
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.CompleteReg where

open import Data.Nat using (ℕ; zero; suc; _≥_; _⊔_; z≤n; s≤s)
  renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; m≤n⇒m≤1+n)
  renaming (≤-trans to ≤N-trans; ≤-refl to ≤N-refl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _*_; _<_; _≤_; ∣_∣)
open import Data.Rational.Base using (positive)
open import Data.Rational.Properties using
  (≤-<-trans; <-trans; +-mono-<; +-mono-≤; +-monoʳ-<; +-monoˡ-<; +-mono-≤-<
  ; +-assoc; +-comm; *-identityʳ; *-monoʳ-<-pos; pos*pos⇒pos; positive⁻¹
  ; ≤-trans; ≤-refl; <⇒≤; <-respˡ-≡)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; cong; trans; subst; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (ε; half; 0<ε; CauchySeq)
open CauchySeq hiding (μ; cauchy) renaming (f to seq-f)
open import Real.Archimedean using (ε-archimedean)
open import Real.CauchyToInterval using
  (K; M; μ≤M; K≥k; cauchy→realI; centre-cauchy→realI)
open import Real.Interval using (RealI)
open import Real.Interval.Complete using (CauchyR)
open import Real.Interval.Continuity using (Close; Close-self)
open import Real.Interval.Kit using
  (0<half; two-half; half<1; pos-lt-double; tri-diff; abs-swap)
open import Real.Interval.LimitLaws using (ε-mono)
open import Real.Interval.OrderLaws using
  (halved-tolerance-pos; halved-tolerance-below)
open import Real.Interval.RegClose using (close-reg)
open import Real.Interval.RegTendsto using (RegTendsto; ε-suc<)
open import Real.Interval.RegularRep using (reg; reg-reg; i; i≥self)
open import Real.Interval.Reasoning using
  (begin<_; _<⟨_⟩≤[_]; _<⟨_⟩≤⟨_⟩≤[_]; _<⟨_⟩≤⟨_⟩<[_]; _≤⟨_⟩<⟨_⟩<[_]; _≤⟨_⟩<⟨_⟩≤[_])
open import Real.Interval.Reasoning.Nat using (beginℕ≤_; _≤ℕ⟨_⟩_; _≤ℕ∎)
open import Real.Interval.Tendsto using (Tendsto)
open import Real.Interval.TendstoReg using (Tendsto-of-RegTendsto)

------------------------------------------------------------------------
-- The metric Cauchy condition
--
-- 度量柯西条件

-- A family is Cauchy in the metric sense when every positive tolerance is
-- eventually met by every pair of representatives.
--
-- 族在度量意义下柯西，指每个正容差最终被任意一对代表满足。
CauchyC : (ℕ → RealI) → Set
CauchyC f =
  ∀ (e : ℚ) (0<e : 0ℚ < e) →
    Σ ℕ (λ N → ∀ n m → n ≥ N → m ≥ N → Close e (f n) (f m))

------------------------------------------------------------------------
-- A canonical inhabitant
--
-- 一个典范居留者

-- The constant family is Cauchy in the metric sense: the zeroth level meets
-- every tolerance, and closeness is reflexive at that point.
--
-- 常族在度量意义下柯西：零层即满足任意容差，贴近在该点自反。
CauchyC-const : (x : RealI) → CauchyC (λ _ → x)
CauchyC-const x e 0<e = zero , λ n m _ _ → Close-self e 0<e x

------------------------------------------------------------------------
-- Budgets for the bridge
--
-- 桥接所用的预算

-- The level budget is a sixteenth of the target tolerance.
--
-- 层预算是目标容差的十六分之一。
cc-q : (d : ℚ) → ℚ
cc-q d = d * half * half * half * half

-- The closeness budget is a quarter of the target tolerance.
--
-- 贴近预算是目标容差的四分之一。
cc-e : (d : ℚ) → ℚ
cc-e d = d * half * half

-- The level budget is positive.
--
-- 层预算为正。
0<cc-q : (d : ℚ) → 0ℚ < d → 0ℚ < cc-q d
0<cc-q d 0<d =
  positive⁻¹ (cc-q d)
    {{pos*pos⇒pos (d * half * half * half)
        {{pos*pos⇒pos (d * half * half)
            {{pos*pos⇒pos (d * half)
                {{pos*pos⇒pos d {{positive 0<d}}
                    half {{positive 0<half}}}}
                half {{positive 0<half}}}}
            half {{positive 0<half}}}}
        half {{positive 0<half}}}}

-- The closeness budget is positive.
--
-- 贴近预算为正。
0<cc-e : (d : ℚ) → 0ℚ < d → 0ℚ < cc-e d
0<cc-e d 0<d =
  positive⁻¹ (cc-e d)
    {{pos*pos⇒pos (d * half)
        {{pos*pos⇒pos d {{positive 0<d}} half {{positive 0<half}}}}
        half {{positive 0<half}}}}

------------------------------------------------------------------------
-- Monotonicity of the nested error bound
--
-- 嵌套误差界的单调性

-- Every slot of the nested bound grows with the level bound.
--
-- 嵌套界中的每个位置都随层界增长。
cc-mono :
  (E q e : ℚ) → E < q →
  E + ((E + (e + E)) + E) < q + ((q + (e + q)) + q)
cc-mono E q e E<q =
  +-mono-< E<q (+-mono-< (+-mono-< E<q (+-monoʳ-< e E<q)) E<q)

------------------------------------------------------------------------
-- Absorbing the constants
--
-- 吸收常数

-- Four copies of the level budget make a quarter of the target.
--
-- 四份层预算合为目标容差的四分之一。
cc-4q : (d : ℚ) → (cc-q d + cc-q d) + (cc-q d + cc-q d) ≡ d * half * half
cc-4q d =
  trans (cong (λ z → z + z) (two-half (d * half * half * half)))
        (two-half (d * half * half))

-- Four level budgets and one closeness budget stay below the target.
--
-- 四份层预算加一份贴近预算低于目标。
cc-const< : (d : ℚ) → 0ℚ < d →
  ((cc-q d + cc-q d) + (cc-q d + cc-q d)) + cc-e d < d
cc-const< d 0<d =
  subst (λ z → z < d)
    (sym (trans (cong (λ z → z + cc-e d) (cc-4q d))
                (two-half (d * half))))
    (halved-tolerance-below d 0<d)

-- One slot moves past a pair.
--
-- 把一个位置挪过一对。
cc-shuffle : (a e : ℚ) → (a + e) + a ≡ (a + a) + e
cc-shuffle a e =
  begin
    (a + e) + a  ≡⟨ +-assoc a e a ⟩
    a + (e + a)  ≡⟨ cong (a +_) (+-comm e a) ⟩
    a + (a + e)  ≡⟨ sym (+-assoc a a e) ⟩
    (a + a) + e  ∎

-- The nested bound is four level budgets plus one closeness budget.
--
-- 嵌套界就是四份层预算加一份贴近预算。
cc-shape : (q e : ℚ) → q + ((q + (e + q)) + q) ≡ ((q + q) + (q + q)) + e
cc-shape q e =
  begin
    q + ((q + (e + q)) + q)
      ≡⟨ cong (q +_) (cong (λ z → z + q) (sym (+-assoc q e q))) ⟩
    q + (((q + e) + q) + q)
      ≡⟨ cong (q +_) (+-assoc (q + e) q q) ⟩
    q + ((q + e) + (q + q))
      ≡⟨ sym (+-assoc q (q + e) (q + q)) ⟩
    (q + (q + e)) + (q + q)
      ≡⟨ cong (λ z → z + (q + q)) (sym (+-assoc q q e)) ⟩
    ((q + q) + e) + (q + q)
      ≡⟨ cc-shuffle (q + q) e ⟩
    ((q + q) + (q + q)) + e
      ∎

-- The nested bound with the chosen budgets stays below the target.
--
-- 取定预算后的嵌套界低于目标。
cc-sum : (d : ℚ) → 0ℚ < d →
  cc-q d + ((cc-q d + (cc-e d + cc-q d)) + cc-q d) < d
cc-sum d 0<d =
  subst (λ z → z < d) (sym (cc-shape (cc-q d) (cc-e d)))
    (cc-const< d 0<d)

------------------------------------------------------------------------
-- The level budget stays below the target
--
-- 层预算低于目标

-- Four level budgets already exceed one.
--
-- 四份层预算已经超过一份。
cc-q<4q : (d : ℚ) → 0ℚ < d →
  cc-q d < (cc-q d + cc-q d) + (cc-q d + cc-q d)
cc-q<4q d 0<d =
  <-trans (pos-lt-double (cc-q d) (0<cc-q d 0<d))
    (pos-lt-double (cc-q d + cc-q d)
      (<-trans (0<cc-q d 0<d) (pos-lt-double (cc-q d) (0<cc-q d 0<d))))

-- The level budget is at most a quarter of the target.
--
-- 层预算不超过目标容差的四分之一。
cc-q<dh : (d : ℚ) → 0ℚ < d → cc-q d < d * half * half
cc-q<dh d 0<d = subst (λ z → cc-q d < z) (cc-4q d) (cc-q<4q d 0<d)

-- The level budget stays below the target.
--
-- 层预算低于目标。
cc-half<d : (d : ℚ) → 0ℚ < d → d * half * half < d * half
cc-half<d d 0<d =
  subst (λ z → d * half * half < z) (*-identityʳ (d * half))
    (*-monoʳ-<-pos (d * half) {{positive (halved-tolerance-pos d 0<d)}} half<1)

cc-q<d : (d : ℚ) → 0ℚ < d → cc-q d < d
cc-q<d d 0<d =
  begin<
    cc-q d
      <⟨ cc-q<dh d 0<d ⟩≤⟨ <⇒≤ (cc-half<d d 0<d) ⟩≤[
      <⇒≤ (halved-tolerance-below d 0<d) ]

------------------------------------------------------------------------
-- Closing the bridge
--
-- 收口

-- One pair of Close-related points is regular-Cauchy at the chosen level.
--
-- 一对 Close 相关的点在所选层上正则柯西。
cc-step :
  (f : ℕ → RealI) (d : ℚ) (0<d : 0ℚ < d) (t : ℕ) →
  ε t < cc-q d →
  (n m : ℕ) → Close (cc-e d) (f n) (f m) →
  ∣ reg (f n) t - reg (f m) t ∣ < d
cc-step f d 0<d t εt<q n m hn =
  begin<
    ∣ reg (f n) t - reg (f m) t ∣
      <⟨ close-reg (cc-e d) (f n) (f m) t hn ⟩≤[
        <⇒≤ (<-trans
          (cc-mono (ε (suc t)) (cc-q d) (cc-e d) (ε-suc< t (cc-q d) εt<q))
          (cc-sum d 0<d)) ]

-- The level carrying the regular budget.
--
-- 承载正则预算的层。
cc-level : (d : ℚ) → 0ℚ < d → Σ ℕ (λ t → ε t < cc-q d)
cc-level d 0<d = ε-archimedean (cc-q d) (0<cc-q d 0<d)

-- The index attached to the closeness budget.
--
-- 贴近预算对应的指标。
cc-index : {f : ℕ → RealI} → CauchyC f → (d : ℚ) → 0ℚ < d →
  Σ ℕ (λ N → ∀ n m → n ≥ N → m ≥ N → Close (cc-e d) (f n) (f m))
cc-index cc d 0<d = cc (cc-e d) (0<cc-e d 0<d)

------------------------------------------------------------------------
-- Cauchy in the metric sense is Cauchy at the regular readout
--
-- 度量意义下的柯西在正则读出上柯西

-- The metric condition implies the regular condition, with the regular
-- width paid inside the budget rather than assumed.
--
-- 度量条件蕴含正则条件，正则宽度在预算之内被花掉，而不是作为假设。
CauchyC→CauchyR : {f : ℕ → RealI} → CauchyC f → CauchyR f
CauchyC→CauchyR {f} cc d 0<d =
  proj₁ (cc-level d 0<d)
    , (<-trans (proj₂ (cc-level d 0<d)) (cc-q<d d 0<d))
    , (proj₁ (cc-index cc d 0<d)
        , (λ n m n≥N m≥N →
             cc-step f d 0<d (proj₁ (cc-level d 0<d))
                     (proj₂ (cc-level d 0<d)) n m
                     (proj₂ (cc-index cc d 0<d) n m n≥N m≥N)))

------------------------------------------------------------------------
-- Sampling at a level budget
--
-- 按层预算抽样

-- The sampling tolerance is the level budget of the frame tolerance.
--
-- 抽样容差是层容差所对应的层预算。
cr-e : ℕ → ℚ
cr-e k = cc-q (ε k)

-- The sampling tolerance is positive.
--
-- 抽样容差为正。
0<cr-e : (k : ℕ) → 0ℚ < cr-e k
0<cr-e k = 0<cc-q (ε k) (0<ε k)

-- Sampling the family at that tolerance yields a level, its own tolerance
-- bound and a pair index.
--
-- 按该容差抽样该族，得到一个层、该层自身的容差界以及成对指标。
cr-wit : {f : ℕ → RealI} (cf : CauchyR f) (k : ℕ) →
  Σ ℕ (λ t → (ε t < cr-e k) ×
    Σ ℕ (λ N → ∀ n m → n ≥ N → m ≥ N →
      ∣ reg (f n) t - reg (f m) t ∣ < cr-e k))
cr-wit cf k = cf (cr-e k) (0<cr-e k)

-- The sampled level.
--
-- 抽样所得之层。
cr-level : {f : ℕ → RealI} (cf : CauchyR f) (k : ℕ) → ℕ
cr-level cf k = proj₁ (cr-wit cf k)

-- The sampled level carries its own tolerance below the sampling tolerance.
--
-- 抽样之层把自身容差置于抽样容差之下。
cr-level< : {f : ℕ → RealI} (cf : CauchyR f) (k : ℕ) →
  ε (cr-level cf k) < cr-e k
cr-level< cf k = proj₁ (proj₂ (cr-wit cf k))

-- The sampled pair index.
--
-- 抽样所得之成对指标。
cr-index : {f : ℕ → RealI} (cf : CauchyR f) (k : ℕ) → ℕ
cr-index cf k = proj₁ (proj₂ (proj₂ (cr-wit cf k)))

-- The sampled pair is close at the sampled level.
--
-- 抽样之成对在该层上贴近。
cr-cauchy : {f : ℕ → RealI} (cf : CauchyR f) (k : ℕ) →
  ∀ n m → n ≥ cr-index cf k → m ≥ cr-index cf k →
  ∣ reg (f n) (cr-level cf k) - reg (f m) (cr-level cf k) ∣ < cr-e k
cr-cauchy cf k = proj₂ (proj₂ (proj₂ (cr-wit cf k)))

------------------------------------------------------------------------
-- Budget arithmetic for the limit
--
-- 极限所用的预算算术

-- Half of the target, twice, stays below it.
--
-- 目标的一半再一半仍低于目标。
cc-e<d : (d : ℚ) → 0ℚ < d → d * half * half < d
cc-e<d d 0<d =
  <-trans (halved-tolerance-below (d * half) (halved-tolerance-pos d 0<d))
    (halved-tolerance-below d 0<d)

-- Four quarter budgets make the target.
--
-- 四份四分之一预算合成目标。
cc-4q2 : (d : ℚ) →
  (d * half * half + d * half * half) + (d * half * half + d * half * half) ≡ d
cc-4q2 d =
  trans (cong (λ z → z + z) (two-half (d * half))) (two-half d)

-- Three quarter budgets stay below the target.
--
-- 三份四分之一预算低于目标。
cc-3q2<d : (d : ℚ) → 0ℚ < d →
  d * half * half + (d * half * half + d * half * half) < d
cc-3q2<d d 0<d =
  subst (λ z → d * half * half + (d * half * half + d * half * half) < z)
    (cc-4q2 d)
    (+-monoˡ-< (d * half * half + d * half * half)
      (pos-lt-double (d * half * half)
        (halved-tolerance-pos (d * half) (halved-tolerance-pos d 0<d))))

-- Three sampling budgets stay below the level budget.
--
-- 三份抽样预算低于层预算。
cr-3q<q : (k : ℕ) → cr-e k + (cr-e k + cr-e k) < ε k * half * half
cr-3q<q k =
  subst (λ z → cr-e k + (cr-e k + cr-e k) < z) (cc-4q (ε k))
    (+-monoˡ-< (cr-e k + cr-e k)
      (pos-lt-double (cr-e k) (0<cc-q (ε k) (0<ε k))))

-- Three sampling budgets stay below the frame tolerance.
--
-- 三份抽样预算低于该层容差。
cr-3q<ε : (k : ℕ) → cr-e k + (cr-e k + cr-e k) < ε k
cr-3q<ε k =
  begin<
    cr-e k + (cr-e k + cr-e k)
      <⟨ cr-3q<q k ⟩≤⟨
        <⇒≤ (halved-tolerance-below (ε k * half)
              (halved-tolerance-pos (ε k) (0<ε k))) ⟩≤[
        <⇒≤ (halved-tolerance-below (ε k) (0<ε k)) ]

-- A small sampling budget stays below a larger tolerance.
--
-- 小的抽样预算低于更大的容差。
cr-e<q : (k t : ℕ) → t ≤ℕ k → (q : ℚ) → ε t < q → cr-e k < q
cr-e<q k t t≤k q εt<q =
  begin<
    cr-e k
      <⟨ cc-q<d (ε k) (0<ε k) ⟩≤⟨ ε-mono t≤k ⟩<[
      εt<q ]

------------------------------------------------------------------------
-- A monotone index modulus
--
-- 单调的指标模数

-- A level is never above its successor.
--
-- 层不会位于其后继之上。
≤suc : (n : ℕ) → n ≤ℕ suc n
≤suc n = m≤n⇒m≤1+n (≤N-refl {n})

-- The running maximum of the sampled indices and levels.
--
-- 抽样指标与层的运行最大值。
cr-mod : {f : ℕ → RealI} (cf : CauchyR f) → ℕ → ℕ
cr-mod cf zero = suc (cr-index cf zero ⊔ cr-level cf zero)
cr-mod cf (suc k) =
  suc (cr-mod cf k ⊔ cr-index cf (suc k) ⊔ cr-level cf (suc k))

-- The modulus grows with the budget level.
--
-- 模数随预算层增长。
cr-mod-mono : {f : ℕ → RealI} (cf : CauchyR f) (k : ℕ) →
  cr-mod cf k ≤ℕ cr-mod cf (suc k)
cr-mod-mono cf k =
  beginℕ≤
    cr-mod cf k
      ≤ℕ⟨ m≤m⊔n (cr-mod cf k) (cr-index cf (suc k)) ⟩
    cr-mod cf k ⊔ cr-index cf (suc k)
      ≤ℕ⟨ m≤m⊔n (cr-mod cf k ⊔ cr-index cf (suc k)) (cr-level cf (suc k)) ⟩
    cr-mod cf k ⊔ cr-index cf (suc k) ⊔ cr-level cf (suc k)
      ≤ℕ⟨ ≤suc (cr-mod cf k ⊔ cr-index cf (suc k) ⊔ cr-level cf (suc k)) ⟩
    suc (cr-mod cf k ⊔ cr-index cf (suc k) ⊔ cr-level cf (suc k))
      ≤ℕ∎

-- The modulus covers the sampled index.
--
-- 模数覆盖抽样的指标。
cr-mod≥idx : {f : ℕ → RealI} (cf : CauchyR f) (k : ℕ) →
  cr-index cf k ≤ℕ cr-mod cf k
cr-mod≥idx cf zero =
  ≤N-trans (m≤m⊔n (cr-index cf zero) (cr-level cf zero))
    (≤suc (cr-index cf zero ⊔ cr-level cf zero) )
cr-mod≥idx cf (suc k) =
  beginℕ≤
    cr-index cf (suc k)
      ≤ℕ⟨ m≤n⊔m (cr-mod cf k) (cr-index cf (suc k)) ⟩
    cr-mod cf k ⊔ cr-index cf (suc k)
      ≤ℕ⟨ m≤m⊔n (cr-mod cf k ⊔ cr-index cf (suc k)) (cr-level cf (suc k)) ⟩
    cr-mod cf k ⊔ cr-index cf (suc k) ⊔ cr-level cf (suc k)
      ≤ℕ⟨ ≤suc (cr-mod cf k ⊔ cr-index cf (suc k) ⊔ cr-level cf (suc k)) ⟩
    suc (cr-mod cf k ⊔ cr-index cf (suc k) ⊔ cr-level cf (suc k))
      ≤ℕ∎

-- The modulus covers the sampled level.
--
-- 模数覆盖抽样的层。
cr-mod≥lvl : {f : ℕ → RealI} (cf : CauchyR f) (k : ℕ) →
  cr-level cf k ≤ℕ cr-mod cf k
cr-mod≥lvl cf zero =
  ≤N-trans (m≤n⊔m (cr-index cf zero) (cr-level cf zero))
    (≤suc (cr-index cf zero ⊔ cr-level cf zero) )
cr-mod≥lvl cf (suc k) =
  ≤N-trans (m≤n⊔m (cr-mod cf k ⊔ cr-index cf (suc k)) (cr-level cf (suc k)))
    (≤suc (cr-mod cf k ⊔ cr-index cf (suc k) ⊔ cr-level cf (suc k)) )

-- The modulus covers its own budget level.
--
-- 模数覆盖自身的预算层。
cr-mod≥self : {f : ℕ → RealI} (cf : CauchyR f) (k : ℕ) →
  k ≤ℕ cr-mod cf k
cr-mod≥self cf zero = z≤n
cr-mod≥self cf (suc k) =
  s≤s (beginℕ≤
    k
      ≤ℕ⟨ cr-mod≥self cf k ⟩
    cr-mod cf k
      ≤ℕ⟨ m≤m⊔n (cr-mod cf k) (cr-index cf (suc k)) ⟩
    cr-mod cf k ⊔ cr-index cf (suc k)
      ≤ℕ⟨ m≤m⊔n (cr-mod cf k ⊔ cr-index cf (suc k)) (cr-level cf (suc k)) ⟩
    cr-mod cf k ⊔ cr-index cf (suc k) ⊔ cr-level cf (suc k)
      ≤ℕ∎)

------------------------------------------------------------------------
-- The limit Cauchy sequence
--
-- 极限柯西列

-- The regular readout of a regular-Cauchy family is a Cauchy sequence in
-- the rational sense.
--
-- 正则柯西族的正则读出是有理意义下的柯西列。
toCauchyR : {f : ℕ → RealI} (cf : CauchyR f) → CauchySeq
CauchySeq.f (toCauchyR {f} cf) = λ n → reg (f n) n
CauchySeq.μ (toCauchyR cf) = λ k → cr-mod cf k
CauchySeq.cauchy (toCauchyR {f} cf) = λ k n m n≥μ m≥μ →
  begin<
    ∣ reg (f n) n - reg (f m) m ∣
      ≤⟨ tri-diff (reg (f n) n) (reg (f n) (cr-level cf k)) (reg (f m) m) ⟩<⟨
        +-mono-<
          (<-trans (reg-reg (f n) (cr-level cf k) n (cr-level cf k)
                      (≤N-trans (cr-mod≥lvl cf k) n≥μ) ≤N-refl)
                   (ε-suc< (cr-level cf k) (cr-e k) (cr-level< cf k)))
          (≤-<-trans
            (tri-diff (reg (f n) (cr-level cf k))
                      (reg (f m) (cr-level cf k)) (reg (f m) m))
            (+-mono-<
              (cr-cauchy cf k n m (≤N-trans (cr-mod≥idx cf k) n≥μ)
                                 (≤N-trans (cr-mod≥idx cf k) m≥μ))
              (<-trans (reg-reg (f m) (cr-level cf k) (cr-level cf k) m
                          ≤N-refl (≤N-trans (cr-mod≥lvl cf k) m≥μ))
                       (ε-suc< (cr-level cf k) (cr-e k) (cr-level< cf k))))) ⟩<[
        cr-3q<ε k ]

-- The limit's regular value is a regular value of the family.
--
-- 极限的正则值是族的正则值。
cr-read : (x : CauchySeq) (t : ℕ) →
  reg (cauchy→realI x) t ≡ seq-f x (M x (i (cauchy→realI x) t))
cr-read x t = centre-cauchy→realI x (i (cauchy→realI x) t)

-- The sequence readout is the family readout at the same index.
--
-- 序列读出就是同指标处的族读出。
cr-seq-f : {f : ℕ → RealI} (cf : CauchyR f) (k : ℕ) →
  seq-f (toCauchyR cf) k ≡ reg (f k) k
cr-seq-f cf k = refl

------------------------------------------------------------------------
-- The limit sequence named once
--
-- 只命名一次的极限序列

-- Naming the constructed sequence and its representative once keeps the
-- readout identities cheap: they are stated about names rather than about
-- the construction term itself.
--
-- 把构造出的序列及其代表各命名一次，使读出恒等式保持便宜：恒等式陈述的是
-- 名字，而不是构造项本身。
module SeqSetup {f : ℕ → RealI} (cf : CauchyR f) where

  cr-seq : CauchySeq
  cr-seq = toCauchyR cf

  cr-L : RealI
  cr-L = cauchy→realI cr-seq

  reg-limit : (t : ℕ) → reg cr-L t ≡ seq-f cr-seq (M cr-seq (i cr-L t))
  reg-limit t = cr-read cr-seq t

  cr-point : (t : ℕ) → ℕ
  cr-point t = M cr-seq (i cr-L t)

  reg-limit-f : (t : ℕ) → reg cr-L t ≡ reg (f (cr-point t)) (cr-point t)
  reg-limit-f t = trans (reg-limit t) (cr-seq-f cf (cr-point t))

-- The limit representative of a regular-Cauchy family.
--
-- 正则柯西族的极限代表。
limR : (f : ℕ → RealI) → CauchyR f → RealI
limR f cf = SeqSetup.cr-L {f} cf

------------------------------------------------------------------------
-- Convergence at the regular readout
--
-- 正则读出上的收敛

-- Sample the family at a level whose regular budget lies deep inside the
-- tolerance, take the output level past that budget and past the sample's
-- own index and level, and compare four regular values on three layers.
-- Each of the four gaps lies inside the sampled regular budget, and four
-- such budgets make a quarter of the sampled level.
--
-- 先在正则预算深居于容差之内的层上取样，再把输出层取到该预算之外、并越过
-- 取样自身的指标与层，随后在三个层上比较四个正则值。四段间隙各自落在取样
-- 的正则预算之内，四份该预算正好是取样层的四分之一。
module LimitProof {f : ℕ → RealI} (cf : CauchyR f) (d : ℚ) (0<d : 0ℚ < d) where

  open SeqSetup {f} cf

  k-wit : Σ ℕ (λ t → ε t < d)
  k-wit = ε-archimedean d 0<d

  k : ℕ
  k = proj₁ k-wit

  εk<d : ε k < d
  εk<d = proj₂ k-wit

  h : ℕ
  h = cr-level cf k

  εh<q : ε h < cr-e k
  εh<q = cr-level< cf k

  i0 : ℕ
  i0 = cr-index cf k

  s-wit : Σ ℕ (λ t → ε t < cr-e k)
  s-wit = ε-archimedean (cr-e k) (0<cr-e k)

  s : ℕ
  s = proj₁ s-wit

  εs<q : ε s < cr-e k
  εs<q = proj₂ s-wit

  t : ℕ
  t = k ⊔ h ⊔ i0 ⊔ s

  t≥k : t ≥ k
  t≥k = beginℕ≤
    k
      ≤ℕ⟨ m≤m⊔n k h ⟩
    k ⊔ h
      ≤ℕ⟨ m≤m⊔n (k ⊔ h) i0 ⟩
    k ⊔ h ⊔ i0
      ≤ℕ⟨ m≤m⊔n ((k ⊔ h) ⊔ i0) s ⟩
    k ⊔ h ⊔ i0 ⊔ s
      ≤ℕ∎

  t≥h : t ≥ h
  t≥h = beginℕ≤
    h
      ≤ℕ⟨ m≤n⊔m k h ⟩
    k ⊔ h
      ≤ℕ⟨ m≤m⊔n (k ⊔ h) i0 ⟩
    k ⊔ h ⊔ i0
      ≤ℕ⟨ m≤m⊔n ((k ⊔ h) ⊔ i0) s ⟩
    k ⊔ h ⊔ i0 ⊔ s
      ≤ℕ∎

  t≥i0 : t ≥ i0
  t≥i0 = beginℕ≤
    i0
      ≤ℕ⟨ m≤n⊔m (k ⊔ h) i0 ⟩
    k ⊔ h ⊔ i0
      ≤ℕ⟨ m≤m⊔n ((k ⊔ h) ⊔ i0) s ⟩
    k ⊔ h ⊔ i0 ⊔ s
      ≤ℕ∎

  t≥s : t ≥ s
  t≥s = m≤n⊔m ((k ⊔ h) ⊔ i0) s

  εt<q : ε t < cr-e k
  εt<q = ≤-<-trans (ε-mono t≥s) εs<q

  εt<d : ε t < d
  εt<d = begin<
    ε t
      <⟨ εt<q ⟩≤⟨ <⇒≤ (cc-q<d (ε k) (0<ε k)) ⟩≤[ <⇒≤ εk<d ]

  j : ℕ
  j = M cr-seq (i cr-L t)

  j≥t : j ≥ t
  j≥t = beginℕ≤
    t
      ≤ℕ⟨ i≥self cr-L t ⟩
    i cr-L t
      ≤ℕ⟨ K≥k (i cr-L t) ⟩
    K (i cr-L t)
      ≤ℕ⟨ cr-mod≥self cf (K (i cr-L t)) ⟩
    cr-mod cf (K (i cr-L t))
      ≤ℕ⟨ μ≤M cr-seq (i cr-L t) ⟩
    j
      ≤ℕ∎

  j≥i0 : j ≥ i0
  j≥i0 = ≤N-trans t≥i0 j≥t

  reg-point : reg cr-L t ≡ reg (f j) j
  reg-point = trans (reg-limit t) (cr-seq-f cf j)

  module Gap (m : ℕ) (m≥i0 : m ≥ i0) where

    gap1 : ∣ reg (f m) t - reg (f m) h ∣ < cr-e k
    gap1 = <-trans (reg-reg (f m) h t h t≥h ≤N-refl) (ε-suc< h (cr-e k) εh<q)

    gap2 : ∣ reg (f m) h - reg (f j) h ∣ < cr-e k
    gap2 = cr-cauchy cf k m j m≥i0 j≥i0

    gap3 : ∣ reg (f j) h - reg (f j) t ∣ < cr-e k
    gap3 = <-trans (reg-reg (f j) h h t ≤N-refl t≥h) (ε-suc< h (cr-e k) εh<q)

    gap4 : ∣ reg (f j) t - reg (f j) j ∣ < cr-e k
    gap4 = <-trans (reg-reg (f j) t t j ≤N-refl j≥t) (ε-suc< t (cr-e k) εt<q)

    four :
      (∣ reg (f m) t - reg (f m) h ∣ + ∣ reg (f m) h - reg (f j) h ∣)
      + (∣ reg (f j) h - reg (f j) t ∣ + ∣ reg (f j) t - reg (f j) j ∣)
      < ε k * half * half
    four =
      subst (λ z →
               (∣ reg (f m) t - reg (f m) h ∣ + ∣ reg (f m) h - reg (f j) h ∣)
               + (∣ reg (f j) h - reg (f j) t ∣ + ∣ reg (f j) t - reg (f j) j ∣)
               < z)
            (cc-4q (ε k))
            (+-mono-< (+-mono-< gap1 gap2) (+-mono-< gap3 gap4))

    tri :
      ∣ reg (f m) t - reg (f j) j ∣
      ≤ (∣ reg (f m) t - reg (f m) h ∣ + ∣ reg (f m) h - reg (f j) h ∣)
        + (∣ reg (f j) h - reg (f j) t ∣ + ∣ reg (f j) t - reg (f j) j ∣)
    tri =
      ≤-trans (tri-diff (reg (f m) t) (reg (f j) h) (reg (f j) j))
        (+-mono-≤
          (tri-diff (reg (f m) t) (reg (f m) h) (reg (f j) h))
          (tri-diff (reg (f j) h) (reg (f j) t) (reg (f j) j)))

    main : ∣ reg (f m) t - reg (f j) j ∣ < d
    main = begin<
      ∣ reg (f m) t - reg (f j) j ∣
        ≤⟨ tri ⟩<⟨ four ⟩≤[ <⇒≤ (<-trans (cc-e<d (ε k) (0<ε k)) εk<d) ]

  step : (m : ℕ) → m ≥ i0 → ∣ reg (f m) t - reg cr-L t ∣ < d
  step m m≥i0 =
    subst (λ z → ∣ reg (f m) t - z ∣ < d) (sym reg-point) (Gap.main m m≥i0)

  result : Σ ℕ (λ t → (ε t < d) ×
    Σ ℕ (λ N → ∀ m → m ≥ N → ∣ reg (f m) t - reg cr-L t ∣ < d))
  result = t , εt<d , i0 , step

-- Every regular-Cauchy family converges to the limit read out of it.
--
-- 每个正则柯西族都收敛于由它读出的极限。
complete-reg : (f : ℕ → RealI) (cf : CauchyR f) → RegTendsto f (limR f cf)
complete-reg f cf d 0<d = LimitProof.result {f} cf d 0<d

------------------------------------------------------------------------
-- Completeness in the neighbourhood form
--
-- 完备性的邻域形式

-- Every regular Cauchy sequence converges to its regular limit, here in the
-- public neighbourhood form rather than at regular representatives.
--
-- 每个正则柯西序列都收敛到它的正则极限，此处取公开的邻域形式，而非正则
-- 代表上的形式。
complete-tendsto : (f : ℕ → RealI) (cf : CauchyR f) → Tendsto f (limR f cf)
complete-tendsto f cf = Tendsto-of-RegTendsto (complete-reg f cf)

------------------------------------------------------------------------
-- Neighbourhood convergence back to convergence on regular values
--
-- 由邻域收敛回到正则值上的收敛

-- The level whose own tolerance lies below the level budget.
--
-- 自身容差低于层预算的那一层。
level-under : (d : ℚ) (0<d : 0ℚ < d) → Σ ℕ (λ t → ε t < cc-q d)
level-under d 0<d = ε-archimedean (cc-q d) (0<cc-q d 0<d)

-- Replacing the layer tolerance by the level budget keeps the assembled
-- bound below the assembled budget.
--
-- 把层容差换成层预算之后，组装好的界仍低于组装好的预算。
bound-shift : (q e E : ℚ) → E < q →
  E + ((E + (e + E)) + E) < q + ((q + (e + q)) + q)
bound-shift q e E E<q =
  +-mono-< E<q
    (+-mono-< (+-mono-< E<q (+-mono-≤-< (≤-refl {x = e}) E<q)) E<q)

-- The regular values of a close pair lie within the assembled budget once
-- the layer tolerance is spent inside it.
--
-- 一对接近的正则值在层容差于组装预算之内花掉之后落在组装预算之内。
reg-gap-mid :
  (f : ℕ → RealI) (L : RealI) (d : ℚ) (0<d : 0ℚ < d) (t : ℕ) →
  ε (suc t) < cc-q d → (n : ℕ) → Close (cc-e d) L (f n) →
  ∣ reg L t - reg (f n) t ∣ < cc-q d + ((cc-q d + (cc-e d + cc-q d)) + cc-q d)
reg-gap-mid f L d 0<d t εt n H =
  <-trans (close-reg (cc-e d) L (f n) t H)
    (bound-shift (cc-q d) (cc-e d) (ε (suc t)) εt)

-- The same gap read in the order the regular condition states it.
--
-- 以正则条件所陈述的次序读同一个间隙。
reg-gap-below :
  (f : ℕ → RealI) (L : RealI) (d : ℚ) (0<d : 0ℚ < d) (t : ℕ) →
  ε (suc t) < cc-q d → (n : ℕ) → Close (cc-e d) L (f n) →
  ∣ reg (f n) t - reg L t ∣ < d
reg-gap-below f L d 0<d t εt n H =
  <-trans
    (<-respˡ-≡ (abs-swap (reg L t) (reg (f n) t))
      (reg-gap-mid f L d 0<d t εt n H))
    (cc-sum d 0<d)

-- The index of the neighbourhood condition serves as the index of the
-- regular condition, with each index closed by the gap bound above.
--
-- 邻域条件的指标直接用作正则条件的指标，每个指标由上文的间隙界收口。
reg-from-tail :
  (f : ℕ → RealI) (L : RealI) (d : ℚ) (0<d : 0ℚ < d) →
  (b : Σ ℕ (λ t → ε t < cc-q d)) →
  (c : Σ ℕ (λ N → ∀ n → n ≥ N → Close (cc-e d) L (f n))) →
  Σ ℕ (λ t → (ε t < d) ×
    Σ ℕ (λ N → ∀ n → n ≥ N → ∣ reg (f n) t - reg L t ∣ < d))
reg-from-tail f L d 0<d (t , εt<q) (N , h) =
  t
    , (<-trans εt<q (cc-q<d d 0<d)
       , (N
          , (λ n n≥N →
               reg-gap-below f L d 0<d t (ε-suc< t (cc-q d) εt<q) n (h n n≥N))))

-- Neighbourhood convergence implies convergence on regular values, with the
-- closeness budget of the regular condition serving as the budget of the
-- neighbourhood. Together with `complete-tendsto` above, the two notions are
-- equivalent.
--
-- 邻域收敛蕴涵正则值收敛：正则条件的贴近预算就用作邻域条件的预算。与上文的
-- `complete-tendsto` 合起来，两个概念等价。
RegTendsto-of-Tendsto :
  {f : ℕ → RealI} {L : RealI} → Tendsto f L → RegTendsto f L
RegTendsto-of-Tendsto {f} {L} tf d 0<d =
  reg-from-tail f L d 0<d (level-under d 0<d) (tf (cc-e d) (0<cc-e d 0<d))
