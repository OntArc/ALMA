------------------------------------------------------------------------
-- Bounds for the diagonal cosine
--
-- 对角余弦的界
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosDiagBound where

open import Data.Nat using (_∸_; suc; s≤s; zero; z≤n; ℕ)
  renaming (_*_ to _*ℕ_; _+_ to _+ℕ_; _^_ to _^ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (proj₁; proj₂)
open import Data.Rational using (0ℚ; 1ℚ; _*_; _+_; _-_; _≤_; ℚ; ∣_∣)
open import Data.Rational.Properties using
  (*-assoc; *-comm; *-distribʳ-+; *-distribˡ-+; *-identityʳ; *-identityˡ
  ; +-assoc; +-comm; +-inverseʳ; +-mono-≤; 0≤p⇒∣p∣≡p; 0≤∣p∣; <⇒≤
  ; ∣p*q∣≡∣p∣*∣q∣; ∣p+q∣≤∣p∣+∣q∣; ≤-refl; ≤-reflexive; ≤-trans)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; module ≡-Reasoning; refl; sym; trans)
open ≡-Reasoning

open import Base.RationalRing using (*ʳ-sub; 0<1)
open import Real using
  (0≤embed; 2ℚ; embed; embed-*-hom; embed-+-hom; embed-mono-≤; embed1≡1)
open import Real.Interval using (RealI)
open import Real.Interval.AbsMul using (abs-lip)
open import Real.Interval.Atan.Core using (altSum; altSum-diff)
open import Real.Interval.Bounded using (m≤m+nℚ)
open import Real.Interval.Exp.Core using (sub-nonNeg; term)
open import Real.Interval.Exp.Factorial using
  (invProd; invProd-nonNeg; invProd≤1; term-factorial; termClosed)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; 0≤diff; 0≤recipPow2; abs-swap; one≤two-mul; powQ-mono
  ; powQ-nonNeg; tri-diff)
open import Real.Interval.Node using (mul-nonNeg)
open import Real.Interval.Rational using (0≤sum; powQ; powQ-suc)
open import Real.Interval.Reasoning using (_≈⟨_⟩_; _≤∎; _≤⟨_⟩_; begin≤_)
open import Real.Interval.Reasoning.Nat using (_≤ℕ∎; _≤ℕ⟨_⟩_; beginℕ≤_)
open import Real.Interval.Series.SumTools using
  (altSum-diff-abs; sumFrom; sumFrom-split; sumFrom-suc-sumTo; sumTo
  ; sumTo-mono; sumTo-nonNeg; sumTo-scale; totSum)
open import Real.Interval.Trig.CosDiagTail
open import Real.Interval.Trig.CosTotal using
  (0≤cosGeo-const; centre≤cosBoundN; cosBoundN; cosGeo-const; cosTerm-geo
  ; qpow-embed; two-mul-eq)
open import Real.Interval.Trig.SinStep using (pow-diff-split)
open import Real.Interval.Trig.Term using
  (cosAbs; cosAbs-nonNeg; cosIdx; cosIdx-eq; powQ-qpow)
open import Real.IntervalEquiv using
  (1≤embed-suc; centre; centre-diff≤; recipPow2; width-nV)

------------------------------------------------------------------------
-- Front of the middle bound
--
-- 中段界的前段

-- Powers of a base at least one stay at least one.
--
-- 底数不小于一时，其任意幂不小于一。
one≤pow : (B m : ℕ) → 1 ≤ℕ B → 1 ≤ℕ B ^ℕ m
one≤pow B zero 1≤B = NP.≤-refl
one≤pow B (suc m) 1≤B =
  NP.≤-trans (NP.*-mono-≤ {1} {B ^ℕ m} {1} {B} (one≤pow B m 1≤B) 1≤B)
    (NP.≤-reflexive (NP.*-comm (B ^ℕ m) B))

-- A base at least one grows when the exponent is raised by an addend.
--
-- 底数不小于一时，指数加上一个加数后幂不减。
pow-add : (B : ℕ) (1≤B : 1 ≤ℕ B) (k d : ℕ) → B ^ℕ k ≤ℕ B ^ℕ (k +ℕ d)
pow-add B 1≤B k zero = NP.≤-reflexive (cong (B ^ℕ_) (sym (NP.+-identityʳ k)))
pow-add B 1≤B k (suc d) = beginℕ≤ B ^ℕ k
  ≤ℕ⟨ pow-add B 1≤B k d ⟩
  B ^ℕ (k +ℕ d)
  ≤ℕ⟨ NP.≤-reflexive (sym (NP.*-identityˡ (B ^ℕ (k +ℕ d)))) ⟩
  1 *ℕ B ^ℕ (k +ℕ d)
  ≤ℕ⟨ NP.*-mono-≤ {1} {B} {B ^ℕ (k +ℕ d)} {B ^ℕ (k +ℕ d)} 1≤B NP.≤-refl ⟩
  B *ℕ B ^ℕ (k +ℕ d)
  ≤ℕ⟨ NP.≤-reflexive (cong (B ^ℕ_) (sym (NP.+-suc k d))) ⟩
  B ^ℕ (k +ℕ suc d)
  ≤ℕ∎

-- Powers of a base at least one grow with the exponent.
--
-- 底数不小于一时，幂随指数单调不减。
pow-mono-nat : (B : ℕ) (1≤B : 1 ≤ℕ B) (k m : ℕ) → k ≤ℕ m → B ^ℕ k ≤ℕ B ^ℕ m
pow-mono-nat B 1≤B k m k≤m =
  NP.≤-trans (pow-add B 1≤B k (proj₁ (NP.m≤n⇒∃[o]m+o≡n k≤m)))
    (NP.≤-reflexive
      (cong (B ^ℕ_) (proj₂ (NP.m≤n⇒∃[o]m+o≡n k≤m))))

-- The cosine index stays within twice the level bound.
--
-- 余弦下标落在层界二倍之内。
cosIdx≤ : (t B : ℕ) → t ≤ℕ 3 +ℕ B → cosIdx t ≤ℕ 2 *ℕ (3 +ℕ B)
cosIdx≤ t B t≤ = beginℕ≤ cosIdx t
  ≤ℕ⟨ NP.≤-reflexive (cosIdx-eq t) ⟩
  t +ℕ t
  ≤ℕ⟨ NP.+-mono-≤ t≤ t≤ ⟩
  (3 +ℕ B) +ℕ (3 +ℕ B)
  ≤ℕ⟨ NP.≤-reflexive (sym (two-mul-eq (3 +ℕ B))) ⟩
  2 *ℕ (3 +ℕ B)
  ≤ℕ∎

-- The embedding sends a successor to the previous value plus one.
--
-- 嵌入把后继送到前一值加一。
embed-suc : (n : ℕ) → embed (suc n) ≡ embed n + 1ℚ
embed-suc n = begin
  embed (suc n)
    ≡⟨ embed-+-hom 1 n ⟩
    embed 1 + embed n
    ≡⟨ cong (_+ embed n) embed1≡1 ⟩
    1ℚ + embed n
    ≡⟨ +-comm 1ℚ (embed n) ⟩
    embed n + 1ℚ
    ∎

-- A front coefficient is bounded by the geometric constant.
--
-- 前段系数被几何常数界住。
coef-front≤ : (B : ℕ) (1≤B : 1 ≤ℕ B) (t : ℕ) → t ≤ℕ 3 +ℕ B
  → embed (cosIdx t *ℕ B ^ℕ cosIdx t) * invProd (cosIdx t)
    ≤ embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B
coef-front≤ B 1≤B t t≤ =
  begin≤ embed (cosIdx t *ℕ B ^ℕ cosIdx t) * invProd (cosIdx t)
    ≤⟨ *-mono-≤-nonNeg (0≤embed (cosIdx t *ℕ B ^ℕ cosIdx t))
         (≤-trans
           (embed-mono-≤ (NP.*-mono-≤ (cosIdx≤ t B t≤)
             (pow-mono-nat B 1≤B (cosIdx t) (2 *ℕ (3 +ℕ B))
               (cosIdx≤ t B t≤))))
           (≤-reflexive (embed-*-hom (2 *ℕ (3 +ℕ B))
             (B ^ℕ (2 *ℕ (3 +ℕ B))))))
         (invProd-nonNeg (cosIdx t)) (invProd≤1 (cosIdx t)) ⟩
    (embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B) * 1ℚ
    ≈⟨ *-identityʳ (embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B) ⟩
    embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B
  ≤∎

-- Every front term is bounded by the geometric constant times the gap.
--
-- 每个前段项被几何常数乘间距界住。
cosDiaFront-term : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
  (B : ℕ) (1≤B : 1 ≤ℕ B) (r≤B : r ≤ embed B) (t : ℕ) → t ≤ℕ 3 +ℕ B
  → ∣ cosAbs r t - cosAbs q t ∣
    ≤ embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B * (r - q)
cosDiaFront-term q r 0≤q q≤r B 1≤B r≤B t t≤ =
  begin≤ ∣ cosAbs r t - cosAbs q t ∣
    ≤⟨ cosAbs-diff-gap q r 0≤q q≤r B 1≤B r≤B t ⟩
    (embed (cosIdx t *ℕ B ^ℕ cosIdx t) * (r - q)) * invProd (cosIdx t)
    ≈⟨ gap-term-comm (embed (cosIdx t *ℕ B ^ℕ cosIdx t)) (r - q) t ⟩
    (embed (cosIdx t *ℕ B ^ℕ cosIdx t) * invProd (cosIdx t)) * (r - q)
    ≤⟨ *-mono-≤-nonNeg
         (mul-nonNeg (0≤embed (cosIdx t *ℕ B ^ℕ cosIdx t))
           (invProd-nonNeg (cosIdx t)))
         (coef-front≤ B 1≤B t t≤)
         (sub-nonNeg q r q≤r) ≤-refl ⟩
    embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B * (r - q)
  ≤∎

-- A sum of terms bounded on its own range is bounded by the count times the
-- bound.
--
-- 逐项在本段内有界的和，被项数乘该界界住。
sumTo-bound : (f : ℕ → ℚ) (D : ℕ) (K : ℚ)
  → ((t : ℕ) → t ≤ℕ D → f t ≤ K) → sumTo f D ≤ embed (suc D) * K
sumTo-bound f zero K h =
  begin≤ f zero
    ≤⟨ h zero NP.≤-refl ⟩
    K
    ≈⟨ sym (*-identityˡ K) ⟩
    1ℚ * K
    ≈⟨ cong (λ z → z * K) (sym embed1≡1) ⟩
    embed 1 * K
  ≤∎
sumTo-bound f (suc D) K h =
  begin≤ sumTo f D + f (suc D)
    ≤⟨ +-mono-≤
         (sumTo-bound f D K (λ t t≤D → h t (NP.m≤n⇒m≤1+n t≤D)))
         (h (suc D) NP.≤-refl) ⟩
    embed (suc D) * K + K
    ≈⟨ cong (λ z → embed (suc D) * K + z) (sym (*-identityˡ K)) ⟩
    embed (suc D) * K + 1ℚ * K
    ≈⟨ sym (*-distribʳ-+ K (embed (suc D)) 1ℚ) ⟩
    (embed (suc D) + 1ℚ) * K
    ≈⟨ cong (λ z → z * K) (sym (embed-suc (suc D))) ⟩
    embed (suc (suc D)) * K
  ≤∎

-- The front segment of the middle gap is bounded independently of the
-- truncation.
--
-- 中段差的前段被一个与截断无关的界界住。
cosDiaFront : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
  (B : ℕ) (1≤B : 1 ≤ℕ B) (r≤B : r ≤ embed B) (D : ℕ) → D ≤ℕ 3 +ℕ B
  → sumTo (λ t → ∣ cosAbs r t - cosAbs q t ∣) D
    ≤ embed (4 +ℕ B) * (embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B * (r - q))
cosDiaFront q r 0≤q q≤r B 1≤B r≤B D D≤ =
  begin≤ sumTo (λ t → ∣ cosAbs r t - cosAbs q t ∣) D
    ≤⟨ sumTo-bound (λ t → ∣ cosAbs r t - cosAbs q t ∣) D
         (embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B * (r - q))
         (λ t t≤D → cosDiaFront-term q r 0≤q q≤r B 1≤B r≤B t
           (NP.≤-trans t≤D D≤)) ⟩
    embed (suc D) * (embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B * (r - q))
    ≤⟨ *-mono-≤-nonNeg (0≤embed (suc D)) (embed-mono-≤ (s≤s D≤))
         (mul-nonNeg (mul-nonNeg (0≤embed (2 *ℕ (3 +ℕ B)))
           (0≤cosGeo-const B)) (sub-nonNeg q r q≤r)) ≤-refl ⟩
    embed (4 +ℕ B) * (embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B * (r - q))
  ≤∎

------------------------------------------------------------------------
-- Middle bound assembly
--
-- 中段界的合并

-- The cosine gap tail from the successor of the wide bound is controlled by
-- the tail of the dyadic sum.
--
-- 宽界后继之上的余弦间距尾部被二进和尾部所控制。
cosDiaTailSuc : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
  (B : ℕ) (1≤B : 1 ≤ℕ B) (r≤B : r ≤ embed B) (d : ℕ)
  → sumFrom (λ t → ∣ cosAbs r t - cosAbs q t ∣) (suc (3 +ℕ B)) d
    ≤ 2ℚ * cosGeo-const B * sumTo (λ e → recipPow2 e) d
cosDiaTailSuc q r 0≤q q≤r B 1≤B r≤B zero =
  mul-nonNeg (ge0-two-cosGeo B) (0≤recipPow2 0)
cosDiaTailSuc q r 0≤q q≤r B 1≤B r≤B (suc e) =
  begin≤ sumFrom (λ t → ∣ cosAbs r t - cosAbs q t ∣) (suc (3 +ℕ B)) (suc e)
    ≈⟨ refl ⟩
    sumFrom (λ t → ∣ cosAbs r t - cosAbs q t ∣) (suc (3 +ℕ B)) e
      + ∣ cosAbs r (suc (3 +ℕ B) +ℕ e) - cosAbs q (suc (3 +ℕ B) +ℕ e) ∣
    ≤⟨ +-mono-≤ (cosDiaTailSuc q r 0≤q q≤r B 1≤B r≤B e)
         (≤-trans
           (≤-reflexive (cong (λ z → ∣ cosAbs r z - cosAbs q z ∣)
             (sym (cong (3 +ℕ_) (NP.+-suc B e)))))
           (cosAbs-tail-gap q r 0≤q q≤r B 1≤B r≤B (suc e))) ⟩
    2ℚ * cosGeo-const B * sumTo (λ e₁ → recipPow2 e₁) e
      + 2ℚ * cosGeo-const B * recipPow2 (suc e)
    ≈⟨ sym (*-distribˡ-+ (2ℚ * cosGeo-const B)
         (sumTo (λ e₁ → recipPow2 e₁) e) (recipPow2 (suc e))) ⟩
    2ℚ * cosGeo-const B
      * (sumTo (λ e₁ → recipPow2 e₁) e + recipPow2 (suc e))
  ≤∎

-- The cosine gap tail from the successor of the wide bound stays below the
-- doubled scale.
--
-- 宽界后继之上的余弦间距尾部保持在二倍量标之下。
cosDiaTailBound-suc : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
  (B : ℕ) (1≤B : 1 ≤ℕ B) (r≤B : r ≤ embed B) (d : ℕ)
  → sumFrom (λ t → ∣ cosAbs r t - cosAbs q t ∣) (suc (3 +ℕ B)) d
    ≤ 2ℚ * cosGeo-const B * (2ℚ * recipPow2 0)
cosDiaTailBound-suc q r 0≤q q≤r B 1≤B r≤B d =
  ≤-trans (cosDiaTailSuc q r 0≤q q≤r B 1≤B r≤B d)
    (*-mono-≤-nonNeg (ge0-two-cosGeo B) ≤-refl
      (sumTo-nonNeg (λ e → recipPow2 e) (λ e → 0≤recipPow2 e) d)
      (sumTo-recipPow2≤ d))

-- The cosine gap up to the wide bound plus any tail is bounded by the front
-- constant plus the doubled scale.
--
-- 宽界之内的余弦间距加上任意尾部，被前段常数与二倍量标之和界住。
cosDiaBound : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
  (B : ℕ) (1≤B : 1 ≤ℕ B) (r≤B : r ≤ embed B) (d : ℕ)
  → sumTo (λ t → ∣ cosAbs r t - cosAbs q t ∣) ((3 +ℕ B) +ℕ d)
    ≤ embed (4 +ℕ B) * (embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B * (r - q))
      + 2ℚ * cosGeo-const B * (2ℚ * recipPow2 0)
cosDiaBound q r 0≤q q≤r B 1≤B r≤B d =
  begin≤ sumTo (λ t → ∣ cosAbs r t - cosAbs q t ∣) ((3 +ℕ B) +ℕ d)
    ≈⟨ sym (sumFrom-suc-sumTo (λ t → ∣ cosAbs r t - cosAbs q t ∣) 0
         ((3 +ℕ B) +ℕ d)) ⟩
    sumFrom (λ t → ∣ cosAbs r t - cosAbs q t ∣) 0 (suc ((3 +ℕ B) +ℕ d))
    ≈⟨ sumFrom-split (λ t → ∣ cosAbs r t - cosAbs q t ∣) 0
         (suc (3 +ℕ B)) d ⟩
    sumFrom (λ t → ∣ cosAbs r t - cosAbs q t ∣) 0 (suc (3 +ℕ B))
      + sumFrom (λ t → ∣ cosAbs r t - cosAbs q t ∣) (0 +ℕ suc (3 +ℕ B)) d
    ≈⟨ cong (λ z → z + sumFrom (λ t → ∣ cosAbs r t - cosAbs q t ∣)
         (0 +ℕ suc (3 +ℕ B)) d)
         (sumFrom-suc-sumTo (λ t → ∣ cosAbs r t - cosAbs q t ∣) 0 (3 +ℕ B)) ⟩
    sumTo (λ i → ∣ cosAbs r (0 +ℕ i) - cosAbs q (0 +ℕ i) ∣) (3 +ℕ B)
      + sumFrom (λ t → ∣ cosAbs r t - cosAbs q t ∣) (0 +ℕ suc (3 +ℕ B)) d
    ≤⟨ +-mono-≤ (cosDiaFront q r 0≤q q≤r B 1≤B r≤B (3 +ℕ B) NP.≤-refl)
         (cosDiaTailBound-suc q r 0≤q q≤r B 1≤B r≤B d) ⟩
    embed (4 +ℕ B) * (embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B * (r - q))
      + 2ℚ * cosGeo-const B * (2ℚ * recipPow2 0)
  ≤∎
------------------------------------------------------------------------
-- Coefficient sum bound
--
-- 系数和的界

-- The coefficient of a middle-gap term at a fixed base.
--
-- 固定底数下中段差项的系数。
coefD : (B : ℕ) → ℕ → ℚ
coefD B t = embed (cosIdx t *ℕ B ^ℕ cosIdx t) * invProd (cosIdx t)

-- The coefficient is the cosine term scaled by its cosine index.
--
-- 系数是余弦项按余弦下标缩放的结果。
coefD-eq : (B : ℕ) (t : ℕ) → coefD B t ≡ embed (cosIdx t) * cosAbs (embed B) t
coefD-eq B t = begin
  embed (cosIdx t *ℕ B ^ℕ cosIdx t) * invProd (cosIdx t)
    ≡⟨ cong (λ z → z * invProd (cosIdx t))
         (embed-*-hom (cosIdx t) (B ^ℕ cosIdx t)) ⟩
  (embed (cosIdx t) * embed (B ^ℕ cosIdx t)) * invProd (cosIdx t)
    ≡⟨ cong (λ z → (embed (cosIdx t) * z) * invProd (cosIdx t))
         (sym (trans (powQ-qpow (embed B) (cosIdx t))
           (qpow-embed B (cosIdx t)))) ⟩
  (embed (cosIdx t) * powQ (embed B) (cosIdx t)) * invProd (cosIdx t)
    ≡⟨ *-assoc (embed (cosIdx t)) (powQ (embed B) (cosIdx t))
         (invProd (cosIdx t)) ⟩
  embed (cosIdx t) * (powQ (embed B) (cosIdx t) * invProd (cosIdx t))
    ≡⟨ cong (embed (cosIdx t) *_)
         (sym (term-factorial (embed B) (cosIdx t))) ⟩
  embed (cosIdx t) * term (embed B) (cosIdx t)
  ≡⟨⟩
  embed (cosIdx t) * cosAbs (embed B) t
  ∎

-- The coefficient is non-negative.
--
-- 系数非负。
0≤coefD : (B : ℕ) (t : ℕ) → 0ℚ ≤ coefD B t
0≤coefD B t =
  mul-nonNeg (0≤embed (cosIdx t *ℕ B ^ℕ cosIdx t)) (invProd-nonNeg (cosIdx t))

-- A natural number stays below itself times a bound of at least one.
--
-- 自然数不超过自身乘上一个不小于一的因子。
d≤dA : (A d : ℕ) → 1 ≤ℕ A → d ≤ℕ d *ℕ A
d≤dA A d 1≤A =
  NP.≤-trans (NP.≤-reflexive (sym (NP.*-identityʳ d))) (NP.*-monoʳ-≤ d 1≤A)

-- The wide index plus a level stays below the wide index times the
-- successor level.
--
-- 宽下标加上层数不超过宽下标乘层数加一。
widen-idx : (A d : ℕ) → 1 ≤ℕ A → A +ℕ d ≤ℕ A *ℕ suc d
widen-idx A d 1≤A =
  NP.≤-trans (NP.+-monoʳ-≤ A (d≤dA A d 1≤A))
    (NP.≤-reflexive (NP.*-comm (suc d) A))

-- Twice the tail index stays below the wide index times the successor
-- level.
--
-- 尾部下标的两倍不超过宽下标乘层数加一。
coefD-idx-nat : (B d : ℕ)
  → 2 *ℕ (3 +ℕ (B +ℕ d)) ≤ℕ (2 *ℕ (3 +ℕ B)) *ℕ suc d
coefD-idx-nat B d = beginℕ≤ 2 *ℕ (3 +ℕ (B +ℕ d))
  ≤ℕ⟨ NP.≤-reflexive (cong (2 *ℕ_) (sym (NP.+-assoc 3 B d))) ⟩
  2 *ℕ ((3 +ℕ B) +ℕ d)
  ≤ℕ⟨ NP.*-monoʳ-≤ 2 (widen-idx (3 +ℕ B) d (s≤s z≤n)) ⟩
  2 *ℕ ((3 +ℕ B) *ℕ suc d)
  ≤ℕ⟨ NP.≤-reflexive (sym (NP.*-assoc 2 (3 +ℕ B) (suc d))) ⟩
  (2 *ℕ (3 +ℕ B)) *ℕ suc d
  ≤ℕ∎

-- The cosine index of a tail coefficient stays below the wide coefficient
-- index.
--
-- 尾部系数的余弦下标不超过宽系数下标。
coefD-idx : (B d : ℕ)
  → embed (cosIdx (3 +ℕ (B +ℕ d)))
    ≤ embed (2 *ℕ (3 +ℕ B)) * embed (suc d)
coefD-idx B d = begin≤ embed (cosIdx (3 +ℕ (B +ℕ d)))
    ≈⟨ cong embed (cosIdx-eq (3 +ℕ (B +ℕ d))) ⟩
    embed ((3 +ℕ (B +ℕ d)) +ℕ (3 +ℕ (B +ℕ d)))
    ≈⟨ cong embed (sym (two-mul-eq (3 +ℕ (B +ℕ d)))) ⟩
    embed (2 *ℕ (3 +ℕ (B +ℕ d)))
    ≤⟨ embed-mono-≤ (coefD-idx-nat B d) ⟩
    embed ((2 *ℕ (3 +ℕ B)) *ℕ suc d)
    ≈⟨ embed-*-hom (2 *ℕ (3 +ℕ B)) (suc d) ⟩
    embed (2 *ℕ (3 +ℕ B)) * embed (suc d)
  ≤∎

-- The wide coefficient of a bound.
--
-- 一个界的宽系数。
coefK : (B : ℕ) → ℚ
coefK B = embed (2 *ℕ (3 +ℕ B)) * cosGeo-const B

-- The wide coefficient is non-negative.
--
-- 宽系数非负。
0≤coefK : (B : ℕ) → 0ℚ ≤ coefK B
0≤coefK B = mul-nonNeg (0≤embed (2 *ℕ (3 +ℕ B))) (0≤cosGeo-const B)

-- The telescoped weighted constant is non-negative.
--
-- 望远镜化后的加权常数非负。
0≤diaW-const : 0ℚ ≤ diaW-const
0≤diaW-const = mul-nonNeg (mul-nonNeg (0≤embed 2) (0≤embed 2)) (0≤recipPow2 0)

-- The weighted partial sum stays under the telescoped constant.
--
-- 加权部分和不超过望远镜常数。
sumTo-weight≤ : (j : ℕ)
  → sumTo (λ i → embed (suc i) * recipPow2 i) j ≤ diaW-const
sumTo-weight≤ j =
  begin≤ sumTo (λ i → embed (suc i) * recipPow2 i) j
    ≈⟨ sumTo-suc-totSum (λ i → embed (suc i) * recipPow2 i) j ⟩
    totSum (λ i → embed (suc i) * recipPow2 i) (suc j)
    ≤⟨ diaWeight≤ (suc j) ⟩
    diaW-const
  ≤∎

-- A tail coefficient decays with the level against the weighted dyadic
-- scale.
--
-- 尾部系数随层数对着加权二进量标衰减。
coefD-tail≤ : (B : ℕ) (1≤B : 1 ≤ℕ B) (d : ℕ)
  → coefD B (3 +ℕ (B +ℕ d)) ≤ coefK B * (embed (suc d) * recipPow2 d)
coefD-tail≤ B 1≤B d = begin≤ coefD B (3 +ℕ (B +ℕ d))
    ≈⟨ coefD-eq B (3 +ℕ (B +ℕ d)) ⟩
    embed (cosIdx (3 +ℕ (B +ℕ d))) * cosAbs (embed B) (3 +ℕ (B +ℕ d))
    ≤⟨ *-mono-≤-nonNeg
         (0≤embed (cosIdx (3 +ℕ (B +ℕ d))))
         (coefD-idx B d)
         (cosAbs-nonNeg (embed B) (0≤embed B) (3 +ℕ (B +ℕ d)))
         (cosTerm-geo (embed B) (0≤embed B) B ≤-refl d) ⟩
    (embed (2 *ℕ (3 +ℕ B)) * embed (suc d))
      * (cosGeo-const B * recipPow2 d)
    ≈⟨ *-assoc (embed (2 *ℕ (3 +ℕ B))) (embed (suc d))
         (cosGeo-const B * recipPow2 d) ⟩
    embed (2 *ℕ (3 +ℕ B))
      * (embed (suc d) * (cosGeo-const B * recipPow2 d))
    ≈⟨ cong (embed (2 *ℕ (3 +ℕ B)) *_)
         (sym (*-assoc (embed (suc d)) (cosGeo-const B) (recipPow2 d))) ⟩
    embed (2 *ℕ (3 +ℕ B))
      * ((embed (suc d) * cosGeo-const B) * recipPow2 d)
    ≈⟨ cong (embed (2 *ℕ (3 +ℕ B)) *_)
         (cong (_* recipPow2 d) (*-comm (embed (suc d)) (cosGeo-const B))) ⟩
    embed (2 *ℕ (3 +ℕ B))
      * ((cosGeo-const B * embed (suc d)) * recipPow2 d)
    ≈⟨ cong (embed (2 *ℕ (3 +ℕ B)) *_)
         (*-assoc (cosGeo-const B) (embed (suc d)) (recipPow2 d)) ⟩
    embed (2 *ℕ (3 +ℕ B))
      * (cosGeo-const B * (embed (suc d) * recipPow2 d))
    ≈⟨ sym (*-assoc (embed (2 *ℕ (3 +ℕ B))) (cosGeo-const B)
         (embed (suc d) * recipPow2 d)) ⟩
    coefK B * (embed (suc d) * recipPow2 d)
  ≤∎

-- A tail term at a shifted index is bounded by the weighted scale.
--
-- 平移下标处的尾部项被加权量标界住。
coefD-tail-term : (B : ℕ) (1≤B : 1 ≤ℕ B) (i : ℕ)
  → coefD B ((3 +ℕ B) +ℕ i) ≤ (embed (suc i) * recipPow2 i) * coefK B
coefD-tail-term B 1≤B i =
  begin≤ coefD B ((3 +ℕ B) +ℕ i)
    ≈⟨ cong (coefD B) (sym (NP.+-assoc 3 B i)) ⟩
    coefD B (3 +ℕ (B +ℕ i))
    ≤⟨ coefD-tail≤ B 1≤B i ⟩
    coefK B * (embed (suc i) * recipPow2 i)
    ≈⟨ *-comm (coefK B) (embed (suc i) * recipPow2 i) ⟩
    (embed (suc i) * recipPow2 i) * coefK B
  ≤∎

-- A partial sum of non-negative terms is monotone in its length.
--
-- 非负项的部分和对长度单调。
sumTo-widen : (f : ℕ → ℚ) (0≤f : (i : ℕ) → 0ℚ ≤ f i) (N o : ℕ)
  → sumTo f N ≤ sumTo f (N +ℕ o)
sumTo-widen f 0≤f N zero =
  ≤-reflexive (cong (sumTo f) (sym (NP.+-identityʳ N)))
sumTo-widen f 0≤f N (suc o) =
  begin≤ sumTo f N
    ≤⟨ sumTo-widen f 0≤f N o ⟩
    sumTo f (N +ℕ o)
    ≤⟨ m≤m+nℚ (sumTo f (N +ℕ o)) (f (suc (N +ℕ o)))
         (0≤f (suc (N +ℕ o))) ⟩
    sumTo f (suc (N +ℕ o))
    ≈⟨ sym (cong (sumTo f) (NP.+-suc N o)) ⟩
    sumTo f (N +ℕ suc o)
  ≤∎

-- The front segment of the coefficient sum is bounded by the wide
-- coefficient times its count.
--
-- 系数和的前段被宽系数乘项数界住。
coefD-front : (B : ℕ) (1≤B : 1 ≤ℕ B) (D : ℕ) → D ≤ℕ 3 +ℕ B
  → sumTo (coefD B) D ≤ embed (suc D) * coefK B
coefD-front B 1≤B D D≤ =
  sumTo-bound (coefD B) D (coefK B)
    (λ t t≤ → coef-front≤ B 1≤B t (NP.≤-trans t≤ D≤))

-- The coefficient tail stays below the wide coefficient times the
-- telescoped constant at any length.
--
-- 系数尾部在任意长度下都不超过宽系数乘望远镜常数。
coefD-tailBound : (B : ℕ) (1≤B : 1 ≤ℕ B) (d : ℕ)
  → sumFrom (coefD B) (3 +ℕ B) d ≤ coefK B * diaW-const
coefD-tailBound B 1≤B zero = mul-nonNeg (0≤coefK B) 0≤diaW-const
coefD-tailBound B 1≤B (suc j) =
  begin≤ sumFrom (coefD B) (3 +ℕ B) (suc j)
    ≈⟨ sumFrom-suc-sumTo (coefD B) (3 +ℕ B) j ⟩
    sumTo (λ i → coefD B ((3 +ℕ B) +ℕ i)) j
    ≤⟨ sumTo-mono (λ i → coefD B ((3 +ℕ B) +ℕ i))
         (λ i → (embed (suc i) * recipPow2 i) * coefK B)
         (λ i → coefD-tail-term B 1≤B i) j ⟩
    sumTo (λ i → (embed (suc i) * recipPow2 i) * coefK B) j
    ≈⟨ sumTo-scale (λ i → embed (suc i) * recipPow2 i) (coefK B) j ⟩
    sumTo (λ i → embed (suc i) * recipPow2 i) j * coefK B
    ≈⟨ *-comm (sumTo (λ i → embed (suc i) * recipPow2 i) j) (coefK B) ⟩
    coefK B * sumTo (λ i → embed (suc i) * recipPow2 i) j
    ≤⟨ *-mono-≤-nonNeg (0≤coefK B) ≤-refl
         (sumTo-nonNeg (λ i → embed (suc i) * recipPow2 i)
           (λ i → mul-nonNeg (0≤embed (suc i)) (0≤recipPow2 i)) j)
         (sumTo-weight≤ j) ⟩
    coefK B * diaW-const
  ≤∎

-- The constant of the coefficient sum at a bound.
--
-- 一个界下系数和的常数。
cosDiaCoefConst : (B : ℕ) → ℚ
cosDiaCoefConst B = embed (3 +ℕ B) * coefK B + coefK B * diaW-const

-- The coefficient sum of a middle gap is bounded independently of its
-- truncation.
--
-- 中段差的系数和与截断无关地被常数界住。
cosDiaCoefBound : (B : ℕ) (1≤B : 1 ≤ℕ B) (D : ℕ)
  → sumTo (coefD B) D ≤ cosDiaCoefConst B
cosDiaCoefBound B 1≤B D =
  begin≤ sumTo (coefD B) D
    ≤⟨ sumTo-widen (coefD B) (0≤coefD B) D (3 +ℕ B) ⟩
    sumTo (coefD B) (D +ℕ (3 +ℕ B))
    ≈⟨ cong (sumTo (coefD B)) (NP.+-comm D (3 +ℕ B)) ⟩
    sumTo (coefD B) ((3 +ℕ B) +ℕ D)
    ≈⟨ sym (sumFrom-suc-sumTo (coefD B) 0 ((3 +ℕ B) +ℕ D)) ⟩
    sumFrom (coefD B) 0 (suc ((3 +ℕ B) +ℕ D))
    ≈⟨ cong (sumFrom (coefD B) 0) (sym (NP.+-suc (3 +ℕ B) D)) ⟩
    sumFrom (coefD B) 0 ((3 +ℕ B) +ℕ suc D)
    ≈⟨ sumFrom-split (coefD B) 0 (3 +ℕ B) (suc D) ⟩
    sumFrom (coefD B) 0 (3 +ℕ B)
      + sumFrom (coefD B) (0 +ℕ 3 +ℕ B) (suc D)
    ≈⟨ cong (λ z → z + sumFrom (coefD B) (0 +ℕ 3 +ℕ B) (suc D))
         (sumFrom-suc-sumTo (coefD B) 0 (2 +ℕ B)) ⟩
    sumTo (λ i → coefD B (0 +ℕ i)) (2 +ℕ B)
      + sumFrom (coefD B) (0 +ℕ 3 +ℕ B) (suc D)
    ≤⟨ +-mono-≤
         (coefD-front B 1≤B (2 +ℕ B) (NP.m≤n⇒m≤1+n (NP.≤-refl {2 +ℕ B})))
         (coefD-tailBound B 1≤B (suc D)) ⟩
    embed (suc (2 +ℕ B)) * coefK B + coefK B * diaW-const
  ≤∎

-- The middle segment of two truncations is bounded by the gap times the
-- coefficient constant.
--
-- 两截断的中段由间距乘系数常数界住。
cosDiaMidBound : (q r : ℚ) (0≤q : 0ℚ ≤ q) (q≤r : q ≤ r)
  (B : ℕ) (1≤B : 1 ≤ℕ B) (r≤B : r ≤ embed B)
  (T : ℕ) (1≤T : 1 ≤ℕ T)
  → ∣ altSum (cosAbs r) T - altSum (cosAbs q) T ∣
    ≤ (r - q) * cosDiaCoefConst B
cosDiaMidBound q r 0≤q q≤r B 1≤B r≤B T 1≤T =
  ≤-trans (cosDiaMid q r 0≤q q≤r B 1≤B r≤B T 1≤T)
    (*-mono-≤-nonNeg (sub-nonNeg q r q≤r) ≤-refl
      (sumTo-nonNeg (coefD B) (0≤coefD B) (T ∸ 1))
      (cosDiaCoefBound B 1≤B (T ∸ 1)))

------------------------------------------------------------------------
-- Power gaps with a two-sided gap
--
-- 双向间距的幂差

-- The gap factor is non-negative once the bound is.
--
-- 界非负时放大后的界加二亦非负。
0≤B+2 : (B : ℚ) → 0ℚ ≤ B → 0ℚ ≤ B + 2ℚ
0≤B+2 B 0≤B = ≤-trans 0≤B (m≤m+nℚ B 2ℚ (0≤embed 2))

-- At level zero the two powers coincide, so their gap vanishes.
--
-- 零层两幂相同，故其差为零。
gap-zero : (q r : ℚ) → ∣ powQ q 0 - powQ r 0 ∣ ≡ 0ℚ
gap-zero q r =
  trans (0≤p⇒∣p∣≡p {1ℚ - 1ℚ} (0≤diff (≤-refl {1ℚ})))
        (+-inverseʳ 1ℚ)

-- An absolute product splits when the first factor is non-negative.
--
-- 首因子非负时，乘积的绝对值可拆开。
abs-gap-left : (p g : ℚ) (0≤p : 0ℚ ≤ p) → ∣ p * g ∣ ≡ p * ∣ g ∣
abs-gap-left p g 0≤p =
  trans (∣p*q∣≡∣p∣*∣q∣ p g) (cong₂ _*_ (0≤p⇒∣p∣≡p 0≤p) refl)

-- The bound factor keeps the first factor of the product below the
-- widened power.
--
-- 界因子把乘积的首因子压在放大幂下。
gap-left≤ : (q : ℚ) (0≤q : 0ℚ ≤ q) (B : ℚ) (0≤B : 0ℚ ≤ B)
            (q≤B : q ≤ B) (g : ℚ) (0≤g : 0ℚ ≤ g) (k : ℕ)
          → powQ q k * g ≤ powQ (B + 2ℚ) k * g
gap-left≤ q 0≤q B 0≤B q≤B g 0≤g k =
  *-mono-≤-nonNeg {a = powQ q k} {a' = powQ (B + 2ℚ) k}
    {b = g} {b' = g}
    (powQ-nonNeg q 0≤q k)
    (≤-trans (powQ-mono q B 0≤q q≤B k)
      (powQ-mono B (B + 2ℚ) 0≤B (m≤m+nℚ B 2ℚ (0≤embed 2)) k))
    0≤g ≤-refl

-- The second factor keeps the product below the bound times the widened
-- power.
--
-- 次因子把乘积压在界乘放大幂之下。
gap-right≤ : (r : ℚ) (0≤r : 0ℚ ≤ r) (B : ℚ) (r≤B : r ≤ B)
             (x y : ℚ) (0≤x : 0ℚ ≤ x) (x≤y : x ≤ y)
           → r * x ≤ B * y
gap-right≤ r 0≤r B r≤B x y 0≤x x≤y =
  *-mono-≤-nonNeg {a = r} {a' = B} {b = x} {b' = y} 0≤r r≤B 0≤x x≤y

-- Pulling the bound factor out of the inner product.
--
-- 把界因子从内层乘积中提出。
gap-shuffle-tail : (B g E : ℚ) → B * (g * E) ≡ g * (B * E)
gap-shuffle-tail B g E = begin
  B * (g * E)
    ≡⟨ sym (*-assoc B g E) ⟩
  (B * g) * E
    ≡⟨ cong (λ z → z * E) (*-comm B g) ⟩
  (g * B) * E
    ≡⟨ *-assoc g B E ⟩
  g * (B * E)
  ∎

-- The two terms reorder into the gap times the sum of coefficients.
--
-- 两项重排为间距乘以系数之和。
gap-shuffle : (g E B : ℚ) → E * g + B * (g * E) ≡ g * (E + B * E)
gap-shuffle g E B = begin
  E * g + B * (g * E)
    ≡⟨ cong (λ z → E * g + z) (gap-shuffle-tail B g E) ⟩
  E * g + g * (B * E)
    ≡⟨ cong₂ _+_ (*-comm E g) refl ⟩
  g * E + g * (B * E)
    ≡⟨ sym (*-distribˡ-+ g E (B * E)) ⟩
  g * (E + B * E)
  ∎

-- The coefficient sum is dominated by the next widened power.
--
-- 系数之和被放大幂的下一层支配。
gap-sum≤ : (B : ℚ) (0≤B : 0ℚ ≤ B) (k : ℕ)
         → powQ (B + 2ℚ) k + B * powQ (B + 2ℚ) k
           ≤ powQ (B + 2ℚ) (suc k)
gap-sum≤ B 0≤B k =
  begin≤ powQ (B + 2ℚ) k + B * powQ (B + 2ℚ) k
    ≤⟨ +-mono-≤ {powQ (B + 2ℚ) k} {2ℚ * powQ (B + 2ℚ) k}
         {B * powQ (B + 2ℚ) k} {B * powQ (B + 2ℚ) k}
         (one≤two-mul (powQ (B + 2ℚ) k)
           (powQ-nonNeg (B + 2ℚ) (0≤B+2 B 0≤B) k))
         ≤-refl ⟩
    2ℚ * powQ (B + 2ℚ) k + B * powQ (B + 2ℚ) k
    ≈⟨ +-comm (2ℚ * powQ (B + 2ℚ) k) (B * powQ (B + 2ℚ) k) ⟩
    B * powQ (B + 2ℚ) k + 2ℚ * powQ (B + 2ℚ) k
    ≈⟨ sym (*-distribʳ-+ (powQ (B + 2ℚ) k) B 2ℚ) ⟩
    (B + 2ℚ) * powQ (B + 2ℚ) k
    ≈⟨ sym (powQ-suc (B + 2ℚ) k) ⟩
    powQ (B + 2ℚ) (suc k)
  ≤∎

-- Powers of two bounded bases differ at most by the gap times a widened
-- power.
--
-- 两个有界底数的幂之差不超过间距乘以放大后的幂。
powQ-gap-abs : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r)
               (B : ℚ) (0≤B : 0ℚ ≤ B) (q≤B : q ≤ B) (r≤B : r ≤ B) (k : ℕ)
             → ∣ powQ q k - powQ r k ∣ ≤ ∣ q - r ∣ * powQ (B + 2ℚ) k
powQ-gap-abs q r 0≤q 0≤r B 0≤B q≤B r≤B zero =
  ≤-trans (≤-reflexive (gap-zero q r))
    (mul-nonNeg (0≤∣p∣ (q - r))
      (powQ-nonNeg (B + 2ℚ) (0≤B+2 B 0≤B) 0))
powQ-gap-abs q r 0≤q 0≤r B 0≤B q≤B r≤B (suc k) =
  begin≤ ∣ powQ q (suc k) - powQ r (suc k) ∣
    ≈⟨ cong ∣_∣ (sym (pow-diff-split q r k)) ⟩
    ∣ powQ q k * (q - r) + r * (powQ q k - powQ r k) ∣
    ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (powQ q k * (q - r))
         (r * (powQ q k - powQ r k)) ⟩
    ∣ powQ q k * (q - r) ∣ + ∣ r * (powQ q k - powQ r k) ∣
    ≈⟨ cong₂ _+_ (abs-gap-left (powQ q k) (q - r) (powQ-nonNeg q 0≤q k))
         (abs-gap-left r (powQ q k - powQ r k) 0≤r) ⟩
    powQ q k * ∣ q - r ∣ + r * ∣ powQ q k - powQ r k ∣
    ≤⟨ +-mono-≤ {powQ q k * ∣ q - r ∣} {powQ (B + 2ℚ) k * ∣ q - r ∣}
         {r * ∣ powQ q k - powQ r k ∣}
         {B * (∣ q - r ∣ * powQ (B + 2ℚ) k)}
         (gap-left≤ q 0≤q B 0≤B q≤B ∣ q - r ∣ (0≤∣p∣ (q - r)) k)
         (gap-right≤ r 0≤r B r≤B (∣ powQ q k - powQ r k ∣)
           (∣ q - r ∣ * powQ (B + 2ℚ) k) (0≤∣p∣ (powQ q k - powQ r k))
           (powQ-gap-abs q r 0≤q 0≤r B 0≤B q≤B r≤B k)) ⟩
    powQ (B + 2ℚ) k * ∣ q - r ∣ + B * (∣ q - r ∣ * powQ (B + 2ℚ) k)
    ≈⟨ gap-shuffle ∣ q - r ∣ (powQ (B + 2ℚ) k) B ⟩
    ∣ q - r ∣ * (powQ (B + 2ℚ) k + B * powQ (B + 2ℚ) k)
    ≤⟨ *-mono-≤-nonNeg
         {a = ∣ q - r ∣} {a' = ∣ q - r ∣}
         {b = powQ (B + 2ℚ) k + B * powQ (B + 2ℚ) k}
         {b' = powQ (B + 2ℚ) (suc k)}
         (0≤∣p∣ (q - r)) ≤-refl
         (0≤sum (powQ (B + 2ℚ) k) (B * powQ (B + 2ℚ) k)
           (powQ-nonNeg (B + 2ℚ) (0≤B+2 B 0≤B) k)
           (mul-nonNeg 0≤B (powQ-nonNeg (B + 2ℚ) (0≤B+2 B 0≤B) k)))
         (gap-sum≤ B 0≤B k) ⟩
    ∣ q - r ∣ * powQ (B + 2ℚ) (suc k)
  ≤∎

-- The cosine term difference factors out the factorial inverse.
--
-- 余弦项之差析出阶乘倒数因子。
cos-diff-factor : (q r : ℚ) (t : ℕ)
  → cosAbs q t - cosAbs r t
    ≡ invProd (cosIdx t) * (powQ q (cosIdx t) - powQ r (cosIdx t))
cos-diff-factor q r t = begin
  cosAbs q t - cosAbs r t
    ≡⟨ cong₂ _-_ (term-factorial q (cosIdx t))
         (term-factorial r (cosIdx t)) ⟩
  termClosed q (cosIdx t) - termClosed r (cosIdx t)
    ≡⟨ sym (*ʳ-sub (powQ q (cosIdx t)) (powQ r (cosIdx t))
           (invProd (cosIdx t))) ⟩
  (powQ q (cosIdx t) - powQ r (cosIdx t)) * invProd (cosIdx t)
    ≡⟨ *-comm (powQ q (cosIdx t) - powQ r (cosIdx t))
         (invProd (cosIdx t)) ⟩
  invProd (cosIdx t) * (powQ q (cosIdx t) - powQ r (cosIdx t))
  ∎

-- Cosine terms at two bounded bases differ by the base gap times a
-- widened cosine term.
--
-- 两个有界底数处的余弦项之差不超过底数间距乘以放大后的余弦项。
cosAbs-gap-abs : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r)
                 (B : ℚ) (0≤B : 0ℚ ≤ B) (q≤B : q ≤ B) (r≤B : r ≤ B)
                 (t : ℕ)
               → ∣ cosAbs q t - cosAbs r t ∣
                 ≤ ∣ q - r ∣ * cosAbs (B + 2ℚ) t
cosAbs-gap-abs q r 0≤q 0≤r B 0≤B q≤B r≤B t =
  begin≤ ∣ cosAbs q t - cosAbs r t ∣
    ≈⟨ cong ∣_∣ (cos-diff-factor q r t) ⟩
    ∣ invProd (cosIdx t) * (powQ q (cosIdx t) - powQ r (cosIdx t)) ∣
    ≈⟨ abs-gap-left (invProd (cosIdx t))
         (powQ q (cosIdx t) - powQ r (cosIdx t))
         (invProd-nonNeg (cosIdx t)) ⟩
    invProd (cosIdx t) * ∣ powQ q (cosIdx t) - powQ r (cosIdx t) ∣
    ≤⟨ *-mono-≤-nonNeg {a = invProd (cosIdx t)} {a' = invProd (cosIdx t)}
         {b = ∣ powQ q (cosIdx t) - powQ r (cosIdx t) ∣}
         {b' = ∣ q - r ∣ * powQ (B + 2ℚ) (cosIdx t)}
         (invProd-nonNeg (cosIdx t)) ≤-refl
         (0≤∣p∣ (powQ q (cosIdx t) - powQ r (cosIdx t)))
         (powQ-gap-abs q r 0≤q 0≤r B 0≤B q≤B r≤B (cosIdx t)) ⟩
    invProd (cosIdx t) * (∣ q - r ∣ * powQ (B + 2ℚ) (cosIdx t))
    ≈⟨ gap-shuffle-tail (invProd (cosIdx t)) ∣ q - r ∣
         (powQ (B + 2ℚ) (cosIdx t)) ⟩
    ∣ q - r ∣ * (invProd (cosIdx t) * powQ (B + 2ℚ) (cosIdx t))
    ≈⟨ cong (λ z → ∣ q - r ∣ * z)
         (*-comm (invProd (cosIdx t)) (powQ (B + 2ℚ) (cosIdx t))) ⟩
    ∣ q - r ∣ * (powQ (B + 2ℚ) (cosIdx t) * invProd (cosIdx t))
    ≈⟨ cong (λ z → ∣ q - r ∣ * z)
         (sym (term-factorial (B + 2ℚ) (cosIdx t))) ⟩
    ∣ q - r ∣ * cosAbs (B + 2ℚ) t
  ≤∎

------------------------------------------------------------------------
-- Bounding the cosine sum by a truncation-free constant
--
-- 余弦和与截断无关的常数界

-- The cosine coefficient of an embedded base is the power over the
-- reciprocal factorial.
--
-- 嵌入底数的余弦系数是幂除以阶乘倒数。
cosAbs-embed-eq : (N t : ℕ)
  → cosAbs (embed N) t ≡ embed (N ^ℕ cosIdx t) * invProd (cosIdx t)
cosAbs-embed-eq N t = begin
  cosAbs (embed N) t
    ≡⟨ term-factorial (embed N) (cosIdx t) ⟩
  powQ (embed N) (cosIdx t) * invProd (cosIdx t)
    ≡⟨ cong (λ z → z * invProd (cosIdx t))
         (trans (powQ-qpow (embed N) (cosIdx t)) (qpow-embed N (cosIdx t))) ⟩
  embed (N ^ℕ cosIdx t) * invProd (cosIdx t)
  ∎

-- From the second term on, the cosine coefficient sits below the
-- coefficient used for the power gap.
--
-- 从第二项起，余弦系数落在幂差所用的系数之下。
cosAbs-suc-le-coefD : (N t : ℕ)
  → cosAbs (embed N) (suc t) ≤ coefD N (suc t)
cosAbs-suc-le-coefD N t =
  begin≤ cosAbs (embed N) (suc t)
    ≈⟨ cosAbs-embed-eq N (suc t) ⟩
    embed (N ^ℕ cosIdx (suc t)) * invProd (cosIdx (suc t))
    ≈⟨ sym (*-identityˡ (embed (N ^ℕ cosIdx (suc t))
         * invProd (cosIdx (suc t)))) ⟩
    1ℚ * (embed (N ^ℕ cosIdx (suc t)) * invProd (cosIdx (suc t)))
    ≤⟨ *-mono-≤-nonNeg
         {a = 1ℚ} {a' = embed (cosIdx (suc t))}
         {b = embed (N ^ℕ cosIdx (suc t)) * invProd (cosIdx (suc t))}
         {b' = embed (N ^ℕ cosIdx (suc t)) * invProd (cosIdx (suc t))}
         (≤-trans (0≤embed 1) (≤-reflexive embed1≡1))
         (1≤embed-suc (suc (cosIdx t)))
         (mul-nonNeg (0≤embed (N ^ℕ cosIdx (suc t)))
           (invProd-nonNeg (cosIdx (suc t)))) ≤-refl ⟩
    embed (cosIdx (suc t))
      * (embed (N ^ℕ cosIdx (suc t)) * invProd (cosIdx (suc t)))
    ≈⟨ sym (*-assoc (embed (cosIdx (suc t)))
         (embed (N ^ℕ cosIdx (suc t))) (invProd (cosIdx (suc t)))) ⟩
    (embed (cosIdx (suc t)) * embed (N ^ℕ cosIdx (suc t)))
      * invProd (cosIdx (suc t))
    ≈⟨ cong (λ z → z * invProd (cosIdx (suc t)))
         (sym (embed-*-hom (cosIdx (suc t)) (N ^ℕ cosIdx (suc t)))) ⟩
    embed (cosIdx (suc t) *ℕ N ^ℕ cosIdx (suc t))
      * invProd (cosIdx (suc t))
  ≤∎

-- The cosine sum stays below one plus the coefficient sum, for every
-- truncation.
--
-- 余弦和在任意截断下都不超过一加上系数和。
cosAbs-sum≤ : (N : ℕ) (T : ℕ)
  → sumTo (cosAbs (embed N)) T ≤ 1ℚ + sumTo (coefD N) T
cosAbs-sum≤ N zero =
  m≤m+nℚ 1ℚ (coefD N 0) (0≤coefD N 0)
cosAbs-sum≤ N (suc T) =
  begin≤ sumTo (cosAbs (embed N)) (suc T)
    ≤⟨ +-mono-≤ (cosAbs-sum≤ N T) (cosAbs-suc-le-coefD N T) ⟩
    (1ℚ + sumTo (coefD N) T) + coefD N (suc T)
    ≈⟨ +-assoc 1ℚ (sumTo (coefD N) T) (coefD N (suc T)) ⟩
    1ℚ + (sumTo (coefD N) T + coefD N (suc T))
  ≤∎

-- One is at most the shifted base two.
--
-- 一不超过平移二的底数。
1≤N+2 : (N : ℕ) → 1 ≤ℕ N +ℕ 2
1≤N+2 N =
  NP.≤-trans (NP.m≤m+n 1 1)
    (NP.≤-trans (NP.m≤m+n 2 N) (NP.≤-reflexive (NP.+-comm 2 N)))

-- The constant attached to the cosine sum of a base.
--
-- 底数余弦和所配的常数。
cosDiaSumConst : (N : ℕ) → ℚ
cosDiaSumConst N = 1ℚ + cosDiaCoefConst (N +ℕ 2)

-- The cosine sum of the widened base is bounded independently of its
-- truncation.
--
-- 放大底数的余弦和与截断无关地被常数界住。
cosDiaSumBound : (N : ℕ) (T : ℕ)
  → sumTo (cosAbs (embed N + 2ℚ)) T ≤ cosDiaSumConst N
cosDiaSumBound N T =
  begin≤ sumTo (cosAbs (embed N + 2ℚ)) T
    ≈⟨ cong (λ z → sumTo (cosAbs z) T) (sym (embed-+-hom N 2)) ⟩
    sumTo (cosAbs (embed (N +ℕ 2))) T
    ≤⟨ ≤-trans (cosAbs-sum≤ (N +ℕ 2) T)
         (+-mono-≤ {1ℚ} {1ℚ} ≤-refl (cosDiaCoefBound (N +ℕ 2) (1≤N+2 N) T)) ⟩
    1ℚ + cosDiaCoefConst (N +ℕ 2)
  ≤∎

-- The middle segment of two truncations is controlled by the gap times
-- the truncation-free cosine constant, with no order hypothesis.
--
-- 两截断的中段由间距乘以截断无关的余弦常数控制，且无需序前提。
cosDiaMidSym : (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r) (N : ℕ)
                (q≤N : q ≤ embed N) (r≤N : r ≤ embed N)
                (T : ℕ) (1≤T : 1 ≤ℕ T)
              → ∣ altSum (cosAbs q) T - altSum (cosAbs r) T ∣
                ≤ ∣ q - r ∣ * cosDiaSumConst N
cosDiaMidSym q r 0≤q 0≤r N q≤N r≤N T 1≤T =
  begin≤ ∣ altSum (cosAbs q) T - altSum (cosAbs r) T ∣
    ≈⟨ cong ∣_∣ (altSum-diff (cosAbs q) (cosAbs r) T) ⟩
    ∣ altSum (λ t → cosAbs q t - cosAbs r t) T ∣
    ≤⟨ altSum-diff-abs (cosAbs q) (cosAbs r) T 1≤T ⟩
    sumTo (λ t → ∣ cosAbs q t - cosAbs r t ∣) (T ∸ 1)
    ≤⟨ sumTo-mono (λ t → ∣ cosAbs q t - cosAbs r t ∣)
         (λ t → cosAbs (embed N + 2ℚ) t * ∣ q - r ∣)
         (λ t → ≤-trans
           (cosAbs-gap-abs q r 0≤q 0≤r (embed N) (0≤embed N) q≤N r≤N t)
           (≤-reflexive (*-comm ∣ q - r ∣ (cosAbs (embed N + 2ℚ) t))))
         (T ∸ 1) ⟩
    sumTo (λ t → cosAbs (embed N + 2ℚ) t * ∣ q - r ∣) (T ∸ 1)
    ≈⟨ sumTo-scale (cosAbs (embed N + 2ℚ)) ∣ q - r ∣ (T ∸ 1) ⟩
    sumTo (cosAbs (embed N + 2ℚ)) (T ∸ 1) * ∣ q - r ∣
    ≈⟨ *-comm (sumTo (cosAbs (embed N + 2ℚ)) (T ∸ 1)) ∣ q - r ∣ ⟩
    ∣ q - r ∣ * sumTo (cosAbs (embed N + 2ℚ)) (T ∸ 1)
    ≤⟨ *-mono-≤-nonNeg
         {a = ∣ q - r ∣} {a' = ∣ q - r ∣}
         {b = sumTo (cosAbs (embed N + 2ℚ)) (T ∸ 1)}
         {b' = cosDiaSumConst N}
         (0≤∣p∣ (q - r)) ≤-refl
         (sumTo-nonNeg (cosAbs (embed N + 2ℚ))
           (λ t → cosAbs-nonNeg (embed N + 2ℚ) (0≤B+2 (embed N) (0≤embed N)) t)
           (T ∸ 1))
         (cosDiaSumBound N (T ∸ 1)) ⟩
    ∣ q - r ∣ * cosDiaSumConst N
  ≤∎

------------------------------------------------------------------------
-- The diagonal cosine gap
--
-- 对角余弦的差界

-- The tail constant of the diagonal cosine.
--
-- 对角余弦的尾常数。
cosDiaTailConst : (x : RealI) → ℚ
cosDiaTailConst x = cosGeo-const (cosBoundN x) * 2ℚ

-- The tail constant is non-negative.
--
-- 尾常数非负。
0≤cosDiaTailConst : (x : RealI) → 0ℚ ≤ cosDiaTailConst x
0≤cosDiaTailConst x =
  ≤-trans (ge0-two-cosGeo (cosBoundN x))
    (≤-reflexive (sym (*-comm (cosGeo-const (cosBoundN x)) 2ℚ)))

-- The weighted coefficient constant is non-negative.
--
-- 加权系数常数非负。
0≤cosDiaCoefConst : (B : ℕ) → 0ℚ ≤ cosDiaCoefConst B
0≤cosDiaCoefConst B =
  0≤sum (embed (3 +ℕ B) * coefK B) (coefK B * diaW-const)
    (mul-nonNeg (0≤embed (3 +ℕ B)) (0≤coefK B))
    (mul-nonNeg (0≤coefK B) 0≤diaW-const)

-- The cosine sum constant is non-negative.
--
-- 余弦和常数非负。
0≤cosDiaSumConst : (N : ℕ) → 0ℚ ≤ cosDiaSumConst N
0≤cosDiaSumConst N =
  0≤sum 1ℚ (cosDiaCoefConst (N +ℕ 2))
    (<⇒≤ 0<1)
    (0≤cosDiaCoefConst (N +ℕ 2))

-- The truncation commutes with the two indices.
--
-- 截断关于两个下标可交换。
cosDiaTcomm : (B n m : ℕ)
  → (3 +ℕ B +ℕ n) +ℕ m ≡ (3 +ℕ B +ℕ m) +ℕ n
cosDiaTcomm B n m = begin
  (3 +ℕ B +ℕ n) +ℕ m
    ≡⟨ sym (NP.+-assoc 3 (B +ℕ n) m) ⟩
  3 +ℕ ((B +ℕ n) +ℕ m)
    ≡⟨ cong (3 +ℕ_) (NP.+-assoc B n m) ⟩
  3 +ℕ (B +ℕ (n +ℕ m))
    ≡⟨ cong (λ z → 3 +ℕ (B +ℕ z)) (NP.+-comm n m) ⟩
  3 +ℕ (B +ℕ (m +ℕ n))
    ≡⟨ cong (3 +ℕ_) (sym (NP.+-assoc B m n)) ⟩
  3 +ℕ ((B +ℕ m) +ℕ n)
    ≡⟨ NP.+-assoc 3 (B +ℕ m) n ⟩
  (3 +ℕ B +ℕ m) +ℕ n
  ∎

-- The diagonal truncation is at least one.
--
-- 对角截断至少为一。
1≤cosDiaT : (B n m : ℕ) → 1 ≤ℕ (3 +ℕ B +ℕ n) +ℕ m
1≤cosDiaT B n m =
  NP.≤-trans (NP.m≤m+n 1 2)
    (NP.≤-trans (NP.m≤m+n 3 B)
      (NP.≤-trans (NP.m≤m+n (3 +ℕ B) n)
        (NP.m≤m+n (3 +ℕ B +ℕ n) m)))

-- Two diagonal cosine terms differ by the two tail remainders and the
-- middle gap.
--
-- 对角余弦两项之差由两段尾巴余项与中段差共同界住。
cosDiaGap : (x : RealI) (N n m : ℕ) (N≤n : N ≤ℕ n) (N≤m : N ≤ℕ m)
  → ∣ cosDiaTerm x n - cosDiaTerm x m ∣
    ≤ cosDiaTailConst x * recipPow2 n
      + (cosDiaSumConst (cosBoundN x) * width-nV x N
         + cosDiaTailConst x * recipPow2 m)
cosDiaGap x N n m N≤n N≤m =
  let B = cosBoundN x
      T = 3 +ℕ B +ℕ n +ℕ m
      c₁ = cosDiaTailConst x
      S = cosDiaSumConst B
      W = width-nV x N
      An = altSum (cosAbs ∣ centre x n ∣)
      Am = altSum (cosAbs ∣ centre x m ∣)
      q = ∣ centre x n ∣
      r = ∣ centre x m ∣
  in ≤-trans
       (tri-diff (cosDiaTerm x n) (An T) (cosDiaTerm x m))
       (+-mono-≤
         (≤-trans (≤-reflexive (sym (abs-swap (An T) (cosDiaTerm x n))))
           (cosDiaTail x n m))
         (≤-trans
           (tri-diff (An T) (Am T) (cosDiaTerm x m))
           (+-mono-≤
             (begin≤ ∣ An T - Am T ∣
               ≤⟨ cosDiaMidSym q r (0≤∣p∣ (centre x n)) (0≤∣p∣ (centre x m))
                    B (centre≤cosBoundN x n) (centre≤cosBoundN x m)
                    T (1≤cosDiaT B n m) ⟩
               ∣ q - r ∣ * S
               ≤⟨ *-mono-≤-nonNeg (0≤∣p∣ (∣ centre x n ∣ - ∣ centre x m ∣))
                    (≤-trans (abs-lip (centre x n) (centre x m))
                      (centre-diff≤ x N n m N≤n N≤m))
                    (0≤cosDiaSumConst B) ≤-refl ⟩
               W * S
               ≈⟨ *-comm W S ⟩
               S * W
             ≤∎)
             (≤-trans
               (≤-reflexive
                 (cong (λ z → ∣ altSum (cosAbs r) z - cosDiaTerm x m ∣)
                   (cosDiaTcomm B n m)))
               (cosDiaTail x m n)))))
