------------------------------------------------------------------------
-- Geometric decomposition of power differences and term decay
--
-- 幂差的几何分解与通项递减
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Atan.DiffDec where

open import Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _≤_; _+_; _-_; _*_)
  renaming (-_ to neg)
open import Data.Rational.Properties using
  (≤-refl; ≤-trans; ≤-reflexive; +-identityˡ; +-inverseʳ; +-assoc; *-identityˡ
  ; *-identityʳ; *-zeroˡ; *-zeroʳ; *-assoc; *-comm; +-mono-≤; *-distribʳ-+
  ; *-inverseˡ)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:-_; _:=_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.PropositionalEquality using (module ≡-Reasoning)
open ≡-Reasoning

open import Base.RationalRing using (0≤1)
open import Real using (embed; embed-+-hom; 0≤embed)
open import Real.Interval.Atan.Core using
  (qpow; qpow-nonNeg; qpow-zero; atanTerm; atanInv; idx; idx-suc; atanInv-nonNeg
  ; idx·inv≡1)
open import Real.Interval.Kit using (*-mono-≤-nonNeg; 0≤diff)

------------------------------------------------------------------------
-- Powers and their differences
--
-- 幂与幂差

-- The embedding of one is the rational one definitionally, so the
-- successor law for the embedding needs no separate constant lemma.
--
-- 嵌入在一处按定义即为有理数一，故嵌入的后继律无需另设常值引理。
embed-one : embed 1 ≡ 1ℚ
embed-one = refl

-- The embedded successor adds one, because the embedding of the sum
-- splits and the embedding of one is the rational one.
--
-- 嵌入的后继加一：和式的嵌入可拆，而一的嵌入即有理数一。
embed-suc : (k : ℕ) → embed (suc (suc k)) ≡ embed (suc k) + 1ℚ
embed-suc k = begin
  embed (suc (suc k))
    ≡⟨ cong embed (sym (trans (NP.+-suc (suc k) 0)
                              (cong suc (NP.+-identityʳ (suc k))))) ⟩
  embed (Data.Nat._+_ (suc k) 1)
    ≡⟨ embed-+-hom (suc k) 1 ⟩
  embed (suc k) + embed 1
    ≡⟨ cong (embed (suc k) +_) embed-one ⟩
  embed (suc k) + 1ℚ
    ∎

-- A product of two non-negative rationals is non-negative: the product
-- bound at zero kills the left factor.
--
-- 两个非负有理数之积非负：在零处取乘积界即消去左因子。
0≤mul : (a b : ℚ) → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
0≤mul a b 0≤a 0≤b =
  subst (λ w → w ≤ a * b) (*-zeroˡ b)
    (*-mono-≤-nonNeg (≤-refl {0ℚ}) 0≤a 0≤b (≤-refl {b}))

------------------------------------------------------------------------
-- The geometric sum of the difference
--
-- 差值的几何和

-- Dividing the difference of powers by the difference of the bases
-- leaves a finite geometric sum: the empty sum at level zero, and one
-- scaled copy plus a pure power at each successor level.
--
-- 幂差除以底数差得到有限几何和：零层为空和，每一后继层是一份缩放副本加一项纯幂。
geomDiff : ℚ → ℚ → ℕ → ℚ
geomDiff q' q zero    = 0ℚ
geomDiff q' q (suc n) = q' * geomDiff q' q n + qpow q n

-- Multiplying the geometric sum back by the difference of the bases
-- recovers the difference of powers, which is what turns the
-- comparison of terms into a comparison of geometric sums.
--
-- 把几何和乘回底数差即得幂差，正是它把通项比较化为几何和比较。
facDiff : (q' q : ℚ) (n : ℕ)
        → qpow q' n - qpow q n ≡ (q' - q) * geomDiff q' q n
facDiff q' q zero = trans (+-inverseʳ 1ℚ) (sym (*-zeroʳ (q' - q)))
facDiff q' q (suc n) = begin
  qpow q' (suc n) - qpow q (suc n)
    ≡⟨ solve 4 (λ A B P Q →
           ((A :* Q) :- (B :* P)) := ((Q :* (A :- B)) :+ ((Q :- P) :* B)))
         refl (qpow q' n) (qpow q n) q q' ⟩
  q' * (qpow q' n - qpow q n) + (q' - q) * qpow q n
    ≡⟨ cong₂ _+_ (cong (q' *_) (facDiff q' q n)) refl ⟩
  q' * ((q' - q) * geomDiff q' q n) + (q' - q) * qpow q n
    ≡⟨ solve 4 (λ Q D S B →
           ((Q :* (D :* S)) :+ (D :* B)) := (D :* ((Q :* S) :+ B)))
         refl q' (q' - q) (geomDiff q' q n) (qpow q n) ⟩
  (q' - q) * (q' * geomDiff q' q n + qpow q n)
    ∎

------------------------------------------------------------------------
-- Growth and recurrence of the geometric sum
--
-- 几何和的增长与递推

-- The sum of the first successors dominates the plain power: every one
-- of its successors is at least that power because the dominant base is
-- at least the smaller one.
--
-- 前若干后继之和支配纯幂：其每一项都因较大底数不小于较小底数而至少为该幂。
geomDiff-lower : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (k : ℕ)
               → embed (suc k) * qpow q k ≤ geomDiff q' q (suc k)
geomDiff-lower q q' 0≤q q≤q' zero =
  ≤-reflexive (trans e1 (sym e2))
  where
  e1 : embed 1 * qpow q 0 ≡ 1ℚ
  e1 = trans (cong (embed 1 *_) (qpow-zero q)) (*-identityʳ 1ℚ)

  e2 : q' * geomDiff q' q 0 + qpow q 0 ≡ 1ℚ
  e2 = begin
    q' * geomDiff q' q 0 + qpow q 0
      ≡⟨ cong (λ z → z + qpow q 0) (*-zeroʳ q') ⟩
    0ℚ + qpow q 0
      ≡⟨ cong (λ z → 0ℚ + z) (qpow-zero q) ⟩
    0ℚ + 1ℚ
      ≡⟨ +-identityˡ 1ℚ ⟩
    1ℚ
      ∎
geomDiff-lower q q' 0≤q q≤q' (suc k) = step
  where
  0≤q' : 0ℚ ≤ q'
  0≤q' = ≤-trans 0≤q q≤q'

  X : ℚ
  X = embed (suc k) * qpow q k

  0≤X : 0ℚ ≤ X
  0≤X = 0≤mul (embed (suc k)) (qpow q k) (0≤embed (suc k))
          (qpow-nonNeg q 0≤q k)

  e-expand : embed (suc (suc k)) * qpow q (suc k) ≡ X * q + qpow q (suc k)
  e-expand = begin
    embed (suc (suc k)) * qpow q (suc k)
      ≡⟨ cong (λ z → z * qpow q (suc k)) (embed-suc k) ⟩
    (embed (suc k) + 1ℚ) * qpow q (suc k)
      ≡⟨ *-distribʳ-+ (qpow q (suc k)) (embed (suc k)) 1ℚ ⟩
    embed (suc k) * qpow q (suc k) + 1ℚ * qpow q (suc k)
      ≡⟨ cong₂ _+_ (sym (*-assoc (embed (suc k)) (qpow q k) q))
           (*-identityˡ (qpow q (suc k))) ⟩
    X * q + qpow q (suc k)
    ∎

  le-q : X * q ≤ X * q'
  le-q = *-mono-≤-nonNeg 0≤X (≤-refl {X}) 0≤q q≤q'

  le-geom : X * q' ≤ geomDiff q' q (suc k) * q'
  le-geom = *-mono-≤-nonNeg 0≤X (geomDiff-lower q q' 0≤q q≤q' k) 0≤q'
              (≤-refl {q'})

  rest₁ : X * q + qpow q (suc k) ≤ X * q' + qpow q (suc k)
  rest₁ = +-mono-≤ le-q (≤-refl {qpow q (suc k)})

  rest₂ : X * q' + qpow q (suc k)
        ≤ q' * geomDiff q' q (suc k) + qpow q (suc k)
  rest₂ = ≤-trans (+-mono-≤ le-geom (≤-refl {qpow q (suc k)}))
            (≤-reflexive (cong (λ z → z + qpow q (suc k))
              (*-comm (geomDiff q' q (suc k)) q')))

  rest : X * q + qpow q (suc k)
       ≤ q' * geomDiff q' q (suc k) + qpow q (suc k)
  rest = ≤-trans rest₁ rest₂

  step : embed (suc (suc k)) * qpow q (suc k)
       ≤ q' * geomDiff q' q (suc k) + qpow q (suc k)
  step = subst (λ z → z ≤ q' * geomDiff q' q (suc k) + qpow q (suc k))
           (sym e-expand) rest

-- Two successor steps collapse into one scaled copy of the sum plus a
-- single geometric term, which is the recurrence shape the comparison
-- of adjacent differences needs.
--
-- 两级后继并作一份缩放副本加单个几何项，正是相邻差分比较所需的递推形状。
geomDiff-third : (q' q : ℚ) (k : ℕ)
               → geomDiff q' q (suc (suc (suc k)))
                 ≡ (q' * q') * geomDiff q' q (suc k)
                   + (q' + q) * qpow q (suc k)
geomDiff-third q' q k = begin
  geomDiff q' q (suc (suc (suc k)))
    ≡⟨ refl ⟩
  q' * geomDiff q' q (suc (suc k)) + qpow q (suc (suc k))
    ≡⟨ refl ⟩
  q' * (q' * geomDiff q' q (suc k) + qpow q (suc k))
    + qpow q (suc k) * q
    ≡⟨ solve 4 (λ Q P S B →
           (Q :* ((Q :* S) :+ B) :+ (B :* P)) := ((Q :* Q) :* S :+ ((Q :+ P) :* B)))
         refl q' q (geomDiff q' q (suc k)) (qpow q (suc k)) ⟩
  (q' * q') * geomDiff q' q (suc k) + (q' + q) * qpow q (suc k)
    ∎

------------------------------------------------------------------------
-- Comparison of adjacent differences
--
-- 相邻差分的比较

-- The sum of two non-negative rationals is non-negative, which is all
-- that the individual bounds below need from addition.
--
-- 两个非负有理数之和非负，下面各条界只需加法这一点。
0≤add : (a b : ℚ) → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
0≤add a b 0≤a 0≤b =
  ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ))) (+-mono-≤ 0≤a 0≤b)

-- A square bounded by one, obtained by applying the product bound to
-- the same comparison twice.
--
-- 平方被一控制：把乘积界对同一个比较用两次。
q'²≤1 : (q' : ℚ) → 0ℚ ≤ q' → q' ≤ 1ℚ → q' * q' ≤ 1ℚ
q'²≤1 q' 0≤q' q'≤1 =
  subst (λ z → q' * q' ≤ z) (sym (*-identityʳ 1ℚ))
    (*-mono-≤-nonNeg 0≤q' q'≤1 0≤q' q'≤1)

-- The product of the two bases with the smaller one is bounded by two,
-- which is the only place where the ceiling of the interval is used.
--
-- 两底数之积再乘较小者被二控制，这是区间上界唯一被用到的地方。
sumq≤2 : (q q' : ℚ) → 0ℚ ≤ q → 0ℚ ≤ q' → q ≤ 1ℚ → q' ≤ 1ℚ
       → (q' + q) * q ≤ 1ℚ + 1ℚ
sumq≤2 q q' 0≤q 0≤q' q≤1 q'≤1 =
  subst (λ z → (q' + q) * q ≤ z) (sym (*-identityʳ (1ℚ + 1ℚ)))
    (*-mono-≤-nonNeg 0≤sum (+-mono-≤ q'≤1 q≤1) 0≤q q≤1)
  where
  0≤sum : 0ℚ ≤ q' + q
  0≤sum = subst (λ z → z ≤ q' + q) (sym (+-identityˡ 0ℚ))
            (+-mono-≤ 0≤q' 0≤q)

-- Twice one is non-negative, which the ceiling two needs at its own
-- level.
--
-- 一加一非负，这是上界二在自己的层上所需的。
0≤two : 0ℚ ≤ 1ℚ + 1ℚ
0≤two = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ))) (+-mono-≤ 0≤1 0≤1)

-- Every geometric sum of non-negative bases is non-negative.
--
-- 非负底数的几何和非负。
geomDiff-nonNeg : (q q' : ℚ) → 0ℚ ≤ q → 0ℚ ≤ q' → (n : ℕ)
                → 0ℚ ≤ geomDiff q' q n
geomDiff-nonNeg q q' 0≤q 0≤q' zero = ≤-refl {0ℚ}
geomDiff-nonNeg q q' 0≤q 0≤q' (suc n) =
  0≤add (q' * geomDiff q' q n) (qpow q n)
    (0≤mul q' (geomDiff q' q n) 0≤q'
      (geomDiff-nonNeg q q' 0≤q 0≤q' n))
    (qpow-nonNeg q 0≤q n)

-- Two levels of growth cost at most a factor two: the recurrence of
-- the geometric sum turns the left side into one copy scaled by the
-- square of the dominant base plus one term carrying the product of
-- the two bases, and each of the two is absorbed by the corresponding
-- bound.
--
-- 两级增长至多付出一个因子二：几何和的递推把左端化为一份按较大底数平方
-- 缩放的副本加一项含两底数之积的项，两项各由相应的界吸收。
geomDiff-crux : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q')
                (q'≤1 : q' ≤ 1ℚ) (k : ℕ)
              → embed (suc k) * geomDiff q' q (suc (suc (suc k)))
              ≤ embed (suc (suc (suc k))) * geomDiff q' q (suc k)
geomDiff-crux q q' 0≤q q≤q' q'≤1 k = final
  where
  0≤q' : 0ℚ ≤ q'
  0≤q' = ≤-trans 0≤q q≤q'

  q≤1 : q ≤ 1ℚ
  q≤1 = ≤-trans q≤q' q'≤1

  E : ℚ
  E = embed (suc k)

  S : ℚ
  S = geomDiff q' q (suc k)

  Bk : ℚ
  Bk = qpow q k

  Q : ℚ
  Q = q' * q'

  T : ℚ
  T = q' + q

  TQ : ℚ
  TQ = T * q

  TWO : ℚ
  TWO = 1ℚ + 1ℚ

  0≤E : 0ℚ ≤ E
  0≤E = 0≤embed (suc k)

  0≤S : 0ℚ ≤ S
  0≤S = geomDiff-nonNeg q q' 0≤q 0≤q' (suc k)

  0≤ES : 0ℚ ≤ E * S
  0≤ES = 0≤mul E S 0≤E 0≤S

  0≤Q : 0ℚ ≤ Q
  0≤Q = 0≤mul q' q' 0≤q' 0≤q'

  Q≤1 : Q ≤ 1ℚ
  Q≤1 = q'²≤1 q' 0≤q' q'≤1

  0≤Bk : 0ℚ ≤ Bk
  0≤Bk = qpow-nonNeg q 0≤q k

  0≤EBk : 0ℚ ≤ E * Bk
  0≤EBk = 0≤mul E Bk 0≤E 0≤Bk

  0≤T : 0ℚ ≤ T
  0≤T = subst (λ z → z ≤ T) (sym (+-identityˡ 0ℚ))
          (+-mono-≤ 0≤q' 0≤q)

  0≤TQ : 0ℚ ≤ TQ
  0≤TQ = 0≤mul T q 0≤T 0≤q

  TQ≤2 : TQ ≤ TWO
  TQ≤2 = sumq≤2 q q' 0≤q 0≤q' q≤1 q'≤1

  0≤TWO : 0ℚ ≤ TWO
  0≤TWO = 0≤two

  eG : geomDiff q' q (suc (suc (suc k))) ≡ Q * S + T * (Bk * q)
  eG = geomDiff-third q' q k

  eA : E * geomDiff q' q (suc (suc (suc k)))
     ≡ Q * (E * S) + TQ * (E * Bk)
  eA = trans (cong (E *_) eG)
         (solve 6 (λ A B C D F G →
              (A :* ((B :* C) :+ (D :* (G :* F))))
              := ((B :* (A :* C)) :+ ((D :* F) :* (A :* G))))
            refl E Q S T q Bk)

  b1 : Q * (E * S) ≤ E * S
  b1 = ≤-trans (*-mono-≤-nonNeg 0≤Q Q≤1 0≤ES (≤-refl {E * S}))
         (≤-reflexive (*-identityˡ (E * S)))

  b2 : TQ * (E * Bk) ≤ TWO * S
  b2 = ≤-trans (*-mono-≤-nonNeg 0≤TQ TQ≤2 0≤EBk (≤-refl {E * Bk}))
         (*-mono-≤-nonNeg 0≤TWO (≤-refl {TWO}) 0≤EBk
           (geomDiff-lower q q' 0≤q q≤q' k))

  step1 : Q * (E * S) + TQ * (E * Bk) ≤ E * S + TWO * S
  step1 = +-mono-≤ b1 b2

  inner : Q * (E * S) + TQ * (E * Bk) ≤ (E + TWO) * S
  inner = ≤-trans step1 (≤-reflexive (sym (*-distribʳ-+ S E TWO)))

  body : E * geomDiff q' q (suc (suc (suc k))) ≤ (E + TWO) * S
  body = subst (λ z → z ≤ (E + TWO) * S) (sym eA) inner

  e2 : embed (suc (suc (suc k))) ≡ E + TWO
  e2 = begin
    embed (suc (suc (suc k)))
      ≡⟨ embed-suc (suc k) ⟩
    embed (suc (suc k)) + 1ℚ
      ≡⟨ cong (_+ 1ℚ) (embed-suc k) ⟩
    (E + 1ℚ) + 1ℚ
      ≡⟨ +-assoc E 1ℚ 1ℚ ⟩
    E + TWO
      ∎

  final : E * geomDiff q' q (suc (suc (suc k)))
        ≤ embed (suc (suc (suc k))) * S
  final = subst (λ z → E * geomDiff q' q (suc (suc (suc k))) ≤ z * S)
            (sym e2) body

------------------------------------------------------------------------
-- The difference sequence decreases
--
-- 差序列递减

-- One factor of the term difference is a plain difference of powers, so
-- grouping the two terms of a difference by their common reciprocal
-- turns the whole difference into one product.
--
-- 通项差的一个因子是纯幂差，故把差的两项按公共倒数归并即把整个差化为一个乘积。
diff-factor : (A B C : ℚ) → A * C - B * C ≡ (A - B) * C
diff-factor A B C =
  solve 3 (λ X Y Z → (X :* Z) :- (Y :* Z) := (X :- Y) :* Z) refl A B C

-- The crux, read at the two odd levels the term comparison uses: the
-- odd index below, two levels up at the next odd index.
--
-- 把关键估计落在通项比较所用的两个奇数层：下为奇数下标，上两级是下一个
-- 奇数下标。
dec-crux : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
           (k : ℕ)
         → embed (idx k) * geomDiff q' q (idx (suc k))
         ≤ embed (idx (suc k)) * geomDiff q' q (idx k)
dec-crux q q' 0≤q q≤q' q'≤1 k =
  subst (λ z → embed (idx k) * geomDiff q' q z ≤ embed z * geomDiff q' q (idx k))
        (sym (idx-suc k))
        (geomDiff-crux q q' 0≤q q≤q' q'≤1 (k +ℕ k))

-- The scaled left side of the crux is non negative: a difference of
-- bases above zero, and a product of an embedding with a geometric sum.
--
-- 关键估计缩放后的左端非负：底数差不小于零，嵌入与几何和之积亦然。
0≤scale : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
          (k : ℕ)
        → 0ℚ ≤ (q' - q) * (embed (idx k) * geomDiff q' q (idx (suc k)))
0≤scale q q' 0≤q q≤q' q'≤1 k =
  0≤mul (q' - q) (embed (idx k) * geomDiff q' q (idx (suc k)))
    (0≤diff q≤q')
    (0≤mul (embed (idx k)) (geomDiff q' q (idx (suc k)))
      (0≤embed (idx k))
      (geomDiff-nonNeg q q' 0≤q (≤-trans 0≤q q≤q') (idx (suc k))))

-- Scaling the crux by the difference of the bases keeps the comparison,
-- because the scaling factor is non negative and the map x ↦ x * c is
-- monotone there.
--
-- 按底数差缩放关键估计仍保序：缩放因子非负，且乘该因子的映射在其上单调。
step-scale : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
             (k : ℕ)
           → (q' - q) * (embed (idx k) * geomDiff q' q (idx (suc k)))
           ≤ (q' - q) * (embed (idx (suc k)) * geomDiff q' q (idx k))
step-scale q q' 0≤q q≤q' q'≤1 k =
  *-mono-≤-nonNeg
    {a = q' - q} {a' = q' - q}
    {b = embed (idx k) * geomDiff q' q (idx (suc k))}
    {b' = embed (idx (suc k)) * geomDiff q' q (idx k)}
    (0≤diff q≤q') (≤-refl {q' - q})
    (0≤mul (embed (idx k)) (geomDiff q' q (idx (suc k))) (0≤embed (idx k))
      (geomDiff-nonNeg q q' 0≤q (≤-trans 0≤q q≤q') (idx (suc k))))
    (dec-crux q q' 0≤q q≤q' q'≤1 k)

-- Scaling by both reciprocals keeps the comparison as well, and the
-- product of the two reciprocals is non negative because each of them is.
--
-- 两名倒数之积再缩放亦保序：两个倒数各自非负，故其积非负。
dec-mid : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
          (k : ℕ)
        → ((q' - q) * (embed (idx k) * geomDiff q' q (idx (suc k))))
            * (atanInv k * atanInv (suc k))
        ≤ ((q' - q) * (embed (idx (suc k)) * geomDiff q' q (idx k)))
            * (atanInv k * atanInv (suc k))
dec-mid q q' 0≤q q≤q' q'≤1 k =
  *-mono-≤-nonNeg
    {a = (q' - q) * (embed (idx k) * geomDiff q' q (idx (suc k)))}
    {a' = (q' - q) * (embed (idx (suc k)) * geomDiff q' q (idx k))}
    {b = atanInv k * atanInv (suc k)}
    {b' = atanInv k * atanInv (suc k)}
    (0≤scale q q' 0≤q q≤q' q'≤1 k)
    (step-scale q q' 0≤q q≤q' q'≤1 k)
    (0≤mul (atanInv k) (atanInv (suc k)) (atanInv-nonNeg k)
      (atanInv-nonNeg (suc k)))
    (≤-refl {atanInv k * atanInv (suc k)})

-- The two reciprocals cancel against the indices, leaving the smaller
-- reciprocal alone on the left side.
--
-- 两个倒数按各自的下标相消，左端只剩较小的那个倒数。
dec-left : (q q' : ℚ) (k : ℕ)
         → ((q' - q) * (embed (idx k) * geomDiff q' q (idx (suc k))))
             * (atanInv k * atanInv (suc k))
           ≡ ((q' - q) * geomDiff q' q (idx (suc k))) * atanInv (suc k)
dec-left q q' k = begin
  ((q' - q) * (embed (idx k) * geomDiff q' q (idx (suc k))))
    * (atanInv k * atanInv (suc k))
    ≡⟨ solve 5 (λ W E S J K →
           ((W :* (E :* S)) :* (J :* K))
             := ((W :* S) :* ((E :* J) :* K)))
        refl (q' - q) (embed (idx k)) (geomDiff q' q (idx (suc k)))
             (atanInv k) (atanInv (suc k)) ⟩
  ((q' - q) * geomDiff q' q (idx (suc k)))
    * ((embed (idx k) * atanInv k) * atanInv (suc k))
    ≡⟨ cong (λ z → ((q' - q) * geomDiff q' q (idx (suc k)))
                    * (z * atanInv (suc k)))
           (idx·inv≡1 k) ⟩
  ((q' - q) * geomDiff q' q (idx (suc k))) * (1ℚ * atanInv (suc k))
    ≡⟨ cong (λ z → ((q' - q) * geomDiff q' q (idx (suc k))) * z)
           (*-identityˡ (atanInv (suc k))) ⟩
  ((q' - q) * geomDiff q' q (idx (suc k))) * atanInv (suc k)
  ∎

-- The same cancellation on the right side, where the larger reciprocal
-- cancels first.
--
-- 右端的同一相消，较大者先被消去。
dec-right : (q q' : ℚ) (k : ℕ)
          → ((q' - q) * (embed (idx (suc k)) * geomDiff q' q (idx k)))
              * (atanInv k * atanInv (suc k))
            ≡ ((q' - q) * geomDiff q' q (idx k)) * atanInv k
dec-right q q' k = begin
  ((q' - q) * (embed (idx (suc k)) * geomDiff q' q (idx k)))
    * (atanInv k * atanInv (suc k))
    ≡⟨ solve 5 (λ W E S J K →
           ((W :* (E :* S)) :* (J :* K))
             := ((W :* S) :* ((E :* K) :* J)))
        refl (q' - q) (embed (idx (suc k))) (geomDiff q' q (idx k))
             (atanInv k) (atanInv (suc k)) ⟩
  ((q' - q) * geomDiff q' q (idx k))
    * ((embed (idx (suc k)) * atanInv (suc k)) * atanInv k)
    ≡⟨ cong (λ z → ((q' - q) * geomDiff q' q (idx k))
                    * (z * atanInv k))
           (idx·inv≡1 (suc k)) ⟩
  ((q' - q) * geomDiff q' q (idx k)) * (1ℚ * atanInv k)
    ≡⟨ cong (λ z → ((q' - q) * geomDiff q' q (idx k)) * z)
           (*-identityˡ (atanInv k)) ⟩
  ((q' - q) * geomDiff q' q (idx k)) * atanInv k
  ∎

-- The comparison of adjacent terms, still phrased on the geometric
-- sums: only the cancelled shape is left.
--
-- 相邻通项的比较，仍写在几何和上：只剩相消后的形状。
dec-products : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
               (k : ℕ)
             → ((q' - q) * geomDiff q' q (idx (suc k))) * atanInv (suc k)
             ≤ ((q' - q) * geomDiff q' q (idx k)) * atanInv k
dec-products q q' 0≤q q≤q' q'≤1 k =
  subst (λ z → z ≤ ((q' - q) * geomDiff q' q (idx k)) * atanInv k)
        (dec-left q q' k)
        (subst (λ z → ((q' - q) * (embed (idx k)
                        * geomDiff q' q (idx (suc k))))
                        * (atanInv k * atanInv (suc k)) ≤ z)
               (dec-right q q' k)
               (dec-mid q q' 0≤q q≤q' q'≤1 k))

-- The left term difference, unfolded into a single product.
--
-- 左端通项差，展开为单个乘积。
diff-lhs : (q q' : ℚ) (k : ℕ)
         → atanTerm q' (suc k) - atanTerm q (suc k)
           ≡ ((q' - q) * geomDiff q' q (idx (suc k))) * atanInv (suc k)
diff-lhs q q' k = begin
  atanTerm q' (suc k) - atanTerm q (suc k)
    ≡⟨ diff-factor (qpow q' (idx (suc k))) (qpow q (idx (suc k)))
           (atanInv (suc k)) ⟩
  (qpow q' (idx (suc k)) - qpow q (idx (suc k))) * atanInv (suc k)
    ≡⟨ cong (_* atanInv (suc k)) (facDiff q' q (idx (suc k))) ⟩
  ((q' - q) * geomDiff q' q (idx (suc k))) * atanInv (suc k)
  ∎

-- The right term difference, unfolded the same way.
--
-- 右端通项差，按同样方式展开。
diff-rhs : (q q' : ℚ) (k : ℕ)
         → atanTerm q' k - atanTerm q k
           ≡ ((q' - q) * geomDiff q' q (idx k)) * atanInv k
diff-rhs q q' k = begin
  atanTerm q' k - atanTerm q k
    ≡⟨ diff-factor (qpow q' (idx k)) (qpow q (idx k)) (atanInv k) ⟩
  (qpow q' (idx k) - qpow q (idx k)) * atanInv k
    ≡⟨ cong (_* atanInv k) (facDiff q' q (idx k)) ⟩
  ((q' - q) * geomDiff q' q (idx k)) * atanInv k
  ∎

-- Adjacent differences of the terms decrease, which is the second
-- premise of the criterion for monotone partial sums.
--
-- 相邻通项差递减，正是部分和单调判据的第二个前提。
diff-dec : (q q' : ℚ) (0≤q : 0ℚ ≤ q) (q≤q' : q ≤ q') (q'≤1 : q' ≤ 1ℚ)
           (k : ℕ)
         → atanTerm q' (suc k) - atanTerm q (suc k)
         ≤ atanTerm q' k - atanTerm q k
diff-dec q q' 0≤q q≤q' q'≤1 k =
  subst (λ z → z ≤ atanTerm q' k - atanTerm q k)
        (sym (diff-lhs q q' k))
        (subst (λ z → ((q' - q) * geomDiff q' q (idx (suc k)))
                        * atanInv (suc k) ≤ z)
               (sym (diff-rhs q q' k))
               (dec-products q q' 0≤q q≤q' q'≤1 k))
