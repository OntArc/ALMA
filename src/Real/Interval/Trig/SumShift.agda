------------------------------------------------------------------------
-- Shifts of the binomial row sums
--
-- 二项式行和推移
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SumShift where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _∸_; _≤_; _<_; s≤s; z≤n)
  renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
open import Data.Rational.Properties using
  (*-zeroˡ; *-assoc; *-comm; *-distribʳ-+; *-distribˡ-+; *-identityˡ; *-identityʳ
  ; +-assoc; +-comm; +-identityˡ; +-identityʳ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂)

open import Base.RationalRing using (rotate-sum)
open import Real using (embed; embed-+-hom)
open import Real.Interval.Rational using (powQ; powQ-suc)
open import Real.Interval.Trig.ParitySum using (bc; bc-zero; bc-succ; dbl)
open import Real.Interval.Trig.Coeff using (nsumQ)

------------------------------------------------------------------------
-- Sum conventions
--
-- 和式的约定

-- Two sums agree once their summands do.
--
-- 逐项相等则两个和式相等。
nsumQ-cong : (f g : ℕ → ℚ) (n : ℕ)
           → (∀ k → k < n → f k ≡ g k)
           → nsumQ f n ≡ nsumQ g n
nsumQ-cong f g zero h = refl
nsumQ-cong f g (suc n) h =
  cong₂ _+_ (nsumQ-cong f g n (λ k p → h k (NP.≤-trans p (NP.n≤1+n n))))
            (h n (NP.n<1+n n))

-- A right factor enters every summand.
--
-- 右侧因子进入每个被加项。
nsumQ-mul : (f : ℕ → ℚ) (c : ℚ) (n : ℕ)
          → nsumQ (λ k → f k * c) n ≡ nsumQ f n * c
nsumQ-mul f c zero = sym (*-zeroˡ c)
nsumQ-mul f c (suc n) =
  trans (cong (λ z → z + f n * c) (nsumQ-mul f c n))
        (sym (*-distribʳ-+ c (nsumQ f n) (f n)))

-- The middle factor of a triple goes last.
--
-- 三元和式的中项移到最后。
swap-mid-a : (a b c : ℚ) → (a + b) + c ≡ a + (c + b)
swap-mid-a a b c = trans (+-assoc a b c) (cong (a +_) (+-comm b c))

-- The middle factor of a triple goes last, in the other grouping.
--
-- 三元和式的中项移到最后，另一种分组。
swap-mid : (a b c : ℚ) → (a + b) + c ≡ (a + c) + b
swap-mid a b c = trans (swap-mid-a a b c) (sym (+-assoc a c b))

-- A sum without its first summand is the shifted sum.
--
-- 去掉首项的和即推移后的和。
nsumQ-shift : (f : ℕ → ℚ) (n : ℕ)
            → nsumQ (λ k → f (suc k)) n + f 0 ≡ nsumQ f (suc n)
nsumQ-shift f zero = refl
nsumQ-shift f (suc n) =
  trans (swap-mid (nsumQ (λ k → f (suc k)) n) (f (suc n)) (f 0))
        (cong (λ z → z + f (suc n)) (nsumQ-shift f n))

------------------------------------------------------------------------
-- The binomial row
--
-- 二项式行

-- The summand of the row at an index.
--
-- 行在某个指标处的被加项。
row-term : ℚ → ℚ → ℕ → ℕ → ℚ
row-term q r n k = embed (bc n k) * powQ q k * powQ r (n ∸ k)

-- The row of the binomial expansion at an order.
--
-- 某个阶数处的二项式展开行。
row : ℚ → ℚ → ℕ → ℚ
row q r n = nsumQ (row-term q r n) (suc n)

-- A power absorbs one more copy of its base.
--
-- 幂吸收一份底数。
row-r-pow : (r : ℚ) (n k : ℕ)
          → powQ r (n ∸ k) * r ≡ powQ r (suc (n ∸ k))
row-r-pow r n k =
  trans (*-comm (powQ r (n ∸ k)) r) (sym (powQ-suc r (n ∸ k)))

-- The second factor enters a summand and raises its exponent.
--
-- 第二因子进入被加项并抬高其指数。
row-term-mul-r : (q r : ℚ) (n k : ℕ)
               → row-term q r n k * r
                 ≡ embed (bc n k) * powQ q k * powQ r (suc (n ∸ k))
row-term-mul-r q r n k =
  trans (*-assoc (embed (bc n k) * powQ q k) (powQ r (n ∸ k)) r)
        (cong (λ z → (embed (bc n k) * powQ q k) * z) (row-r-pow r n k))

-- The raised exponent is the exponent of the successor order.
--
-- 抬高的指数即后继阶数的指数。
row-r-exp : (r : ℚ) (n k : ℕ) → k ≤ n
          → powQ r (suc (n ∸ k)) ≡ powQ r (suc n ∸ k)
row-r-exp r n k p = cong (powQ r) (sym (NP.∸-suc {m = k} {n = n} p))

-- The row times a factor pulls the factor inside.
--
-- 行乘一个因子，把因子拉进和式。
row-mul-c-a : (q r c : ℚ) (n : ℕ)
            → row q r n * c ≡ nsumQ (λ k → row-term q r n k * c) (suc n)
row-mul-c-a q r c n = sym (nsumQ-mul (row-term q r n) c (suc n))

-- Each summand absorbs the second factor.
--
-- 每个被加项吸收第二因子。
row-mul-r-b : (q r : ℚ) (n : ℕ)
            → nsumQ (λ k → row-term q r n k * r) (suc n)
              ≡ nsumQ (λ k → embed (bc n k) * powQ q k * powQ r (suc (n ∸ k))) (suc n)
row-mul-r-b q r n =
  nsumQ-cong (λ k → row-term q r n k * r)
             (λ k → embed (bc n k) * powQ q k * powQ r (suc (n ∸ k)))
             (suc n)
             (λ k _ → row-term-mul-r q r n k)

-- The raised exponents then reindex.
--
-- 抬高的指数随后重新对齐。
row-mul-r-c : (q r : ℚ) (n : ℕ)
            → nsumQ (λ k → embed (bc n k) * powQ q k * powQ r (suc (n ∸ k))) (suc n)
              ≡ nsumQ (λ k → embed (bc n k) * powQ q k * powQ r (suc n ∸ k)) (suc n)
row-mul-r-c q r n =
  nsumQ-cong (λ k → embed (bc n k) * powQ q k * powQ r (suc (n ∸ k)))
             (λ k → embed (bc n k) * powQ q k * powQ r (suc n ∸ k))
             (suc n)
             (λ k p → cong (λ z → (embed (bc n k) * powQ q k) * z)
                            (row-r-exp r n k (NP.≤-pred p)))

-- Both halves of the pull-in.
--
-- 拉进的两半。
row-mul-r-bc : (q r : ℚ) (n : ℕ)
             → nsumQ (λ k → row-term q r n k * r) (suc n)
               ≡ nsumQ (λ k → embed (bc n k) * powQ q k * powQ r (suc n ∸ k)) (suc n)
row-mul-r-bc q r n = trans (row-mul-r-b q r n) (row-mul-r-c q r n)

-- The row times its second factor is the shifted row.
--
-- 行乘其第二因子即推移后的行。
row-mul-r : (q r : ℚ) (n : ℕ)
          → row q r n * r
            ≡ nsumQ (λ k → embed (bc n k) * powQ q k * powQ r (suc n ∸ k)) (suc n)
row-mul-r q r n = trans (row-mul-c-a q r r n) (row-mul-r-bc q r n)

------------------------------------------------------------------------
-- Sum arithmetic
--
-- 和式的算术

-- The outer grouping of four addends turns inside.
--
-- 四个加项的外层分组转入内层。
+-quad-a : (a b c d : ℚ) → (a + b) + (c + d) ≡ ((a + b) + c) + d
+-quad-a a b c d = sym (+-assoc (a + b) c d)

-- The middle addends swap and the inner grouping closes.
--
-- 中间加项互换且内层分组闭合。
+-quad-bc : (a b c d : ℚ) → ((a + b) + c) + d ≡ (a + c) + (b + d)
+-quad-bc a b c d = trans (cong (λ z → z + d) (swap-mid a b c))
                        (+-assoc (a + c) b d)

-- Four addends regroup across the middle.
--
-- 四个加项跨中项重排。
+-quad : (a b c d : ℚ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
+-quad a b c d = trans (+-quad-a a b c d) (+-quad-bc a b c d)

-- Summation is additive in the summand.
--
-- 求和对被加项可加。
nsumQ-add : (f g : ℕ → ℚ) (n : ℕ)
          → nsumQ (λ k → f k + g k) n ≡ nsumQ f n + nsumQ g n
nsumQ-add f g zero = refl
nsumQ-add f g (suc n) =
  trans (cong (λ z → z + (f n + g n)) (nsumQ-add f g n))
        (+-quad (nsumQ f n) (nsumQ g n) (f n) (g n))

-- A sum reads from its head.
--
-- 和式从头部读起。
nsumQ-head : (f : ℕ → ℚ) (n : ℕ)
           → nsumQ f (suc n) ≡ f 0 + nsumQ (λ k → f (suc k)) n
nsumQ-head f n =
  trans (sym (nsumQ-shift f n))
        (+-comm (nsumQ (λ k → f (suc k)) n) (f 0))

-- The count of a prefix sum is rewritten to the successor form.
--
-- 前缀和的项数改写成后继形式。
prefix-count : (f : ℕ → ℚ) (m k : ℕ)
             → nsumQ f (suc (m +ℕ suc k)) ≡ nsumQ f (suc (m +ℕ k)) + f (suc (m +ℕ k))
prefix-count f m k = cong (λ z → nsumQ f (suc z)) (NP.+-suc m k)

-- The inductive piece: the inner sum absorbs its next summand.
--
-- 归纳一步：内层和式吸收下一个被加项。
prefix-mid : (f : ℕ → ℚ) (m k : ℕ)
  → nsumQ f (suc (m +ℕ k))
    ≡ nsumQ f (suc m) + nsumQ (λ j → f (suc m +ℕ j)) k
  → nsumQ f (suc (m +ℕ k)) + f (suc (m +ℕ k))
    ≡ nsumQ f (suc m) + (nsumQ (λ j → f (suc m +ℕ j)) k + f (suc (m +ℕ k)))
prefix-mid f m k ih =
  trans (cong (λ z → z + f (suc (m +ℕ k))) ih)
        (+-assoc (nsumQ f (suc m)) (nsumQ (λ j → f (suc m +ℕ j)) k)
                 (f (suc (m +ℕ k))))

-- A sum splits into a prefix and the tail behind it.
--
-- 和式劈成前缀与其后的尾巴。
nsumQ-prefix : (f : ℕ → ℚ) (m k : ℕ)
             → nsumQ f (suc (m +ℕ k))
               ≡ nsumQ f (suc m) + nsumQ (λ j → f (suc m +ℕ j)) k
nsumQ-prefix f m zero =
  trans (cong (λ z → nsumQ f (suc z)) (NP.+-identityʳ m))
        (sym (+-identityʳ (nsumQ f (suc m))))
nsumQ-prefix f m (suc k) =
  trans (prefix-count f m k) (prefix-mid f m k (nsumQ-prefix f m k))

-- The same split at a prefix shorter than the sum.
--
-- 同一劈法，用于比和式更短的前缀。
nsumQ-prefix-≤ : (f : ℕ → ℚ) (m n : ℕ) → m ≤ n
               → nsumQ f (suc n)
                 ≡ nsumQ f (suc m) + nsumQ (λ j → f (suc m +ℕ j)) (n ∸ m)
nsumQ-prefix-≤ f m n m≤n =
  trans (sym (cong (nsumQ f) (cong suc (NP.m+[n∸m]≡n m≤n))))
        (nsumQ-prefix f m (n ∸ m))

------------------------------------------------------------------------
-- The first factor of a row summand
--
-- 行被加项的第一因子

-- The first factor absorbs one more copy of its base.
--
-- 第一因子吸收一份底数。
row-q-pow : (q : ℚ) (k : ℕ) → powQ q k * q ≡ powQ q (suc k)
row-q-pow q k = trans (*-comm (powQ q k) q) (sym (powQ-suc q k))

-- The first factor enters a summand and raises its exponent.
--
-- 第一因子进入被加项并抬高其指数。
row-term-mul-q-a : (q r : ℚ) (n k : ℕ)
                 → row-term q r n k * q
                   ≡ (embed (bc n k) * powQ q k) * (q * powQ r (n ∸ k))
row-term-mul-q-a q r n k =
  trans (*-assoc (embed (bc n k) * powQ q k) (powQ r (n ∸ k)) q)
        (cong ((embed (bc n k) * powQ q k) *_) (*-comm (powQ r (n ∸ k)) q))

-- The outer grouping of the raised product turns inside.
--
-- 抬高之积的外层分组转入内层。
row-term-mul-q-b1 : (q r : ℚ) (n k : ℕ)
                  → (embed (bc n k) * powQ q k) * (q * powQ r (n ∸ k))
                    ≡ ((embed (bc n k) * powQ q k) * q) * powQ r (n ∸ k)
row-term-mul-q-b1 q r n k =
  sym (*-assoc (embed (bc n k) * powQ q k) q (powQ r (n ∸ k)))

-- The first factor pairs with its own base inside.
--
-- 第一因子在内层与其底数配对。
row-term-mul-q-b2 : (q r : ℚ) (n k : ℕ)
                  → ((embed (bc n k) * powQ q k) * q) * powQ r (n ∸ k)
                    ≡ (embed (bc n k) * (powQ q k * q)) * powQ r (n ∸ k)
row-term-mul-q-b2 q r n k =
  cong (_* powQ r (n ∸ k)) (*-assoc (embed (bc n k)) (powQ q k) q)

-- The paired factor is read at the successor index.
--
-- 配对后的因子按后继指标读出。
row-term-mul-q-b3 : (q r : ℚ) (n k : ℕ)
                  → (embed (bc n k) * (powQ q k * q)) * powQ r (n ∸ k)
                    ≡ (embed (bc n k) * powQ q (suc k)) * powQ r (n ∸ k)
row-term-mul-q-b3 q r n k =
  cong (_* powQ r (n ∸ k))
       (cong (embed (bc n k) *_) (row-q-pow q k))

-- Both halves of the raised product.
--
-- 抬高之积的两半。
row-term-mul-q-bab : (q r : ℚ) (n k : ℕ)
                   → (embed (bc n k) * powQ q k) * (q * powQ r (n ∸ k))
                     ≡ (embed (bc n k) * (powQ q k * q)) * powQ r (n ∸ k)
row-term-mul-q-bab q r n k =
  trans (row-term-mul-q-b1 q r n k) (row-term-mul-q-b2 q r n k)

-- The raised exponent is read at the successor index.
--
-- 抬高的指数按后继指标读出。
row-term-mul-q-b : (q r : ℚ) (n k : ℕ)
                 → (embed (bc n k) * powQ q k) * (q * powQ r (n ∸ k))
                   ≡ (embed (bc n k) * powQ q (suc k)) * powQ r (n ∸ k)
row-term-mul-q-b q r n k =
  trans (row-term-mul-q-bab q r n k) (row-term-mul-q-b3 q r n k)

-- The summand absorbs the first factor.
--
-- 被加项吸收第一因子。
row-term-mul-q : (q r : ℚ) (n k : ℕ)
               → row-term q r n k * q
                 ≡ (embed (bc n k) * powQ q (suc k)) * powQ r (n ∸ k)
row-term-mul-q q r n k =
  trans (row-term-mul-q-a q r n k) (row-term-mul-q-b q r n k)

-- Each summand absorbs the first factor.
--
-- 每个被加项吸收第一因子。
row-mul-q-b : (q r : ℚ) (n : ℕ)
            → nsumQ (λ k → row-term q r n k * q) (suc n)
              ≡ nsumQ (λ k → (embed (bc n k) * powQ q (suc k)) * powQ r (n ∸ k)) (suc n)
row-mul-q-b q r n =
  nsumQ-cong (λ k → row-term q r n k * q)
             (λ k → (embed (bc n k) * powQ q (suc k)) * powQ r (n ∸ k))
             (suc n)
             (λ k _ → row-term-mul-q q r n k)

-- The row times its first factor is the raised first factor.
--
-- 行乘其第一因子即抬高后的第一因子。
row-mul-q : (q r : ℚ) (n : ℕ)
          → row q r n * q
            ≡ nsumQ (λ k → (embed (bc n k) * powQ q (suc k)) * powQ r (n ∸ k)) (suc n)
row-mul-q q r n = trans (row-mul-c-a q r q n) (row-mul-q-b q r n)

------------------------------------------------------------------------
-- The successor row
--
-- 后继行

-- The summand produced by the first half at a successor index.
--
-- 第一半在后继指标处给出的被加项。
rowTermA : ℚ → ℚ → ℕ → ℕ → ℚ
rowTermA q r n k = (embed (bc n k) * powQ q (suc k)) * powQ r (n ∸ k)

-- The summand produced by the second half at a successor index.
--
-- 第二半在后继指标处给出的被加项。
rowTermC : ℚ → ℚ → ℕ → ℕ → ℚ
rowTermC q r n k = (embed (bc n (suc k)) * powQ q (suc k)) * powQ r (n ∸ k)

-- The two halves of a successor summand.
--
-- 后继被加项的两半。
rowTermD : ℚ → ℚ → ℕ → ℕ → ℚ
rowTermD q r n k = rowTermA q r n k + rowTermC q r n k

-- The summand of the row that is being raised.
--
-- 被抬高的那一行的被加项。
rowTermB : ℚ → ℚ → ℕ → ℕ → ℚ
rowTermB q r n k = embed (bc n k) * powQ q k * powQ r (suc n ∸ k)

-- The embedding of zero is the rational zero.
--
-- 零的嵌入是有理零。
embed-zero : embed zero ≡ 0ℚ
embed-zero = refl

-- A raised summand reads the Pascal step of its coefficient.
--
-- 抬高的被加项读出其系数的帕斯卡步。
row-suc-term-sum : (q r : ℚ) (n k : ℕ)
                 → row-term q r (suc n) (suc k)
                   ≡ (embed (bc n k) + embed (bc n (suc k))) * powQ q (suc k)
                     * powQ r (n ∸ k)
row-suc-term-sum q r n k =
  cong (λ z → z * powQ q (suc k) * powQ r (n ∸ k))
       (embed-+-hom (bc n k) (bc n (suc k)))

-- The two embedded coefficients part into the two halves.
--
-- 两个嵌入系数分裂成两半。
row-suc-term-split : (q r : ℚ) (n k : ℕ)
                   → (embed (bc n k) + embed (bc n (suc k))) * powQ q (suc k)
                     * powQ r (n ∸ k)
                     ≡ rowTermD q r n k
row-suc-term-split q r n k =
  trans (cong (_* powQ r (n ∸ k))
              (*-distribʳ-+ (powQ q (suc k))
                            (embed (bc n k))
                            (embed (bc n (suc k)))))
        (*-distribʳ-+ (powQ r (n ∸ k))
                      (embed (bc n k) * powQ q (suc k))
                      (embed (bc n (suc k)) * powQ q (suc k)))

-- A successor summand is the two halves side by side.
--
-- 后继被加项即两半并排。
row-suc-term : (q r : ℚ) (n k : ℕ)
             → row-term q r (suc n) (suc k) ≡ rowTermD q r n k
row-suc-term q r n k =
  trans (row-suc-term-sum q r n k) (row-suc-term-split q r n k)

-- The head of the successor row is the head of the raised row.
--
-- 后继行的首项即被抬高行的首项。
row-suc-head : (q r : ℚ) (n : ℕ)
             → row-term q r (suc n) 0 ≡ rowTermB q r n 0
row-suc-head q r n =
  cong (λ z → z * powQ q 0 * powQ r (suc n ∸ 0))
       (cong embed (sym (bc-zero n)))

-- The last second-half summand vanishes.
--
-- 第二半的末项为零。
row-suc-C-embed : (q r : ℚ) (n : ℕ)
                → rowTermC q r n n
                  ≡ (embed zero * powQ q (suc n)) * powQ r (n ∸ n)
row-suc-C-embed q r n =
  cong (λ z → (z * powQ q (suc n)) * powQ r (n ∸ n))
       (cong embed (bc-succ n))

-- The embedded zero becomes the rational zero.
--
-- 嵌入零变为有理零。
row-suc-C-zero : (q r : ℚ) (n : ℕ)
               → (embed zero * powQ q (suc n)) * powQ r (n ∸ n)
                 ≡ (0ℚ * powQ q (suc n)) * powQ r (n ∸ n)
row-suc-C-zero q r n =
  cong (λ z → (z * powQ q (suc n)) * powQ r (n ∸ n)) embed-zero

-- Both replacements in sequence.
--
-- 两处替换依次相接。
row-suc-C-pair : (q r : ℚ) (n : ℕ)
               → rowTermC q r n n ≡ (0ℚ * powQ q (suc n)) * powQ r (n ∸ n)
row-suc-C-pair q r n =
  trans (row-suc-C-embed q r n) (row-suc-C-zero q r n)

-- The leading zero factor absorbs the power.
--
-- 前置零因子吸收该幂。
row-suc-C-mul : (q r : ℚ) (n : ℕ)
              → (0ℚ * powQ q (suc n)) * powQ r (n ∸ n) ≡ 0ℚ * powQ r (n ∸ n)
row-suc-C-mul q r n =
  cong (_* powQ r (n ∸ n)) (*-zeroˡ (powQ q (suc n)))

-- The trailing zero factor closes.
--
-- 末尾零因子收尾。
row-suc-C-last : (q r : ℚ) (n : ℕ)
               → 0ℚ * powQ r (n ∸ n) ≡ 0ℚ
row-suc-C-last q r n = *-zeroˡ (powQ r (n ∸ n))

-- Both closing steps in sequence.
--
-- 两步收尾依次相接。
row-suc-C-rest : (q r : ℚ) (n : ℕ)
               → (0ℚ * powQ q (suc n)) * powQ r (n ∸ n) ≡ 0ℚ
row-suc-C-rest q r n = trans (row-suc-C-mul q r n) (row-suc-C-last q r n)

-- The last second-half summand vanishes identically.
--
-- 第二半的末项恒为零。
row-suc-C : (q r : ℚ) (n : ℕ) → rowTermC q r n n ≡ 0ℚ
row-suc-C q r n = trans (row-suc-C-pair q r n) (row-suc-C-rest q r n)

-- A sum drops its vanishing last summand.
--
-- 和式丢弃为零的末项。
nsumQ-last-zero-a : (f : ℕ → ℚ) (n : ℕ) → f n ≡ 0ℚ
                  → nsumQ f (suc n) ≡ nsumQ f n + 0ℚ
nsumQ-last-zero-a f n h = cong (nsumQ f n +_) h

-- A sum drops a vanishing last summand.
--
-- 和式丢弃为零的末项。
nsumQ-last-zero : (f : ℕ → ℚ) (n : ℕ) → f n ≡ 0ℚ
                → nsumQ f (suc n) ≡ nsumQ f n
nsumQ-last-zero f n h = trans (nsumQ-last-zero-a f n h) (+-identityʳ (nsumQ f n))

-- The raised row splits at its head.
--
-- 被抬高的行在首项处劈开。
row-suc-B-head : (q r : ℚ) (n : ℕ)
               → nsumQ (rowTermB q r n) (suc n)
                 ≡ rowTermB q r n 0 + nsumQ (rowTermC q r n) n
row-suc-B-head q r n = nsumQ-head (rowTermB q r n) n

-- The successor row splits at its head.
--
-- 后继行在首项处劈开。
row-suc-L : (q r : ℚ) (n : ℕ)
          → row q r (suc n)
            ≡ row-term q r (suc n) 0 + nsumQ (rowTermD q r n) (suc n)
row-suc-L q r n =
  trans (nsumQ-head (row-term q r (suc n)) (suc n))
        (cong (row-term q r (suc n) 0 +_)
              (nsumQ-cong (λ k → row-term q r (suc n) (suc k))
                          (rowTermD q r n)
                          (suc n)
                          (λ k _ → row-suc-term q r n k)))

-- Where a middle summand goes.
--
-- 中间和式走向何处。
+-rot-mid : (a h c : ℚ) → a + (h + c) ≡ (a + c) + h
+-rot-mid a h c = trans (sym (+-assoc a h c)) (swap-mid a h c)

-- The moved summand reaches the outside.
--
-- 移动后的和式到达外侧。
+-rot : (a h c : ℚ) → a + (h + c) ≡ h + (a + c)
+-rot a h c = trans (+-rot-mid a h c) (+-comm (a + c) h)

-- The two products enter their own sums.
--
-- 两个乘积各自进入和式。
row-suc-R-a : (q r : ℚ) (n : ℕ)
            → row q r n * q + row q r n * r
              ≡ nsumQ (rowTermA q r n) (suc n) + nsumQ (rowTermB q r n) (suc n)
row-suc-R-a q r n =
  trans (cong (_+ row q r n * r) (row-mul-q q r n))
        (cong (nsumQ (rowTermA q r n) (suc n) +_) (row-mul-r q r n))

-- The raised sum splits at its head.
--
-- 被抬高的和在首项处劈开。
row-suc-R-b : (q r : ℚ) (n : ℕ)
            → nsumQ (rowTermA q r n) (suc n) + nsumQ (rowTermB q r n) (suc n)
              ≡ nsumQ (rowTermA q r n) (suc n)
                + (rowTermB q r n 0 + nsumQ (rowTermC q r n) n)
row-suc-R-b q r n =
  cong (nsumQ (rowTermA q r n) (suc n) +_) (row-suc-B-head q r n)

-- Both steps of entry and split.
--
-- 进入与劈开两步相接。
row-suc-R-ab : (q r : ℚ) (n : ℕ)
             → row q r n * q + row q r n * r
               ≡ nsumQ (rowTermA q r n) (suc n)
                 + (rowTermB q r n 0 + nsumQ (rowTermC q r n) n)
row-suc-R-ab q r n = trans (row-suc-R-a q r n) (row-suc-R-b q r n)

-- The middle summand moves outside.
--
-- 中间和式移到外侧。
row-suc-R-c : (q r : ℚ) (n : ℕ)
            → nsumQ (rowTermA q r n) (suc n)
              + (rowTermB q r n 0 + nsumQ (rowTermC q r n) n)
              ≡ rowTermB q r n 0
                + (nsumQ (rowTermA q r n) (suc n) + nsumQ (rowTermC q r n) n)
row-suc-R-c q r n =
  +-rot (nsumQ (rowTermA q r n) (suc n))
        (rowTermB q r n 0)
        (nsumQ (rowTermC q r n) n)

-- Entry, split and move.
--
-- 进入、劈开与移动。
row-suc-R-abc : (q r : ℚ) (n : ℕ)
              → row q r n * q + row q r n * r
                ≡ rowTermB q r n 0
                  + (nsumQ (rowTermA q r n) (suc n) + nsumQ (rowTermC q r n) n)
row-suc-R-abc q r n = trans (row-suc-R-ab q r n) (row-suc-R-c q r n)

-- The third sum regains its vanishing last summand.
--
-- 第三和式补回为零的末项。
row-suc-R-d : (q r : ℚ) (n : ℕ)
            → rowTermB q r n 0
              + (nsumQ (rowTermA q r n) (suc n) + nsumQ (rowTermC q r n) n)
              ≡ rowTermB q r n 0
                + (nsumQ (rowTermA q r n) (suc n) + nsumQ (rowTermC q r n) (suc n))
row-suc-R-d q r n =
  cong (rowTermB q r n 0 +_)
       (cong (nsumQ (rowTermA q r n) (suc n) +_)
             (sym (nsumQ-last-zero (rowTermC q r n) n (row-suc-C q r n))))

-- The two halves merge into the successor summands.
--
-- 两半并入后继被加项。
row-suc-R-e : (q r : ℚ) (n : ℕ)
            → rowTermB q r n 0
              + (nsumQ (rowTermA q r n) (suc n) + nsumQ (rowTermC q r n) (suc n))
              ≡ rowTermB q r n 0 + nsumQ (rowTermD q r n) (suc n)
row-suc-R-e q r n =
  cong (rowTermB q r n 0 +_)
       (sym (nsumQ-add (rowTermA q r n) (rowTermC q r n) (suc n)))

-- Both closing steps of the alignment.
--
-- 对齐的两步收尾。
row-suc-R-de : (q r : ℚ) (n : ℕ)
             → rowTermB q r n 0
               + (nsumQ (rowTermA q r n) (suc n) + nsumQ (rowTermC q r n) n)
               ≡ rowTermB q r n 0 + nsumQ (rowTermD q r n) (suc n)
row-suc-R-de q r n = trans (row-suc-R-d q r n) (row-suc-R-e q r n)

-- The raised row reassembles the row times the two factors.
--
-- 被抬高的行重组为该行乘两因子。
row-suc-R : (q r : ℚ) (n : ℕ)
          → row q r n * q + row q r n * r
            ≡ rowTermB q r n 0 + nsumQ (rowTermD q r n) (suc n)
row-suc-R q r n = trans (row-suc-R-abc q r n) (row-suc-R-de q r n)

-- Both heads meet.
--
-- 两处首项相接。
row-suc-head-sum : (q r : ℚ) (n : ℕ)
                 → row-term q r (suc n) 0 + nsumQ (rowTermD q r n) (suc n)
                   ≡ rowTermB q r n 0 + nsumQ (rowTermD q r n) (suc n)
row-suc-head-sum q r n =
  cong (_+ nsumQ (rowTermD q r n) (suc n)) (row-suc-head q r n)

-- The successor row meets the raised head.
--
-- 后继行与被抬高行的首项相接。
row-suc-a : (q r : ℚ) (n : ℕ)
          → row q r (suc n)
            ≡ rowTermB q r n 0 + nsumQ (rowTermD q r n) (suc n)
row-suc-a q r n = trans (row-suc-L q r n) (row-suc-head-sum q r n)

-- The successor row is the row times the two factors.
--
-- 后继行即该行乘上两个因子。
row-suc : (q r : ℚ) (n : ℕ)
        → row q r (suc n) ≡ row q r n * q + row q r n * r
row-suc q r n = trans (row-suc-a q r n) (sym (row-suc-R q r n))

-- The row of the next level is the row times the sum of the factors.
--
-- 下一层的行是本层行乘以两因子之和。
row-suc-add : (q r : ℚ) (n : ℕ) → row q r (suc n) ≡ row q r n * (q + r)
row-suc-add q r n = trans (row-suc q r n) (sym (*-distribˡ-+ (row q r n) q r))

------------------------------------------------------------------------
-- The binomial expansion
--
-- 二项式展开

-- The embedding of the unit is the rational unit.
--
-- 单位的嵌入是有理单位。
embed-one : embed (suc zero) ≡ 1ℚ
embed-one = refl

-- The zeroth row summand is the embedded coefficient.
--
-- 第零行被加项是嵌入后的系数。
row-term-zero-ab : (q r : ℚ)
                 → row-term q r 0 0 ≡ embed (bc 0 0)
row-term-zero-ab q r =
  trans (*-identityʳ (embed (bc 0 0) * 1ℚ))
        (*-identityʳ (embed (bc 0 0)))

-- The zeroth row summand is the rational unit.
--
-- 第零行被加项是有理单位。
row-term-zero : (q r : ℚ) → row-term q r 0 0 ≡ 1ℚ
row-term-zero q r = trans (row-term-zero-ab q r) embed-one

-- The zeroth row is the rational unit.
--
-- 第零行是有理单位。
row-zero : (q r : ℚ) → row q r 0 ≡ 1ℚ
row-zero q r = trans (+-identityˡ (row-term q r 0 0)) (row-term-zero q r)

-- The sum carries its first factor into the next row.
--
-- 和式把第一因子带进下一行。
powQ-add-binom-prev : (q r : ℚ) (n : ℕ)
                    → powQ (q + r) n ≡ row q r n
                    → powQ (q + r) (suc n) ≡ (q + r) * row q r n
powQ-add-binom-prev q r n ih =
  trans (powQ-suc (q + r) n) (cong ((q + r) *_) ih)

-- The product is commuted before distributing.
--
-- 乘积在分配前交换次序。
powQ-add-binom-first : (q r : ℚ) (n : ℕ)
                     → powQ (q + r) n ≡ row q r n
                     → powQ (q + r) (suc n) ≡ row q r n * (q + r)
powQ-add-binom-first q r n ih =
  trans (powQ-add-binom-prev q r n ih) (*-comm (q + r) (row q r n))

-- The distribution splits the product into the two rows.
--
-- 分配把乘积劈成两行。
powQ-add-binom-pair : (q r : ℚ) (n : ℕ)
                    → powQ (q + r) n ≡ row q r n
                    → powQ (q + r) (suc n) ≡ row q r n * q + row q r n * r
powQ-add-binom-pair q r n ih =
  trans (powQ-add-binom-first q r n ih) (*-distribˡ-+ (row q r n) q r)

-- The binomial expansion of a sum of two rationals.
--
-- 两个有理数之和的二项式展开。
powQ-add-binom : (q r : ℚ) (n : ℕ) → powQ (q + r) n ≡ row q r n
powQ-add-binom q r zero = sym (row-zero q r)
powQ-add-binom q r (suc n) =
  trans (powQ-add-binom-pair q r n (powQ-add-binom q r n)) (sym (row-suc q r n))

------------------------------------------------------------------------
-- Splitting a sum at the doubled index
--
-- 在双倍指标处劈开和式

-- First link: the successor pair reads as one successor over the swapped sum.
--
-- 第一段：后继对读成一次后继叠加交换后的和。
dbl-add-suc-a : (n : ℕ) → suc n +ℕ suc n ≡ suc (n +ℕ suc n)
dbl-add-suc-a n =
  trans (NP.+-suc (suc n) n) (cong suc (NP.+-comm (suc n) n))

-- The doubled index is the argument added to itself, at the successor.
--
-- 双倍指标在后续处即参数自加。
dbl-add-suc : (n : ℕ) → suc n +ℕ suc n ≡ suc (suc (n +ℕ n))
dbl-add-suc n = trans (dbl-add-suc-a n) (cong suc (NP.+-suc n n))

-- Two copies of the argument add up to the doubled index.
--
-- 参数的两份相加即为双倍指标。
dbl-add : (n : ℕ) → n +ℕ n ≡ dbl n
dbl-add zero = refl
dbl-add (suc n) = trans (dbl-add-suc n) (cong (λ z → suc (suc z)) (dbl-add n))

-- A sum up to the doubled bound splits into even and odd halves.
--
-- 到双倍界为止的和式劈成偶半与奇半。
nsumQ-dbl : (f : ℕ → ℚ) (n : ℕ)
          → nsumQ f (suc (dbl n))
            ≡ nsumQ (λ i → f (dbl i)) (suc n) + nsumQ (λ i → f (suc (dbl i))) n
nsumQ-dbl f zero = sym (+-identityʳ (0ℚ + f 0))
nsumQ-dbl f (suc n) =
  trans (cong (λ z → (z + f (suc (dbl n))) + f (suc (suc (dbl n))))
              (nsumQ-dbl f n))
        (rotate-sum (nsumQ (λ i → f (dbl i)) (suc n))
                    (nsumQ (λ i → f (suc (dbl i))) n)
                    (f (suc (dbl n)))
                    (f (suc (suc (dbl n)))))

-- The truncated difference of two doubled indices is doubled.
--
-- 两个双倍指标的截断差仍是双倍。
dbl-∸ : (i n : ℕ) → dbl n ∸ dbl i ≡ dbl (n ∸ i)
dbl-∸ zero zero = refl
dbl-∸ zero (suc n) = refl
dbl-∸ (suc i) zero = refl
dbl-∸ (suc i) (suc n) = dbl-∸ i n

-- The odd second index of a doubled level is one below the doubled difference.
--
-- 双倍层上的奇第二指标比双倍差少一。
dbl-∸-suc : (i n : ℕ) → dbl n ∸ suc (dbl i) ≡ dbl (n ∸ i) ∸ suc zero
dbl-∸-suc zero zero = refl
dbl-∸-suc zero (suc n) = refl
dbl-∸-suc (suc i) zero = refl
dbl-∸-suc (suc i) (suc n) = dbl-∸-suc i n

-- A positive difference drops the subtracted index to successor form.
--
-- 正差值把被减指标下沉到后继形。
∸-suc-pos : (k n : ℕ) → k < n → n ∸ k ≡ suc (n ∸ suc k)
∸-suc-pos zero zero b = ⊥-elim (NP.<-asym b b)
∸-suc-pos zero (suc n) _ = refl
∸-suc-pos (suc k) zero b = ⊥-elim (NP.<-asym b (s≤s z≤n))
∸-suc-pos (suc k) (suc n) b = ∸-suc-pos k n (NP.≤-pred b)

-- The odd second index is a successor of the doubled positive difference.
--
-- 奇第二指标是正双倍差的后继。
dbl-suc-∸ : (i n : ℕ) → i < n → dbl (n ∸ i) ∸ suc zero ≡ suc (dbl (n ∸ suc i))
dbl-suc-∸ i n b = cong (λ z → dbl z ∸ suc zero) (∸-suc-pos i n b)
