------------------------------------------------------------------------
-- Convolution coefficients against the embedded factorial
--
-- 卷积系数与嵌入阶乘
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosConv where

open import Data.Nat as NP using (ℕ; zero; suc; _∸_; _≤_; z≤n)
import Data.Nat.Properties as NPr
open import Data.Rational using (ℚ; 1ℚ; _+_; _*_; 1/_; NonZero)
open import Data.Rational.Properties using
  (*-assoc; *-comm; *-identityʳ; *-inverseʳ; *-zeroˡ; *-distribʳ-+; +-identityˡ
  ; pos⇒nonZero; pos*pos⇒pos)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂)

open import Real using (embed; embed-*-hom; embed-+-hom)
open import Real.Interval.Exp.Factorial using (prod; prod-pos; prod-nonZero)
open import Real.Interval.Rational using (recip-*-hom)
open import Real.Interval.Trig.Fac using (nfac)
open import Real.Interval.Trig.ParitySum using (bc; dbl; nsum; E)
open import Real.Interval.Trig.Split using (fac-split; ∸-decomp)
open import Real.Interval.Trig.Coeff using (coef; prod-nfac; nsumQ; conv)

------------------------------------------------------------------------
-- The doubled index
--
-- 双倍指标

-- The doubled index splits at any addend.
--
-- 双倍指标在任意加项处切分。
dbl-add : (a b : ℕ) → dbl (a NP.+ b) ≡ dbl a NP.+ dbl b
dbl-add zero b = refl
dbl-add (suc a) b = cong (λ z → suc (suc z)) (dbl-add a b)

-- The truncated difference balances the subtracted index.
--
-- 截断差与减数配平。
dbl-swap : (i n : ℕ) → i NP.≤ n → dbl (n ∸ i) NP.+ dbl i ≡ dbl n
dbl-swap i n b =
  trans (sym (dbl-add (n ∸ i) i)) (sym (cong dbl (∸-decomp n i b)))

-- The two distances add up to the doubled index.
--
-- 两段距离相加得到双倍指标。
dbl-idx : (i n : ℕ) → i NP.≤ n → dbl i NP.+ dbl (n ∸ i) ≡ dbl n
dbl-idx i n b = trans (NPr.+-comm (dbl i) (dbl (n ∸ i))) (dbl-swap i n b)

-- First link of the split: the factorial moves onto the doubled index.
--
-- 切分第一段：阶乘搬到加倍指标上。
row-split-a : (i n : ℕ) (b : i NP.≤ n)
            → nfac (dbl n)
              ≡ bc (dbl i NP.+ dbl (n ∸ i)) (dbl i) NP.* nfac (dbl i)
                NP.* nfac (dbl (n ∸ i))
row-split-a i n b =
  trans (sym (cong nfac (dbl-idx i n b))) (fac-split (dbl i) (dbl (n ∸ i)))

-- Second link of the split: the index reads back as the doubled bound.
--
-- 切分第二段：指标读回为加倍后的界。
row-split-b : (i n : ℕ) (b : i NP.≤ n)
            → bc (dbl i NP.+ dbl (n ∸ i)) (dbl i) NP.* nfac (dbl i)
              NP.* nfac (dbl (n ∸ i))
              ≡ bc (dbl n) (dbl i) NP.* nfac (dbl i) NP.* nfac (dbl (n ∸ i))
row-split-b i n b =
  cong (λ J → bc J (dbl i) NP.* nfac (dbl i) NP.* nfac (dbl (n ∸ i)))
       (dbl-idx i n b)

-- The embedded factorial splits at a bounded index.
--
-- 嵌入阶乘在有界指标处切分。
row-split : (i n : ℕ) (b : i NP.≤ n)
          → nfac (dbl n) ≡ bc (dbl n) (dbl i) NP.* nfac (dbl i) NP.* nfac (dbl (n ∸ i))
row-split i n b = trans (row-split-a i n b) (row-split-b i n b)

-- First link: the embedding enters the split product.
--
-- 第一段：嵌入进入切分之积。
row-embed-a : (i n : ℕ) (b : i NP.≤ n)
            → embed (nfac (dbl n))
              ≡ embed (bc (dbl n) (dbl i) NP.* nfac (dbl i))
                * embed (nfac (dbl (n ∸ i)))
row-embed-a i n b =
  trans (cong embed (row-split i n b))
        (embed-*-hom (bc (dbl n) (dbl i) NP.* nfac (dbl i))
                     (nfac (dbl (n ∸ i))))

-- Second link: the head product is embedded factorwise.
--
-- 第二段：首因子逐项嵌入。
row-embed-b : (i n : ℕ) (b : i NP.≤ n)
            → embed (bc (dbl n) (dbl i) NP.* nfac (dbl i)) * embed (nfac (dbl (n ∸ i)))
              ≡ embed (bc (dbl n) (dbl i)) * embed (nfac (dbl i))
                * embed (nfac (dbl (n ∸ i)))
row-embed-b i n b =
  cong (_* embed (nfac (dbl (n ∸ i))))
       (embed-*-hom (bc (dbl n) (dbl i)) (nfac (dbl i)))

-- Splitting passes through the embedding.
--
-- 切分透过嵌入搬运。
row-embed : (i n : ℕ) (b : i NP.≤ n)
          → embed (nfac (dbl n))
            ≡ embed (bc (dbl n) (dbl i)) * embed (nfac (dbl i))
              * embed (nfac (dbl (n ∸ i)))
row-embed i n b = trans (row-embed-a i n b) (row-embed-b i n b)

------------------------------------------------------------------------
-- The factorial of the doubled index
--
-- 双倍指标的阶乘

-- A product of two rational factorials never vanishes.
--
-- 两个有理阶乘之积不为零。
prod-mul-nonZero : (a b : ℕ) → NonZero (prod a * prod b)
prod-mul-nonZero a b =
  pos⇒nonZero (prod a * prod b)
    ⦃ pos*pos⇒pos (prod a) ⦃ prod-pos a ⦄ (prod b) ⦃ prod-pos b ⦄ ⦄

-- The embedded factorial reaches the ordered pair.
--
-- 嵌入阶乘到达有序对。
ps-1 : (i n : ℕ) (b : i NP.≤ n)
     → prod (dbl n)
       ≡ (embed (bc (dbl n) (dbl i)) * embed (nfac (dbl i)))
         * embed (nfac (dbl (n ∸ i)))
ps-1 i n b = trans (prod-nfac (dbl n)) (row-embed i n b)

-- The first embedded factorial is the first rational factorial.
--
-- 首个嵌入阶乘就是首个有理阶乘。
ps-2 : (i n : ℕ) (b : i NP.≤ n)
     → (embed (bc (dbl n) (dbl i)) * embed (nfac (dbl i)))
       * embed (nfac (dbl (n ∸ i)))
       ≡ (embed (bc (dbl n) (dbl i)) * prod (dbl i))
         * embed (nfac (dbl (n ∸ i)))
ps-2 i n b =
  cong (λ z → (embed (bc (dbl n) (dbl i)) * z)
              * embed (nfac (dbl (n ∸ i))))
       (sym (prod-nfac (dbl i)))

-- The second embedded factorial is the second rational factorial.
--
-- 第二个嵌入阶乘就是第二个有理阶乘。
ps-3 : (i n : ℕ) (b : i NP.≤ n)
     → (embed (bc (dbl n) (dbl i)) * prod (dbl i))
       * embed (nfac (dbl (n ∸ i)))
       ≡ (embed (bc (dbl n) (dbl i)) * prod (dbl i)) * prod (dbl (n ∸ i))
ps-3 i n b =
  cong (λ z → (embed (bc (dbl n) (dbl i)) * prod (dbl i)) * z)
       (sym (prod-nfac (dbl (n ∸ i))))

-- The ordered pair reassociates under the binomial factor.
--
-- 有序对在二项式因子下重新结合。
ps-4 : (i n : ℕ)
     → (embed (bc (dbl n) (dbl i)) * prod (dbl i)) * prod (dbl (n ∸ i))
       ≡ embed (bc (dbl n) (dbl i)) * (prod (dbl i) * prod (dbl (n ∸ i)))
ps-4 i n =
  *-assoc (embed (bc (dbl n) (dbl i))) (prod (dbl i)) (prod (dbl (n ∸ i)))

-- The factorial of the doubled index in ordered form.
--
-- 双倍指标的阶乘，写成有序形式。
ps-12 : (i n : ℕ) (b : i NP.≤ n)
      → prod (dbl n)
        ≡ (embed (bc (dbl n) (dbl i)) * prod (dbl i))
          * embed (nfac (dbl (n ∸ i)))
ps-12 i n b = trans (ps-1 i n b) (ps-2 i n b)

-- The split stops one regrouping before the ordered form.
--
-- 切分停在有序形式之前一次重排。
prod-split-a : (i n : ℕ) (b : i NP.≤ n)
             → prod (dbl n)
               ≡ (embed (bc (dbl n) (dbl i)) * prod (dbl i))
                 * prod (dbl (n ∸ i))
prod-split-a i n b = trans (ps-12 i n b) (ps-3 i n b)

-- The rational factorial reaches the ordered form.
--
-- 有理阶乘到达有序形式。
prod-split : (i n : ℕ) (b : i NP.≤ n)
           → prod (dbl n)
             ≡ embed (bc (dbl n) (dbl i)) * (prod (dbl i) * prod (dbl (n ∸ i)))
prod-split i n b = trans (prod-split-a i n b) (ps-4 i n)

------------------------------------------------------------------------
-- Cancelling a pair of reciprocals
--
-- 消去一对倒数

-- A pair of reciprocals against its own product, read backwards.
--
-- 一对倒数与其自身乘积，反向读取。
pair-swap : (a b c : ℚ) ⦃ na : NonZero a ⦄ ⦃ nb : NonZero b ⦄
            ⦃ nab : NonZero (a * b) ⦄
          → (1/ a * 1/ b) * (c * (a * b)) ≡ (c * (a * b)) * (1/ (a * b))
pair-swap a b c =
  trans (cong (_* (c * (a * b))) (sym (recip-*-hom a b)))
        (*-comm (1/ (a * b)) (c * (a * b)))

-- The trailing reciprocal passes into the right factor.
--
-- 尾部的倒数移入右侧因子。
pair-drop : (a b c : ℚ) ⦃ nab : NonZero (a * b) ⦄
          → (c * (a * b)) * (1/ (a * b)) ≡ c * ((a * b) * (1/ (a * b)))
pair-drop a b c = *-assoc c (a * b) (1/ (a * b))

-- The reciprocal of the pair cancels the pair.
--
-- 对的倒数消去该对。
pair-one : (a b c : ℚ) ⦃ nab : NonZero (a * b) ⦄
         → (c * (a * b)) * (1/ (a * b)) ≡ c * 1ℚ
pair-one a b c =
  trans (pair-drop a b c) (cong (c *_) (*-inverseʳ (a * b)))

-- The unit on the right disappears.
--
-- 右侧的单位消失。
pair-mid : (a b c : ℚ) ⦃ nab : NonZero (a * b) ⦄
         → (c * (a * b)) * (1/ (a * b)) ≡ c
pair-mid a b c = trans (pair-one a b c) (*-identityʳ c)

-- A pair of reciprocals cancels its own product.
--
-- 一对倒数消去自身乘积。
pair-cancel : (a b c : ℚ) ⦃ na : NonZero a ⦄ ⦃ nb : NonZero b ⦄
              ⦃ nab : NonZero (a * b) ⦄
            → (1/ a * 1/ b) * (c * (a * b)) ≡ c
pair-cancel a b c = trans (pair-swap a b c) (pair-mid a b c)

------------------------------------------------------------------------
-- The convolution term
--
-- 卷积项

-- The convolution term at a bounded index.
--
-- 有界指标处的卷积项。
coef-term : (i n : ℕ) (b : i NP.≤ n)
          → coef (dbl i) (dbl (n ∸ i)) * prod (dbl n)
            ≡ embed (bc (dbl n) (dbl i))
coef-term i n b =
  trans (cong (λ z → coef (dbl i) (dbl (n ∸ i)) * z) (prod-split i n b))
        (pair-cancel (prod (dbl i)) (prod (dbl (n ∸ i)))
                     (embed (bc (dbl n) (dbl i)))
                     ⦃ prod-nonZero (dbl i) ⦄
                     ⦃ prod-nonZero (dbl (n ∸ i)) ⦄
                     ⦃ prod-mul-nonZero (dbl i) (dbl (n ∸ i)) ⦄)

------------------------------------------------------------------------
-- Sum level
--
-- 和式层

-- A bound below an index also bounds it below the successor.
--
-- 指标在小界之下时也在其后继之下。
≤-wk : (i n : ℕ) → i NP.≤ n → i NP.≤ suc n
≤-wk i n b = NPr.≤-trans b (NPr.n≤1+n n)

-- The bounded sum carries the index bound as an explicit argument.
--
-- 带界求和把指标界作为显式参数携带。
nsumQb : (n : ℕ) → ((i : ℕ) → i NP.≤ n → ℚ) → ℚ
nsumQb zero f = f zero z≤n
nsumQb (suc n) f = nsumQb n (λ i b → f i (≤-wk i n b)) + f (suc n) NPr.≤-refl

-- Ignoring the bound, the bounded sum is the plain sum.
--
-- 忽略界时带界求和等于普通求和。
bq-erase : (f : ℕ → ℚ) (n : ℕ) → nsumQb n (λ i _ → f i) ≡ nsumQ f (suc n)
bq-erase f zero = sym (+-identityˡ (f zero))
bq-erase f (suc n) = cong (λ z → z + f (suc n)) (bq-erase f n)

-- The bounded sum respects pointwise equality.
--
-- 逐点相等时带界求和相等。
bq-cong : (n : ℕ) (f g : (i : ℕ) → i NP.≤ n → ℚ)
        → ((i : ℕ) (b : i NP.≤ n) → f i b ≡ g i b)
        → nsumQb n f ≡ nsumQb n g
bq-cong zero f g h = h zero z≤n
bq-cong (suc n) f g h =
  cong₂ _+_ (bq-cong n (λ i b → f i (≤-wk i n b))
                       (λ i b → g i (≤-wk i n b))
                       (λ i b → h i (≤-wk i n b)))
          (h (suc n) NPr.≤-refl)

-- Multiplication on the right distributes over the sum.
--
-- 右乘对和式分配。
sum-mul : (f : ℕ → ℚ) (c : ℚ) (k : ℕ) → nsumQ f k * c ≡ nsumQ (λ i → f i * c) k
sum-mul f c zero = *-zeroˡ c
sum-mul f c (suc k) =
  trans (*-distribʳ-+ c (nsumQ f k) (f k))
        (cong (λ z → z + f k * c) (sum-mul f c k))

-- The embedding preserves finite sums.
--
-- 嵌入保持有限和。
sum-embed : (h : ℕ → ℕ) (k : ℕ) → embed (nsum h k) ≡ nsumQ (λ i → embed (h i)) k
sum-embed h zero = refl
sum-embed h (suc k) =
  trans (embed-+-hom (nsum h k) (h k))
        (cong (λ z → z + embed (h k)) (sum-embed h k))

-- First link of the transported sum identity.
--
-- 搬运后和式等式的第一段。
conv-eq-part1 : (n : ℕ)
              → conv n * prod (dbl n)
                ≡ nsumQb n (λ i _ → coef (dbl i) (dbl (n ∸ i)) * prod (dbl n))
conv-eq-part1 n =
  trans (sum-mul (λ i → coef (dbl i) (dbl (n ∸ i))) (prod (dbl n)) (suc n))
        (sym (bq-erase (λ i → coef (dbl i) (dbl (n ∸ i)) * prod (dbl n)) n))

-- Second link: the summands move onto the embedded binomials.
--
-- 第二段：被加项搬到嵌入二项式上。
conv-eq-part2 : (n : ℕ)
              → nsumQb n (λ i _ → coef (dbl i) (dbl (n ∸ i)) * prod (dbl n))
                ≡ nsumQb n (λ i _ → embed (bc (dbl n) (dbl i)))
conv-eq-part2 n = bq-cong n (λ i _ → coef (dbl i) (dbl (n ∸ i)) * prod (dbl n))
                            (λ i _ → embed (bc (dbl n) (dbl i)))
                            (λ i b → coef-term i n b)

-- Third link: the bounded sum folds back into the plain sum.
--
-- 第三段：带界求和折回普通求和。
conv-eq-part3 : (n : ℕ)
              → nsumQb n (λ i _ → embed (bc (dbl n) (dbl i))) ≡ embed (E n)
conv-eq-part3 n =
  trans (bq-erase (λ i → embed (bc (dbl n) (dbl i))) n)
        (sym (sum-embed (λ i → bc (dbl n) (dbl i)) (suc n)))

-- The first two links of the transported identity.
--
-- 搬运等式的头两段。
conv-prod-a : (n : ℕ)
            → conv n * prod (dbl n)
              ≡ nsumQb n (λ i _ → embed (bc (dbl n) (dbl i)))
conv-prod-a n = trans (conv-eq-part1 n) (conv-eq-part2 n)

-- The convolution sum times the factorial is the embedded even sum.
--
-- 卷积和乘以阶乘等于偶数和的嵌入。
conv-prod : (n : ℕ) → conv n * prod (dbl n) ≡ embed (E n)
conv-prod n = trans (conv-prod-a n) (conv-eq-part3 n)
