------------------------------------------------------------------------
-- Splitting a factorial at a binomial index
--
-- 在二项式指标处切分阶乘
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.Split where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; s≤s)
open import Data.Nat.Properties using
  (+-assoc; +-comm; +-suc; +-identityʳ; *-assoc; *-comm; *-distribʳ-+
  ; *-distribˡ-+; *-suc; *-zeroˡ; *-identityˡ; *-identityʳ; ≤-pred; ≤-reflexive
  ; ≤-trans; n≤1+n; <-cmp)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Real.Interval.Trig.ParitySum using (bc; bc-zero; bc-succ; bc-over)
open import Real.Interval.Trig.Fac using (nfac; bc-one; sub-step)

------------------------------------------------------------------------
-- Subtraction bookkeeping
--
-- 减法记账

-- Adding the subtracted part back recovers the original.
--
-- 把减去的部分加回来即得原数。
∸-add : (m n : ℕ) → (m + n) ∸ m ≡ n
∸-add zero n = refl
∸-add (suc m) n = ∸-add m n

-- Below the bound the truncated difference plus the subtrahend is the minuend.
--
-- 在界内，截断差加回减数即被减数。
∸-decomp : (m n : ℕ) → n ≤ m → m ≡ (m ∸ n) + n
∸-decomp zero zero p = refl
∸-decomp zero (suc n) ()
∸-decomp (suc m) zero p = sym (cong suc (+-identityʳ m))
∸-decomp (suc m) (suc n) p =
  trans (cong suc (∸-decomp m n (≤-pred p))) (sym (+-suc (m ∸ n) n))

-- The truncated difference plus the subtrahend is a successor block.
--
-- 截断差加回减数后写成后继块。
zb-b : (J k : ℕ) → (k ∸ suc J) + suc J ≡ suc (J + (k ∸ suc J))
zb-b J k = trans (+-suc (k ∸ suc J) J) (cong suc (+-comm (k ∸ suc J) J))

-- Beyond the bound the minuend reads as the row index plus a gap.
--
-- 越界后被减数读成行指标加缺口。
zb-c : (J k : ℕ) → J < k → k ≡ suc (J + (k ∸ suc J))
zb-c J k ltk = trans (∸-decomp k (suc J) ltk) (zb-b J k)

-- Beyond the row index every binomial entry vanishes.
--
-- 越过行指标后二项式项全为零。
bc-zero-beyond : (J k : ℕ) → J < k → bc J k ≡ 0
bc-zero-beyond J k ltk =
  subst (λ z → bc J z ≡ 0) (sym (zb-c J k ltk)) (bc-over J (k ∸ suc J))

------------------------------------------------------------------------
-- Vanishing products
--
-- 消失的乘积

-- A product with a vanishing factor vanishes.
--
-- 因子为零的乘积为零。
zero-mul : (a b : ℕ) → a ≡ 0 → a * b ≡ 0
zero-mul a b h = trans (cong (λ z → z * b) h) (*-zeroˡ b)

-- A sum of vanishing terms vanishes.
--
-- 两个消失项之和为零。
zero-sum : (a b : ℕ) → a ≡ 0 → b ≡ 0 → a + b ≡ 0
zero-sum a b ha hb = trans (cong₂ _+_ ha hb) refl

------------------------------------------------------------------------
-- The multiplicative Pascal gap
--
-- 乘性的帕斯卡缺口

-- Below the diagonal the gap identity degenerates to zero on both sides.
--
-- 在次对角线以下，缺口恒等式两侧同为零。
gap-zero-l : (J m : ℕ) → J ≤ m → bc J (suc m) * (J ∸ m) ≡ 0
gap-zero-l J m p =
  zero-mul (bc J (suc m)) (J ∸ m) (bc-zero-beyond J (suc m) (s≤s p))

-- The same degeneration on the right-hand side.
--
-- 同一退化在右侧的形态。
gap-zero-r : (J m : ℕ) → J ≤ m
           → bc J (suc m) + bc J (suc m) * (J ∸ suc m) ≡ 0
gap-zero-r J m p =
  zero-sum (bc J (suc m)) (bc J (suc m) * (J ∸ suc m))
    (bc-zero-beyond J (suc m) (s≤s p))
    (zero-mul (bc J (suc m)) (J ∸ suc m) (bc-zero-beyond J (suc m) (s≤s p)))

-- The same factor identity, read by trichotomy of the row index.
--
-- 同一因子恒等式，按行指标的三分法读出。
gap-tri : (J m : ℕ) → Tri (J < suc m) (J ≡ suc m) (suc m < J)
        → bc J (suc m) * (J ∸ m)
          ≡ bc J (suc m) + bc J (suc m) * (J ∸ suc m)
gap-tri J m (tri< a _ _) =
  trans (gap-zero-l J m (≤-pred a)) (sym (gap-zero-r J m (≤-pred a)))
gap-tri J m (tri≈ _ e _) =
  trans (cong (λ z → bc J (suc m) * z) (sub-step J m (≤-reflexive (sym e))))
        (*-suc (bc J (suc m)) (J ∸ suc m))
gap-tri J m (tri> _ _ c) =
  trans (cong (λ z → bc J (suc m) * z)
               (sub-step J m (≤-trans (n≤1+n (suc m)) c)))
        (*-suc (bc J (suc m)) (J ∸ suc m))

-- The gap factor equals the predecessor gap plus the entry itself.
--
-- 缺口因子等于前一缺口加上该项本身。
gap-factor : (J m : ℕ)
           → bc J (suc m) * (J ∸ m)
             ≡ bc J (suc m) + bc J (suc m) * (J ∸ suc m)
gap-factor J m = gap-tri J m (<-cmp J (suc m))

------------------------------------------------------------------------
-- The unconditional gap identity
--
-- 无条件的缺口恒等式

-- Shifting the index up multiplies the entry by the remaining distance.
--
-- 指标上移一格使该项乘以剩余距离。
gap-base-l : (J : ℕ) → bc J (suc zero) * suc zero ≡ J
gap-base-l J = trans (cong (λ z → z * suc zero) (bc-one J)) (*-identityʳ J)

-- The right-hand side of the base case reads the same.
--
-- 基情形的右侧读出同一个数。
gap-base-r : (J : ℕ) → bc J zero * J ≡ J
gap-base-r J = trans (cong (λ z → z * J) (bc-zero J)) (*-identityˡ J)

-- The Pascal row unfolds into the two preceding entries.
--
-- 帕斯卡行展开为前两个项。
xpand : (J2 m : ℕ)
      → bc (suc J2) (suc (suc m)) * suc (suc m)
        ≡ (bc J2 (suc m) + bc J2 (suc (suc m))) * suc (suc m)
xpand J2 m = refl

-- The unfolded row distributes over the factor.
--
-- 展开后的行对因子分配。
row-dist : (J2 m : ℕ)
         → (bc J2 (suc m) + bc J2 (suc (suc m))) * suc (suc m)
           ≡ bc J2 (suc m) * suc (suc m) + bc J2 (suc (suc m)) * suc (suc m)
row-dist J2 m =
  *-distribʳ-+ (suc (suc m)) (bc J2 (suc m)) (bc J2 (suc (suc m)))

-- One more successor factor splits off the entry itself.
--
-- 再取一个后继因子即分离出该项本身。
suc-split : (a m : ℕ) → a * suc (suc m) ≡ a * suc m + a
suc-split a m = trans (*-suc a (suc m)) (+-comm a (a * suc m))

-- Two rewritten summands add up to the rewritten sum.
--
-- 两个改写后的加数相加得改写后的和。
pair-sum : (u v w z : ℕ) → u ≡ w → v ≡ z → u + v ≡ w + z
pair-sum u v w z hu hv = trans (cong₂ _+_ hu hv) refl

-- The row sums regroup into the predecessor row plus the recoupled tail.
--
-- 行和重组为前一行加重新配对的尾项。
row-pair : (J2 m : ℕ)
           (h1 : bc J2 (suc m) * suc (suc m)
                 ≡ bc J2 (suc m) * suc m + bc J2 (suc m))
           (h2 : bc J2 (suc (suc m)) * suc (suc m)
                 ≡ bc J2 (suc m) * (J2 ∸ suc m))
         → bc J2 (suc m) * suc (suc m) + bc J2 (suc (suc m)) * suc (suc m)
           ≡ (bc J2 (suc m) * suc m + bc J2 (suc m))
             + bc J2 (suc m) * (J2 ∸ suc m)
row-pair J2 m h1 h2 = pair-sum _ _ _ _ h1 h2

-- The gap hypothesis rewrites the leading summand.
--
-- 缺口假设改写首个加数。
row-head : (J2 m : ℕ)
           (IH0 : bc J2 (suc m) * suc m ≡ bc J2 m * (J2 ∸ m))
         → bc J2 (suc m) * suc m + bc J2 (suc m)
           ≡ bc J2 m * (J2 ∸ m) + bc J2 (suc m)
row-head J2 m IH0 = cong (λ z → z + bc J2 (suc m)) IH0

-- The rewritten leading summand carries the whole bracket.
--
-- 改写后的首加数带动整个括号。
row-shift : (J2 m : ℕ)
            (IH0 : bc J2 (suc m) * suc m ≡ bc J2 m * (J2 ∸ m))
          → (bc J2 (suc m) * suc m + bc J2 (suc m))
              + bc J2 (suc m) * (J2 ∸ suc m)
            ≡ (bc J2 m * (J2 ∸ m) + bc J2 (suc m))
              + bc J2 (suc m) * (J2 ∸ suc m)
row-shift J2 m IH0 =
  cong (λ z → z + bc J2 (suc m) * (J2 ∸ suc m)) (row-head J2 m IH0)

-- The bracket reassociates to the right.
--
-- 括号向右重新结合。
row-assoc : (J2 m : ℕ)
            (IH0 : bc J2 (suc m) * suc m ≡ bc J2 m * (J2 ∸ m))
          → (bc J2 (suc m) * suc m + bc J2 (suc m))
              + bc J2 (suc m) * (J2 ∸ suc m)
            ≡ bc J2 m * (J2 ∸ m)
              + (bc J2 (suc m) + bc J2 (suc m) * (J2 ∸ suc m))
row-assoc J2 m IH0 =
  trans (row-shift J2 m IH0)
        (+-assoc (bc J2 m * (J2 ∸ m)) (bc J2 (suc m))
                 (bc J2 (suc m) * (J2 ∸ suc m)))

-- The gap factor collapses the trailing bracket.
--
-- 缺口因子把尾括号压回单项。
row-close : (J2 m : ℕ)
          → bc J2 m * (J2 ∸ m)
            + (bc J2 (suc m) + bc J2 (suc m) * (J2 ∸ suc m))
            ≡ bc J2 m * (J2 ∸ m) + bc J2 (suc m) * (J2 ∸ m)
row-close J2 m =
  cong (bc J2 m * (J2 ∸ m) +_) (sym (gap-factor J2 m))

-- The two trailing products merge into a single product.
--
-- 两个尾乘积并作单项乘积。
row-merge : (J2 m : ℕ)
          → bc J2 m * (J2 ∸ m) + bc J2 (suc m) * (J2 ∸ m)
            ≡ (bc J2 m + bc J2 (suc m)) * (J2 ∸ m)
row-merge J2 m =
  sym (*-distribʳ-+ (J2 ∸ m) (bc J2 m) (bc J2 (suc m)))

-- The merged row reads as the successor row.
--
-- 合并后的行读成后继行。
row-read : (J2 m : ℕ)
         → bc (suc J2) (suc m) * (J2 ∸ m)
           ≡ (bc J2 m + bc J2 (suc m)) * (J2 ∸ m)
row-read J2 m = refl

-- The two closing steps in one block.
--
-- 两个收尾步骤合成一块。
row-tail : (J2 m : ℕ)
         → bc J2 m * (J2 ∸ m)
           + (bc J2 (suc m) + bc J2 (suc m) * (J2 ∸ suc m))
           ≡ (bc J2 m + bc J2 (suc m)) * (J2 ∸ m)
row-tail J2 m = trans (row-close J2 m) (row-merge J2 m)

------------------------------------------------------------------------
-- Assembling the step
--
-- 组装步进

-- The successor row is the predecessor row up to the bound.
--
-- 后继行在界内即前一行。
row-open : (J2 m : ℕ)
         → bc (suc J2) (suc (suc m)) * suc (suc m)
           ≡ bc J2 (suc m) * suc (suc m) + bc J2 (suc (suc m)) * suc (suc m)
row-open J2 m = trans (xpand J2 m) (row-dist J2 m)

-- The half of the chain that only uses the factor split.
--
-- 只用因子分裂的那半条链。
row-top : (J2 m : ℕ)
          (IH1 : bc J2 (suc (suc m)) * suc (suc m)
                 ≡ bc J2 (suc m) * (J2 ∸ suc m))
        → bc (suc J2) (suc (suc m)) * suc (suc m)
          ≡ (bc J2 (suc m) * suc m + bc J2 (suc m))
            + bc J2 (suc m) * (J2 ∸ suc m)
row-top J2 m IH1 =
  trans (row-open J2 m) (row-pair J2 m (suc-split (bc J2 (suc m)) m) IH1)

-- The other half closes the bracket.
--
-- 另一半把括号收掉。
row-bot : (J2 m : ℕ)
          (IH0 : bc J2 (suc m) * suc m ≡ bc J2 m * (J2 ∸ m))
        → (bc J2 (suc m) * suc m + bc J2 (suc m))
            + bc J2 (suc m) * (J2 ∸ suc m)
          ≡ (bc J2 m + bc J2 (suc m)) * (J2 ∸ m)
row-bot J2 m IH0 = trans (row-assoc J2 m IH0) (row-tail J2 m)

-- The two halves meet at the merged row.
--
-- 两半在合并后的行相遇。
u-mid : (J2 m : ℕ)
        (IH0 : bc J2 (suc m) * suc m ≡ bc J2 m * (J2 ∸ m))
        (IH1 : bc J2 (suc (suc m)) * suc (suc m)
               ≡ bc J2 (suc m) * (J2 ∸ suc m))
      → bc (suc J2) (suc (suc m)) * suc (suc m)
        ≡ (bc J2 m + bc J2 (suc m)) * (J2 ∸ m)
u-mid J2 m IH0 IH1 = trans (row-top J2 m IH1) (row-bot J2 m IH0)

-- The step of the gap identity at both indices shifted.
--
-- 两个指标同时上移的缺口步进。
u-step : (J2 m : ℕ)
         (IH0 : bc J2 (suc m) * suc m ≡ bc J2 m * (J2 ∸ m))
         (IH1 : bc J2 (suc (suc m)) * suc (suc m)
                ≡ bc J2 (suc m) * (J2 ∸ suc m))
       → bc (suc J2) (suc (suc m)) * suc (suc m)
         ≡ bc (suc J2) (suc m) * (J2 ∸ m)
u-step J2 m IH0 IH1 = trans (u-mid J2 m IH0 IH1) (sym (row-read J2 m))

------------------------------------------------------------------------
-- The unconditional gap identity
--
-- 无条件的缺口恒等式

-- The gap identity holds without any bound.
--
-- 缺口恒等式无需任何界。
bc-mul : (J m : ℕ) → bc J (suc m) * suc m ≡ bc J m * (J ∸ m)
bc-mul zero zero = refl
bc-mul zero (suc m) = refl
bc-mul (suc J2) zero = trans (gap-base-l (suc J2)) (sym (gap-base-r (suc J2)))
bc-mul (suc J2) (suc m) = u-step J2 m (bc-mul J2 m) (bc-mul J2 (suc m))

------------------------------------------------------------------------
-- Splitting the embedded factorial
--
-- 切分嵌入阶乘

-- The successor factor of the row reads as the distance.
--
-- 行的后继因子读出为距离。
core-mid : (m' n : ℕ)
         → bc (m' + n) (suc m') * suc m' ≡ bc (m' + n) m' * n
core-mid m' n =
  trans (bc-mul (m' + n) m') (cong (bc (m' + n) m' *_) (∸-add m' n))

-- The row unfolding distributes the successor index.
--
-- 行展开把后继指标分配出去。
core-c1 : (m' n : ℕ)
        → bc (m' + n) m' * suc (m' + n)
          ≡ bc (m' + n) m' * suc m' + bc (m' + n) m' * n
core-c1 m' n = *-distribˡ-+ (bc (m' + n) m') (suc m') n

-- The predecessor entry is replaced by the successor entry.
--
-- 前一项被后继项替换。
core-c2 : (m' n : ℕ)
        → bc (m' + n) m' * suc m' + bc (m' + n) m' * n
          ≡ bc (m' + n) m' * suc m' + bc (m' + n) (suc m') * suc m'
core-c2 m' n =
  cong (λ z → bc (m' + n) m' * suc m' + z) (sym (core-mid m' n))

-- The two entries merge into the successor row.
--
-- 两项并作后继行。
core-c3 : (m' n : ℕ)
        → bc (m' + n) m' * suc m' + bc (m' + n) (suc m') * suc m'
          ≡ (bc (m' + n) m' + bc (m' + n) (suc m')) * suc m'
core-c3 m' n =
  sym (*-distribʳ-+ (suc m') (bc (m' + n) m') (bc (m' + n) (suc m')))

-- The row unfolding in one block.
--
-- 行展开合成一块。
core-12 : (m' n : ℕ)
        → bc (m' + n) m' * suc (m' + n)
          ≡ bc (m' + n) m' * suc m' + bc (m' + n) (suc m') * suc m'
core-12 m' n = trans (core-c1 m' n) (core-c2 m' n)

-- The successor entry absorbs the distance.
--
-- 后继项吸收距离。
core : (m' n : ℕ)
     → bc (m' + n) m' * suc (m' + n)
       ≡ (bc (m' + n) m' + bc (m' + n) (suc m')) * suc m'
core m' n = trans (core-12 m' n) (core-c3 m' n)

------------------------------------------------------------------------
-- The bridge from the row to the ordered pair
--
-- 从行到有序对的桥

-- The distance factor steps past the first factorial.
--
-- 距离因子越过首个阶乘。
bw-1 : (m' n : ℕ)
     → bc (m' + n) m' * (nfac m' * suc (m' + n))
       ≡ (nfac m' * bc (m' + n) m') * suc (m' + n)
bw-1 m' n =
  trans (sym (*-assoc (bc (m' + n) m') (nfac m') (suc (m' + n))))
        (cong (_* suc (m' + n)) (*-comm (bc (m' + n) m') (nfac m')))

-- The first factorial passes to the far side.
--
-- 首个阶乘移到远端。
bw-2 : (m' n : ℕ)
     → (nfac m' * bc (m' + n) m') * suc (m' + n)
       ≡ (bc (m' + n) m' * suc (m' + n)) * nfac m'
bw-2 m' n =
  trans (*-assoc (nfac m') (bc (m' + n) m') (suc (m' + n)))
        (*-comm (nfac m') (bc (m' + n) m' * suc (m' + n)))

-- The first two bridge steps in one block.
--
-- 前两步桥合成一块。
bw-12 : (m' n : ℕ)
      → bc (m' + n) m' * (nfac m' * suc (m' + n))
        ≡ (bc (m' + n) m' * suc (m' + n)) * nfac m'
bw-12 m' n = trans (bw-1 m' n) (bw-2 m' n)

-- The merged row carries the first factorial.
--
-- 合并后的行带动首个阶乘。
bw-3 : (m' n : ℕ)
     → (bc (m' + n) m' * suc (m' + n)) * nfac m'
       ≡ ((bc (m' + n) m' + bc (m' + n) (suc m')) * suc m') * nfac m'
bw-3 m' n = cong (_* nfac m') (core m' n)

-- The merged row splits onto its ordered pair.
--
-- 合并后的行裂到有序对上。
bw-4 : (m' n : ℕ)
     → ((bc (m' + n) m' + bc (m' + n) (suc m')) * suc m') * nfac m'
       ≡ (bc (m' + n) m' + bc (m' + n) (suc m'))
         * (nfac m' * suc m')
bw-4 m' n =
  trans (*-assoc (bc (m' + n) m' + bc (m' + n) (suc m')) (suc m') (nfac m'))
        (cong ((bc (m' + n) m' + bc (m' + n) (suc m')) *_)
              (*-comm (suc m') (nfac m')))

-- The last two bridge steps in one block.
--
-- 后两步桥合成一块。
bw-34 : (m' n : ℕ)
      → (bc (m' + n) m' * suc (m' + n)) * nfac m'
        ≡ (bc (m' + n) m' + bc (m' + n) (suc m'))
          * (nfac m' * suc m')
bw-34 m' n = trans (bw-3 m' n) (bw-4 m' n)

-- The distance factor stands at the head of the ordered pair.
--
-- 距离因子立在有序对的头部。
bridge : (m' n : ℕ)
       → bc (m' + n) m' * (nfac m' * suc (m' + n))
         ≡ (bc (m' + n) m' + bc (m' + n) (suc m'))
           * (nfac m' * suc m')
bridge m' n = trans (bw-12 m' n) (bw-34 m' n)

------------------------------------------------------------------------
-- The successor column
--
-- 后继列

-- The induction hypothesis passes through the successor factor.
--
-- 归纳假设穿过后继因子。
fs-h : (m' n : ℕ)
       (H : nfac (m' + n) ≡ bc (m' + n) m' * nfac m' * nfac n)
     → nfac (m' + n) * suc (m' + n)
       ≡ (bc (m' + n) m' * nfac m' * nfac n) * suc (m' + n)
fs-h m' n H = cong (λ z → z * suc (m' + n)) H

-- The factored row splits its first two factors apart.
--
-- 分解后的行把前两个因子拆开。
fs-1 : (m' n : ℕ)
     → (bc (m' + n) m' * nfac m' * nfac n) * suc (m' + n)
       ≡ (bc (m' + n) m' * nfac m') * (suc (m' + n) * nfac n)
fs-1 m' n =
  trans (*-assoc (bc (m' + n) m' * nfac m') (nfac n) (suc (m' + n)))
        (cong ((bc (m' + n) m' * nfac m') *_)
              (*-comm (nfac n) (suc (m' + n))))

-- The distance factor moves inside the second pair.
--
-- 距离因子移入第二个因子对。
fs-2 : (m' n : ℕ)
     → (bc (m' + n) m' * nfac m') * (suc (m' + n) * nfac n)
       ≡ bc (m' + n) m' * ((nfac m' * suc (m' + n)) * nfac n)
fs-2 m' n =
  trans (*-assoc (bc (m' + n) m') (nfac m') (suc (m' + n) * nfac n))
        (cong (bc (m' + n) m' *_)
              (sym (*-assoc (nfac m') (suc (m' + n)) (nfac n))))

-- The bridge and the outer factor reassemble the column.
--
-- 桥与外侧因子重新装配该列。
fs-3 : (m' n : ℕ)
     → bc (m' + n) m' * ((nfac m' * suc (m' + n)) * nfac n)
       ≡ ((bc (m' + n) m' + bc (m' + n) (suc m'))
         * (nfac m' * suc m')) * nfac n
fs-3 m' n =
  trans (sym (*-assoc (bc (m' + n) m') (nfac m' * suc (m' + n)) (nfac n)))
        (cong (_* nfac n) (bridge m' n))

-- The hypothesis and the first split in one block.
--
-- 归纳假设与首次拆开合成一块。
fs-a : (m' n : ℕ)
       (H : nfac (m' + n) ≡ bc (m' + n) m' * nfac m' * nfac n)
     → nfac (m' + n) * suc (m' + n)
       ≡ (bc (m' + n) m' * nfac m') * (suc (m' + n) * nfac n)
fs-a m' n H = trans (fs-h m' n H) (fs-1 m' n)

-- The second split in one block.
--
-- 第二次拆开单独一块。
fs-b : (m' n : ℕ)
       (H : nfac (m' + n) ≡ bc (m' + n) m' * nfac m' * nfac n)
     → nfac (m' + n) * suc (m' + n)
       ≡ bc (m' + n) m' * ((nfac m' * suc (m' + n)) * nfac n)
fs-b m' n H = trans (fs-a m' n H) (fs-2 m' n)

-- The successor column of the split.
--
-- 切分的后继列。
fs-step : (m' n : ℕ)
          (H : nfac (m' + n) ≡ bc (m' + n) m' * nfac m' * nfac n)
        → nfac (m' + n) * suc (m' + n)
          ≡ ((bc (m' + n) m' + bc (m' + n) (suc m'))
            * (nfac m' * suc m')) * nfac n
fs-step m' n H = trans (fs-b m' n H) (fs-3 m' n)

------------------------------------------------------------------------
-- The base column
--
-- 基列

-- The product of the two unit factors is the unit factor.
--
-- 两个单位因子之积仍是单位因子。
base-2 : (a : ℕ) → (suc zero * suc zero) * a ≡ a
base-2 a = *-identityˡ a

-- The zeroth column of the split.
--
-- 切分的第零列。
base-col : (n : ℕ) → bc n zero * nfac zero * nfac n ≡ nfac n
base-col n =
  trans (cong (λ z → (z * nfac zero) * nfac n) (bc-zero n)) (base-2 (nfac n))

-- The embedded factorial splits at any binomial index.
--
-- 嵌入阶乘在任意二项式指标处切分。
fac-split : (m n : ℕ)
          → nfac (m + n) ≡ bc (m + n) m * nfac m * nfac n
fac-split zero n = sym (base-col n)
fac-split (suc m') n = fs-step m' n (fac-split m' n)
