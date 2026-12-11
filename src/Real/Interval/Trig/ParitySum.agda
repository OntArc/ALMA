------------------------------------------------------------------------
-- Even and odd halves of a Pascal row
--
-- 帕斯卡行的偶半与奇半
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.ParitySum where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_)
open import Data.Nat.Properties using
  ( +-assoc; +-comm; +-identityʳ; +-suc; *-assoc; *-distribˡ-+ )
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open ≡-Reasoning

------------------------------------------------------------------------
-- Doubling an index
--
-- 指标的二倍

-- Doubling, kept recursive so that each successor argument unfolds into
-- two successors.
--
-- 二倍函数，保持递归定义，使每个后继实参展开为两个后继。
dbl : ℕ → ℕ
dbl zero = zero
dbl (suc i) = suc (suc (dbl i))

------------------------------------------------------------------------
-- Pascal's triangle
--
-- 帕斯卡三角

-- The binomial coefficient, enumerated on the row index.
--
-- 二项式系数，按行指标枚举。
bc : ℕ → ℕ → ℕ
bc zero zero = 1
bc zero (suc k) = 0
bc (suc m) zero = 1
bc (suc m) (suc k) = bc m k + bc m (suc k)

-- Past the diagonal the entries vanish, read by their distance.
--
-- 越过对角线后每一项为零，按距离读出。
mutual
  bc-over : (m j : ℕ) → bc m (suc (m + j)) ≡ 0
  bc-over zero j = refl
  bc-over (suc m) j =
    trans (cong₂ _+_ (bc-over m j) (bc-over-far m j)) refl

  bc-over-far : (m j : ℕ) → bc m (suc (suc (m + j))) ≡ 0
  bc-over-far m j =
    trans (cong (λ z → bc m (suc z)) (sym (+-suc m j))) (bc-over m (suc j))

-- A unit shift of the first addend reads as a successor.
--
-- 首加项的单位移位读作后继。
+-one : (m : ℕ) → m + suc zero ≡ suc m
+-one m =
  begin
    m + suc zero
  ≡⟨ +-suc m zero ⟩
    suc (m + zero)
  ≡⟨ cong suc (+-identityʳ m) ⟩
    suc m
  ∎

-- One step past the diagonal.
--
-- 对角线上方一步。
bc-succ : (m : ℕ) → bc m (suc m) ≡ 0
bc-succ m =
  trans (cong (λ z → bc m (suc z)) (sym (+-identityʳ m))) (bc-over m zero)

-- The first column is one.
--
-- 第一列恒为一。
bc-zero : (m : ℕ) → bc m zero ≡ suc zero
bc-zero zero = refl
bc-zero (suc m) = refl

-- The diagonal is one.
--
-- 对角线恒为一。
bc-diag : (m : ℕ) → bc m m ≡ suc zero
bc-diag zero = refl
bc-diag (suc m) =
  begin
    bc m m + bc m (suc m)
  ≡⟨ cong₂ _+_ (bc-diag m) (bc-succ m) ⟩
    suc zero + 0
  ≡⟨ +-identityʳ (suc zero) ⟩
    suc zero
  ∎

------------------------------------------------------------------------
-- Finite sums
--
-- 有限和

-- Summation of the first `n` values.
--
-- 前 `n` 个值之和。
nsum : (ℕ → ℕ) → ℕ → ℕ
nsum f zero = 0
nsum f (suc n) = nsum f n + f n

-- Regrouping the two leading addends into the middle.
--
-- 把前两个加项并进中间。
+-shuffle-a : (a b c d : ℕ) → (a + b) + (c + d) ≡ a + ((b + c) + d)
+-shuffle-a a b c d =
  begin
    (a + b) + (c + d)
  ≡⟨ +-assoc a b (c + d) ⟩
    a + (b + (c + d))
  ≡⟨ cong (a +_) (sym (+-assoc b c d)) ⟩
    a + ((b + c) + d)
  ∎

+-shuffle-b : (a b c d : ℕ) → a + ((b + c) + d) ≡ a + (c + (b + d))
+-shuffle-b a b c d =
  begin
    a + ((b + c) + d)
  ≡⟨ cong (λ z → a + (z + d)) (+-comm b c) ⟩
    a + ((c + b) + d)
  ≡⟨ cong (a +_) (+-assoc c b d) ⟩
    a + (c + (b + d))
  ∎

+-shuffle-c : (a b c d : ℕ) → a + (c + (b + d)) ≡ (a + c) + (b + d)
+-shuffle-c a b c d = sym (+-assoc a c (b + d))

+-shuffle-ab : (a b c d : ℕ) → (a + b) + (c + d) ≡ a + (c + (b + d))
+-shuffle-ab a b c d = trans (+-shuffle-a a b c d) (+-shuffle-b a b c d)

-- Interchanging addends of two sums.
--
-- 两个和的加项互换。
+-shuffle : (a b c d : ℕ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
+-shuffle a b c d = trans (+-shuffle-ab a b c d) (+-shuffle-c a b c d)

-- Summation is additive in the summand.
--
-- 求和对被加项可加。
nsum-add : (f g : ℕ → ℕ) (n : ℕ)
         → nsum (λ i → f i + g i) n ≡ nsum f n + nsum g n
nsum-add f g zero = refl
nsum-add f g (suc n) =
  begin
    nsum (λ i → f i + g i) n + (f n + g n)
  ≡⟨ cong₂ _+_ (nsum-add f g n) refl ⟩
    (nsum f n + nsum g n) + (f n + g n)
  ≡⟨ +-shuffle (nsum f n) (nsum g n) (f n) (g n) ⟩
    (nsum f n + f n) + (nsum g n + g n)
  ∎

-- A sum splits into its head and the sum of the shifted values.
--
-- 一个和分裂为首项与移位后的和。
nsum-tail : (f : ℕ → ℕ) (n : ℕ)
          → f zero + nsum (λ i → f (suc i)) n ≡ nsum f (suc n)
nsum-tail f zero = +-identityʳ (f zero)
nsum-tail f (suc n) =
  begin
    f zero + (nsum (λ i → f (suc i)) n + f (suc n))
  ≡⟨ sym (+-assoc (f zero) (nsum (λ i → f (suc i)) n) (f (suc n))) ⟩
    (f zero + nsum (λ i → f (suc i)) n) + f (suc n)
  ≡⟨ cong (λ z → z + f (suc n)) (nsum-tail f n) ⟩
    nsum f (suc n) + f (suc n)
  ∎

-- A four-term summand splits into two pairs, and each pair splits again.
--
-- 四项被加项先分成两对，每对再分开。
split2 : (p q r : ℕ → ℕ) (n : ℕ)
       → nsum (λ i → (p i + q i) + (q i + r i)) n
       ≡ (nsum p n + nsum q n) + (nsum q n + nsum r n)
split2 p q r n =
  begin
    nsum (λ i → (p i + q i) + (q i + r i)) n
  ≡⟨ nsum-add (λ i → p i + q i) (λ i → q i + r i) n ⟩
    nsum (λ i → p i + q i) n + nsum (λ i → q i + r i) n
  ≡⟨ cong₂ _+_ (nsum-add p q n) (nsum-add q r n) ⟩
    (nsum p n + nsum q n) + (nsum q n + nsum r n)
  ∎

------------------------------------------------------------------------
-- A twofold sum
--
-- 二倍和

-- A twofold sum is the sum of the addend with itself.
--
-- 二倍等于自身相加。
two-eq : (m : ℕ) → suc (suc zero) * m ≡ m + m
two-eq m = cong (m +_) (+-identityʳ m)

-- Two unit shifts fold into a twofold sum.
--
-- 两个单位移位并成二倍和。
+-double-a : (s : ℕ) → (suc zero + s) + suc zero ≡ suc zero + (s + suc zero)
+-double-a s = +-assoc (suc zero) s (suc zero)

+-double-b : (s : ℕ) → suc zero + (s + suc zero) ≡ suc zero + (suc zero + s)
+-double-b s = cong (suc zero +_) (+-comm s (suc zero))

+-double-c : (s : ℕ) → suc zero + (suc zero + s) ≡ (suc zero + suc zero) + s
+-double-c s = sym (+-assoc (suc zero) (suc zero) s)

+-double-ab : (s : ℕ) → (suc zero + s) + suc zero ≡ suc zero + (suc zero + s)
+-double-ab s = trans (+-double-a s) (+-double-b s)

+-double : (s : ℕ) → (suc zero + s) + suc zero ≡ suc (suc zero) + s
+-double s = trans (+-double-ab s) (+-double-c s)

------------------------------------------------------------------------
-- The halves
--
-- 两半

-- The even half of the row of index `n`.
--
-- 指标 `n` 那一行的偶半。
E : ℕ → ℕ
E n = nsum (λ i → bc (dbl n) (dbl i)) (suc n)

-- The odd half of the row of index `n`.
--
-- 指标 `n` 那一行的奇半。
O : ℕ → ℕ
O n = nsum (λ i → bc (dbl n) (suc (dbl i))) n

-- The even half without its last column.
--
-- 去掉末列的偶半。
Ahat : ℕ → ℕ
Ahat n = nsum (λ j → bc (dbl n) (dbl j)) n

-- The even half shifted by one column, without its last column.
--
-- 去掉末列且整体移一列的偶半。
evn : ℕ → ℕ
evn n = nsum (λ j → bc (dbl n) (dbl (suc j))) n

-- The even row pair, written as two adjacent pairs.
--
-- 偶侧行对，写成两组相邻的对。
evenPair : ℕ → ℕ → ℕ
evenPair n i =
  (bc (dbl n) (dbl i) + bc (dbl n) (suc (dbl i)))
    + (bc (dbl n) (suc (dbl i)) + bc (dbl n) (dbl (suc i)))

-- The even half equals one and two at the first two indices.
--
-- 偶半在前两个指标处分别为一与二。
E-zero : E zero ≡ suc zero
E-zero = refl

-- The second value of the even half is two.
--
-- 偶半的第二个值为二。
E-one : E (suc zero) ≡ suc (suc zero)
E-one = refl

-- The odd half equals two at the first index.
--
-- 奇半在首个指标处为二。
O-one : O (suc zero) ≡ suc (suc zero)
O-one = refl

-- The truncated even half plus one recovers the even half.
--
-- 截断偶半加一还原偶半。
Ahat-plus : (n : ℕ) → Ahat n + suc zero ≡ E n
Ahat-plus n = cong (Ahat n +_) (sym (bc-diag (dbl n)))

-- The unit shift commutes onto the truncated half.
--
-- 单位移位换到截断半一侧。
Ahat-shift : (n : ℕ) → suc zero + Ahat n ≡ E n
Ahat-shift n = trans (+-comm (suc zero) (Ahat n)) (Ahat-plus n)

-- The shifted truncated half plus one recovers the even half.
--
-- 移位截断半加一还原偶半。
evn-plus : (n : ℕ) → suc zero + evn n ≡ E n
evn-plus n =
  trans (sym (cong (λ z → z + evn n) (bc-zero (dbl n))))
        (nsum-tail (λ j → bc (dbl n) (dbl j)) n)

------------------------------------------------------------------------
-- The Pascal step of the even half
--
-- 偶半的帕斯卡一步

-- The last row expands through a Pascal step and a doubled column.
--
-- 末行经一次帕斯卡与一个二倍列展开。
E-pascal-head : (n : ℕ)
              → E (suc n) ≡ nsum (λ j → bc (dbl (suc n)) (dbl j)) (suc n) + suc zero
E-pascal-head n =
  cong (nsum (λ j → bc (dbl (suc n)) (dbl j)) (suc n) +_)
       (bc-diag (dbl (suc n)))

-- The head column of the last row is the unit shift.
--
-- 末行的首列即单位移位。
E-head-row : (n : ℕ)
           → suc zero + nsum (evenPair n) n
           ≡ nsum (λ j → bc (dbl (suc n)) (dbl j)) (suc n)
E-head-row n =
  trans (sym (cong (λ z → z + nsum (evenPair n) n) (bc-zero (dbl (suc n)))))
        (nsum-tail (λ j → bc (dbl (suc n)) (dbl j)) n)

-- The head row is read backwards under the doubled column.
--
-- 首行在二倍列下反向读出。
E-pascal-body : (n : ℕ)
              → nsum (λ j → bc (dbl (suc n)) (dbl j)) (suc n) + suc zero
              ≡ (suc zero + nsum (evenPair n) n) + suc zero
E-pascal-body n = cong (_+ suc zero) (sym (E-head-row n))

-- The head row and its reading compose into one step.
--
-- 首行与其反向读法合为一步。
E-pascal-mid : (n : ℕ)
             → E (suc n) ≡ (suc zero + nsum (evenPair n) n) + suc zero
E-pascal-mid n = trans (E-pascal-head n) (E-pascal-body n)

-- A doubled column folds into two unit shifts.
--
-- 一个二倍列折成两个单位移位。
E-pascal : (n : ℕ) → E (suc n) ≡ suc (suc zero) + nsum (evenPair n) n
E-pascal n = trans (E-pascal-mid n) (+-double (nsum (evenPair n) n))

-- The expanded row splits into the halves.
--
-- 展开后的行分裂为两半。
E-split : (n : ℕ)
        → nsum (evenPair n) n ≡ (Ahat n + O n) + (O n + evn n)
E-split n =
  split2 (λ i → bc (dbl n) (dbl i)) (λ i → bc (dbl n) (suc (dbl i)))
         (λ i → bc (dbl n) (dbl (suc i))) n

------------------------------------------------------------------------
-- Closing the even half
--
-- 闭合偶半

-- The two unit shifts split onto the pairs.
--
-- 两个单位移位分到两对上。
close-sh : (a b c d : ℕ)
         → suc (suc zero) + ((a + b) + (c + d))
         ≡ (suc zero + (a + b)) + (suc zero + (c + d))
close-sh a b c d = +-shuffle (suc zero) (suc zero) (a + b) (c + d)

-- A unit shift closes against its own addend.
--
-- 单位移位与自身加项闭合。
close-left-pair : (a o e : ℕ) → suc zero + a ≡ e
                → suc zero + (a + o) ≡ e + o
close-left-pair a o e H =
  trans (sym (+-assoc (suc zero) a o)) (cong (λ z → z + o) H)

-- The closing lemma before the final twofold.
--
-- 二倍之前的闭合引理。
close-mid : (a o c e : ℕ) → suc zero + a ≡ e → suc zero + c ≡ e
          → suc (suc zero) + ((a + o) + (c + o)) ≡ (e + o) + (e + o)
close-mid a o c e H J =
  trans (close-sh a o c o)
        (cong₂ _+_ (close-left-pair a o e H) (close-left-pair c o e J))

-- The even half at a successor is twice the sum of the two halves.
--
-- 后继处的偶半是两半之和的二倍。
E-split-swap : (n : ℕ)
             → nsum (evenPair n) n ≡ (Ahat n + O n) + (evn n + O n)
E-split-swap n =
  trans (E-split n) (cong ((Ahat n + O n) +_) (+-comm (O n) (evn n)))

-- The last row reduces to two plus the pair sum.
--
-- 末行归约为二加对和。
E-suc-steps : (n : ℕ)
            → E (suc n) ≡ suc (suc zero) + ((Ahat n + O n) + (evn n + O n))
E-suc-steps n = trans (E-pascal n) (cong (suc (suc zero) +_) (E-split-swap n))

-- The pair sum closes into two equal halves.
--
-- 对和闭合为两个相等的半。
E-suc-mid : (n : ℕ) → E (suc n) ≡ (E n + O n) + (E n + O n)
E-suc-mid n =
  trans (E-suc-steps n)
        (close-mid (Ahat n) (O n) (evn n) (E n) (Ahat-shift n) (evn-plus n))

-- The even half doubles the sum of the two halves.
--
-- 偶半是两半之和的二倍。
E-suc : (n : ℕ) → E (suc n) ≡ suc (suc zero) * (E n + O n)
E-suc n = trans (E-suc-mid n) (sym (two-eq (E n + O n)))

------------------------------------------------------------------------
-- The Pascal step of the odd half
--
-- 奇半的帕斯卡一步

-- The head column of the odd half.
--
-- 奇半的首列。
bhead : ℕ → ℕ
bhead n = bc (dbl n) (suc zero)

-- The odd half shifted by one column, without its last column.
--
-- 去掉末列且整体移一列的奇半。
osh : ℕ → ℕ
osh n = nsum (λ j → bc (dbl n) (suc (dbl (suc j)))) n

-- The odd row pair, written as two adjacent pairs.
--
-- 奇侧行对，写成两组相邻的对。
oddPair : ℕ → ℕ → ℕ
oddPair n j =
  (bc (dbl n) (suc (dbl j)) + bc (dbl n) (dbl (suc j)))
    + (bc (dbl n) (dbl (suc j)) + bc (dbl n) (suc (dbl (suc j))))

-- The last row of the odd half splits into its head and the pairs.
--
-- 奇半的末行分裂为首项与各对。
O-head : (n : ℕ)
       → O (suc n) ≡ (suc (suc zero) + bhead n) + nsum (oddPair n) n
O-head n =
  trans (sym (nsum-tail (λ i → bc (dbl (suc n)) (suc (dbl i))) n))
        (cong (λ z → z + nsum (oddPair n) n)
              (cong suc (cong (λ z → z + bhead n) (bc-zero (dbl n)))))

-- The pairs split into the two shifted halves.
--
-- 各对分裂为两个移位半。
O-split : (n : ℕ) → nsum (oddPair n) n ≡ (O n + evn n) + (evn n + osh n)
O-split n =
  split2 (λ j → bc (dbl n) (suc (dbl j)))
         (λ j → bc (dbl n) (dbl (suc j)))
         (λ j → bc (dbl n) (suc (dbl (suc j)))) n

-- The head column and the shifted odd half recover the odd half.
--
-- 首列与移位奇半还原奇半。
B0-mid : (n : ℕ)
       → bhead n + osh n ≡ O n + bc (dbl n) (suc (dbl n))
B0-mid n = nsum-tail (λ i → bc (dbl n) (suc (dbl i))) n

-- The last odd column past the diagonal contributes nothing.
--
-- 越过对角线的末个奇列不贡献任何量。
B0-snoc : (n : ℕ) → O n + bc (dbl n) (suc (dbl n)) ≡ O n
B0-snoc n =
  trans (cong (O n +_) (bc-succ (dbl n))) (+-identityʳ (O n))

-- The odd head and the shifted odd half close onto the odd half.
--
-- 奇首列与移位奇半闭合为奇半。
B0-osh : (n : ℕ) → bhead n + osh n ≡ O n
B0-osh n = trans (B0-mid n) (B0-snoc n)

------------------------------------------------------------------------
-- Closing the odd half
--
-- 闭合奇半

-- Moving a summand past a pair.
--
-- 把一个加项越过一组对。
mid-ab : (a y z : ℕ) → a + (y + z) ≡ (y + a) + z
mid-ab a y z =
  trans (sym (+-assoc a y z)) (cong (λ w → w + z) (+-comm a y))

+-mid : (a y z : ℕ) → a + (y + z) ≡ y + (a + z)
+-mid a y z = trans (mid-ab a y z) (+-assoc y a z)

-- A summand carrying a shift moves onto the far side.
--
-- 携带移位的加项换到另一侧。
y3 : (b o e t : ℕ) → b + o ≡ t → b + (o + e) ≡ t + e
y3 b o e t H = trans (sym (+-assoc b o e)) (cong (λ z → z + e) H)

-- The head column closes onto the first pair.
--
-- 首列闭合到首对。
Y-s12 : (n : ℕ)
      → bhead n + ((O n + evn n) + (evn n + osh n))
      ≡ (O n + evn n) + (bhead n + (osh n + evn n))
Y-s12 n =
  begin
    bhead n + ((O n + evn n) + (evn n + osh n))
  ≡⟨ cong (bhead n +_) (cong ((O n + evn n) +_) (+-comm (evn n) (osh n))) ⟩
    bhead n + ((O n + evn n) + (osh n + evn n))
  ≡⟨ +-mid (bhead n) (O n + evn n) (osh n + evn n) ⟩
    (O n + evn n) + (bhead n + (osh n + evn n))
  ∎

-- The head column is absorbed by the closed pair.
--
-- 首列被已闭合的对吸收。
Y-s3 : (n : ℕ)
     → (O n + evn n) + (bhead n + (osh n + evn n))
     ≡ (O n + evn n) + (O n + evn n)
Y-s3 n =
  cong ((O n + evn n) +_) (y3 (bhead n) (osh n) (evn n) (O n) (B0-osh n))

-- The head column closes onto the pair sum.
--
-- 首列闭合到对和。
Y-shift : (n : ℕ)
        → bhead n + ((O n + evn n) + (evn n + osh n))
        ≡ (O n + evn n) + (O n + evn n)
Y-shift n = trans (Y-s12 n) (Y-s3 n)

-- The sum of the halves reads as a successor.
--
-- 两半之和读作一个后继。
EO-suc : (n : ℕ) → E n + O n ≡ suc (evn n + O n)
EO-suc n = cong (λ z → z + O n) (sym (evn-plus n))

-- The pair sum is read with the shifted side first.
--
-- 对和改读作移位侧在前。
EO-comm : (e o : ℕ) → (o + e) + (o + e) ≡ (e + o) + (e + o)
EO-comm e o = cong₂ _+_ (+-comm o e) (+-comm o e)

-- The twofold of the sum of the halves.
--
-- 两半之和的二倍。
Z-a : (n : ℕ)
    → (E n + O n) + (E n + O n) ≡ suc (evn n + O n) + suc (evn n + O n)
Z-a n = cong₂ _+_ (EO-suc n) (EO-suc n)

-- Two successors of a pair sum fold into a doubly shifted sum.
--
-- 一对后继折成双重移位和。
Z-b : (e o : ℕ) → suc (e + o) + suc (e + o) ≡ suc (suc ((e + o) + (e + o)))
Z-b e o = cong suc (+-suc (e + o) (e + o))

-- The doubly shifted sum unfolds into the twofold of the halves.
--
-- 双重移位和展开为两半之和的二倍。
Z-ab : (n : ℕ)
     → suc (suc ((evn n + O n) + (evn n + O n))) ≡ (E n + O n) + (E n + O n)
Z-ab n = trans (sym (Z-b (evn n) (O n))) (sym (Z-a n))

-- The doubly shifted pair sum is the twofold of the two halves.
--
-- 双重移位对和即两半之和的二倍。
Z : (n : ℕ)
  → suc (suc ((evn n + O n) + (evn n + O n))) ≡ suc (suc zero) * (E n + O n)
Z n = trans (Z-ab n) (sym (two-eq (E n + O n)))

-- The closing chain of the odd half.
--
-- 奇半的闭合链。
P1 : (n : ℕ)
   → (suc (suc zero) + bhead n) + ((O n + evn n) + (evn n + osh n))
   ≡ suc (suc zero) + (bhead n + ((O n + evn n) + (evn n + osh n)))
P1 n = +-assoc (suc (suc zero)) (bhead n) ((O n + evn n) + (evn n + osh n))

-- The head column and its shift pull together under the unit prefix.
--
-- 首列与其移位在单位前缀下合并。
P2 : (n : ℕ)
   → suc (suc zero) + (bhead n + ((O n + evn n) + (evn n + osh n)))
   ≡ suc (suc zero) + ((O n + evn n) + (O n + evn n))
P2 n = cong (suc (suc zero) +_) (Y-shift n)

-- Two unit shifts read as a double successor.
--
-- 两个单位移位读作双重后继。
P3 : (n : ℕ)
   → suc (suc zero) + ((O n + evn n) + (O n + evn n))
   ≡ suc (suc ((O n + evn n) + (O n + evn n)))
P3 n = refl

-- The pair sum swaps its addends inside the double successor.
--
-- 对和在双重后继内互换加项。
P4 : (n : ℕ)
   → suc (suc ((O n + evn n) + (O n + evn n)))
   ≡ suc (suc ((evn n + O n) + (evn n + O n)))
P4 n = cong (λ z → suc (suc z)) (EO-comm (evn n) (O n))

-- The first closing pair of steps.
--
-- 收尾的第一组步。
P12 : (n : ℕ)
    → (suc (suc zero) + bhead n) + ((O n + evn n) + (evn n + osh n))
    ≡ suc (suc zero) + ((O n + evn n) + (O n + evn n))
P12 n = trans (P1 n) (P2 n)

-- The second closing pair of steps.
--
-- 收尾的第二组步。
P34 : (n : ℕ)
    → suc (suc zero) + ((O n + evn n) + (O n + evn n))
    ≡ suc (suc ((evn n + O n) + (evn n + O n)))
P34 n = trans (P3 n) (P4 n)

-- The closing chain of the odd half, from its head to the double successor.
--
-- 奇半的闭合链，从首列到双重后继。
O-shift : (n : ℕ)
        → (suc (suc zero) + bhead n) + ((O n + evn n) + (evn n + osh n))
        ≡ suc (suc ((evn n + O n) + (evn n + O n)))
O-shift n = trans (P12 n) (P34 n)

-- The odd half at a successor is twice the sum of the two halves.
--
-- 后继处的奇半是两半之和的二倍。
O-steps : (n : ℕ)
        → O (suc n)
        ≡ (suc (suc zero) + bhead n) + ((O n + evn n) + (evn n + osh n))
O-steps n =
  trans (O-head n) (cong ((suc (suc zero) + bhead n) +_) (O-split n))

-- The odd half reaches the double successor before the twofold.
--
-- 奇半先到双重后继，再取二倍。
O-mid : (n : ℕ)
      → O (suc n) ≡ suc (suc ((evn n + O n) + (evn n + O n)))
O-mid n = trans (O-steps n) (O-shift n)

-- The odd half at a successor is twice the sum of the two halves.
--
-- 后继处的奇半是两半之和的二倍。
O-suc : (n : ℕ) → O (suc n) ≡ suc (suc zero) * (E n + O n)
O-suc n = trans (O-mid n) (Z n)

------------------------------------------------------------------------
-- The two halves agree
--
-- 两半相等

-- The two halves agree from the first index on.
--
-- 从首个指标起两半相等。
even-odd : (n : ℕ) → E (suc n) ≡ O (suc n)
even-odd zero = trans E-one (sym O-one)
even-odd (suc n) = trans (E-suc (suc n)) (sym (O-suc (suc n)))

------------------------------------------------------------------------
-- Closed form of the even half
--
-- 偶半的闭式

-- The twofold of a doubled value is the product of two twos.
--
-- 一个二倍值的再二倍是两个二的乘积。
two-fold : (a : ℕ)
         → suc (suc zero) * (a + a)
         ≡ (suc (suc zero) * suc (suc zero)) * a
two-fold a =
  begin
    suc (suc zero) * (a + a)
  ≡⟨ cong (suc (suc zero) *_) (sym (two-eq a)) ⟩
    suc (suc zero) * (suc (suc zero) * a)
  ≡⟨ sym (*-assoc (suc (suc zero)) (suc (suc zero)) a) ⟩
    (suc (suc zero) * suc (suc zero)) * a
  ∎

-- The even half at a double successor, with the odd half folded back.
--
-- 双重后继处的偶半，奇半折回。
E-quad-mid : (n : ℕ)
           → E (suc (suc n)) ≡ suc (suc zero) * (E (suc n) + E (suc n))
E-quad-mid n =
  trans (E-suc (suc n))
        (cong (suc (suc zero) *_) (cong (E (suc n) +_) (sym (even-odd n))))

-- The even half at a double successor is four times the even half.
--
-- 双重后继处的偶半是偶半的四倍。
E-quad : (n : ℕ)
       → E (suc (suc n)) ≡ (suc (suc zero) * suc (suc zero)) * E (suc n)
E-quad n = trans (E-quad-mid n) (two-fold (E (suc n)))

-- Three shifts of the exponent are a product by eight.
--
-- 指数加三是一次乘以八。
pow-three : (k : ℕ)
          → suc (suc zero) ^ suc (suc (suc k))
          ≡ (suc (suc zero) * suc (suc zero))
            * (suc (suc zero) * suc (suc zero) ^ k)
pow-three k =
  sym (*-assoc (suc (suc zero)) (suc (suc zero)) (suc (suc zero) * suc (suc zero) ^ k))

-- The fourfold factor is absorbed into the closed base.
--
-- 四倍因子并入闭式的底。
E-closed-step : (n : ℕ)
              → (suc (suc zero) * suc (suc zero))
                * (suc (suc zero) * suc (suc zero) ^ dbl n)
              ≡ suc (suc zero) ^ suc (dbl (suc n))
E-closed-step n = sym (pow-three (dbl n))

-- The step of the closed form, taken at the previous value.
--
-- 闭式的步进，在下标的前一值处取用。
E-closed-mid : (n : ℕ)
             → E (suc n) ≡ suc (suc zero) ^ suc (dbl n)
             → E (suc (suc n))
             ≡ (suc (suc zero) * suc (suc zero))
               * (suc (suc zero) * suc (suc zero) ^ dbl n)
E-closed-mid n H =
  trans (E-quad n)
        (cong ((suc (suc zero) * suc (suc zero)) *_) H)

-- The even half at a successor is a power of two with the doubled index
-- shifted up by one.
--
-- 后继处的偶半是底二、指数为二倍指标加一的幂。
E-closed : (n : ℕ) → E (suc n) ≡ suc (suc zero) ^ suc (dbl n)
E-closed zero = E-one
E-closed (suc n) = trans (E-closed-mid n (E-closed n)) (E-closed-step n)
