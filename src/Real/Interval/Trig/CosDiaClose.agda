------------------------------------------------------------------------
-- Closeness estimates for the diagonal cosine
--
-- 对角余弦的靠近性估计
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosDiaClose where

open import Data.Nat using (suc; s≤s; z≤n; ℕ)
  renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as NP
open import Data.Product using (_,_; _×_; proj₁; proj₂; Σ)
open import Data.Rational using (-_; 0ℚ; 1ℚ; _*_; _+_; _-_; _<_; _≤_; ℚ; ∣_∣)
open import Data.Rational.Base using (nonNegative)
open import Data.Rational.Properties using
  (*-comm; *-distribʳ-+; *-monoˡ-≤-nonNeg; *-zeroˡ; +-comm; +-identityˡ; +-mono-≤
  ; 0≤p⇒∣p∣≡p; 0≤∣p∣; <-respˡ-≡; <⇒≤; neg-distrib-+; ∣-p∣≡∣p∣; ≤-trans
  ; ∣p+q∣≤∣p∣+∣q∣; ∣p∣≡p∨∣p∣≡-p; ≤-<-trans; ≤-refl; ≤-reflexive)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)
open import Data.Sum using (inj₁; inj₂)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; cong₂; module ≡-Reasoning; refl; sym; trans)
open ≡-Reasoning

open import Base.RationalRing using (cancel-common; sub-add-split)
open import Real using (0<ε; 2ℚ; embed-mono-≤; half; ε)
open import Real.Archimedean using (ε-archimedean)
open import Real.CauchyToInterval using
  (K; K-dom; M; centre-cauchy→realI; centre-point; point; μ≤M)
open import Real.Interval using (RealI)
open import Real.Interval.AbsMul using (abs-lip; term1')
open import Real.Interval.Arith using (1ℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.Atan.Core using (altSum)
open import Real.Interval.Budget using (gapBudget)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-trans)
open import Real.Interval.Kit using
  (*-mono-≤-nonNeg; 0<half; abs-self-diff; abs-swap; le-plus; recipPow2-bound
  ; recipPow2-mono; tri-diff)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Node using
  (0≤width-n; centre-1ℝ; centre-add; centre-sub; mul-nonNeg)
open import Real.Interval.Rational using (mag)
open import Real.Interval.Reasoning using (_≈⟨_⟩_; _≤∎; _≤⟨_⟩<[_]; _≤⟨_⟩_; begin≤_)
open import Real.Interval.Reasoning.Nat using (_≤ℕ∎; _≤ℕ⟨_⟩_; beginℕ≤_)
open import Real.Interval.Trig.CosDiag using (cosDia; cosDiaSeq)
open import Real.Interval.Trig.CosDiagBound using
  (0≤cosDiaSumConst; 0≤cosDiaTailConst; cosDiaMidSym; cosDiaSumConst
  ; cosDiaTailConst)
open import Real.Interval.Trig.CosDiagPoint using
  (centre-cosqW; cosDiaMod-suc; cosDiaPoint≈cosqW; cosqW-idx; cosqW-idx-suc)
open import Real.Interval.Trig.CosDiagTail using (cosDiaTail; cosDiaTerm)
open import Real.Interval.Trig.CosTotal using (centre≤cosBoundN; cosBoundN)
open import Real.Interval.Trig.Limit using
  (altLimit-cong-eq; centre-altLimit; ε-level; ε-triple)
open import Real.Interval.Trig.Order using (cosPairW; cosW-mod; cosqW)
open import Real.Interval.Trig.RepBound using (abs-centre≤two-mag)
open import Real.Interval.Trig.Term using (cosAbs)
open import Real.IntervalEquiv using (centre; recipPow2; width)

-- Supplies the lower bound one for the truncation length of the
-- middle-segment gap.
--
-- 为中段差界的截断长度提供下界一。
1≤cosGapT : (Bx By m n : ℕ) → 1 ≤ℕ (3 +ℕ Bx +ℕ m) +ℕ (3 +ℕ By +ℕ n)
1≤cosGapT Bx By m n =
  beginℕ≤ 1
    ≤ℕ⟨ NP.m≤m+n 1 2 ⟩
    3
    ≤ℕ⟨ NP.m≤m+n 3 Bx ⟩
    3 +ℕ Bx
    ≤ℕ⟨ NP.m≤m+n (3 +ℕ Bx) m ⟩
    3 +ℕ Bx +ℕ m
    ≤ℕ⟨ NP.m≤m+n (3 +ℕ Bx +ℕ m) (3 +ℕ By +ℕ n) ⟩
    (3 +ℕ Bx +ℕ m) +ℕ (3 +ℕ By +ℕ n)
  ≤ℕ∎

------------------------------------------------------------------------
-- Difference bound
--
-- 差界

-- Two diagonal cosine terms at their own depths differ by the two tail
-- remainders and the centre gap scaled by the coefficient sum, the gap
-- being taken between the two centres at those depths.
--
-- 对角余弦的两项在各自深度上之差由两段尾巴余项与按中心差缩放的系数和界住，
-- 中心差取两个中心在相应深度上的差。
cosDiaTerm-gap : (x y : RealI) (w : ℚ) (j k : ℕ)
  → ∣ (centre x j - centre y k) ∣ ≤ w
  → ∣ (cosDiaTerm x j - cosDiaTerm y k) ∣
    ≤ cosDiaTailConst x * recipPow2 j
      + (cosDiaSumConst (cosBoundN x +ℕ cosBoundN y) * w
         + cosDiaTailConst y * recipPow2 k)
cosDiaTerm-gap x y w j k hyp =
  let Bx = cosBoundN x
      By = cosBoundN y
      B  = Bx +ℕ By
      S  = cosDiaSumConst B
      ix = 3 +ℕ Bx +ℕ j
      iy = 3 +ℕ By +ℕ k
      T  = ix +ℕ iy
      q  = ∣ centre x j ∣
      p  = ∣ centre y k ∣
      A  = altSum (cosAbs q) T
      A' = altSum (cosAbs p) T
      tx = cosDiaTerm x j
      ty = cosDiaTerm y k
      c₁ = cosDiaTailConst x
      c₂ = cosDiaTailConst y
      rx = recipPow2 j
      ry = recipPow2 k
      tailX = ≤-trans (≤-reflexive (abs-swap tx A)) (cosDiaTail x j iy)
      tailY = ≤-trans
        (≤-reflexive (cong (λ z → ∣ (altSum (cosAbs p) z - ty) ∣) (NP.+-comm ix iy)))
        (cosDiaTail y k ix)
      mid = begin≤ ∣ (A - A') ∣
              ≤⟨ cosDiaMidSym q p (0≤∣p∣ (centre x j)) (0≤∣p∣ (centre y k))
                   B
                   (≤-trans (centre≤cosBoundN x j) (embed-mono-≤ (NP.m≤m+n Bx By)))
                   (≤-trans (centre≤cosBoundN y k) (embed-mono-≤ (NP.m≤n+m By Bx)))
                   T (1≤cosGapT Bx By j k) ⟩
              ∣ (q - p) ∣ * S
              ≤⟨ *-mono-≤-nonNeg
                   (0≤∣p∣ (∣ centre x j ∣ - ∣ centre y k ∣))
                   (≤-trans (abs-lip (centre x j) (centre y k)) hyp)
                   (0≤cosDiaSumConst B) ≤-refl ⟩
              w * S
              ≤⟨ ≤-reflexive (*-comm w S) ⟩
              S * w
            ≤∎
  in begin≤ ∣ (tx - ty) ∣
       ≤⟨ tri-diff tx A ty ⟩
       ∣ (tx - A) ∣ + ∣ (A - ty) ∣
       ≤⟨ +-mono-≤ tailX
            (begin≤ ∣ (A - ty) ∣
               ≤⟨ tri-diff A A' ty ⟩
               ∣ (A - A') ∣ + ∣ (A' - ty) ∣
               ≤⟨ +-mono-≤ mid tailY ⟩
               S * w + c₂ * ry
             ≤∎) ⟩
       c₁ * rx + (S * w + c₂ * ry)
     ≤∎

------------------------------------------------------------------------
-- Centre gap of the diagonal cosine
--
-- 对角余弦的中心差

-- The centre of the diagonal cosine is the diagonal term at the sampled
-- index.
--
-- 对角余弦的中心等于采样下标处的对角项。
cosDiaCentre : (x : RealI) (n : ℕ)
  → centre (cosDia x) n ≡ cosDiaTerm x (M (cosDiaSeq x) n)
cosDiaCentre x n = centre-cauchy→realI (cosDiaSeq x) n

-- The centre gap of the diagonal cosine is bounded by the two sampling
-- tails and the scaled centre gap of the representatives.
--
-- 对角余弦的中心差由两段采样尾巴与按代表元中心差缩放的项共同界住。
cosDia-centre-gap-at : (x y : RealI) (w : ℚ) (n : ℕ)
  (hyp : ∣ (centre x (M (cosDiaSeq x) n) - centre y (M (cosDiaSeq y) n)) ∣ ≤ w)
  → ∣ (centre (cosDia x) n - centre (cosDia y) n) ∣
    ≤ cosDiaTailConst x * recipPow2 (M (cosDiaSeq x) n)
      + (cosDiaSumConst (cosBoundN x +ℕ cosBoundN y) * w
         + cosDiaTailConst y * recipPow2 (M (cosDiaSeq y) n))
cosDia-centre-gap-at x y w n hyp =
  let Bx = cosBoundN x
      By = cosBoundN y
      B  = Bx +ℕ By
      S  = cosDiaSumConst B
      mx = M (cosDiaSeq x) n
      my = M (cosDiaSeq y) n
      dx = 3 +ℕ Bx +ℕ mx
      dy = 3 +ℕ By +ℕ my
      T  = dx +ℕ dy
      q  = ∣ centre x mx ∣
      p  = ∣ centre y my ∣
      A  = altSum (cosAbs q) T
      A' = altSum (cosAbs p) T
      tailX = ≤-trans (≤-reflexive (abs-swap (cosDiaTerm x mx) A)) (cosDiaTail x mx dy)
      tailY = ≤-trans
        (≤-reflexive
          (cong (λ z → ∣ (altSum (cosAbs p) z - cosDiaTerm y my) ∣) (NP.+-comm dx dy)))
        (cosDiaTail y my dx)
      mid = begin≤ ∣ (A - A') ∣
              ≤⟨ cosDiaMidSym q p (0≤∣p∣ (centre x mx)) (0≤∣p∣ (centre y my))
                   B
                   (≤-trans (centre≤cosBoundN x mx) (embed-mono-≤ (NP.m≤m+n Bx By)))
                   (≤-trans (centre≤cosBoundN y my) (embed-mono-≤ (NP.m≤n+m By Bx)))
                   T (1≤cosGapT Bx By mx my) ⟩
              ∣ (q - p) ∣ * S
              ≤⟨ *-mono-≤-nonNeg
                   (0≤∣p∣ (∣ centre x mx ∣ - ∣ centre y my ∣))
                   (≤-trans (abs-lip (centre x mx) (centre y my)) hyp)
                   (0≤cosDiaSumConst B) ≤-refl ⟩
              w * S
              ≤⟨ ≤-reflexive (*-comm w S) ⟩
              S * w
            ≤∎
  in begin≤ ∣ (centre (cosDia x) n - centre (cosDia y) n) ∣
       ≤⟨ ≤-reflexive (cong₂ (λ a b → ∣ (a - b) ∣) (cosDiaCentre x n) (cosDiaCentre y n)) ⟩
       ∣ (cosDiaTerm x mx - cosDiaTerm y my) ∣
       ≤⟨ tri-diff (cosDiaTerm x mx) A (cosDiaTerm y my) ⟩
       ∣ (cosDiaTerm x mx - A) ∣ + ∣ (A - cosDiaTerm y my) ∣
       ≤⟨ +-mono-≤ tailX
            (begin≤ ∣ (A - cosDiaTerm y my) ∣
               ≤⟨ tri-diff A A' (cosDiaTerm y my) ⟩
               ∣ (A - A') ∣ + ∣ (A' - cosDiaTerm y my) ∣
               ≤⟨ +-mono-≤ mid tailY ⟩
               S * w + cosDiaTailConst y * recipPow2 my
             ≤∎) ⟩
       cosDiaTailConst x * recipPow2 mx
         + (S * w + cosDiaTailConst y * recipPow2 my)
     ≤∎

------------------------------------------------------------------------
-- Global centre gap
--
-- 全局中心差

-- A uniformly close pair of representatives keeps the gap bound of the
-- sampled centres.
--
-- 逐点一致靠近的两个代表元保持采样中心的差界。
cosDia-centre-gap : (x y : RealI) (w : ℚ)
  (h : (j k : ℕ) → ∣ (centre x j - centre y k) ∣ ≤ w) (n : ℕ)
  → ∣ (centre (cosDia x) n - centre (cosDia y) n) ∣
    ≤ cosDiaTailConst x * recipPow2 (M (cosDiaSeq x) n)
      + (cosDiaSumConst (cosBoundN x +ℕ cosBoundN y) * w
         + cosDiaTailConst y * recipPow2 (M (cosDiaSeq y) n))
cosDia-centre-gap x y w h n =
  cosDia-centre-gap-at x y w n (h (M (cosDiaSeq x) n) (M (cosDiaSeq y) n))

------------------------------------------------------------------------
-- The diagonal sampling index dominates the level
--
-- 对角采样下标压住层号

-- The diagonal sequence samples beyond its own level at every stage.
--
-- 对角序列在每一层都采样到该层之后。
dia-lb : (x : RealI) (n : ℕ) → suc n ≤ℕ M (cosDiaSeq x) n
dia-lb x n =
  NP.≤-trans (s≤s (K-dom n))
    (NP.≤-trans (cosDiaMod-suc x (K n)) (μ≤M (cosDiaSeq x) n))

-- The sampling index itself dominates the level.
--
-- 采样下标本身压住层号。
dia-≤ : (x : RealI) (n : ℕ) → n ≤ℕ M (cosDiaSeq x) n
dia-≤ x n = NP.≤-trans (NP.n≤1+n n) (dia-lb x n)

------------------------------------------------------------------------
-- Regrouping the two tail terms
--
-- 两个尾项的重排

-- The two tail terms regroup into the budget shape.
--
-- 两个尾项重排为预算形状。
regroup : (a b s r w : ℚ) → a * r + (s * w + b * r) ≡ (a + b) * r + s * w
regroup a b s r w =
  solve 5 (λ a b s r w →
    a :* r :+ (s :* w :+ b :* r) := (a :+ b) :* r :+ s :* w)
    refl a b s r w

------------------------------------------------------------------------
-- Closeness to a rational point
--
-- 与有理点的靠近

-- Once the budget bounds the two tail remainders and the centre gap, the
-- sampled closeness at radius `w` bounds the difference of the two
-- diagonal cosines.
--
-- 当预算压住两个尾项与中心差之后，半径为 `w` 的采样靠近性即给出两条对角
-- 余弦之差的上界。
close-bound :
  (x : RealI) (q : ℚ) (k : ℕ) (w : ℚ) (N : ℕ)
  → ((n : ℕ) → N ≤ℕ n
     → (cosDiaTailConst x + cosDiaTailConst (point q)) * recipPow2 n
       + cosDiaSumConst (cosBoundN x +ℕ cosBoundN (point q)) * w < ε k)
  → (n : ℕ) → N ≤ℕ n
  → ∣ (centre x (M (cosDiaSeq x) n) - q) ∣ ≤ w
  → ∣ (centre (cosDia x) n - centre (cosDia (point q)) n) ∣ < ε k
close-bound x q k w N bd n N≤n h =
  let Tx = cosDiaTailConst x
      Ty = cosDiaTailConst (point q)
      S = cosDiaSumConst (cosBoundN x +ℕ cosBoundN (point q))
      rx≤ = recipPow2-mono (dia-≤ x n)
      ry≤ = recipPow2-mono (dia-≤ (point q) n)
      hpt : ∣ (centre x (M (cosDiaSeq x) n)
               - centre (point q) (M (cosDiaSeq (point q)) n)) ∣ ≤ w
      hpt =
        ≤-trans
          (≤-reflexive
            (cong ∣_∣
              (cong (λ z → centre x (M (cosDiaSeq x) n) - z)
                (centre-point q (M (cosDiaSeq (point q)) n)))))
          h
      g = cosDia-centre-gap-at x (point q) w n hpt
      a1 = *-monoˡ-≤-nonNeg Tx {{nonNegative (0≤cosDiaTailConst x)}} rx≤
      a2 = *-monoˡ-≤-nonNeg Ty
             {{nonNegative (0≤cosDiaTailConst (point q))}} ry≤
      mid = +-mono-≤ a1 (+-mono-≤ (≤-refl {S * w}) a2)
      shape = regroup Tx Ty S (recipPow2 n) w
  in ≤-<-trans
       (begin≤ ∣ (centre (cosDia x) n - centre (cosDia (point q)) n) ∣
         ≤⟨ g ⟩
         Tx * recipPow2 (M (cosDiaSeq x) n)
           + (S * w + Ty * recipPow2 (M (cosDiaSeq (point q)) n))
         ≤⟨ mid ⟩
         Tx * recipPow2 n + (S * w + Ty * recipPow2 n)
         ≤⟨ ≤-reflexive shape ⟩
         (Tx + Ty) * recipPow2 n + S * w
       ≤∎)
       (bd n N≤n)

-- If the sampled centre of `x` at each depth stays within `w` of the
-- rational `q`, the two cosines agree to `ε k` from some depth on. The
-- radius `w` is returned, so that callers can supply closeness at the
-- precision demanded.
--
-- 若 `x` 在每一深度上的采样中心与有理数 `q` 的距离不超过 `w`，则两条余弦
-- 自某深度起相差不超过 `ε k`。半径 `w` 由本引理给出，调用方按该精度提供
-- 靠近性。
cosDia-close-point :
  (x : RealI) (q : ℚ) (k : ℕ)
  → Σ (ℚ × ℕ) (λ (w , N) → (0ℚ < w)
      × ((n : ℕ) → N ≤ℕ n
         → ∣ (centre x (M (cosDiaSeq x) n) - q) ∣ ≤ w
         → ∣ (centre (cosDia x) n - centre (cosDia (point q)) n) ∣ < ε k))
cosDia-close-point x q k =
  let 0≤C : 0ℚ ≤ cosDiaTailConst x + cosDiaTailConst (point q)
      0≤C = +-mono-≤ (0≤cosDiaTailConst x) (0≤cosDiaTailConst (point q))
      0≤S : 0ℚ ≤ cosDiaSumConst (cosBoundN x +ℕ cosBoundN (point q))
      0≤S = 0≤cosDiaSumConst (cosBoundN x +ℕ cosBoundN (point q))
      budget = gapBudget (cosDiaTailConst x + cosDiaTailConst (point q))
                         (cosDiaSumConst (cosBoundN x +ℕ cosBoundN (point q)))
                         0≤C 0≤S k
      (w , N) = proj₁ budget
      0<w = proj₁ (proj₂ budget)
  in (w , N) , 0<w , close-bound x q k w N (proj₂ (proj₂ budget))

------------------------------------------------------------------------
-- Cosine at a nearby representative
--
-- 代表元靠近时的余弦

-- Equivalent representatives have equivalent diagonal cosines, with the
-- rational point read through `point`.
--
-- 等价的两个代表元其对角余弦也等价，有理点经 `point` 读入。
cosDia-near-point : (x : RealI) (q : ℚ) → x ≈ℝ point q → cosDia x ≈ℝ cosDia (point q)
cosDia-near-point x q x≈q k =
  let budget = cosDia-close-point x q k
      w = proj₁ (proj₁ budget)
      N₀ = proj₂ (proj₁ budget)
      0<w = proj₁ (proj₂ budget)
      cl = proj₂ (proj₂ budget)
      small = ε-archimedean w 0<w
      j = proj₁ small
      εj<w = proj₂ small
      near = x≈q j
      N₁ = proj₁ near
      close = proj₂ near
      N = N₀ +ℕ N₁
      N₀≤N = NP.m≤m+n N₀ N₁
      N₁≤N = NP.m≤n+m N₁ N₀
  in N , λ n N≤n →
       cl n (NP.≤-trans N₀≤N N≤n)
         (≤-trans
           (≤-reflexive
             (sym
               (cong ∣_∣
                 (cong (λ z → centre x (M (cosDiaSeq x) n) - z)
                   (centre-point q (M (cosDiaSeq x) n))))))
           (<⇒≤ (≤-<-trans
             (<⇒≤ (close (M (cosDiaSeq x) n)
                     (NP.≤-trans N₁≤N (NP.≤-trans N≤n (dia-≤ x n)))))
             εj<w)))

------------------------------------------------------------------------
-- Value at a nearby representative
--
-- 代表元靠近时的余弦值

-- A representative equivalent to a rational point takes the wide cosine
-- value at that point.
--
-- 与有理点等价的代表元取该点处的宽域余弦值。
cosDia-near-value : (x : RealI) (r : ℚ) (0≤r : 0ℚ ≤ r) (r≤2 : r ≤ 2ℚ)
  → x ≈ℝ point r → cosDia x ≈ℝ cosqW r 0≤r r≤2
cosDia-near-value x r 0≤r r≤2 x≈r =
  ≈ℝ-trans (cosDia-near-point x r x≈r) (cosDiaPoint≈cosqW r 0≤r r≤2)

-- The width budget of the squared magnitude.
--
-- 平方幅度的宽度预算。
square-budget : (c : RealI) → ℚ
square-budget c = width c 0 * width c 0 * half

-- The squared magnitude budget is non-negative.
--
-- 平方的幅度预算非负。
0≤square-budget : (c : RealI) → 0ℚ ≤ square-budget c
0≤square-budget c =
  mul-nonNeg (mul-nonNeg (0≤width-n c 0) (0≤width-n c 0)) (<⇒≤ 0<half)

------------------------------------------------------------------------
-- The centre of a square
--
-- 平方的中心

-- The centre of a square is its doubled-index centre squared from
-- some level on.
--
-- 平方的中心自某一层起等于其二倍下标中心的平方。
centre-square-close : (c : RealI) (k : ℕ)
  → Σ ℕ (λ N → (n : ℕ) → N ≤ℕ n
      → ∣ centre (c *ℝ c) n - centre c (n +ℕ n) * centre c (n +ℕ n) ∣ < ε k)
centre-square-close c k =
  let bd = recipPow2-bound (square-budget c) (0≤square-budget c) k
  in proj₁ bd , (λ n N≤n → ≤-<-trans (term1' c c n) (proj₂ bd n N≤n))

------------------------------------------------------------------------
-- The right-hand centre at doubled index
--
-- 二倍下标处的右端中心

-- The centre of the doubled square minus one is the centre of the square
-- added to itself, minus one.
--
-- 平方减一的中心等于平方中心自加后再减一。
centre-rhs : (c : RealI) (n : ℕ)
  → centre (((c *ℝ c) +ℝ (c *ℝ c)) -ℝ 1ℝ) n
    ≡ ((centre (c *ℝ c) n + centre (c *ℝ c) n) - 1ℚ)
centre-rhs c n =
  trans
    (centre-sub ((c *ℝ c) +ℝ (c *ℝ c)) 1ℝ n)
    (cong₂ _-_ (centre-add (c *ℝ c) (c *ℝ c) n) (centre-1ℝ n))

-- One layer of the right-hand centre bound: the doubled-index square
-- carries the budget of two squares.
--
-- 右端中心界的一层：二倍下标平方承担两份平方的预算。
rhs-centre-step : (c : RealI) (k n : ℕ)
  → square-budget c * recipPow2 n + square-budget c * recipPow2 n < ε k
  → ∣ centre (((c *ℝ c) +ℝ (c *ℝ c)) -ℝ 1ℝ) n
      - (((centre c (n +ℕ n) * centre c (n +ℕ n))
          + (centre c (n +ℕ n) * centre c (n +ℕ n))) - 1ℚ) ∣
    < ε k
rhs-centre-step c k n h< =
  let A = centre (c *ℝ c) n
      B = centre c (n +ℕ n) * centre c (n +ℕ n)
      r = recipPow2 n
      e : ((A + A) - 1ℚ) - ((B + B) - 1ℚ) ≡ (A - B) + (A - B)
      e = trans (cancel-common (A + A) (B + B) (- 1ℚ))
                (sub-add-split A B A B)
      h≤ : ∣ centre (((c *ℝ c) +ℝ (c *ℝ c)) -ℝ 1ℝ) n
             - ((B + B) - 1ℚ) ∣
           ≤ square-budget c * r + square-budget c * r
      h≤ = begin≤
             ∣ centre (((c *ℝ c) +ℝ (c *ℝ c)) -ℝ 1ℝ) n
               - ((B + B) - 1ℚ) ∣
           ≈⟨ cong (λ z → ∣ z - ((B + B) - 1ℚ) ∣) (centre-rhs c n) ⟩
             ∣ ((A + A) - 1ℚ) - ((B + B) - 1ℚ) ∣
           ≈⟨ cong ∣_∣ e ⟩
             ∣ (A - B) + (A - B) ∣
           ≤⟨ ∣p+q∣≤∣p∣+∣q∣ (A - B) (A - B) ⟩
             ∣ A - B ∣ + ∣ A - B ∣
           ≤⟨ +-mono-≤ (term1' c c n) (term1' c c n) ⟩
             square-budget c * r + square-budget c * r
           ≤∎
  in ≤-<-trans h≤ h<

-- The right-hand centre is the doubled square of the doubled-index
-- centre, up to a vanishing error.
--
-- 右端中心与其二倍下标中心之平方的两倍相差一个消失的误差。
cosRhs-centre-close : (c : RealI) (k : ℕ)
  → Σ ℕ (λ N → (n : ℕ) → N ≤ℕ n
      → ∣ centre (((c *ℝ c) +ℝ (c *ℝ c)) -ℝ 1ℝ) n
          - (((centre c (n +ℕ n) * centre c (n +ℕ n))
              + (centre c (n +ℕ n) * centre c (n +ℕ n))) - 1ℚ)
        ∣ < ε k)
cosRhs-centre-close c k =
  let K = square-budget c
      C = K + K
      0≤C = +-mono-≤ (0≤square-budget c) (0≤square-budget c)
      bd = recipPow2-bound C 0≤C k
  in proj₁ bd , (λ n N≤n →
       rhs-centre-step c k n
         (≤-<-trans (≤-reflexive (sym (*-distribʳ-+ (recipPow2 n) K K)))
                    (proj₂ bd n N≤n)))

------------------------------------------------------------------------
-- The gap to the frozen point value
--
-- 与冻结点值的差界

-- The frozen point cosine of the n-th sampled centre.
--
-- 第 n 个采样中心处的冻结点余弦。
cosqWAt-c : (x : RealI) (cb : (m : ℕ) → ∣ centre x m ∣ ≤ 2ℚ) (n : ℕ) → ℚ
cosqWAt-c x cb n =
  altSum (cosAbs ∣ centre x (M (cosDiaSeq x) n) ∣)
    (cosqW-idx ∣ centre x (M (cosDiaSeq x) n) ∣
      (0≤∣p∣ (centre x (M (cosDiaSeq x) n)))
      (cb (M (cosDiaSeq x) n)) n)

-- The frozen point cosine of the n-th sampled centre.
--
-- 第 n 个采样中心处的冻结点余弦。
cosqWAt : (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (n : ℕ) → ℚ
cosqWAt x xb n =
  cosqWAt-c x (λ m → abs-centre≤two-mag x m xb) n

-- At each level past the modulus, the frozen prefix and the wide prefix
-- of the same centre differ by less than the tolerance.
--
-- 在模数之后的每一层，同一中心的冻结前缀与宽域前缀之差小于容差。
cosDia-gap-at-c : (x : RealI) (cb : (m : ℕ) → ∣ centre x m ∣ ≤ 2ℚ) (k n : ℕ)
  → cosW-mod k ≤ℕ n
  → ∣ cosDiaTerm x (M (cosDiaSeq x) n) - cosqWAt-c x cb n ∣ < ε k
cosDia-gap-at-c x cb k n N≤n =
  let
    c = centre x (M (cosDiaSeq x) n)
    0≤c = 0≤∣p∣ c
    c≤2 = cb (M (cosDiaSeq x) n)
    X = 3 +ℕ cosBoundN x +ℕ M (cosDiaSeq x) n
    Y = cosqW-idx ∣ c ∣ 0≤c c≤2 n
    N≤M : cosW-mod k ≤ℕ M (cosDiaSeq x) n
    N≤M = beginℕ≤ cosW-mod k
      ≤ℕ⟨ N≤n ⟩
      n
      ≤ℕ⟨ NP.n≤1+n n ⟩
      suc n
      ≤ℕ⟨ dia-lb x n ⟩
      M (cosDiaSeq x) n
      ≤ℕ∎
    hX : suc (cosW-mod k) ≤ℕ X
    hX = NP.≤-trans (s≤s N≤M)
      (s≤s (NP.m≤n+m (M (cosDiaSeq x) n) (2 +ℕ cosBoundN x)))
    hY : suc (cosW-mod k) ≤ℕ Y
    hY = NP.≤-trans (s≤s N≤n) (cosqW-idx-suc ∣ c ∣ 0≤c c≤2 n)
  in cosPairW ∣ c ∣ 0≤c c≤2 k X Y hX hY

-- The gap is uniform from the modulus on.
--
-- 自模数起，该差界一致成立。
cosDia-gap-c : (x : RealI) (cb : (m : ℕ) → ∣ centre x m ∣ ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ cosDiaTerm x (M (cosDiaSeq x) n) - cosqWAt-c x cb n ∣ < ε k)
cosDia-gap-c x cb k = cosW-mod k , cosDia-gap-at-c x cb k

-- The same gap read on the centres of the diagonal cosine.
--
-- 同一差界在对角余弦的中心上读出。
cosDia-gap-centre-c : (x : RealI) (cb : (m : ℕ) → ∣ centre x m ∣ ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia x) n - cosqWAt-c x cb n ∣ < ε k)
cosDia-gap-centre-c x cb k =
  let
    N = proj₁ (cosDia-gap-c x cb k)
    h = proj₂ (cosDia-gap-c x cb k)
  in N , λ n N≤n →
       <-respˡ-≡
         (sym (cong (λ z → ∣ z - cosqWAt-c x cb n ∣)
           (centre-cauchy→realI (cosDiaSeq x) n)))
         (h n N≤n)

-- The same gap read on the centres of the diagonal cosine.
--
-- 同一差界在对角余弦的中心上读出。
cosDia-gap-centre : (x : RealI) (xb : mag (RealI.l x) (RealI.u x) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia x) n - cosqWAt x xb n ∣ < ε k)
cosDia-gap-centre x xb k =
  cosDia-gap-centre-c x (λ m → abs-centre≤two-mag x m xb) k

------------------------------------------------------------------------
-- The centre at a doubled argument
--
-- 倍角自变量处的中心

-- Adding a number to itself doubles its centre.
--
-- 一数与自身相加，其中心就是两倍中心。
centre-double : (x : RealI) (n : ℕ)
  → centre (x +ℝ x) n ≡ centre x n + centre x n
centre-double x n = centre-add x x n

-- The frozen point cosine is a centre of the point-layer cosine.
--
-- 冻结点余弦就是点层余弦的一个中心。
cosqWAt-centre-c : (y : RealI) (cb : (m : ℕ) → ∣ centre y m ∣ ≤ 2ℚ) (n : ℕ)
  → cosqWAt-c y cb n
      ≡ centre (cosqW ∣ centre y (M (cosDiaSeq y) n) ∣
                 (0≤∣p∣ (centre y (M (cosDiaSeq y) n)))
                 (cb (M (cosDiaSeq y) n))) n
cosqWAt-centre-c y cb n =
  sym (centre-altLimit (cosAbs ∣ centre y (M (cosDiaSeq y) n) ∣)
        (λ k → suc (cosW-mod k))
        (cosPairW ∣ centre y (M (cosDiaSeq y) n) ∣
          (0≤∣p∣ (centre y (M (cosDiaSeq y) n)))
          (cb (M (cosDiaSeq y) n)))
        n)

-- The frozen point cosine is a centre of the point-layer cosine.
--
-- 冻结点余弦就是点层余弦的一个中心。
cosqWAt-centre : (y : RealI) (yb : mag (RealI.l y) (RealI.u y) ≤ 2ℚ) (n : ℕ)
  → cosqWAt y yb n
      ≡ centre (cosqW ∣ centre y (M (cosDiaSeq y) n) ∣
                 (0≤∣p∣ (centre y (M (cosDiaSeq y) n)))
                 (abs-centre≤two-mag y (M (cosDiaSeq y) n) yb)) n
cosqWAt-centre y yb n =
  cosqWAt-centre-c y (λ m → abs-centre≤two-mag y m yb) n

-- The frozen centre of the doubled argument.
--
-- 倍角自变量的冻结中心。
doubleCentre : (x : RealI) (n : ℕ) → ℚ
doubleCentre x n = ∣ centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n) ∣

-- The gap at the doubled argument, read on the point-layer cosine.
--
-- 倍角自变量上的差界，写成点层余弦的中心。
cosDia-gap-double-c : (x : RealI) (cb : (m : ℕ) → ∣ centre (x +ℝ x) m ∣ ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia (x +ℝ x)) n
          - centre (cosqW (doubleCentre x n)
              (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
              (cb (M (cosDiaSeq (x +ℝ x)) n))) n ∣ < ε k)
cosDia-gap-double-c x cb k =
  let
    N = proj₁ (cosDia-gap-centre-c (x +ℝ x) cb k)
    h = proj₂ (cosDia-gap-centre-c (x +ℝ x) cb k)
  in N , λ n N≤n →
       <-respˡ-≡
         (cong (λ z → ∣ centre (cosDia (x +ℝ x)) n - z ∣)
           (cosqWAt-centre-c (x +ℝ x) cb n))
         (h n N≤n)

------------------------------------------------------------------------
-- The gap at the doubled argument, read on the point-layer cosine.
--
-- 倍角自变量上的差界，写成点层余弦的中心。
cosDia-gap-double : (x : RealI) (xb : mag (RealI.l (x +ℝ x)) (RealI.u (x +ℝ x)) ≤ 2ℚ) (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosDia (x +ℝ x)) n
          - centre (cosqW (doubleCentre x n)
              (0≤∣p∣ (centre (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n)))
              (abs-centre≤two-mag (x +ℝ x) (M (cosDiaSeq (x +ℝ x)) n) xb)) n ∣ < ε k)
cosDia-gap-double x xb k =
  cosDia-gap-double-c x (λ m → abs-centre≤two-mag (x +ℝ x) m xb) k

-- Transporting the wide cosine along numeric equality
--
-- 沿数值相等搬运宽域余弦

-- Numerically equal arguments give equal wide cosines.
--
-- 数值相等的自变量给出相等的宽域余弦。
cosqW-eq : (a b : ℚ) (0≤a : 0ℚ ≤ a) (a≤2 : a ≤ 2ℚ)
           (0≤b : 0ℚ ≤ b) (b≤2 : b ≤ 2ℚ)
         → a ≡ b → cosqW a 0≤a a≤2 ≈ℝ cosqW b 0≤b b≤2
cosqW-eq a b 0≤a a≤2 0≤b b≤2 e =
  altLimit-cong-eq (cosAbs a) (cosAbs b)
    (λ k → suc (cosW-mod k)) (λ k → suc (cosW-mod k))
    (cosPairW a 0≤a a≤2) (cosPairW b 0≤b b≤2)
    (λ j → cong (λ z → cosAbs z j) e)

------------------------------------------------------------------------
-- Unfolding the doubled centre
--
-- 展开加倍中心

-- The doubled centre is the absolute value of the doubled sample.
--
-- 加倍中心等于加倍样本的绝对值。
doubleCentre-eq : (x : RealI) (n : ℕ)
  → doubleCentre x n
      ≡ ∣ centre x (M (cosDiaSeq (x +ℝ x)) n)
          + centre x (M (cosDiaSeq (x +ℝ x)) n) ∣
doubleCentre-eq x n =
  cong (λ z → ∣ z ∣) (centre-add x x (M (cosDiaSeq (x +ℝ x)) n))

-- A non-negative sample makes the doubled centre the plain sum.
--
-- 非负样本使加倍中心化为普通和。
doubleCentre-nonneg : (x : RealI) (n : ℕ)
  → (0≤q : 0ℚ ≤ centre x (M (cosDiaSeq (x +ℝ x)) n))
  → doubleCentre x n
      ≡ centre x (M (cosDiaSeq (x +ℝ x)) n)
        + centre x (M (cosDiaSeq (x +ℝ x)) n)
doubleCentre-nonneg x n 0≤q =
  let
    q = centre x (M (cosDiaSeq (x +ℝ x)) n)
    0≤2q = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ))) (+-mono-≤ 0≤q 0≤q)
  in begin
    doubleCentre x n
      ≡⟨ doubleCentre-eq x n ⟩
    ∣ q + q ∣
      ≡⟨ 0≤p⇒∣p∣≡p 0≤2q ⟩
    q + q
  ∎

------------------------------------------------------------------------
-- The doubled absolute value
--
-- 绝对值的加倍

-- Doubling commutes with the absolute value.
--
-- 加倍与绝对值交换。
abs-double : (q : ℚ) → ∣ q + q ∣ ≡ ∣ q ∣ + ∣ q ∣
abs-double q =
  case ∣p∣≡p∨∣p∣≡-p q of λ where
    (inj₁ h) →
      let
        q-nn : 0ℚ ≤ q
        q-nn = ≤-trans (0≤∣p∣ q) (≤-reflexive h)
      in begin
        ∣ q + q ∣
          ≡⟨ 0≤p⇒∣p∣≡p (+-mono-≤ q-nn q-nn) ⟩
        q + q
          ≡⟨ sym (cong₂ _+_ h h) ⟩
        ∣ q ∣ + ∣ q ∣
        ∎
    (inj₂ h) →
      let
        -q-nn : 0ℚ ≤ - q
        -q-nn = ≤-trans (0≤∣p∣ q) (≤-reflexive h)
        -q-q-nn : 0ℚ ≤ - q + - q
        -q-q-nn = ≤-trans (≤-reflexive (sym (+-identityˡ 0ℚ)))
                    (+-mono-≤ -q-nn -q-nn)
        -q+q-nn : 0ℚ ≤ - (q + q)
        -q+q-nn = ≤-trans -q-q-nn (≤-reflexive (sym (neg-distrib-+ q q)))
      in begin
        ∣ q + q ∣
          ≡⟨ sym (∣-p∣≡∣p∣ (q + q)) ⟩
        ∣ - (q + q) ∣
          ≡⟨ 0≤p⇒∣p∣≡p -q+q-nn ⟩
        - (q + q)
          ≡⟨ neg-distrib-+ q q ⟩
        - q + - q
          ≡⟨ sym (cong₂ _+_ h h) ⟩
        ∣ q ∣ + ∣ q ∣
        ∎

------------------------------------------------------------------------
-- Transport of the wide cosine along the doubling identity
--
-- 沿加倍恒等式搬运宽域余弦

-- The wide cosine of a doubled argument agrees with the doubled absolute argument.
--
-- 加倍自变量的宽域余弦与加倍绝对值自变量的宽域余弦一致。
cosqW-abs-double : (q : ℚ)
  (0≤a : 0ℚ ≤ ∣ q + q ∣) (a≤2 : ∣ q + q ∣ ≤ 2ℚ)
  (0≤b : 0ℚ ≤ ∣ q ∣ + ∣ q ∣) (b≤2 : ∣ q ∣ + ∣ q ∣ ≤ 2ℚ)
  → cosqW ∣ q + q ∣ 0≤a a≤2 ≈ℝ cosqW (∣ q ∣ + ∣ q ∣) 0≤b b≤2
cosqW-abs-double q 0≤a a≤2 0≤b b≤2 =
  cosqW-eq ∣ q + q ∣ (∣ q ∣ + ∣ q ∣) 0≤a a≤2 0≤b b≤2 (abs-double q)

------------------------------------------------------------------------
-- Stability at a common index
--
-- 同一下标处的稳定性

-- The wide sampling index dominates the requested level.
--
-- 宽域采样下标支配所要求的层数。
idx-dominates : (q : ℚ) (0≤q : 0ℚ ≤ q) (q≤2 : q ≤ 2ℚ) (k n : ℕ)
  → cosW-mod k ≤ℕ n
  → suc (cosW-mod k) ≤ℕ cosqW-idx q 0≤q q≤2 n
idx-dominates q 0≤q q≤2 k n N≤n =
  NP.≤-trans (s≤s N≤n) (cosqW-idx-suc q 0≤q q≤2 n)

-- Two nearby rational points have nearby wide cosine centres.
--
-- 两个相近有理点的宽域余弦中心相近。
cosqW-centre-gap :
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r)
  (q≤2 : q ≤ 2ℚ) (r≤2 : r ≤ 2ℚ) (k n : ℕ)
  (N≤n : cosW-mod k ≤ℕ n)
  → ∣ centre (cosqW q 0≤q q≤2) n - centre (cosqW r 0≤r r≤2) n ∣
    ≤ ε k + (∣ q - r ∣ * cosDiaSumConst 2 + ε k)
cosqW-centre-gap q r 0≤q 0≤r q≤2 r≤2 k n N≤n =
  let Tq = cosqW-idx q 0≤q q≤2 n
      Tr = cosqW-idx r 0≤r r≤2 n
      T = Tq +ℕ Tr
      Aq = altSum (cosAbs q) Tq
      Ar = altSum (cosAbs r) Tr
      AqT = altSum (cosAbs q) T
      ArT = altSum (cosAbs r) T
      N≤Tq : suc (cosW-mod k) ≤ℕ Tq
      N≤Tq = idx-dominates q 0≤q q≤2 k n N≤n
      N≤Tr : suc (cosW-mod k) ≤ℕ Tr
      N≤Tr = idx-dominates r 0≤r r≤2 k n N≤n
      Tq≤T : Tq ≤ℕ T
      Tq≤T = NP.m≤m+n Tq Tr
      N≤T : suc (cosW-mod k) ≤ℕ T
      N≤T = NP.≤-trans N≤Tq Tq≤T
      1≤T : 1 ≤ℕ T
      1≤T = NP.≤-trans (NP.≤-trans (s≤s z≤n) N≤Tq) Tq≤T
  in ≤-trans
       (≤-reflexive
         (cong₂ (λ a b → ∣ a - b ∣)
           (centre-cosqW q 0≤q q≤2 n)
           (centre-cosqW r 0≤r r≤2 n)))
       (begin≤ ∣ Aq - Ar ∣
         ≤⟨ tri-diff Aq AqT Ar ⟩
         ∣ Aq - AqT ∣ + ∣ AqT - Ar ∣
         ≤⟨ +-mono-≤
              (<⇒≤ (cosPairW q 0≤q q≤2 k Tq T N≤Tq N≤T))
              (≤-trans (tri-diff AqT ArT Ar)
                (+-mono-≤
                  (cosDiaMidSym q r 0≤q 0≤r 2 q≤2 r≤2 T 1≤T)
                  (<⇒≤ (cosPairW r 0≤r r≤2 k T Tr N≤T N≤Tr)))) ⟩
         ε k + (∣ q - r ∣ * cosDiaSumConst 2 + ε k)
         ≤∎)

------------------------------------------------------------------------
-- Strict form with an explicit level
--
-- 带显式层数的严格形式

-- Three copies at the quadruple level lie below one copy at the level.
--
-- 四分层处的三份容差落在该层一份容差之下。
three-parts : (k : ℕ)
  → ε (ε-level k) + (ε (ε-level k) + ε (ε-level k)) < ε k
three-parts k =
  let j = ε-level k
  in _≤⟨_⟩<[_] (ε j + (ε j + ε j))
       (≤-reflexive (+-comm (ε j) (ε j + ε j)))
       (ε-triple k)

-- Nearby rational points stay within tolerance from a level on.
--
-- 相近有理点自某一层起落在容差之内。
cosqW-centre-close :
  (q r : ℚ) (0≤q : 0ℚ ≤ q) (0≤r : 0ℚ ≤ r)
  (q≤2 : q ≤ 2ℚ) (r≤2 : r ≤ 2ℚ) (k : ℕ)
  (mid≤ : ∣ q - r ∣ * cosDiaSumConst 2 ≤ ε (ε-level k))
  → Σ ℕ (λ N → (n : ℕ) → N ≤ℕ n
      → ∣ centre (cosqW q 0≤q q≤2) n - centre (cosqW r 0≤r r≤2) n ∣ < ε k)
cosqW-centre-close q r 0≤q 0≤r q≤2 r≤2 k mid≤ =
  cosW-mod (ε-level k) , (λ n N≤n →
    _≤⟨_⟩<[_]
      ∣ centre (cosqW q 0≤q q≤2) n - centre (cosqW r 0≤r r≤2) n ∣
      (≤-trans
        (cosqW-centre-gap q r 0≤q 0≤r q≤2 r≤2 (ε-level k) n N≤n)
        (+-mono-≤ (≤-refl {ε (ε-level k)})
          (+-mono-≤ mid≤ (≤-refl {ε (ε-level k)}))))
      (three-parts k))

------------------------------------------------------------------------
-- Equal arguments give equal wide cosine centres
--
-- 相等的自变量给出相等的宽域余弦中心

-- Two window proofs on the same argument compute different truncation
-- lengths; when the two arguments are equal the centre gap pays only the
-- two tail tolerances, so the centres agree to any tolerance from one
-- level on.
--
-- 同一自变量上的两种窗口证明算出不同的截断长度；两个自变量相等时，中心差界
-- 只付两段尾部容差，故两个中心自某一层起落在任意容差内。
cosqW-eq-centre :
  (a b : ℚ) (0≤a : 0ℚ ≤ a) (a≤2 : a ≤ 2ℚ) (0≤b : 0ℚ ≤ b) (b≤2 : b ≤ 2ℚ)
  → a ≡ b → (k : ℕ)
  → Σ ℕ (λ N → ∀ n → N ≤ℕ n
      → ∣ centre (cosqW a 0≤a a≤2) n
          - centre (cosqW b 0≤b b≤2) n ∣ < ε k)
cosqW-eq-centre a b 0≤a a≤2 0≤b b≤2 e k = suc (cosW-mod J) , step
  where
  J : ℕ
  J = ε-level k

  zero : ∣ a - b ∣ ≡ 0ℚ
  zero = trans (sym (cong (λ z → ∣ a - z ∣) e)) (abs-self-diff a)

  vanish : ε J + (∣ a - b ∣ * cosDiaSumConst 2 + ε J) ≡ ε J + ε J
  vanish =
    trans
      (cong (λ z → ε J + (z + ε J))
        (trans (cong (λ z → z * cosDiaSumConst 2) zero)
               (*-zeroˡ (cosDiaSumConst 2))))
      (cong (λ z → ε J + z) (+-identityˡ (ε J)))

  two< : ε J + ε J < ε k
  two< =
    ≤-<-trans
      (+-mono-≤ (≤-refl {ε J}) (le-plus (ε J) (ε J) (<⇒≤ (0<ε J))))
      (three-parts k)

  step : ∀ n → suc (cosW-mod J) ≤ℕ n
       → ∣ centre (cosqW a 0≤a a≤2) n
           - centre (cosqW b 0≤b b≤2) n ∣ < ε k
  step n N≤n =
    ≤-<-trans
      (begin≤ ∣ centre (cosqW a 0≤a a≤2) n - centre (cosqW b 0≤b b≤2) n ∣
       ≤⟨ cosqW-centre-gap a b 0≤a 0≤b a≤2 b≤2 J n
            (NP.≤-trans (NP.n≤1+n (cosW-mod J)) N≤n) ⟩
         ε J + (∣ a - b ∣ * cosDiaSumConst 2 + ε J)
       ≤⟨ ≤-reflexive vanish ⟩
         ε J + ε J
       ≤∎)
      two<
