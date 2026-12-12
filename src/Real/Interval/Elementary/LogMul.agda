------------------------------------------------------------------------
-- The multiplication law of the logarithm
--
-- 对数的乘法律
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Elementary.LogMul where

open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; _+_; _-_; _*_; _<_)
open import Data.Rational.Properties using
  (+-assoc; +-comm; +-identityˡ; +-identityʳ; *-comm; *-distribˡ-+; *-identityʳ)
open import Relation.Binary.PropositionalEquality using
  (_≡_; cong; sym; module ≡-Reasoning)
open ≡-Reasoning

open import Real using (half)
open import Real.Interval using (RealI; embedℚ)
open import Real.Interval.Arith using (0ℝ; 1ℝ; _+ℝ_; _-ℝ_)
open import Real.Interval.ArithLaws using
  (+ℝ-assoc; +ℝ-comm; +ℝ-identityˡ; sub-add-cancelℝ)
open import Real.Interval.DensityArch using (≤ℝ-of-slack)
open import Real.Interval.Embed using (0ℝ<ℝ1ℝ; embedℚ-+; embedℚ-cong)
open import Real.Interval.Equiv using (_≈ℝ_; ≈ℝ-refl; ≈ℝ-sym; ≈ℝ-trans)
open import Real.Interval.Exp.Bisect using (half-add)
open import Real.Interval.Exp.Full using (expq-total; expq-total-pos)
open import Real.Interval.Exp.MulTotal using (expq-mul-total)
open import Real.Interval.Elementary.Continuous using (rat-above; rat-below)
open import Real.Interval.Elementary.LogAdjunction using
  (expq-lt-of-rat-lt-log; log-total-le-expq; log-total-lt-expq
  ; rat-le-log-of-expq-lt)
open import Real.Interval.Log.Full using (logℝ-total)
open import Real.Interval.Mul using (_*ℝ_)
open import Real.Interval.Mul.Laws using (*ℝ-comm)
open import Real.Interval.Mul.Order using
  (pos*pos; <-*mono; *ℝ-≤-mono; ≈-<-respʳ; ≤-resp-≈ˡ; ≤-resp-≈ʳ; +ℝ-cong)
open import Real.Interval.Order using (_<ℝ_; <-trans)
open import Real.Interval.OrderComplete.Base using (_≤ℝ_; ≤ℝ-trans)
open import Real.Interval.OrderLaws using
  (≈-<-resp; <-+mono; halved-tolerance-pos)
open import Real.Interval.OrderLe using
  (<⇒≤ℝ; ≤ℝ-antisym; ≤ℝ-+-mono; <-≤ℝ-trans; ≤ℝ-<trans)
open import Real.Interval.Recip using (recipℝ)
open import Real.Interval.RecipLaws using (recipℝ-1)
open import Real.Interval.RecipOrder using (recipℝ-strict-antitone-of)
open import Real.Interval.Reasoning.Equiv using (beginℝ_; _≈ℝ⟨_⟩_; _∎ℝ)

------------------------------------------------------------------------
-- Rational slack
--
-- 有理余量

-- A tolerance is split into two equal parts that add back to it, and the
-- two shifted rationals of a pair are reshuffled into one shifted sum.
--
-- 容差拆成两半之后相加还原，一对平移过的有理点则并成一个平移之和。
mid-shift : (m r : ℚ) → m + (r + m) ≡ r + (m + m)
mid-shift m r =
  begin
    m + (r + m)
      ≡⟨ sym (+-assoc m r m) ⟩
    (m + r) + m
      ≡⟨ cong (_+ m) (+-comm m r) ⟩
    (r + m) + m
      ≡⟨ +-assoc r m m ⟩
    r + (m + m)
      ∎

-- Sum shift: once the doubled shift equals `e`, the two shifted points recombine into `p + r` shifted by `e`.
--
-- 和式平移：当双倍平移量等于 `e` 时，两个平移过的点并成 `p + r` 再平移 `e`。
sum-shift : (p r m e : ℚ) → m + m ≡ e → (p + m) + (r + m) ≡ (p + r) + e
sum-shift p r m e eq =
  begin
    (p + m) + (r + m)
      ≡⟨ +-assoc p m (r + m) ⟩
    p + (m + (r + m))
      ≡⟨ cong (p +_) (mid-shift m r) ⟩
    p + (r + (m + m))
      ≡⟨ cong (p +_) (cong (r +_) eq) ⟩
    p + (r + e)
      ≡⟨ sym (+-assoc p r e) ⟩
    (p + r) + e
      ∎

-- A doubled shift is the shift by the whole tolerance: `embedℚ m +ℝ embedℚ m ≈ℝ embedℚ e` whenever `m + m ≡ e`.
--
-- 双倍平移即整份容差的平移：只要 `m + m ≡ e`，就有 `embedℚ m +ℝ embedℚ m ≈ℝ embedℚ e`。
emb-double : (m e : ℚ) (eq : m + m ≡ e) →
             embedℚ m +ℝ embedℚ m ≈ℝ embedℚ e
emb-double m e eq =
  ≈ℝ-trans (≈ℝ-sym (embedℚ-+ m m)) (embedℚ-cong eq)

------------------------------------------------------------------------
-- Shifting a sum of reals
--
-- 实数和的平移

-- Two points, each shifted by the same half tolerance, are the unshifted
-- sum shifted by the whole tolerance.
--
-- 两个各平移了半个容差的点相加，等于未平移之和平移整个容差。
shift-sum-emb : (p r m e : ℚ) (eq : m + m ≡ e) →
  (embedℚ p +ℝ embedℚ m) +ℝ (embedℚ r +ℝ embedℚ m)
    ≈ℝ embedℚ (p + r) +ℝ embedℚ e
shift-sum-emb p r m e eq =
  beginℝ
    (embedℚ p +ℝ embedℚ m) +ℝ (embedℚ r +ℝ embedℚ m)
      ≈ℝ⟨ +ℝ-cong (≈ℝ-sym (embedℚ-+ p m)) (≈ℝ-sym (embedℚ-+ r m)) ⟩
    embedℚ (p + m) +ℝ embedℚ (r + m)
      ≈ℝ⟨ ≈ℝ-sym (embedℚ-+ (p + m) (r + m)) ⟩
    embedℚ ((p + m) + (r + m))
      ≈ℝ⟨ embedℚ-cong (sum-shift p r m e eq) ⟩
    embedℚ ((p + r) + e)
      ≈ℝ⟨ embedℚ-+ (p + r) e ⟩
    embedℚ (p + r) +ℝ embedℚ e
      ∎ℝ

-- Reals shift like rationals do: pulling a shifted point out of the middle leaves the doubled shift at the end.
--
-- 实数的平移与有理数同样：把平移过的点从中间提出，末尾便留下双倍的平移。
mid-shift-real : (y : RealI) (m : ℚ) →
  embedℚ m +ℝ (y +ℝ embedℚ m)
    ≈ℝ y +ℝ (embedℚ m +ℝ embedℚ m)
mid-shift-real y m =
  beginℝ
    embedℚ m +ℝ (y +ℝ embedℚ m)
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc (embedℚ m) y (embedℚ m)) ⟩
    (embedℚ m +ℝ y) +ℝ embedℚ m
      ≈ℝ⟨ +ℝ-cong (+ℝ-comm (embedℚ m) y) (≈ℝ-refl {x = embedℚ m}) ⟩
    (y +ℝ embedℚ m) +ℝ embedℚ m
      ≈ℝ⟨ +ℝ-assoc y (embedℚ m) (embedℚ m) ⟩
    y +ℝ (embedℚ m +ℝ embedℚ m)
      ∎ℝ

-- The pair of shifted reals is the unshifted sum shifted once by the whole tolerance.
--
-- 两个平移过的实数之和，就是未平移之和平移整份容差。
sum-shift-real : (x y : RealI) (m e : ℚ) (eq : m + m ≡ e) →
  (x +ℝ embedℚ m) +ℝ (y +ℝ embedℚ m) ≈ℝ (x +ℝ y) +ℝ embedℚ e
sum-shift-real x y m e eq =
  beginℝ
    (x +ℝ embedℚ m) +ℝ (y +ℝ embedℚ m)
      ≈ℝ⟨ +ℝ-assoc x (embedℚ m) (y +ℝ embedℚ m) ⟩
    x +ℝ (embedℚ m +ℝ (y +ℝ embedℚ m))
      ≈ℝ⟨ +ℝ-cong (≈ℝ-refl {x = x}) (mid-shift-real y m) ⟩
    x +ℝ (y +ℝ (embedℚ m +ℝ embedℚ m))
      ≈ℝ⟨ +ℝ-cong (≈ℝ-refl {x = x})
             (+ℝ-cong (≈ℝ-refl {x = y}) (emb-double m e eq)) ⟩
    x +ℝ (y +ℝ embedℚ e)
      ≈ℝ⟨ ≈ℝ-sym (+ℝ-assoc x y (embedℚ e)) ⟩
    (x +ℝ y) +ℝ embedℚ e
      ∎ℝ

------------------------------------------------------------------------
-- Rational points around a real
--
-- 实数附近的有理点

-- The two windows around a real: a point below it within `m`, and a point
-- above it within `m`, each with the pair of bounds it is chosen for.
--
-- 实数两侧的两个窗：下方 `m` 之内的一点与上方 `m` 之内的一点，各自带着
-- 取点时所用的那对界。
BelowPoint : (x : RealI) (m : ℚ) → Set
BelowPoint x m = Σ ℚ (λ p → (x -ℝ embedℚ m <ℝ embedℚ p) × (embedℚ p <ℝ x))

-- The mirrored window: a rational point above the real, strictly below the shifted upper bound, together with both bounds.
--
-- 镜像的窗：实数上方的一点，严格低于平移过的上界，并带着那两个界。
AbovePoint : (x : RealI) (m : ℚ) → Set
AbovePoint x m = Σ ℚ (λ q → (x <ℝ embedℚ q) × (embedℚ q <ℝ x +ℝ embedℚ m))

-- The rational point picked below the real.
--
-- 下方有理点：窗中取定的那一点。
below-rat : (x : RealI) (m : ℚ) (w : BelowPoint x m) → ℚ
below-rat x m w = proj₁ w

-- That point stays within the tolerance below the real.
--
-- 该点在实数下方一容差之内。
below-near : (x : RealI) (m : ℚ) (w : BelowPoint x m) →
             x -ℝ embedℚ m <ℝ embedℚ (proj₁ w)
below-near x m w = proj₁ (proj₂ w)

-- That point lies strictly below the real.
--
-- 该点严格低于实数。
below-lt : (x : RealI) (m : ℚ) (w : BelowPoint x m) →
           embedℚ (proj₁ w) <ℝ x
below-lt x m w = proj₂ (proj₂ w)

-- The rational point picked above the real.
--
-- 上方有理点：窗中取定的那一点。
above-rat : (x : RealI) (m : ℚ) (w : AbovePoint x m) → ℚ
above-rat x m w = proj₁ w

-- That point lies strictly above the real.
--
-- 该点严格高于实数。
above-gt : (x : RealI) (m : ℚ) (w : AbovePoint x m) →
           x <ℝ embedℚ (proj₁ w)
above-gt x m w = proj₁ (proj₂ w)

-- That point stays within the tolerance above the real.
--
-- 该点在实数上方一容差之内。
above-ub : (x : RealI) (m : ℚ) (w : AbovePoint x m) →
           embedℚ (proj₁ w) <ℝ x +ℝ embedℚ m
above-ub x m w = proj₂ (proj₂ w)

------------------------------------------------------------------------
-- Elementary slack steps
--
-- 初等余量步

sub-lt-add : (x : RealI) (p : ℚ) (e : ℚ)
             (h : x -ℝ embedℚ e <ℝ embedℚ p) →
             x <ℝ embedℚ p +ℝ embedℚ e
sub-lt-add x p e h =
  ≈-<-resp (sub-add-cancelℝ x (embedℚ e))
    (<-+mono (x -ℝ embedℚ e) (embedℚ p) (embedℚ e) h)

-- Strict inequalities add: one strict bound on each summand gives one strict bound on the sum.
--
-- 严格序相加：两个加数各有一道严格界，和便得到一道严格界。
add-two-lt : (x x' y y' : RealI) → x <ℝ x' → y <ℝ y' →
             x +ℝ y <ℝ x' +ℝ y'
add-two-lt x x' y y' hx hy =
  <-trans (<-+mono x x' y hx)
    (≈-<-respʳ (+ℝ-comm y' x')
      (≈-<-resp (≈ℝ-sym (+ℝ-comm x' y)) (<-+mono y y' x' hy)))

-- Strict inequalities multiply once the larger factors are positive.
--
-- 较大的两个因子为正时，严格序可以相乘。
prod-two-lt : (c d a b : RealI) (0<d : 0ℝ <ℝ d) (0<a : 0ℝ <ℝ a)
              (c<a : c <ℝ a) (d<b : d <ℝ b) →
              c *ℝ d <ℝ a *ℝ b
prod-two-lt c d a b 0<d 0<a c<a d<b =
  <-trans (<-*mono c a d c<a 0<d)
    (≈-<-respʳ (*ℝ-comm b a)
      (≈-<-resp (*ℝ-comm d a) (<-*mono d b a d<b 0<a)))

-- A weak inequality survives multiplication by a nonnegative factor on the left.
--
-- 弱序在左侧乘上非负因子后保持不变。
le-*-left : (x y z : RealI) (x≤y : x ≤ℝ y) (0≤z : 0ℝ ≤ℝ z) →
            z *ℝ x ≤ℝ z *ℝ y
le-*-left x y z x≤y 0≤z =
  ≤-resp-≈ʳ (≤-resp-≈ˡ (*ℝ-comm x z) (*ℝ-≤-mono x y z x≤y 0≤z))
    (*ℝ-comm y z)

------------------------------------------------------------------------
-- Squeezing a sum and a product
--
-- 收拢和与积

-- The bounds are pushed to the shifted points first and only then compared
-- with the target, so that the slack is spent on one side at a time.
--
-- 先把两端的界推到平移过的点上，再与目标比较，使余量一次只花在一侧。
slack-add :
  (x y z : RealI) (p r m e : ℚ)
  (near-p : x -ℝ embedℚ m <ℝ embedℚ p)
  (near-r : y -ℝ embedℚ m <ℝ embedℚ r)
  (pair : embedℚ (p + r) ≤ℝ z)
  (m-add : m + m ≡ e) →
  x +ℝ y ≤ℝ z +ℝ embedℚ e
slack-add x y z p r m e near-p near-r pair m-add =
  <⇒≤ℝ
    (<-≤ℝ-trans
      (≈-<-respʳ (shift-sum-emb p r m e m-add)
        (add-two-lt x (embedℚ p +ℝ embedℚ m) y
          (embedℚ r +ℝ embedℚ m)
          (sub-lt-add x p m near-p) (sub-lt-add y r m near-r)))
      (≤ℝ-+-mono {x = embedℚ (p + r)} {y = z} {z = embedℚ e} pair))

-- The symmetric slack step: the target is bounded above by the sum plus the whole tolerance, once both summands are sandwiched by rational points.
--
-- 对称的余量步：两个加数各被有理点夹住之后，目标由和加整份容差给出上界。
slack-le :
  (x y z : RealI) (q r m e : ℚ)
  (lower-q : x <ℝ embedℚ q)
  (lower-r : y <ℝ embedℚ r)
  (upper-q : embedℚ q <ℝ x +ℝ embedℚ m)
  (upper-r : embedℚ r <ℝ y +ℝ embedℚ m)
  (pair : z ≤ℝ embedℚ (q + r))
  (m-add : m + m ≡ e) →
  z ≤ℝ x +ℝ y +ℝ embedℚ e
slack-le x y z q r m e lower-q lower-r upper-q upper-r pair m-add =
  <⇒≤ℝ
    (≤ℝ-<trans pair
      (≈-<-respʳ (sum-shift-real x y m e m-add)
        (≈-<-resp (≈ℝ-sym (embedℚ-+ q r))
          (add-two-lt (embedℚ q) (x +ℝ embedℚ m) (embedℚ r)
            (y +ℝ embedℚ m) upper-q upper-r))))

------------------------------------------------------------------------
-- The law with no side condition
--
-- 无附加条件的定律

log-exp-low : (a : RealI) (0<a : 0ℝ <ℝ a) (m : ℚ)
              (wa : BelowPoint (logℝ-total a 0<a) m) →
              expq-total (proj₁ wa) <ℝ a
log-exp-low a 0<a m wa =
  expq-lt-of-rat-lt-log a 0<a (proj₁ wa) (below-lt (logℝ-total a 0<a) m wa)

-- The lower point is tight: the logarithm stays below that point plus the whole tolerance.
--
-- 下方的点贴得很紧：对数仍低于该点加整份容差。
log-tight-low : (a : RealI) (0<a : 0ℝ <ℝ a) (m : ℚ)
                (wa : BelowPoint (logℝ-total a 0<a) m) →
                logℝ-total a 0<a <ℝ embedℚ (proj₁ wa) +ℝ embedℚ m
log-tight-low a 0<a m wa =
  sub-lt-add (logℝ-total a 0<a) (proj₁ wa) m
    (below-near (logℝ-total a 0<a) m wa)

-- Below the product: the exponentials of the two lower points multiply to a value below `a *ℝ b`.
--
-- 乘积之下：两个下点的指数相乘，其值低于 `a *ℝ b`。
prod-below : (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) (m : ℚ)
             (wa : BelowPoint (logℝ-total a 0<a) m)
             (wb : BelowPoint (logℝ-total b 0<b) m) →
             expq-total (proj₁ wa + proj₁ wb) <ℝ a *ℝ b
prod-below a b 0<a 0<b m wa wb =
  ≈-<-resp (≈ℝ-sym (expq-mul-total (proj₁ wa) (proj₁ wb)))
    (prod-two-lt (expq-total (proj₁ wa)) (expq-total (proj₁ wb)) a b
      (expq-total-pos (proj₁ wb)) 0<a
      (log-exp-low a 0<a m wa) (log-exp-low b 0<b m wb))

-- The pair of lower points is still below the logarithm of the product.
--
-- 两个下点之和仍低于乘积的对数。
pair-below : (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) (m : ℚ)
             (wa : BelowPoint (logℝ-total a 0<a) m)
             (wb : BelowPoint (logℝ-total b 0<b) m) →
             embedℚ (proj₁ wa + proj₁ wb)
               ≤ℝ logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b)
pair-below a b 0<a 0<b m wa wb =
  rat-le-log-of-expq-lt (a *ℝ b) (pos*pos a b 0<a 0<b)
    (proj₁ wa + proj₁ wb) (prod-below a b 0<a 0<b m wa wb)

-- Above the logarithm: a point above `log a` exponentiates to a value above `a`.
--
-- 对数之上：高于 `log a` 的一点取指数后高于 `a`。
log-big-low : (a : RealI) (0<a : 0ℝ <ℝ a) (m : ℚ)
              (ua : AbovePoint (logℝ-total a 0<a) m) →
              a ≤ℝ expq-total (proj₁ ua)
log-big-low a 0<a m ua =
  log-total-lt-expq a 0<a (proj₁ ua) (above-gt (logℝ-total a 0<a) m ua)

-- The product stays below the exponential of the two upper points.
--
-- 乘积仍低于两个上点的指数。
prod-above : (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) (m : ℚ)
             (ua : AbovePoint (logℝ-total a 0<a) m)
             (ub : AbovePoint (logℝ-total b 0<b) m) →
             a *ℝ b ≤ℝ expq-total (proj₁ ua + proj₁ ub)
prod-above a b 0<a 0<b m ua ub =
  ≤-resp-≈ʳ
    (≤ℝ-trans
      (*ℝ-≤-mono a (expq-total (proj₁ ua)) b
        (log-big-low a 0<a m ua) (<⇒≤ℝ 0<b))
      (le-*-left b (expq-total (proj₁ ub)) (expq-total (proj₁ ua))
        (log-big-low b 0<b m ub) (<⇒≤ℝ (expq-total-pos (proj₁ ua)))))
    (≈ℝ-sym (expq-mul-total (proj₁ ua) (proj₁ ub)))

-- The logarithm of the product stays below the pair of upper points.
--
-- 乘积的对数仍低于两个上点之和。
pair-above : (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) (m : ℚ)
             (ua : AbovePoint (logℝ-total a 0<a) m)
             (ub : AbovePoint (logℝ-total b 0<b) m) →
             logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b)
               ≤ℝ embedℚ (proj₁ ua + proj₁ ub)
pair-above a b 0<a 0<b m ua ub =
  log-total-le-expq (a *ℝ b) (pos*pos a b 0<a 0<b)
    (proj₁ ua + proj₁ ub) (prod-above a b 0<a 0<b m ua ub)

-- The two halves of the law, one slack step at a time. Each step moves
-- the logarithm of the product against a pair of rational points that
-- sandwich it, turns the pair into one point through the multiplication
-- law of the exponential, and returns to the logarithm.
--
-- 定律的两半，每次只花一份余量。每一步都把乘积的对数与夹住它的两个
-- 有理点比较，借指数的乘法律把两点并成一点，再回到对数。
add-slack :
  (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b)
  (e : ℚ) (0<e : 0ℚ < e) (m : ℚ) (m-add : m + m ≡ e)
  (wa : BelowPoint (logℝ-total a 0<a) m)
  (wb : BelowPoint (logℝ-total b 0<b) m) →
  logℝ-total a 0<a +ℝ logℝ-total b 0<b
    ≤ℝ logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b) +ℝ embedℚ e
add-slack a b 0<a 0<b e 0<e m m-add wa wb =
  slack-add (logℝ-total a 0<a) (logℝ-total b 0<b)
    (logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b))
    (proj₁ wa) (proj₁ wb) m e
    (below-near (logℝ-total a 0<a) m wa)
    (below-near (logℝ-total b 0<b) m wb)
    (pair-below a b 0<a 0<b m wa wb)
    m-add

-- The upper half of the law, one slack step at a time.
--
-- 定律的上半，每次只花一份余量。
le-slack :
  (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b)
  (e : ℚ) (0<e : 0ℚ < e) (m : ℚ) (m-add : m + m ≡ e)
  (ua : AbovePoint (logℝ-total a 0<a) m)
  (ub : AbovePoint (logℝ-total b 0<b) m) →
  logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b)
    ≤ℝ (logℝ-total a 0<a +ℝ logℝ-total b 0<b) +ℝ embedℚ e
le-slack a b 0<a 0<b e 0<e m m-add ua ub =
  slack-le (logℝ-total a 0<a) (logℝ-total b 0<b)
    (logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b))
    (proj₁ ua) (proj₁ ub) m e
    (above-gt (logℝ-total a 0<a) m ua)
    (above-gt (logℝ-total b 0<b) m ub)
    (above-ub (logℝ-total a 0<a) m ua)
    (above-ub (logℝ-total b 0<b) m ub)
    (pair-above a b 0<a 0<b m ua ub)
    m-add

-- Adding logarithms: the sum of the two logarithms stays below the logarithm of the product, with the tolerance halved first.
--
-- 对数相加：两个对数之和低于乘积的对数，容差先对半分开。
log-mul-add :
  (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) →
  logℝ-total a 0<a +ℝ logℝ-total b 0<b
    ≤ℝ logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b)
log-mul-add a b 0<a 0<b =
  ≤ℝ-of-slack (logℝ-total a 0<a +ℝ logℝ-total b 0<b)
    (logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b))
    (λ e 0<e →
      add-slack a b 0<a 0<b e 0<e (e * half) (half-add e)
        (rat-below (logℝ-total a 0<a) (e * half)
          (halved-tolerance-pos e 0<e))
        (rat-below (logℝ-total b 0<b) (e * half)
          (halved-tolerance-pos e 0<e)))

-- The reverse bound: the logarithm of the product stays below the sum of the logarithms.
--
-- 反向的界：乘积的对数低于两个对数之和。
log-mul-le :
  (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) →
  logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b)
    ≤ℝ logℝ-total a 0<a +ℝ logℝ-total b 0<b
log-mul-le a b 0<a 0<b =
  ≤ℝ-of-slack (logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b))
    (logℝ-total a 0<a +ℝ logℝ-total b 0<b)
    (λ e 0<e →
      le-slack a b 0<a 0<b e 0<e (e * half) (half-add e)
        (rat-above (logℝ-total a 0<a) (e * half)
          (halved-tolerance-pos e 0<e))
        (rat-above (logℝ-total b 0<b) (e * half)
          (halved-tolerance-pos e 0<e)))

-- The unrestricted law for positive factors, closed by antisymmetry of the two bounds.
--
-- 正因子下的无限制定律，由两道界取反对称而闭合。
log-mul-general :
  (a b : RealI) (0<a : 0ℝ <ℝ a) (0<b : 0ℝ <ℝ b) →
  logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b)
    ≈ℝ logℝ-total a 0<a +ℝ logℝ-total b 0<b
log-mul-general a b 0<a 0<b =
  ≤ℝ-antisym (log-mul-le a b 0<a 0<b) (log-mul-add a b 0<a 0<b)

------------------------------------------------------------------------
-- Consequences
--
-- 推论

-- One lies below the reciprocal of a factor that lies below one.
--
-- 小于一的因子的倒数大于一。
one<recip-of : (a : RealI) (0<a : 0ℝ <ℝ a) (a<1 : a <ℝ 1ℝ) →
  1ℝ <ℝ recipℝ a 0<a
one<recip-of a 0<a a<1 =
  ≈-<-resp recipℝ-1
    (recipℝ-strict-antitone-of a 1ℝ 0<a 0ℝ<ℝ1ℝ a<1)

-- The restricted forms follow from the general law by dropping the
-- hypotheses on the size of the factors.
--
-- 两个受限形式由一般定律略去因子大小的假设得到。
log-mul :
  (a b : RealI) (0<a : 0ℝ <ℝ a) (1<a : 1ℝ <ℝ a)
  (0<b : 0ℝ <ℝ b) (1<b : 1ℝ <ℝ b) →
  logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b)
    ≈ℝ logℝ-total a 0<a +ℝ logℝ-total b 0<b
log-mul a b 0<a 1<a 0<b 1<b = log-mul-general a b 0<a 0<b

-- The form for factors below one, recovered from the unrestricted law by dropping the size hypotheses.
--
-- 因子小于一时的形式，由无限制定律略去大小假设得到。
log-mul-below-one :
  (a b : RealI) (0<a : 0ℝ <ℝ a) (a<1 : a <ℝ 1ℝ)
  (0<b : 0ℝ <ℝ b) (b<1 : b <ℝ 1ℝ) →
  logℝ-total (a *ℝ b) (pos*pos a b 0<a 0<b)
    ≈ℝ logℝ-total a 0<a +ℝ logℝ-total b 0<b
log-mul-below-one a b 0<a a<1 0<b b<1 = log-mul-general a b 0<a 0<b
