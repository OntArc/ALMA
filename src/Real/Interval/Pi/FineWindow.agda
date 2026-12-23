------------------------------------------------------------------------
-- The fine window of the half-pi cosine bound
--
-- 半π余弦界细带的窗口
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Pi.FineWindow where

open import Data.Integer using (+_)
open import Data.Rational using (ℚ; 0ℚ; _/_; _<_; _≤_)
open import Data.Rational.Properties using (≤-<-trans; <-irrefl; _<?_; _≤?_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (from-yes)

open import Real using (2ℚ)
open import Real.Interval.Trig.ZeroBound using (q-lo2; q-hi2)

------------------------------------------------------------------------
-- A rational point inside the fine window
--
-- 细带内部的一个有理点

-- The midpoint of the fine window is a rational strictly inside it.
--
-- 细带的中点是一个严格落在其内部的有理数。
q-mid : ℚ
q-mid = (+ 31415927 / 20000000)

-- The window has positive width.
--
-- 细带具有正宽度。
lo2<hi2 : q-lo2 < q-hi2
lo2<hi2 = from-yes (q-lo2 <? q-hi2)

-- The midpoint lies strictly above the lower endpoint.
--
-- 中点严格落在下端点的上方。
lo2<mid : q-lo2 < q-mid
lo2<mid = from-yes (q-lo2 <? q-mid)

-- The midpoint lies strictly below the upper endpoint.
--
-- 中点严格落在下端点的下方。
mid<hi2 : q-mid < q-hi2
mid<hi2 = from-yes (q-mid <? q-hi2)

-- The midpoint is non-negative.
--
-- 中点非负。
0≤mid : 0ℚ ≤ q-mid
0≤mid = from-yes (0ℚ ≤? q-mid)

-- The midpoint is at most two.
--
-- 中点不超过二。
mid≤2 : q-mid ≤ 2ℚ
mid≤2 = from-yes (q-mid ≤? 2ℚ)

------------------------------------------------------------------------
-- The fine-window dichotomy fails at the midpoint
--
-- 细带判定在中点处失效

-- The midpoint satisfies neither branch of the dichotomy.
--
-- 中点不满足该判定的任一支。
mid-nowhere : ¬ ((q-mid ≤ q-lo2) ⊎ (q-hi2 ≤ q-mid))
mid-nowhere (inj₁ mid≤lo2) = <-irrefl refl (≤-<-trans mid≤lo2 lo2<mid)
mid-nowhere (inj₂ hi2≤mid) = <-irrefl refl (≤-<-trans hi2≤mid mid<hi2)

-- No function decides the dichotomy at every rational.
--
-- 不存在对每个有理数判定该分支的函数。
no-window-oracle : ¬ ((q : ℚ) → (q ≤ q-lo2) ⊎ (q-hi2 ≤ q))
no-window-oracle decide = mid-nowhere (decide q-mid)
