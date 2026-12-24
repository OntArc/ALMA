------------------------------------------------------------------------
-- The diagonal sine as a setoid endomorphism
--
-- 对角正弦作为 setoid 自同态
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.SinProper where

open import Relation.Binary.Morphism.Bundles using (SetoidHomomorphism)

open import Real.Interval.Equiv using (RealSetoid)
open import Real.Interval.Trig.SinDiaCong using (sinDia-cong)
open import Real.Interval.Trig.SinDiaReal using (sinDia)

------------------------------------------------------------------------
-- The sine respects real equality
--
-- 正弦尊重实数相等

-- The diagonal sine, packaged with its compatibility proof as a
-- standard setoid homomorphism. The function alone is not a morphism of
-- the real setoid.
--
-- 对角正弦连同相容性证明打包为标准 setoid 同态。
-- 单独的函数不是实数 setoid 的态射。
sinOp : SetoidHomomorphism RealSetoid RealSetoid
sinOp = record
  { ⟦_⟧ = sinDia
  ; isRelHomomorphism = record { cong = λ {x} {y} → sinDia-cong x y }
  }
