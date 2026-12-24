------------------------------------------------------------------------
-- The diagonal cosine as a setoid endomorphism
--
-- 对角余弦作为 setoid 自同态
------------------------------------------------------------------------

{-# OPTIONS --safe --cubical-compatible --guardedness --exact-split --double-check #-}

module Real.Interval.Trig.CosProper where

open import Relation.Binary.Morphism.Bundles using (SetoidHomomorphism)

open import Real.Interval.Equiv using (RealSetoid)
open import Real.Interval.Trig.CosDiag using (cosDia)
open import Real.Interval.Trig.CosDiagCong using (cosDia-cong)

------------------------------------------------------------------------
-- The cosine respects real equality
--
-- 余弦尊重实数相等

-- The diagonal cosine, packaged with its compatibility proof as a
-- standard setoid homomorphism. The function alone is not a morphism of
-- the real setoid.
--
-- 对角余弦连同相容性证明打包为标准 setoid 同态。
-- 单独的函数不是实数 setoid 的态射。
cosOp : SetoidHomomorphism RealSetoid RealSetoid
cosOp = record
  { ⟦_⟧ = cosDia
  ; isRelHomomorphism = record { cong = λ {x} {y} → cosDia-cong x y }
  }
