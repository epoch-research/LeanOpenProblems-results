import Submission.RelativeRank104
import Submission.MixedFiber104

/-! # Rational scalar matches at a mixed equal-coordinate fiber -/

namespace Erdos104.AtScalar

open FiberDescent
open scoped TensorProduct

universe u
variable {k F G K : Type u} [Field k] [Field F] [Field G] [Field K]
  [Algebra k F] [Algebra k G] [CharZero k] [IsAlgClosed k] [FinTrdeg k F]
  [Algebra (F ⊗[k] G) K] [IsFractionRing (F ⊗[k] G) K]
  {x x' : F × F} {y y' : G × G}
  (hx : Transcendental k x.1) (hy : AlgebraicIndependent k ![y.1, y.2])
  (hy' : AlgebraicIndependent k ![y'.1, y'.2])
  (h : IsSquare (algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x y) /
    algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x' y')))

local notation "evₓ" => atTrans hx
local notation "evᵧ" => atTrans (z := Prod.fst y) (AlgebraicIndependent.transcendental hy 0)
local notation "match₁" => (∃ r : RatFunc k, Prod.fst x' = evₓ r ∧ Prod.fst y' = evᵧ r)
local notation "match₂" => (∃ r : RatFunc k, Prod.snd x' = evₓ r ∧ Prod.snd y' = evᵧ r)
local notation "exchange" => (∃ p q : RatFunc k, Prod.fst x' = evₓ p ∧ Prod.snd x' = evₓ q ∧
  (evᵧ p - Prod.fst y') * (evᵧ q - Prod.snd y') = 4)

include hx hy hy' h

private theorem cases_of_square :
    (AlgebraicIndependent k ![x'.1, x'.2] → match₁ ∨ match₂) ∧ (match₁ ∨ match₂ ∨ exchange) := by
  let : Algebra (RatFunc k) F := (evₓ).toRingHom.toAlgebra
  let : Algebra (RatFunc k) G := (evᵧ).toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) F := .of_algebraMap_eq fun a => ((evₓ).commutes a).symm
  have : IsScalarTower k (RatFunc k) G := .of_algebraMap_eq fun a => ((evᵧ).commutes a).symm
  have hX : algebraMap (RatFunc k) F RatFunc.X = x.1 := atTrans_X hx
  have hY : algebraMap (RatFunc k) G RatFunc.X = y.1 := atTrans_X (hy.transcendental 0)
  have hz : x.1 ∉ Set.range (algebraMap k F) := fun ⟨a, ha⟩ => hx (ha ▸ isAlgebraic_algebraMap a)
  have hb : MixedFiber.BranchLaw (RatFunc k) x.2 y.2 x'.1 x'.2 y'.1 y'.2 4 := by
    intro E _ _ θ ψ hne
    simpa only [map_ofNat] using branch_over_parameter x x' y y' hX hY hz h E θ ψ hne
  have hv := relative_trans_second hy hY
  have hw := relative_trans_rat hy'
  constructor
  · intro hx'
    exact MixedFiber.scalar_match (by norm_num) hv (relative_trans_rat hx') hw hb
  · have H := MixedFiber.scalar_match_or_exchange (by norm_num) hv hw hb
    simp only [map_ofNat] at H
    exact H

/-- If both primed pairs are dominant, a primed coordinate on both sides is given by one
rational function of the corresponding original first coordinate. -/
theorem both_dominant (hx' : AlgebraicIndependent k ![x'.1, x'.2]) : match₁ ∨ match₂ :=
  (cases_of_square hx hy hy' h).1 hx'

/-- If only the column pairs are known to be dominant, the additional alternative is a
rational row center whose column separation product is four. -/
theorem one_dominant : match₁ ∨ match₂ ∨ exchange :=
  (cases_of_square hx hy hy' h).2

end Erdos104.AtScalar
