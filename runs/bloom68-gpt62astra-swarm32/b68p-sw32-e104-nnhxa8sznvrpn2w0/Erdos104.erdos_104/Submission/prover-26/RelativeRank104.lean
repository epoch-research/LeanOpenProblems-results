import Submission.FiberDescent104

/-! # Relative rank tests at a mixed equal-coordinate fiber -/

namespace Erdos104.FiberDescent
open scoped TensorProduct

universe u
open Algebra

lemma trdeg_ratFunc (k : Type u) [Field k] : trdeg k (RatFunc k) = 1 := by
  have : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial k))
  rw [← trdeg_add_eq k (Polynomial k) (A := RatFunc k), trdeg_eq_zero (R := Polynomial k), add_zero, Polynomial.trdeg_of_isDomain]

lemma relative_trans_pair {k L F : Type u} [Field k] [Field L] [Field F] [Algebra k L]
    [Algebra L F] [Algebra k F] [IsScalarTower k L F] (hL : trdeg k L ≤ 1) {p q : F}
    (hpq : AlgebraicIndependent k ![p, q]) : Transcendental L p ∨ Transcendental L q := by
  by_contra! h
  have hp : IsAlgebraic L p := not_not.mp h.1
  have hq : IsAlgebraic L q := not_not.mp h.2
  let A := algebraicClosure L F
  let a : A := ⟨p, mem_algebraicClosure_iff.mpr hp⟩
  let b : A := ⟨q, mem_algebraicClosure_iff.mpr hq⟩
  let : Algebra k A := ((algebraMap L A).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq
    fun c => IsScalarTower.algebraMap_apply k L F c
  have hind : AlgebraicIndependent k ![a,b] := by
    apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k A F)
    convert! hpq using 1
    ext i
    fin_cases i <;> rfl
  have hcard := hind.lift_cardinalMk_le_trdeg
  have eq : trdeg k A = trdeg k L := by rw [← trdeg_add_eq k L (A := A), trdeg_eq_zero (R := L), add_zero]
  simp [eq] at hcard
  exact (show ¬ (2 : Cardinal) ≤ 1 by norm_num) (hcard.trans hL)

lemma relative_trans_rat {k F : Type u} [Field k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] {p q : F}
    (hpq : AlgebraicIndependent k ![p, q]) :
    Transcendental (RatFunc k) p ∨ Transcendental (RatFunc k) q :=
  relative_trans_pair (trdeg_ratFunc k).le hpq

/-- After a scalar coordinate has been identified with the rational parameter, its
partner in a dominant pair is still transcendental. -/
lemma relative_trans_second {k F : Type u} [Field k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] {p q : F}
    (hpq : AlgebraicIndependent k ![p, q]) (hp : algebraMap (RatFunc k) F RatFunc.X = p) :
    Transcendental (RatFunc k) q :=
  (relative_trans_rat hpq).resolve_left fun h => h (hp ▸ isAlgebraic_algebraMap _)

/-- Adapter from the two independent first coordinates to a single parameter field.
The test can then use ANY pair of embeddings over this parameter field. -/
theorem branch_over_parameter {k F G K : Type u} [Field k] [Field F] [Field G] [Field K]
    [Algebra k F] [Algebra k G] [CharZero k] [IsAlgClosed k] [FinTrdeg k F]
    [Algebra (F ⊗[k] G) K] [IsFractionRing (F ⊗[k] G) K]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [Algebra (RatFunc k) G] [IsScalarTower k (RatFunc k) G]
    (x x' : F × F) (y y' : G × G)
    (hx : algebraMap (RatFunc k) F RatFunc.X = x.1) (hy : algebraMap (RatFunc k) G RatFunc.X = y.1)
    (hz : x.1 ∉ Set.range (algebraMap k F))
    (h : IsSquare (algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x y) /
       algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x' y'))) (E : Type u) [Field E]
    [Algebra (RatFunc k) E] (θ : F →ₐ[RatFunc k] E) (ψ : G →ₐ[RatFunc k] E)
    (hne : θ x.2 ≠ ψ y.2) :
    θ x'.1 = ψ y'.1 ∨ θ x'.2 = ψ y'.2 ∨ (θ x'.1 - ψ y'.1)*(θ x'.2 - ψ y'.2) = 4 := by
  let L := RatFunc k
  let : Algebra k E := ((algebraMap L E).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hh : (θ.restrictScalars k) x.1 = (ψ.restrictScalars k) y.1 := by
    change θ _ = ψ _
    rw [← hx, ← hy, θ.commutes, ψ.commutes]
  rcases MixedTaylor.mixed_branch_of_same_class (θ.restrictScalars k) (ψ.restrictScalars k)
    x x' y y' h hz hh hne with h'|h'
  · rcases mul_eq_zero.mp h' with h''|h''
    · exact Or.inl (sub_eq_zero.mp h'')
    · exact Or.inr (.inl (sub_eq_zero.mp h''))
  · exact Or.inr (.inr h')

end Erdos104.FiberDescent
