import Submission.LowerDensityCanonical

/-!
# Non-vacuous checks of the density argument

The first two checks count one and two edge events over `F₂`.  The final
check uses a genuinely nonconstant coefficient obstruction over `F₇`, and
asserts density for the actual tagged graph rather than just a point count.
-/

open Finset MvPolynomial
open scoped Classical
open E571LowerTrdeg E571LowerDensity

namespace E571LowerDensityExamples

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev C2 := Fin 1 × Monomial (Fin 1 ⊕ Fin 1) 1

/-- For one affine polynomial in two variables over `F₂`, exactly four of
the eight coefficient vectors vanish at any specified point. -/
theorem f2_single_event (x : (Fin 1 ⊕ Fin 1) → ZMod 2) :
    (Finset.univ.filter (fun c : C2 → ZMod 2 => vanishesAt 1 c x)).card = 4 := by
  have h := single_vanishing_card (J := Fin 1) 1 x
  simp only [Fintype.card_fun, generic_coefficient_card, Fintype.card_fin, ZMod.card] at h
  norm_num [Nat.choose] at h
  have h' : (Finset.univ.filter (fun c : C2 → ZMod 2 => vanishesAt 1 c x)).card * 2 = 8 := by
    convert h using 1
    congr 2
    ext c
    simp
  omega

/-- For two distinct points exactly two of those eight vectors vanish at
both, exhibiting literal pairwise independence even in the smallest field. -/
theorem f2_pair_event (x y : (Fin 1 ⊕ Fin 1) → ZMod 2) (hxy : x ≠ y) :
    (Finset.univ.filter (fun c : C2 → ZMod 2 =>
      vanishesAt 1 c x ∧ vanishesAt 1 c y)).card = 2 := by
  have h := pair_vanishing_card (J := Fin 1) 1 (by decide) x y hxy
  simp only [Fintype.card_fun, generic_coefficient_card, Fintype.card_fin, ZMod.card] at h
  norm_num [Nat.choose] at h
  have h' : (Finset.univ.filter (fun c : C2 → ZMod 2 =>
      vanishesAt 1 c x ∧ vanishesAt 1 c y)).card * 4 = 8 := by
    convert h using 1
    congr 2
    ext c
    simp
  omega

abbrev C7 := Fin 1 × Monomial (Fin 2 ⊕ Fin 2) 1

def constantCoefficient : C7 := (0, ⟨0, by simp⟩)

/-- Over `F₇`, with one polynomial in four variables and its constant
coefficient constrained to be nonzero, there is a 98-vertex bipartite host
with at least `ceil(7³/2)=172` edges. -/
theorem f7_nonconstant_obstruction_dense :
    ∃ c : C7 → ZMod 7, c constantCoefficient ≠ 0 ∧
      (genericHost 2 1 c).IsBipartite ∧ Fintype.card (Tagged 2 (ZMod 7)) = 98 ∧
      172 ≤ #((genericHost 2 1 c).edgeFinset) := by
  let Δ : MvPolynomial C7 ℤ := MvPolynomial.X constantCoefficient
  have hred : MvPolynomial.map (algebraMap ℤ (ZMod 7)) Δ ≠ 0 := by
    dsimp [Δ]
    rw [MvPolynomial.map_X]
    exact MvPolynomial.X_ne_zero constantCoefficient
  have hq : Δ.totalDegree + 4 < Fintype.card (ZMod 7) := by
    dsimp [Δ]
    rw [MvPolynomial.totalDegree_X, ZMod.card]
    decide
  obtain ⟨c, hc, hbip, hvertices, hedges⟩ :=
    exists_dense_genericHost_avoiding_obstruction 2 1 (by decide) (by decide) Δ hred hq
  refine ⟨c, ?_, hbip, ?_, ?_⟩
  · simpa [Δ] using hc
  · norm_num [genericHost_vertex_card, ZMod.card]
  · norm_num [ZMod.card] at hedges
    omega

/-- The canonical two-nonroot, three-edge tree yields a fixed bipartite
rooted power with an all-orders `4/3` lower bound in polynomial form. -/
theorem canonical_four_thirds_lower :
    ∃ p N : ℕ, 0 < p ∧
      (standardPowerGraph (E571CanonicalTree.tree 2 3 (by decide) (by decide))
        (E571CanonicalGraph.nonroots 2 1) p).IsBipartite ∧
      ∀ n ≥ N, n^4 ≤ 524288 *
        (SimpleGraph.extremalNumber n
          (standardPowerGraph (E571CanonicalTree.tree 2 3 (by decide) (by decide))
            (E571CanonicalGraph.nonroots 2 1) p))^3 := by
  simpa using canonical_tree_power_lower 2 3 (by decide) (by decide)

/-- The final asymptotic statement is non-vacuously instantiated at `4/3`. -/
theorem rational_four_thirds_lower :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), H.IsBipartite ∧
      (fun n : ℕ => (n : ℝ)^((4 : ℝ)/3)) =O[Filter.atTop]
        (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ)) := by
  have h := rational_bipartite_extremal_lower (4/3 : ℚ) (by norm_num) (by norm_num)
  simpa using h

#print axioms f2_single_event
#print axioms f2_pair_event
#print axioms f7_nonconstant_obstruction_dense
#print axioms canonical_four_thirds_lower
#print axioms rational_four_thirds_lower

end E571LowerDensityExamples
