import Submission.SevenColoring

/-!
# Finite witnesses for the remaining Hadwiger–Nelson question

These are compactness equivalences, not a proof of either possible answer.
In particular, failure of a restricted coloring template is not the finite
unit-distance obstruction required by the last equivalence below.
-/

namespace Erdos508

/-- Ordinary finite-colorability is determined by all finite subgraphs. -/
theorem colorable_iff_finite_subgraphs {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    G.Colorable n ↔ ∀ H : G.Subgraph, H.verts.Finite → H.coe.Colorable n := by
  classical
  constructor
  · rintro ⟨c⟩ H _
    refine ⟨SimpleGraph.Coloring.mk (fun v => c v.val) ?_⟩
    intro v w hvw
    exact c.valid (H.adj_sub hvw)
  · intro h
    exact SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
      (fun H hH => Classical.choice (h H hH))

/-- Finite subsets here carry all their actual Euclidean unit-distance edges. -/
theorem plane_colorable_iff_finite_sets (n : ℕ) :
    (SimpleGraph.UnitDistancePlaneGraph Set.univ).Colorable n ↔
      ∀ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite →
        (SimpleGraph.UnitDistancePlaneGraph S).Colorable n := by
  classical
  constructor
  · rintro ⟨c⟩ S _
    refine ⟨SimpleGraph.Coloring.mk (fun p => c ⟨p.val, Set.mem_univ _⟩) ?_⟩
    intro p q hpq
    exact c.valid hpq
  · intro h
    apply (colorable_iff_finite_subgraphs _ n).2
    intro H hH
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Subtype.val '' H.verts
    obtain ⟨c⟩ := h S (hH.image Subtype.val)
    refine ⟨SimpleGraph.Coloring.mk
      (fun p => c ⟨p.val.val, ⟨p.val, p.property, rfl⟩⟩) ?_⟩
    intro p q hpq
    exact c.valid (H.adj_sub hpq)

/-- Equality to seven requires an actual finite non-six-colorable point graph. -/
theorem plane_eq_seven_iff_finite_obstruction :
    (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber = 7 ↔
      ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite ∧
        ¬ (SimpleGraph.UnitDistancePlaneGraph S).Colorable 6 := by
  classical
  rw [plane_eq_seven_iff_not_six_colorable, plane_colorable_iff_finite_sets]
  push Not
  rfl

/-- To negate equality to seven, every finite point graph must admit six colors. -/
theorem plane_ne_seven_iff_finite_colorability :
    (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber ≠ 7 ↔
      ∀ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite →
        (SimpleGraph.UnitDistancePlaneGraph S).Colorable 6 := by
  rw [plane_ne_seven_iff_six_colorable, plane_colorable_iff_finite_sets]

end Erdos508
