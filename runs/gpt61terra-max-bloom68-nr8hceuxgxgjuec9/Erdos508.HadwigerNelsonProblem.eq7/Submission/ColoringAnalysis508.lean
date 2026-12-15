import Submission.Isbell508
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph

/-!
# The exact content of the Erdős 508 statement

The graph below is the one in `Submission/Spec.lean`, reconstructed from its
public definitions; that file and its admitted theorem are not imported.  The
results isolate the remaining question without assuming its answer.
-/

open SimpleGraph

namespace Erdos508Analysis

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev PlaneGraph := UnitDistancePlaneGraph (Set.univ : Set Plane)

/-- `Set.univ` introduces no restriction: adjacency is Euclidean unit distance. -/
theorem adjacency (p q : (Set.univ : Set Plane)) :
    PlaneGraph.Adj p q ↔ dist (p : Plane) (q : Plane) = 1 := Iff.rfl

/-- Explicitly, the metric in the specification is the Euclidean `L²` metric. -/
theorem adjacency_coordinates (p q : (Set.univ : Set Plane)) :
    PlaneGraph.Adj p q ↔
      ((p : Plane) 0 - (q : Plane) 0) ^ 2 +
      ((p : Plane) 1 - (q : Plane) 1) ^ 2 = 1 := by
  change dist (p : Plane) (q : Plane) = 1 ↔ _
  have hsq : dist (p : Plane) (q : Plane) ^ 2 =
      ((p : Plane) 0 - (q : Plane) 0) ^ 2 +
      ((p : Plane) 1 - (q : Plane) 1) ^ 2 := by
    simp [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  constructor
  · intro h
    rw [← hsq, h]
    norm_num
  · intro h
    rw [← hsq] at h
    have hd : 0 ≤ dist (p : Plane) (q : Plane) := dist_nonneg
    nlinarith

/-- The specification graph and the graph used for the Isbell construction are isomorphic. -/
def planeGraphIso : PlaneGraph ≃g Erdos508Isbell.unitDistanceGraph where
  toEquiv := Equiv.Set.univ Plane
  map_rel_iff' := by
    intro p q
    simp only [Erdos508Isbell.unitDistanceGraph_adj]
    change ((p : Plane) ≠ (q : Plane) ∧
      (dist (p : Plane) (q : Plane) = 1 ∨ dist (q : Plane) (p : Plane) = 1)) ↔
      dist (p : Plane) (q : Plane) = 1
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · simpa only [_root_.dist_comm (q : Plane) (p : Plane)] using h
    · intro h
      constructor
      · intro he
        have hne : dist (p : Plane) (q : Plane) ≠ 0 := by rw [h]; norm_num
        exact hne (dist_eq_zero.mpr he)
      · exact Or.inl h

/-- The explicit Isbell coloring supplies the classical upper bound. -/
theorem seven_upper : PlaneGraph.chromaticNumber ≤ 7 := by
  rw [SimpleGraph.chromaticNumber_congr planeGraphIso]
  exact Erdos508Isbell.chromaticNumber_le_seven.chromaticNumber_le

/-- Colorability is by an arbitrary function on all points, without regularity hypotheses. -/
theorem colorable_iff_function (n : ℕ) :
    PlaneGraph.Colorable n ↔ ∃ f : Plane → Fin n,
      ∀ p q : Plane, dist p q = 1 → f p ≠ f q := by
  constructor
  · rintro ⟨C⟩
    refine ⟨fun p => C ⟨p, Set.mem_univ p⟩, ?_⟩
    intro p q h
    apply C.valid
    change dist p q = 1
    exact h
  · rintro ⟨f, hf⟩
    refine ⟨SimpleGraph.Coloring.mk (fun p => f p.1) ?_⟩
    intro p q hpq
    exact hf p.1 q.1 hpq

/-- Because the plane is seven-colorable, equality to seven is exactly failure of six-colorability. -/
theorem eq_seven_iff_not_six :
    PlaneGraph.chromaticNumber = 7 ↔ ¬ PlaneGraph.Colorable 6 := by
  have h7 : PlaneGraph.Colorable 7 :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp seven_upper
  have h := SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := PlaneGraph) (n := 6)
  norm_num at h
  simpa [h7] using h

/-- This is exactly the negation of the proposition stated in the specification. -/
theorem ne_seven_iff_six_coloring :
    PlaneGraph.chromaticNumber ≠ 7 ↔ ∃ f : Plane → Fin 6,
      ∀ p q : Plane, dist p q = 1 → f p ≠ f q := by
  classical
  have h : PlaneGraph.chromaticNumber ≠ 7 ↔ PlaneGraph.Colorable 6 :=
    (not_congr eq_seven_iff_not_six).trans Classical.not_not
  exact h.trans (colorable_iff_function 6)

/-- Equivalently, any proper coloring using fewer than seven colors refutes the equality. -/
theorem ne_seven_iff_fewer_than_seven :
    PlaneGraph.chromaticNumber ≠ 7 ↔ ∃ n : ℕ, n < 7 ∧
      ∃ f : Plane → Fin n, ∀ p q : Plane, dist p q = 1 → f p ≠ f q := by
  constructor
  · intro h
    exact ⟨6, by decide, ne_seven_iff_six_coloring.mp h⟩
  · rintro ⟨n, hn, f, hf⟩
    have hc : PlaneGraph.Colorable n := (colorable_iff_function n).mpr ⟨f, hf⟩
    have hc6 : PlaneGraph.Colorable 6 := hc.mono (by omega)
    exact ne_seven_iff_six_coloring.mpr ((colorable_iff_function 6).mp hc6)

/-- A non-six-colorable unit-distance graph forces the equality to seven. -/
theorem eq_seven_of_unit_obstruction {V : Type*} (G : SimpleGraph V)
    (coords : V → Plane)
    (hunit : ∀ {x y}, G.Adj x y → dist (coords x) (coords y) = 1)
    (hnot6 : ¬ G.Colorable 6) : PlaneGraph.chromaticNumber = 7 := by
  apply eq_seven_iff_not_six.mpr
  intro hc
  apply hnot6
  apply hc.of_hom
  refine ⟨fun v => ⟨coords v, Set.mem_univ _⟩, ?_⟩
  intro x y hxy
  exact hunit hxy

/-- De Bruijn--Erdős compactness, in Mathlib's finite-subgraph form. -/
theorem colorable_iff_finite_subgraphs {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    G.Colorable n ↔ ∀ H : G.Subgraph, H.verts.Finite → H.coe.Colorable n := by
  classical
  constructor
  · intro hc H _
    exact hc.of_hom H.hom
  · intro hs
    apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    intro H hfin
    exact (hs H hfin).some

/-- A counterexample to equality is equivalent to six-colorability of every finite subgraph. -/
theorem ne_seven_iff_finite_six_colorable :
    PlaneGraph.chromaticNumber ≠ 7 ↔
      ∀ H : PlaneGraph.Subgraph, H.verts.Finite → H.coe.Colorable 6 := by
  classical
  have h : PlaneGraph.chromaticNumber ≠ 7 ↔ PlaneGraph.Colorable 6 :=
    (not_congr eq_seven_iff_not_six).trans Classical.not_not
  exact h.trans (colorable_iff_finite_subgraphs PlaneGraph 6)

/-- Conversely, proving the equality is equivalent to a finite non-six-colorable unit graph. -/
theorem eq_seven_iff_finite_obstruction :
    PlaneGraph.chromaticNumber = 7 ↔
      ∃ H : PlaneGraph.Subgraph, H.verts.Finite ∧ ¬ H.coe.Colorable 6 := by
  classical
  rw [eq_seven_iff_not_six, colorable_iff_finite_subgraphs]
  simp only [not_forall, exists_prop]

#print axioms seven_upper
#print axioms ne_seven_iff_six_coloring
#print axioms ne_seven_iff_fewer_than_seven
#print axioms eq_seven_of_unit_obstruction
#print axioms ne_seven_iff_finite_six_colorable
#print axioms eq_seven_iff_finite_obstruction

end Erdos508Analysis
