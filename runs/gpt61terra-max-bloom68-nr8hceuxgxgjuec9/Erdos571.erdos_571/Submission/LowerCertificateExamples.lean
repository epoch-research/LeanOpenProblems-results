import Submission.LowerCertificateNonvacuity

/-!
# Concrete audit: one rooted edge

The general transfer is non-vacuously instantiated at the one-edge pattern
with one root and one nonroot, where the prescribed interpolation degree is
one.  This is an existence result for the general certificate, not an
assertion that its non-effective witness size is the sharp value two.
-/

open Finset MvPolynomial
open E571LowerTrdeg E571LowerCertificate

namespace E571LowerCertificateExamples

open Classical

/-- The unique nonroot of a two-vertex single-edge pattern. -/
def oneEdgeNonroot : Finset (Fin 2) := {1}

/-- A fixed enumeration of the edge set, to make instance choices explicit. -/
noncomputable abbrev oneEdgeEnumeration : Fintype ((⊤ : SimpleGraph (Fin 2)).edgeSet) :=
  inferInstance

/-- The classical enumeration used by the polymorphic balance definition. -/
noncomputable abbrev oneEdgeClassicalEnumeration : Fintype ((⊤ : SimpleGraph (Fin 2)).edgeSet) :=
  @SimpleGraph.fintypeEdgeSet (Fin 2) ⊤ Sym2.instFintype
    (fun a b => Classical.propDecidable ((⊤ : SimpleGraph (Fin 2)).Adj a b))


/-- The top simple graph on two vertices is a single edge. -/
theorem oneEdge_edge_count :
    (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by
  simpa using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 2))

/-- The cardinality is independent of the instance used to enumerate edges. -/
theorem oneEdge_edge_count_any (inst : Fintype ((⊤ : SimpleGraph (Fin 2)).edgeSet)) :
    (@SimpleGraph.edgeFinset (Fin 2) ⊤ inst).card = 1 := by
  have heq : @SimpleGraph.edgeFinset (Fin 2) ⊤ inst =
      @SimpleGraph.edgeFinset (Fin 2) ⊤ oneEdgeEnumeration := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
  exact (congrArg Finset.card heq).trans oneEdge_edge_count

/-- Its complementary root set contains exactly one vertex. -/
theorem oneEdge_root_count : (rootIndices oneEdgeNonroot).card = 1 := by
  simp [rootIndices, oneEdgeNonroot, Finset.card_sdiff]

/-- The one-rooted edge satisfies the cross-multiplied Bukh–Conlon balance. -/
theorem oneEdge_balanced :
    E571Greedy.BalancedDensity (⊤ : SimpleGraph (Fin 2)) oneEdgeNonroot := by
  intro S hS
  have hS' : S = ∅ ∨ S = {1} := Finset.subset_singleton_iff.mp hS
  rcases hS' with rfl | rfl
  · simp
  · have hm : s((0 : Fin 2), (1 : Fin 2)) ∈
        E571Greedy.incidentEdges (⊤ : SimpleGraph (Fin 2)) {1} := by
      rw [E571Greedy.mem_incidentEdges_iff]
      constructor
      · apply (@SimpleGraph.mem_edgeFinset (Fin 2) (⊤ : SimpleGraph (Fin 2)) _
          oneEdgeClassicalEnumeration).mpr
        simp
      · exact ⟨1, by simp, by simp [Sym2.mem_iff]⟩
    have hc : 0 < (E571Greedy.incidentEdges (⊤ : SimpleGraph (Fin 2)) {1}).card :=
      Finset.card_pos.mpr ⟨_, hm⟩
    simpa [oneEdgeNonroot, oneEdge_edge_count_any] using hc

/-- The actual scalar coefficient space for this pattern has dimension three:
constant term, left coordinate, and right coordinate. -/
theorem oneEdge_coefficient_count :
    Fintype.card (CoeffIndex oneEdgeNonroot 1 1) = 3 := by
  rw [generic_coefficient_card_finset]
  simp [oneEdgeNonroot, Nat.choose]

/-- Concrete application: one nonzero integer polynomial in those three
coefficient variables excludes a fixed large rooted family over all fields. -/
theorem oneEdge_generic_certificate :
    ∃ (P : ℕ) (Δ : MvPolynomial (CoeffIndex oneEdgeNonroot 1 1) ℤ), Δ ≠ 0 ∧
      ∀ (K : Type*) [Field K] (c : CoeffIndex oneEdgeNonroot 1 1 → K),
        MvPolynomial.aeval c Δ ≠ 0 →
        ∀ (root : Fin 2 → Tagged 1 K) (f : Fin P → (Fin 2 ↪ Tagged 1 K)),
          Function.Injective f →
            (∀ i, f i ∈ rootedCopySet (⊤ : SimpleGraph (Fin 2)) oneEdgeNonroot 1 1 c root) →
              False := by
  have hd : (1 * (rootIndices oneEdgeNonroot).card + 1) * 1 ≤ 1 + 1 := by
    rw [oneEdge_root_count]
  obtain ⟨P, Δ, hΔ, _, hforbid⟩ := generic_host_integer_certificate
    (⊤ : SimpleGraph (Fin 2)) oneEdgeNonroot oneEdge_balanced 1 1 (oneEdge_edge_count_any _) hd
  exact ⟨P, Δ, hΔ, hforbid⟩

#print axioms oneEdge_edge_count
#print axioms oneEdge_root_count
#print axioms oneEdge_balanced
#print axioms oneEdge_coefficient_count
#print axioms oneEdge_generic_certificate

end E571LowerCertificateExamples
