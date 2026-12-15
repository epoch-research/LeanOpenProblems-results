import Submission.EdgeRootExtraction713

/-!
# Blocker-extraction regression checks

The three-vertex one-edge graph checks that a blocker can hit every rooted
copy via an isolated vertex, so spanning freeness needs an extra hypothesis.
The triangle example exercises the spanning theorem in the connected case;
a rooted path demonstrates that the abstract hitting theorem needs no edge flip.
-/

open EdgeRootExtraction713

namespace EdgeRootRegression

def G3 : SimpleGraph (Fin 3) := SimpleGraph.edge 0 1
def S3 : Finset (Fin 3) := {0, 1}
def B3 (_ : Sym2 (Fin 3)) : Finset (Fin 3) := {2}
def E3 : Finset (Sym2 (Fin 3)) := {s(0, 1)}

theorem root_edge : G3.Adj 0 1 := by
  rw [G3, SimpleGraph.edge_adj]
  decide

open scoped Classical in
theorem safe_edges : ∀ e ∈ G3.edgeFinset,
    e.toFinset ⊆ S3 ∧ Disjoint (B3 e) S3 := by
  classical
  intro e he
  have hh : e = s((0 : Fin 3), 1) := by
    have hh := SimpleGraph.mem_edgeFinset.mp he
    simp only [G3, SimpleGraph.edge, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Set.mem_singleton_iff] at hh
    exact hh.1
  subst e
  constructor
  · intro v hv
    simpa [Sym2.toFinset_mk_eq, S3] using hv
  · decide

open scoped Classical in
/-- Every injective three-vertex copy uses vertex 2, regardless of the
orientation of its distinguished edge. -/
theorem all_copies_hit : ∀ φ : G3.Copy G3, s(φ 0, φ 1) ∈ G3.edgeFinset →
    ∃ x, φ x ∈ B3 s(φ 0, φ 1) := by
  intro φ _
  have hf : Function.Injective (fun x => φ x) := φ.injective
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hf) (2 : Fin 3)
  exact ⟨x, by simpa [B3] using hx⟩

/-- This is a concrete counterexample to omitting the no-isolates condition
for the spanning-free conclusion. -/
theorem spanning_is_not_free : ¬ G3.Free G3 := by
  intro h
  exact h ⟨SimpleGraph.Copy.id G3⟩

theorem has_isolated_vertex : ¬ (∀ x, ∃ y, G3.Adj x y) := by
  intro hn
  obtain ⟨y, hy⟩ := hn (2 : Fin 3)
  simp [G3, SimpleGraph.edge_adj] at hy

open scoped Classical in
/-- The unrestricted selected-vertex theorem nevertheless applies. -/
theorem selected_is_free : G3.Free (G3.induce (S3 : Set (Fin 3))) := by
  exact selected_induce_free_of_rooted_blockers G3 G3 G3 0 1 root_edge S3 B3 le_rfl
    (fun e he => (safe_edges e he).2) all_copies_hit

theorem E3_in_host : ∀ e ∈ E3, e ∈ G3.edgeSet := by
  intro e he
  have hh : e = s((0 : Fin 3), 1) := by simpa [E3] using he
  subst e
  exact root_edge

theorem B3_size : ∀ e ∈ E3, (B3 e).card ≤ 1 := by
  intro e _
  simp [B3]

theorem B3_away : ∀ e ∈ E3, Disjoint e.toFinset (B3 e) := by
  intro e he
  have hh : e = s((0 : Fin 3), 1) := by simpa [E3] using he
  subst e
  decide

open scoped Classical in
/-- Applying the quantitative extraction to a nonempty graph really gives
at least one retained edge. -/
theorem extracts_nonempty : ∃ (S : Finset (Fin 3)) (H : SimpleGraph (Fin 3)),
    H ≤ G3 ∧ H.edgeFinset.Nonempty ∧
    (∀ e ∈ H.edgeFinset, e.toFinset ⊆ S ∧ Disjoint (B3 e) S) := by
  classical
  obtain ⟨S, H, hHG, _hsub, hsafe, hcount⟩ :=
    exists_spanning_blocker_extraction G3 E3 B3 1 E3_in_host B3_size B3_away
  have hc : E3.card = 1 := by decide
  have hpos : H.edgeFinset.card > 0 := by
    rw [hc] at hcount
    by_contra hz
    have hz' : H.edgeFinset.card = 0 := by omega
    rw [hz'] at hcount
    norm_num at hcount
  exact ⟨S, H, hHG, Finset.card_pos.mp hpos, hsafe⟩

open scoped Classical in
/-- Directly exercise the induced-free extraction, including its edge bound. -/
theorem extraction_induced_bound :
    ∃ (S : Finset (Fin 3)) (H : SimpleGraph (Fin 3)),
      1 ≤ 8 * (H.induce (S : Set (Fin 3))).edgeFinset.card ∧
      G3.Free (H.induce (S : Set (Fin 3))) := by
  classical
  have hhit : ∀ φ : G3.Copy G3, s(φ 0, φ 1) ∈ E3 →
      ∃ x, φ x ∈ B3 s(φ 0, φ 1) := by
    intro φ _
    have hf : Function.Injective (fun x => φ x) := φ.injective
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hf) (2 : Fin 3)
    exact ⟨x, by simpa [B3] using hx⟩
  obtain ⟨S, H, _hHG, _hsub, _hsafe, _hsame, hbound, hfree⟩ :=
    exists_blocker_extraction_induce_free G3 G3 0 1 root_edge E3 B3 1
      E3_in_host B3_size B3_away hhit
  refine ⟨S, H, ?_, hfree⟩
  simpa [E3] using hbound


open scoped Classical in
/-- A fully formal counterexample to unrestricted spanning freeness, with
all the retained-edge safety and rooted-copy hitting hypotheses verified. -/
theorem isolated_vertex_counterexample :
    G3.Adj 0 1 ∧
    (∀ e ∈ G3.edgeFinset, e.toFinset ⊆ S3 ∧ Disjoint (B3 e) S3) ∧
    (∀ φ : G3.Copy G3, s(φ 0, φ 1) ∈ G3.edgeFinset →
      ∃ x, φ x ∈ B3 s(φ 0, φ 1)) ∧
    ¬ G3.Free G3 ∧ G3.Free (G3.induce (S3 : Set (Fin 3))) ∧
    ¬ (∀ x, ∃ y, G3.Adj x y) := by
  exact ⟨root_edge, safe_edges, all_copies_hit, spanning_is_not_free,
    selected_is_free, has_isolated_vertex⟩

/-- The complete three-vertex host is used to test the connected case. -/
def Triangle3 : SimpleGraph (Fin 3) := ⊤

theorem triangle_root : Triangle3.Adj 0 1 := by
  change (0 : Fin 3) ≠ 1
  decide

theorem E3_in_triangle : ∀ e ∈ E3, e ∈ Triangle3.edgeSet := by
  intro e he
  have hh : e = s((0 : Fin 3), 1) := by simpa [E3] using he
  subst e
  exact triangle_root

open scoped Classical in
/-- A genuine connected-forbidden-graph application retains an edge and
produces a triangle-free spanning subgraph. -/
theorem connected_extraction_retains_edge :
    ∃ (S : Finset (Fin 3)) (H : SimpleGraph (Fin 3)),
      H ≤ Triangle3 ∧ H.edgeFinset.Nonempty ∧
      (∀ e ∈ H.edgeFinset, e.toFinset ⊆ S ∧ Disjoint (B3 e) S) ∧
      Triangle3.Free H := by
  classical
  have hp : Triangle3.Preconnected := by
    change (⊤ : SimpleGraph (Fin 3)).Preconnected
    exact SimpleGraph.preconnected_top
  have hn := preconnected_no_isolates_of_adj Triangle3 0 1 triangle_root hp
  have hhit : ∀ φ : Triangle3.Copy Triangle3, s(φ 0, φ 1) ∈ E3 →
      ∃ x, φ x ∈ B3 s(φ 0, φ 1) := by
    intro φ _
    have hf : Function.Injective (fun x => φ x) := φ.injective
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hf) (2 : Fin 3)
    exact ⟨x, by simpa [B3] using hx⟩
  obtain ⟨S, H, hHG, _hsub, hsafe, hcount, hfree⟩ :=
    exists_spanning_blocker_extraction_free Triangle3 Triangle3 0 1 triangle_root
      E3 B3 1 E3_in_triangle B3_size B3_away hn hhit
  have hc : E3.card = 1 := by decide
  have hpos : H.edgeFinset.card > 0 := by
    rw [hc] at hcount
    by_contra hz
    have hz' : H.edgeFinset.card = 0 := by omega
    rw [hz'] at hcount
    norm_num at hcount
  exact ⟨S, H, hHG, Finset.card_pos.mp hpos, hsafe, hfree⟩


open scoped Classical in
/-- The extraction has no hidden nonemptiness assumption on the host type. -/
theorem empty_host_extraction :
    ∃ H : SimpleGraph (Fin 0), H ≤ ⊥ ∧ H.edgeFinset = ∅ := by
  classical
  obtain ⟨_S, H, hHG, hsub, _hsafe, _hcount⟩ :=
    exists_spanning_blocker_extraction (⊥ : SimpleGraph (Fin 0)) ∅
      (fun _ => ∅) 0 (by simp) (by simp) (by simp)
  exact ⟨H, hHG, Finset.subset_empty.mp hsub⟩

open scoped Classical in
/-- With no blockers, the requested exponent is `0 + 2`, giving factor 4. -/
theorem zero_blocker_factor :
    ∃ H : SimpleGraph (Fin 3), H ≤ G3 ∧ 1 ≤ 4 * H.edgeFinset.card := by
  classical
  obtain ⟨_S, H, hHG, _hsub, _hsafe, hcount⟩ :=
    exists_spanning_blocker_extraction G3 E3 (fun _ => ∅) 0 E3_in_host
      (by simp) (by simp)
  refine ⟨H, hHG, ?_⟩
  simpa [E3] using hcount

/-- A three-vertex path, rooted at an edge with differently sized degrees. -/
def Path3 : SimpleGraph (Fin 3) := SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 1 2

theorem path_root : Path3.Adj 0 1 := by
  simp [Path3, SimpleGraph.edge_adj]

theorem path_other_edge : Path3.Adj 1 2 := by
  simp [Path3, SimpleGraph.edge_adj]

theorem path_no_isolates : ∀ x, ∃ y, Path3.Adj x y := by
  intro x
  fin_cases x
  · exact ⟨1, path_root⟩
  · exact ⟨0, path_root.symm⟩
  · exact ⟨1, path_other_edge.symm⟩

theorem path_zero_only_neighbor (v : Fin 3) (h : Path3.Adj 0 v) : v = 1 := by
  fin_cases v <;> norm_num [Path3, SimpleGraph.edge_adj] at *

/-- This rooted graph admits no automorphism exchanging the root endpoints. -/
theorem path_root_has_no_flip :
    ¬ ∃ σ : Path3 ≃g Path3, σ 0 = 1 ∧ σ 1 = 0 := by
  intro ⟨σ, h0, h1⟩
  have h : Path3.Adj 0 (σ 2) := by
    have hh : Path3.Adj (σ 1) (σ 2) := σ.map_rel_iff.mpr path_other_edge
    simpa [h1] using hh
  have h2 : σ 2 = 1 := path_zero_only_neighbor _ h
  have h20 : (2 : Fin 3) = 0 := σ.injective (by rw [h2, h0])
  exact (by decide : (2 : Fin 3) ≠ 0) h20

open scoped Classical in
/-- The extraction and rooted hitting conclusion works even without a flip:
its hypothesis already covers every actual orientation of every copy. -/
theorem unflippable_root_extraction :
    ∃ (S : Finset (Fin 3)) (H : SimpleGraph (Fin 3)),
      H ≤ Triangle3 ∧ H.edgeFinset.Nonempty ∧
      (∀ e ∈ H.edgeFinset, e.toFinset ⊆ S ∧ Disjoint (B3 e) S) ∧
      Path3.Free H := by
  classical
  have hhit : ∀ φ : Path3.Copy Triangle3, s(φ 0, φ 1) ∈ E3 →
      ∃ x, φ x ∈ B3 s(φ 0, φ 1) := by
    intro φ _
    have hf : Function.Injective (fun x => φ x) := φ.injective
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hf) (2 : Fin 3)
    exact ⟨x, by simpa [B3] using hx⟩
  obtain ⟨S, H, hHG, _hsub, hsafe, hcount, hfree⟩ :=
    exists_spanning_blocker_extraction_free Path3 Triangle3 0 1 path_root
      E3 B3 1 E3_in_triangle B3_size B3_away path_no_isolates hhit
  have hc : E3.card = 1 := by decide
  have hpos : H.edgeFinset.card > 0 := by
    rw [hc] at hcount
    by_contra hz
    have hz' : H.edgeFinset.card = 0 := by omega
    rw [hz'] at hcount
    norm_num at hcount
  exact ⟨S, H, hHG, Finset.card_pos.mp hpos, hsafe, hfree⟩


#print axioms safe_edges
#print axioms all_copies_hit
#print axioms selected_is_free
#print axioms extracts_nonempty
#print axioms extraction_induced_bound
#print axioms isolated_vertex_counterexample
#print axioms connected_extraction_retains_edge
#print axioms empty_host_extraction
#print axioms zero_blocker_factor
#print axioms path_root_has_no_flip
#print axioms unflippable_root_extraction
end EdgeRootRegression
