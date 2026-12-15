import Submission.EdgeConflict

/-!
# Vertex conflicts as incident-edge conflicts

For a diameter-two pattern, a pair of nonadjacent pattern vertices has a
common neighbor.  Thus vertex conflicts can be encoded on the two used
edges through that common neighbor.  After deleting host edges whose own
endpoints conflict, an edge-clean copy is simultaneously vertex-clean.
The derived edge relation remains locally bounded, not globally bounded.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571VertexEdgeConflict

open E571EdgeConflict

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)

/-- Local vertex conflicts have at most `q` conflicting neighbors at each
physical center, for each fixed physical vertex. -/
noncomputable def LocallyVertexBounded (q : ℕ) : Prop :=
  ∀ z v, ((G.neighborFinset v).filter (RV z)).card ≤ q

/-- A non-induced copy with neither a conflicting pair of distinct vertices
nor a conflicting pair of distinct physical used edges. -/
def JointCleanCopy {U : Type*} (F : SimpleGraph U) : Prop :=
  ∃ f : SimpleGraph.Copy F G,
    (∀ a b, a ≠ b → ¬ RV (f a) (f b)) ∧
    (∀ a b c d, F.Adj a b → F.Adj c d →
      s(f a,f b) ≠ s(f c,f d) → ¬ RE s(f a,f b) s(f c,f d))

/-- Precomposing with a copy preserves simultaneous cleanliness. -/
theorem jointCleanCopy_of_copy {U W : Type*} {F : SimpleGraph U} {H : SimpleGraph W}
    (i : SimpleGraph.Copy F H) (h : JointCleanCopy G RV RE H) :
    JointCleanCopy G RV RE F := by
  obtain ⟨f, hv, he⟩ := h
  refine ⟨f.comp i, ?_, ?_⟩
  · intro a b hab
    exact hv (i a) (i b) (i.injective.ne hab)
  · intro a b c d hab hcd hne
    exact he (i a) (i b) (i c) (i d) (i.toHom.map_adj hab) (i.toHom.map_adj hcd) hne

/-- Delete physical edges whose endpoints conflict. -/
def vertexCleanGraph (hsym : Std.Symm RV) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ RV x y
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, fun hyx => h.2 (hsym.symm _ _ hyx)⟩⟩
  loopless := ⟨by intro x h; exact G.irrefl h.1⟩

theorem vertexCleanGraph_le (hsym : Std.Symm RV) : vertexCleanGraph G RV hsym ≤ G := by
  intro x y h
  exact h.1

/-- Two incident physical edges conflict when their other endpoints
vertex-conflict. -/
def incidentVertexConflict (e f : Sym2 V) : Prop :=
  ∃ w a b, e = s(w,a) ∧ f = s(w,b) ∧ RV a b

/-- Combine the original physical-edge conflicts with the newly encoded
vertex conflicts. -/
def combined (e f : Sym2 V) : Prop := RE e f ∨ incidentVertexConflict RV e f

theorem incidentVertexConflict_symm (hsym : Std.Symm RV) :
    Std.Symm (incidentVertexConflict RV) := by
  constructor
  rintro e f ⟨w,a,b,he,hf,hab⟩
  exact ⟨w,b,a,hf,he,hsym.symm _ _ hab⟩

theorem combined_symm (hV : Std.Symm RV) (hE : Std.Symm RE) :
    Std.Symm (combined RV RE) := by
  constructor
  intro e f h
  rcases h with h | h
  · exact Or.inl (hE.symm _ _ h)
  · exact Or.inr ((incidentVertexConflict_symm RV hV).symm _ _ h)

/-- If `{x,y}` conflicts through an incident edge `{v,z}`, then either
`z` is one of `x,y`, or it vertex-conflicts with one of `x,y`. -/
theorem incident_conflict_cases {x y v z : V}
    (h : incidentVertexConflict RV s(x,y) s(v,z)) :
    RV x z ∨ RV y z ∨ z = x ∨ z = y := by
  obtain ⟨w,a,b,he,hf,hrel⟩ := h
  rcases (Sym2.eq_iff.mp he) with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    rcases (Sym2.eq_iff.mp hf) with ⟨h3,h4⟩ | ⟨h3,h4⟩ <;>
    simp_all

/-- Encoding the vertex relation increases the physical-edge local bound
by at most `2*qV+2`; this bound is still genuinely local. -/
theorem combined_locally_bounded (qV qE : ℕ)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE) :
    LocallyBounded G (combined RV RE) (qE+2*qV+2) := by
  classical
  intro e he v
  induction e using Sym2.ind with
  | _ x y =>
    let N := G.neighborFinset v
    let A := N.filter fun z => RE s(x,y) s(v,z)
    let B := N.filter fun z => RV x z
    let C := N.filter fun z => RV y z
    let D : Finset V := {x,y}
    have hA : A.card ≤ qE := hE s(x,y) he v
    have hB : B.card ≤ qV := hV x v
    have hC : C.card ≤ qV := hV y v
    have hD : D.card ≤ 2 := by
      dsimp [D]
      calc
        _ ≤ ({y} : Finset V).card+1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have hsub : (N.filter fun z => combined RV RE s(x,y) s(v,z)) ⊆ A ∪ B ∪ C ∪ D := by
      intro z hz
      obtain ⟨hzN, hbad⟩ := Finset.mem_filter.mp hz
      simp only [Finset.mem_union]
      rcases hbad with hbad | hbad
      · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hzN,hbad⟩)))
      · rcases incident_conflict_cases RV hbad with hx | hy | hzx | hzy
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hzN,hx⟩)))
        · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hzN,hy⟩))
        · exact Or.inr (by simp [D, hzx])
        · exact Or.inr (by simp [D, hzy])
    have hAB := Finset.card_union_le A B
    have hABC := Finset.card_union_le (A ∪ B) C
    have hABCD := Finset.card_union_le (A ∪ B ∪ C) D
    have hcard := Finset.card_le_card hsub
    change (N.filter fun z => combined RV RE s(x,y) s(v,z)).card ≤ qE+2*qV+2
    omega

/-- Local edge bounds survive restriction to a spanning subgraph. -/
theorem locally_bounded_of_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (hle : H ≤ G) (q : ℕ) (hlocal : LocallyBounded G RE q) : LocallyBounded H RE q := by
  classical
  intro e he v
  have heG : e ∈ G.edgeSet := SimpleGraph.edgeSet_mono hle he
  have hsub : ((H.neighborFinset v).filter fun w => RE e s(v,w)) ⊆
      ((G.neighborFinset v).filter fun w => RE e s(v,w)) := by
    intro w hw
    obtain ⟨hwN, hwR⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr
      (hle ((H.mem_neighborFinset v w).mp hwN)), hwR⟩
  exact (Finset.card_le_card hsub).trans (hlocal e heG v)

/-- Every pair of distinct pattern vertices is adjacent or has a common
neighbor.  This includes all `K_{2,p}` with `p > 0`. -/
def DiameterTwo {U : Type*} (F : SimpleGraph U) : Prop :=
  ∀ a b, a ≠ b → F.Adj a b ∨ ∃ c, F.Adj c a ∧ F.Adj c b

/-- The diameter-two property is preserved by graph isomorphism. -/
theorem diameterTwo_of_iso {U W : Type*} {F : SimpleGraph U} {H : SimpleGraph W}
    (e : F ≃g H) (hF : DiameterTwo F) : DiameterTwo H := by
  intro a b hab
  have hpre : e.symm a ≠ e.symm b := e.symm.injective.ne hab
  rcases hF (e.symm a) (e.symm b) hpre with h | ⟨c, hca, hcb⟩
  · left
    simpa using e.toHom.map_adj h
  · right
    refine ⟨e c, ?_, ?_⟩
    · simpa using e.toHom.map_adj hca
    · simpa using e.toHom.map_adj hcb

/-- A clean copy in the filtered host for the combined edge relation is a
simultaneously clean copy of any diameter-two pattern in the original host. -/
theorem joint_of_clean_diameterTwo {U : Type*} (F : SimpleGraph U)
    (hdiam : DiameterTwo F) (hsym : Std.Symm RV)
    (hcopy : CleanCopy F (vertexCleanGraph G RV hsym) (combined RV RE)) :
    JointCleanCopy G RV RE F := by
  obtain ⟨f, hf⟩ := hcopy
  let H := vertexCleanGraph G RV hsym
  let i : SimpleGraph.Copy H G := SimpleGraph.Copy.ofLE H G (vertexCleanGraph_le G RV hsym)
  refine ⟨i.comp f, ?_, ?_⟩
  · intro a b hab hrel
    change RV (f a) (f b) at hrel
    rcases hdiam a b hab with hAdj | ⟨c, hca, hcb⟩
    · have h := f.toHom.map_adj hAdj
      exact h.2 hrel
    · have he : s(f c,f a) ≠ s(f c,f b) := by
        intro heq
        exact hab (f.injective (Sym2.congr_right.mp heq))
      have hbad : incidentVertexConflict RV s(f c,f a) s(f c,f b) :=
        ⟨f c, f a, f b, rfl, rfl, hrel⟩
      exact hf c a c b hca hcb he (Or.inr hbad)
  · intro a b c d hab hcd hne hrel
    change s(f a,f b) ≠ s(f c,f d) at hne
    change RE s(f a,f b) s(f c,f d) at hrel
    exact hf a b c d hab hcd hne (Or.inl hrel)

/-- If every pattern vertex has a neighbor, a zero-locally-bounded vertex
relation is automatically absent from every edge-clean copy.  The vertex
relation is not required to be globally empty. -/
theorem joint_of_edge_clean_locally_vertex_zero {U : Type*} (F : SimpleGraph U)
    (hnoisolates : ∀ b, ∃ c, F.Adj c b)
    (hV : LocallyVertexBounded G RV 0) (hcopy : CleanCopy F G RE) :
    JointCleanCopy G RV RE F := by
  classical
  obtain ⟨f, he⟩ := hcopy
  refine ⟨f, ?_, he⟩
  intro a b _ hrel
  obtain ⟨c, hcb⟩ := hnoisolates b
  let S := (G.neighborFinset (f c)).filter (RV (f a))
  have hzero : S.card = 0 := Nat.eq_zero_of_le_zero (hV (f a) (f c))
  have hmem : f b ∈ S := Finset.mem_filter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr (f.toHom.map_adj hcb), hrel⟩
  rw [Finset.card_eq_zero.mp hzero] at hmem
  exact Finset.notMem_empty _ hmem

/-- Deleting vertex-conflicting host edges removes at most `qV*n` edges;
the inequality is deliberately looser than the handshaking factor `1/2`. -/
theorem edges_le_vertexClean_add (qV : ℕ) (hsym : Std.Symm RV)
    (hV : LocallyVertexBounded G RV qV) :
    G.edgeFinset.card ≤ (vertexCleanGraph G RV hsym).edgeFinset.card + qV*Fintype.card V := by
  classical
  let H := vertexCleanGraph G RV hsym
  have hdegree (v : V) : G.degree v ≤ H.degree v + qV := by
    have hN : H.neighborFinset v = (G.neighborFinset v).filter (fun w => ¬ RV v w) := by
      ext w
      simp only [Finset.mem_filter, H.mem_neighborFinset, G.mem_neighborFinset]
      rfl
    have hbad : ((G.neighborFinset v).filter (RV v)).card ≤ qV := hV v v
    have hpart := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v) (RV v)
    rw [← hN, H.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hpart
    omega
  have hsum : (∑ v : V, G.degree v) ≤ ∑ v : V, (H.degree v + qV) :=
    Finset.sum_le_sum (fun v _ => hdegree v)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges,
    H.sum_degrees_eq_twice_card_edges] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  change G.edgeFinset.card ≤ H.edgeFinset.card + qV * Fintype.card V
  nlinarith

end E571VertexEdgeConflict
