import Submission.EG.Basic

/-! # Cycle pieces of vertex-simple tours -/

namespace EG184

open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- Take precisely the given edges and their endpoints; no isolated vertices are added. -/
private def edgePiece (S : Finset G.edgeSet) : G.Subgraph where
  verts := {v | ∃ e ∈ S, v ∈ (e : Sym2 V)}
  Adj v w := ∃ e ∈ S, (e : Sym2 V) = s(v, w)
  adj_sub := by
    rintro v w ⟨e, -, h⟩
    rw [← mem_edgeSet, ← h]
    exact e.property
  edge_vert := by
    rintro v w ⟨e, he, h⟩
    exact ⟨e, he, h ▸ Sym2.mem_mk_left v w⟩
  symm.symm := by
    rintro v w ⟨e, he, h⟩
    exact ⟨e, he, h.trans Sym2.eq_swap⟩

private theorem mem_edgePiece {S : Finset G.edgeSet} {b : Sym2 V} :
    b ∈ (edgePiece S).edgeSet ↔ ∃ e ∈ S, (e : Sym2 V) = b := by
  induction b using Sym2.ind with | h v w => rfl

private theorem step_edge (T : Tours G) (e : G.edgeSet) :
    s(T.tail e, T.tail (T.next e)) = (e : Sym2 V) := by
  rw [← T.continuous e, T.edge_eq e]

variable [Fintype V]

private noncomputable abbrev orbitPiece (T : Tours G) (i : G.edgeSet) : G.Subgraph :=
  edgePiece (orbitSet T.next i)

private theorem piece_mem_orbit {E : Type*} [Fintype E] {p : Equiv.Perm E} {i e : E} :
    e ∈ orbitSet p i ↔ p.SameCycle i e := by
  simp [orbitSet]

private theorem orbitPiece_step (T : Tours G) {i e : G.edgeSet} (he : T.next.SameCycle i e) :
    (orbitPiece T i).Adj (T.tail e) (T.tail (T.next e)) :=
  ⟨e, piece_mem_orbit.mpr he, (step_edge T e).symm⟩

/-- The head of an orbit edge is also the tail of an orbit edge. -/
private theorem orbitPiece_tail (T : Tours G) {i : G.edgeSet} {v : V}
    (hv : v ∈ (orbitPiece T i).verts) : ∃ e, T.next.SameCycle i e ∧ T.tail e = v := by
  obtain ⟨e, he, h⟩ := hv
  have hcycle := piece_mem_orbit.mp he
  rw [← step_edge T e, Sym2.mem_iff] at h
  rcases h with h | h
  · exact ⟨e, hcycle, h.symm⟩
  · exact ⟨T.next e, hcycle.apply_right, h.symm⟩

private theorem orbitPiece_connected (T : Tours G) (i : G.edgeSet) :
    (orbitPiece T i).coe.Connected := by
  let x (n : ℕ) : (orbitPiece T i).verts :=
    ⟨T.tail ((T.next ^ n) i), (orbitPiece_step T Equiv.Perm.SameCycle.rfl.pow_right).fst_mem⟩
  have step (n : ℕ) : (orbitPiece T i).coe.Adj (x n) (x (n + 1)) := by
    change (orbitPiece T i).Adj (T.tail ((T.next ^ n) i)) (T.tail ((T.next ^ (n + 1)) i))
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact orbitPiece_step T Equiv.Perm.SameCycle.rfl.pow_right
  have reach (n : ℕ) : (orbitPiece T i).coe.Reachable (x 0) (x n) := by
    induction n with
    | zero => exact .rfl
    | succ n ih => exact ih.trans (step n).reachable
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨x 0, fun w => ?_⟩
  obtain ⟨e, he, hw⟩ := orbitPiece_tail T w.property
  obtain ⟨n, rfl⟩ := he.exists_nat_pow_eq
  exact (Subtype.ext hw : x n = w) ▸ reach n

/-- Coincident forward and backward neighbors would identify the incoming and outgoing
undirected edges, forcing that edge to be a loop. -/
private theorem orbit_neighbors_ne (T : Tours G) (e : G.edgeSet) :
    T.tail (T.next e) ≠ T.tail (T.next.symm e) := by
  intro h
  have hpred : T.next.symm e = e := by
    apply Subtype.ext
    rw [← step_edge T (T.next.symm e), ← step_edge T e, T.next.apply_symm_apply, ← h]
    exact Sym2.eq_swap
  exact (orbitPiece_step T (Equiv.Perm.SameCycle.refl _ e)).ne (by rw [h, hpred])

/-- Simplicity determines an incident orbit edge by its tail, both when it is traversed
forwards and when it is traversed backwards. -/
private theorem orbitPiece_neighbors (T : Tours G) (hs : SimpleTours T.tail T.next)
    {i e : G.edgeSet} (he : T.next.SameCycle i e) :
    (orbitPiece T i).neighborSet (T.tail e) = {T.tail (T.next e), T.tail (T.next.symm e)} := by
  ext w
  simp only [Subgraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hf, h⟩
    have hfe := (piece_mem_orbit.mp hf).symm.trans he
    rcases Sym2.eq_iff.mp ((step_edge T f).trans h) with ⟨ht, hw⟩ | ⟨hw, ht⟩
    · have h' := hs f e hfe ht
      exact Or.inl (h' ▸ hw.symm)
    · have h' := T.next.eq_symm_apply.mpr (hs (T.next f) e hfe.apply_left ht)
      exact Or.inr (h' ▸ hw.symm)
  · rintro (rfl | rfl)
    · exact orbitPiece_step T he
    · simpa only [Equiv.apply_symm_apply] using (orbitPiece_step T he.symm_apply_right).symm

private theorem orbitPiece_regular (T : Tours G) (hs : SimpleTours T.tail T.next) (i : G.edgeSet) :
    (orbitPiece T i).coe.IsRegularOfDegree 2 := by
  intro v
  obtain ⟨e, he, hv⟩ := orbitPiece_tail T v.property
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard,
    ← hv, orbitPiece_neighbors T hs he, Set.ncard_pair (orbit_neighbors_ne T e)]

/-- The orbits of a vertex-simple tour decompose the graph into connected 2-regular pieces. -/
theorem simple_pieces {V : Type*} [Fintype V] {G : SimpleGraph V} (T : Tours G)
    (hs : SimpleTours T.tail T.next) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card ≤ (orbitFamily T.next).card := by
  classical
  let D : Finset G.Subgraph := (orbitFamily T.next).image edgePiece
  have memD (H : G.Subgraph) : H ∈ D ↔ ∃ i, orbitPiece T i = H := by
    simp [D, orbitFamily, Finset.mem_image, orbitPiece]
  refine ⟨D, ?_, ⟨?_, ?_⟩, Finset.card_image_le⟩
  · intro H hH
    obtain ⟨i, rfl⟩ := (memD H).mp hH
    exact ⟨orbitPiece_connected T i, orbitPiece_regular T hs i⟩
  · intro H hH K hK hHK
    obtain ⟨i, rfl⟩ := (memD H).mp hH
    obtain ⟨j, rfl⟩ := (memD K).mp hK
    apply Set.disjoint_left.mpr
    intro b hbi hbj
    obtain ⟨e, he, hbe⟩ := mem_edgePiece.mp hbi
    obtain ⟨f, hf, hbf⟩ := mem_edgePiece.mp hbj
    have hfe : f = e := Subtype.ext (hbf.trans hbe.symm)
    subst f
    have hij := (piece_mem_orbit.mp he).trans (piece_mem_orbit.mp hf).symm
    apply hHK
    apply congrArg edgePiece
    ext k
    rw [piece_mem_orbit, piece_mem_orbit]
    exact ⟨hij.symm.trans, hij.trans⟩
  · apply Set.Subset.antisymm
    · intro b hb
      obtain ⟨H, _, h⟩ := Set.mem_iUnion₂.mp hb
      exact H.edgeSet_subset h
    · intro b hb
      let i : G.edgeSet := ⟨b, hb⟩
      exact Set.mem_iUnion₂.mpr ⟨orbitPiece T i, (memD _).mpr ⟨i, rfl⟩,
        mem_edgePiece.mpr ⟨i, piece_mem_orbit.mpr .rfl, rfl⟩⟩

end EG184
