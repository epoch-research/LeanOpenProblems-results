import Submission.Pack184Channels

/-! # Size, degree and location of the edges reserved by a packing -/

namespace EG184.Routing

variable {I V : Type*} [Fintype I] {C : I → Finset V} {E : Finset (Sym2 V)}
    {U bad : Finset V} {B : Batch I V} {s : ℕ}

private theorem card_pair_union_le {α : Type*} [DecidableEq α] (A : I × I → Finset α) {k : ℕ}
    (h : ∀ ij, (A ij).card ≤ k) : (Finset.univ.biUnion A).card ≤ k * (Fintype.card I)^2 := by
  calc
    _ ≤ (Finset.univ : Finset (I × I)).card * k :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun ij _ ↦ h ij)
    _ = _ := by rw [Finset.card_univ, Fintype.card_prod, pow_two, Nat.mul_comm]

private theorem card_two_union_le {α β : Type*} [DecidableEq β] {R : Finset α} {T : α → Finset β}
    {m : ℕ} (hR : R.card ≤ m) (hT : ∀ p ∈ R, (T p).card ≤ 2) : (R.biUnion T).card ≤ 2 * m :=
  calc
    _ ≤ R.card * 2 := Finset.card_biUnion_le_card_mul R T 2 hT
    _ ≤ m * 2 := Nat.mul_le_mul_right _ hR
    _ = _ := Nat.mul_comm ..

/-- Each of the at most `4096 * U.card` channels in an ordered pair uses at
most two edges. -/
theorem Packed.card_batchEdges_le (h : Packed C E U B bad s) :
    (batchEdges B).card ≤ 2 * (4096 * U.card) * (Fintype.card I)^2 := by
  classical
  exact card_pair_union_le (fun ij ↦ (B ij).biUnion footprint) fun ij ↦
    card_two_union_le (h.capacity ij) fun p hp ↦ (h.valid ij p hp).1.card_footprint_le

/-- At a vertex only the channels counted by its load contribute neighbors.
Each of these has at most two *other* vertices. -/
theorem Packed.card_adj_batchEdges_le (h : Packed C E U B bad s) (v : V) :
    (adj (batchEdges B) v).card ≤ 2 * (s^778) * (Fintype.card I)^2 := by
  classical
  let R (ij : I × I) := (B ij).filter fun p ↦ v ∈ p
  let others (p : List V) := p.toFinset.erase v
  let A (ij : I × I) := (R ij).biUnion others
  have hsub : adj (batchEdges B) v ⊆ Finset.univ.biUnion A := by
    intro w hw
    obtain ⟨e, he, hwe⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨heB, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨hne, hwe⟩ := Finset.mem_erase.mp hwe
    obtain ⟨ij, p, hp, hep⟩ := mem_batchEdges.mp heB
    have hvp := mem_word_of_mem_footprint hep hve
    have hwp := mem_word_of_mem_footprint hep (Sym2.mem_toFinset.mp hwe)
    exact Finset.mem_biUnion.mpr ⟨ij, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_filter.mpr ⟨hp, hvp⟩, Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hwp⟩⟩⟩
  refine (Finset.card_le_card hsub).trans (card_pair_union_le A fun ij ↦ ?_)
  apply card_two_union_le (R := R ij) (T := others) (h.cap ij v)
  intro p hp
  obtain ⟨hp, hvp⟩ := Finset.mem_filter.mp hp
  have hsize := (h.valid ij p hp).1.card_toFinset_le
  change (p.toFinset.erase v).card ≤ 2
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hvp)]
  omega

private theorem mem_scope_of_mem_core {i : I} {a : V} (ha : a ∈ C i) : a ∈ scope C := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩

/-- Even a channel through an exterior vertex has a core endpoint on
*each* of its two edges. -/
theorem Packed.batchEdges_subset_incident (h : Packed C E U B bad s) :
    batchEdges B ⊆ incident E (scope C) := by
  classical
  intro e he
  obtain ⟨ij, p, hp, hep⟩ := mem_batchEdges.mp he
  obtain ⟨hc, hE⟩ := h.valid ij p hp
  obtain ⟨i, a, b, ha, rfl, _⟩ := hc.edge_witness hep
  exact Finset.mem_filter.mpr ⟨hE hep, a, Sym2.mem_mk_left _ _, mem_scope_of_mem_core ha⟩

/-- No reserved edge spends an edge internal to any of the disjoint cores. -/
theorem Packed.batchEdges_disjoint_inside (h : Packed C E U B bad s)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (i : I) :
    Disjoint (batchEdges B) (inside E (C i)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he hein
  obtain ⟨ij, p, hp, hep⟩ := mem_batchEdges.mp he
  obtain ⟨j, a, b, ha, rfl, hb⟩ := (h.valid ij p hp).1.edge_witness hep
  have hci := (Finset.mem_filter.mp hein).2
  have hai := hci _ (Sym2.mem_mk_left _ _)
  have hbi := hci _ (Sym2.mem_mk_right _ _)
  have hji : j = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hd hne) ha hai
  subst i
  rcases hb with hout | ⟨k, hjk, hbk⟩
  · exact hout (mem_scope_of_mem_core hbi)
  · exact Finset.disjoint_left.mp (hd hjk) hbi hbk

end EG184.Routing
