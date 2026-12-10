import Submission.ClusterDefs

/-! # Edge and vertex witnesses for cluster channels -/

namespace EG184.Routing

variable {V I : Type*} [Fintype I] {C : I → Finset V} {ij : I × I} {p : List V}

theorem mem_batchEdges {B : Batch I V} {e : Sym2 V} :
    e ∈ batchEdges B ↔ ∃ ij p, p ∈ B ij ∧ e ∈ footprint p := by
  classical
  simp [batchEdges]

theorem footprint_subset_batchEdges {B : Batch I V} (hp : p ∈ B ij) :
    footprint p ⊆ batchEdges B := fun _ he ↦ mem_batchEdges.mpr ⟨ij, p, hp, he⟩

theorem channel.footprint_nonempty (h : channel C ij p) : (footprint p).Nonempty := by
  classical
  obtain ⟨_, a, _, b, _, rfl | ⟨z, _, rfl⟩⟩ := h <;> simp [footprint, edges]

theorem channel.card_footprint_le (h : channel C ij p) : (footprint p).card ≤ 2 := by
  classical
  apply (List.toFinset_card_le (edges p)).trans
  obtain ⟨_, a, _, b, _, rfl | ⟨z, _, rfl⟩⟩ := h <;> simp [edges]

open scoped Classical in
theorem channel.card_toFinset_le (h : channel C ij p) : p.toFinset.card ≤ 3 := by
  apply (List.toFinset_card_le p).trans
  obtain ⟨_, a, _, b, _, rfl | ⟨z, _, rfl⟩⟩ := h <;> simp

/-- A core supplies each end of the channel. An intermediate vertex lies in
`U` as soon as the first edge does. -/
theorem channel.mem_support {E : Finset (Sym2 V)} {U : Finset V}
    (h : channel C ij p) (hCU : ∀ i, C i ⊆ U) (hEU : supported E U)
    (he : footprint p ⊆ E) {x : V} (hx : x ∈ p) : x ∈ U := by
  classical
  obtain ⟨_, a, ha, b, hb, rfl | ⟨z, _, rfl⟩⟩ := h
  · rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
    · exact hCU _ ha
    · exact hCU _ hb
  · rcases (show x = a ∨ x = z ∨ x = b by simpa using hx) with rfl | rfl | rfl
    · exact hCU _ ha
    · exact hEU _ (he (show s(a,x) ∈ footprint [a,x,b] by simp [footprint, edges])) _
        (Sym2.mem_mk_right _ _)
    · exact hCU _ hb

/-- Every end of a consecutive edge occurs in the word. -/
theorem mem_word_of_mem_footprint {e : Sym2 V} {x : V} (he : e ∈ footprint p) (hx : x ∈ e) :
    x ∈ p := by
  classical
  have hem : e ∈ edges p := List.mem_toFinset.mp he
  clear he
  induction p with
  | nil => simp [edges] at hem
  | cons a l ih =>
    cases l with
    | nil => simp [edges] at hem
    | cons b l =>
      rcases List.mem_cons.mp hem with rfl | htail
      · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih htail)

/-- Orient any channel edge out of a core. The other endpoint is either
exterior or in a different core. -/
theorem channel.edge_witness {e : Sym2 V} (h : channel C ij p) (he : e ∈ footprint p) :
    ∃ i a b, a ∈ C i ∧ e = s(a,b) ∧ (b ∉ scope C ∨ ∃ j, i ≠ j ∧ b ∈ C j) := by
  classical
  obtain ⟨hne, a, ha, b, hb, rfl | ⟨z, hz, rfl⟩⟩ := h
  · have heq : e = s(a,b) := by simpa [footprint, edges] using he
    exact ⟨ij.1, a, b, ha, heq, Or.inr ⟨ij.2, hne, hb⟩⟩
  · rcases (show e = s(a,z) ∨ e = s(z,b) by simpa [footprint, edges] using he) with rfl | rfl
    · exact ⟨ij.1, a, z, ha, rfl, Or.inl hz⟩
    · exact ⟨ij.2, b, z, hb, Sym2.eq_swap, Or.inl hz⟩

end EG184.Routing
