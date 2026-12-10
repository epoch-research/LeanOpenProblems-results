import Submission.EG.SparseCycles

/-! # Greedy deletion of long simple cycles

The multiset invariant records exactly which edges were paid for. There is
no restriction on how the cycles to delete are chosen.
-/

namespace EG.Sparse

private theorem peel_aux (E : Edges) (q : ℕ) :
    ∃ (D : Multiset Edges) (F : Edges), (∀ P ∈ D, Atom P) ∧ ShortCycles F q ∧
      D.bind Finset.val + F.val = E.val ∧ D.card * (q+1) + F.card ≤ E.card := by
  classical
  by_cases h : ShortCycles E q
  · exact ⟨0, E, by simp, h, by simp, by simp⟩
  unfold ShortCycles at h
  push Not at h
  obtain ⟨l, hn, h₃, hsub, hlong⟩ := h
  let C := (ring l).toFinset
  have hc : C.card = l.length := card_ring hn h₃
  have hpart : (E \ C).val + C.val = E.val := tsub_add_cancel_of_le (Finset.val_le_iff.mpr hsub)
  have hsize := Finset.card_sdiff_add_card_eq_card hsub
  obtain ⟨D, F, ha, hs, he, hd⟩ := peel_aux (E \ C) q
  refine ⟨C ::ₘ D, F, ?_, hs, ?_, ?_⟩
  · intro P hP
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact .inr ⟨l, hn, h₃, rfl⟩
    · exact ha _ hP
  · rw [Multiset.cons_bind, add_assoc, he, add_comm, hpart]
  · rw [Multiset.card_cons, Nat.add_mul, one_mul]
    change (E \ C).card + C.card = _ at hsize
    omega
termination_by E.card
decreasing_by
  change (E \ C).card < E.card
  change (E \ C).card + C.card = _ at hsize
  omega

/-- Delete edge-disjoint cycles of length `> q`. In fact one only pays for
removed edges, at most one piece per `q+1` of them (rounded down). -/
theorem peel_cycles (E : Edges) (q : ℕ) :
    ∃ F ⊆ E, ShortCycles F q ∧ Cover (E \ F) (((E \ F).card / (q+1) : ℕ) : ℝ) := by
  obtain ⟨D, F, ha, hs, he, hd⟩ := peel_aux E q
  have hf : F ⊆ E := Finset.val_le_iff.mp (he ▸ Multiset.le_add_left ..)
  have hz := Finset.card_sdiff_add_card_eq_card hf
  have hcount : D.card ≤ (E \ F).card / (q+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  refine ⟨F, hf, hs, D, ha, ?_, by exact_mod_cast hcount⟩
  rw [Finset.sdiff_val, ← he, add_tsub_cancel_right]

end EG.Sparse
