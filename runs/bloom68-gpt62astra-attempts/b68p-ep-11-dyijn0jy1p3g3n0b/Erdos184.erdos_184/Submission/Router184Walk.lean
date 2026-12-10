import Submission.ClusterDefs

/-! # Joining two arms in the unused pool and translating to list paths -/

namespace EG184.Routing.RouterConstruction

variable {V : Type*} {H F : Finset (Sym2 V)}

open scoped Classical in
noncomputable def freshGraph (H F : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (↑(H \ F) : Set (Sym2 V))

theorem fresh_adj {v w : V} (he : s(v,w) ∈ H) (hf : s(v,w) ∉ F) (hne : v ≠ w) :
    (freshGraph H F).Adj v w := by
  classical
  exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨Finset.mem_sdiff.mpr ⟨he,hf⟩,hne⟩

open scoped Classical in
private theorem fresh_footprint {p : List V} (hp : p.IsChain (freshGraph H F).Adj) :
    footprint p ⊆ H \ F := by
  classical
  change (edges p).toFinset ⊆ _
  induction p with
  | nil => simp [edges]
  | cons a l ih =>
    cases l with
    | nil => simp [edges]
    | cons b t =>
      rw [edges, List.toFinset_cons, Finset.insert_subset_iff]
      exact ⟨((SimpleGraph.fromEdgeSet_adj _).mp hp.rel).1, ih hp.tail⟩

/-- The arms may intersect or use a common edge. Append first, then erase
loops. The resulting *list* has one more vertex than its edge length. -/
theorem join_arms {z x y : V} (p : (freshGraph H F).Walk z x) (q : (freshGraph H F).Walk z y)
    {P : V → Prop} (hp : ∀ v ∈ p.support, P v) (hq : ∀ v ∈ q.support, P v) :
    ∃ w : List V, between w x y ∧ w.length ≤ p.length + q.length + 1 ∧
      (∀ v ∈ w, P v) ∧ footprint w ⊆ H ∧ Disjoint (footprint w) F := by
  classical
  let r := p.reverse.append q
  let b := r.bypass
  have hf := fresh_footprint b.isChain_adj_support
  refine ⟨b.support, ⟨r.bypass_isPath.support_nodup, ?_, ?_⟩, ?_, ?_, hf.trans Finset.sdiff_subset,
    Finset.disjoint_left.mpr (fun _ he ↦ (Finset.mem_sdiff.mp (hf he)).2)⟩
  · rw [List.head?_eq_some_head b.support_ne_nil, b.head_support]
  · rw [List.getLast?_eq_some_getLast b.support_ne_nil, b.getLast_support]
  · calc
      _ = b.length + 1 := b.length_support
      _ ≤ r.length + 1 := Nat.add_le_add_right r.length_bypass_le_length 1
      _ = _ := by simp [r]
  · intro v hv
    have hr := r.support_bypass_subset_support hv
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hr with h | h
    · exact hp v (by simpa only [p.support_reverse, List.mem_reverse] using h)
    · exact hq v h

end EG184.Routing.RouterConstruction
