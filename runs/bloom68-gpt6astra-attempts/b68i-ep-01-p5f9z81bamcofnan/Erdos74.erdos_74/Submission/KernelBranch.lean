import Submission.KernelOdd

/-! A finite branching tree of bounded odd-walk obstructions. -/

open SimpleGraph
namespace E74
namespace Kernel

/-- An explicit primitive-recursive bound for the number of certificate edges. -/
def edgeKernelBound : ℕ → ℕ → ℕ
  | 0, D => 2*D+1
  | k+1, D => (2*D+1) * (edgeKernelBound k (6*D+3) + 1)

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The union of the obstructions in the branching tree still requires more than
`k` monochromatic edges, for every labeling of the ambient vertex set. -/
theorem exists_edge_kernel (k D : ℕ) (G : SimpleGraph V)
    (hD : ComponentDiamBound G D) (h : ¬ CutBound G k) :
    ∃ E : Finset (Sym2 V), E.card ≤ edgeKernelBound k D ∧
      (∀ e ∈ E, e ∈ G.edgeSet) ∧
      ∀ c : V → Bool, k < (E ∩ badEdges G c).card := by
  classical
  induction k generalizing G D with
  | zero =>
    obtain ⟨E, hcard, hsub, hbad⟩ := exists_edge_obstruction hD h
    exact ⟨E, hcard, hsub, fun c => Finset.card_pos.mpr (hbad c)⟩
  | succ k ih =>
    obtain ⟨C, hCcard, hCsub, hCbad⟩ :=
      exists_edge_obstruction hD (not_cutBound_zero h)
    have hex (e : Sym2 V) : ∃ E : Finset (Sym2 V),
        E.card ≤ edgeKernelBound k (6*D+3) ∧
        (∀ f ∈ E, f ∈ (G.deleteEdges {e}).edgeSet) ∧
        ∀ c : V → Bool, k < (E ∩ badEdges (G.deleteEdges {e}) c).card :=
      ih _ _ (componentDiamBound_deleteEdge hD e) (not_cutBound_deleteEdge h e)
    choose F hFcard hFsub hFbad using hex
    let E := C ∪ C.biUnion F
    refine ⟨E, ?_, ?_, ?_⟩
    · calc
        E.card ≤ C.card + (C.biUnion F).card := Finset.card_union_le _ _
        _ ≤ C.card + ∑ e ∈ C, (F e).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ C.card + ∑ _e ∈ C, edgeKernelBound k (6*D+3) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun e _ => hFcard e) _
        _ = C.card * (edgeKernelBound k (6*D+3) + 1) := by simp; ring
        _ ≤ (2*D+1) * (edgeKernelBound k (6*D+3) + 1) :=
          Nat.mul_le_mul_right _ hCcard
        _ = edgeKernelBound (k+1) D := rfl
    · intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact hCsub f hf
      · obtain ⟨e, he, hf⟩ := Finset.mem_biUnion.mp hf
        exact (show f ∈ G.edgeSet ∧ f ∉ ({e} : Set (Sym2 V)) from
          (by simpa only [edgeSet_deleteEdges, Set.mem_sdiff] using hFsub e f hf)).1
    · intro c
      obtain ⟨e, he⟩ := hCbad c
      obtain ⟨heC, heBad⟩ := Finset.mem_inter.mp he
      have heE : e ∈ E ∩ badEdges G c :=
        Finset.mem_inter.mpr ⟨Finset.mem_union_left _ heC, heBad⟩
      have hsub : F e ∩ badEdges (G.deleteEdges {e}) c ⊆
          (E ∩ badEdges G c).erase e := by
        intro f hf
        obtain ⟨hfF, hfBad⟩ := Finset.mem_inter.mp hf
        rw [badEdges_deleteEdge] at hfBad
        obtain ⟨hne, hfBad⟩ := Finset.mem_erase.mp hfBad
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heC, hfF⟩), hfBad⟩⟩
      have hlt := (hFbad e c).trans_le (Finset.card_le_card hsub)
      have hc := Finset.card_erase_add_one heE
      omega

end Kernel
end E74
