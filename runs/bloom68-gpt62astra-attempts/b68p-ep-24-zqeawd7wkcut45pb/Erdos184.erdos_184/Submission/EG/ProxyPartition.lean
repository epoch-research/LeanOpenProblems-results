import Submission.EG.One

/-! Index the input cover by its occurrences, including when it is empty. -/
namespace EG.Proxy

structure Parts {ι : Type*} [Fintype ι] (Q : Edges) (a : ι → Edges) : Prop where
  atom : ∀ i, Atom (a i)
  separate : ∀ ⦃i j⦄, i ≠ j → Disjoint (a i) (a j)
  total : Finset.univ.biUnion a = Q

variable {ι : Type*} [Fintype ι] {Q : Edges} {a : ι → Edges}

theorem Parts.sub (d : Parts Q a) (i : ι) : a i ⊆ Q := by
  rw [← d.total]; exact Finset.subset_biUnion_of_mem a (Finset.mem_univ _)

theorem Parts.same (d : Parts Q a) {i j : ι} {e : Edge} (hi : e ∈ a i) (hj : e ∈ a j) : i = j := by
  by_contra hn
  exact Finset.disjoint_left.mp (d.separate hn) hi hj

/-- The finite index type has exactly the cardinal of the witnessing multiset.
Disjointness is between different *positions*, not merely different values. -/
theorem parts_of_cover {b : ℝ} (cov : Cover Q b) :
    ∃ n : ℕ, (n : ℝ) ≤ b ∧ ∃ a : Fin n → Edges, Parts Q a := by
  classical
  obtain ⟨M, hatom, ledger, hcard⟩ := cov
  let l := M.toList
  have hnd : (M.bind Finset.val).Nodup := ledger ▸ Q.nodup
  let _ : Std.Symm (fun A B : Edges => Disjoint A.val B.val) := ⟨fun _ _ h => h.symm⟩
  have hp : l.Pairwise (fun A B : Edges => Disjoint A.val B.val) := by
    apply Multiset.pairwise_coe_iff_pairwise.mp
    rw [show (l : Multiset Edges) = M from M.coe_toList]
    exact (Multiset.nodup_bind.mp hnd).2
  refine ⟨l.length, by simpa only [l, Multiset.length_toList] using hcard, l.get,
    fun i => hatom _ (Multiset.mem_toList.mp (l.get_mem i)), ?_, ?_⟩
  · intro i j hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact Finset.disjoint_val.mp (List.pairwise_iff_get.mp hp i j hij)
    · exact (Finset.disjoint_val.mp (List.pairwise_iff_get.mp hp j i hji)).symm
  · ext e
    change _ ↔ e ∈ Q.val
    rw [← ledger, Multiset.mem_bind]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨l.get i, Multiset.mem_toList.mp (l.get_mem i), hi⟩
    · rintro ⟨A, hA, he⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr hA)
      exact ⟨i, hi ▸ he⟩

end EG.Proxy
