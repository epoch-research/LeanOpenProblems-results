import Submission.PathDecompRotate

/-!
# Transferring a path start across an edge

Designate one path as active. If a pivot on the active path releases `uw`,
use a reserved path starting at `w` and transfer recursively in the remaining
family. The previous active path contained `uw`, so no path in the smaller
family uses that spoke. In particular, the reserved start at `w` is no longer
needed to guarantee starts for the smaller family's spokes. This proves
termination without making a global choice of a sequence of pivots.
-/

open SimpleGraph

universe u
namespace Weighted184.PathDecomp
variable {V : Type u} {G : SimpleGraph V}

/-- Edge augmentation on one active strand and a pool of reserved strands.
Only the other ends of spokes in the current inventory need a reserve. -/
private theorem transfer_aux {u : V} (a : Strand G) (S : Multiset (Strand G))
    (h : G.Adj u a.start) (hn : (a.edges + inventory S).Nodup)
    (hpool : ∀ w : V, s(u,w) ∈ a.edges + inventory S → w ∈ starts S) :
    ∃ T : Multiset (Strand G), inventory T = s(u,a.start) ::ₘ (a.edges + inventory S) ∧
      starts T = u ::ₘ starts S := by
  classical
  rcases a.extend_or_pivot h with ⟨b, hb, he⟩ | ⟨w, hw, b, r, hb, ha, he⟩
  · exact ⟨b ::ₘ S, by simp [he], by simp [hb]⟩
  · have hnodup := Multiset.nodup_add.mp hn
    have hwown : s(u,w) ∈ a.edges := by simp [ha]
    have hwfree : s(u,w) ∉ inventory S := Multiset.disjoint_left.mp hnodup.2.2 hwown
    obtain ⟨c, hc, hcstart⟩ := Multiset.mem_map.mp (hpool w (Multiset.mem_add.mpr (.inl hwown)))
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hc
    have hrec (y : V) (hy : s(u,y) ∈ c.edges + inventory R) : y ∈ starts R := by
      have hy' : s(u,y) ∈ inventory (c ::ₘ R) := by simpa only [inventory_cons] using hy
      have hne : y ≠ w := fun eq => hwfree (eq ▸ hy')
      have := hpool y (Multiset.mem_add.mpr (.inr hy'))
      simpa [hcstart, hne] using this
    obtain ⟨T, hT, hr⟩ := transfer_aux c R (hcstart ▸ hw)
      (by simpa only [inventory_cons] using hnodup.2.1) hrec
    refine ⟨b ::ₘ T, ?_, ?_⟩
    · rw [inventory_cons, hT, he, ha, inventory_cons, hcstart]
      simp only [Multiset.cons_add, Multiset.add_cons]
      exact Multiset.cons_swap ..
    · rw [starts_cons, hr, hb, starts_cons, hcstart, Multiset.cons_swap]
termination_by S.card
decreasing_by simp_all only [Multiset.card_cons, Nat.lt_succ_self]

/-- Add one edge while preserving a reserved starting point at each vertex,
and move the surplus at `x` to `u`. The cardinality of the family does not
change. The multiset equation records the new inventory exactly. -/
theorem transfer [Fintype V] (D : Multiset (Strand G)) {x u : V}
    (h : G.Adj u x) (hn : (inventory D).Nodup)
    (hstart : x ::ₘ (Finset.univ : Finset V).val ≤ starts D) :
    ∃ T : Multiset (Strand G), inventory T = s(u,x) ::ₘ inventory D ∧
      u ::ₘ (Finset.univ : Finset V).val ≤ starts T ∧ T.card = D.card := by
  classical
  have hx : x ∈ starts D := Multiset.subset_of_le hstart (Multiset.mem_cons_self ..)
  obtain ⟨a, ha, hax⟩ := Multiset.mem_map.mp hx
  obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hrest : (Finset.univ : Finset V).val ≤ starts S := by simpa [hax] using hstart
  obtain ⟨T, he, hs⟩ := transfer_aux a S (hax ▸ h) (by simpa only [inventory_cons] using hn)
    (fun w _ => Multiset.subset_of_le hrest (Finset.mem_univ w))
  exact ⟨T, by simpa only [hax, inventory_cons] using he, hs ▸ Multiset.cons_le_cons _ hrest,
    by simpa using congrArg Multiset.card hs⟩

end Weighted184.PathDecomp
