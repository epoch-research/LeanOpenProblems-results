import Submission.GraphMass
import Submission.MaskInd
import Submission.Partial

/-! Bounding the obstruction mass by the number of edges in a rooted tree times the host order. -/
namespace Erdos548
open SimpleGraph Finset Rooted
variable {V W : Type*} [Fintype W] (T : SimpleGraph V) (G : SimpleGraph W)

theorem rooted_bound (hf : T.IsAcyclic) (A : Finset V) (r : V) (hr : r∈A) :
    mass G (Realizes T G A r) ≤ ((A.card : ℚ)-1) * Fintype.card W := by
  classical
  refine MaskInd.forest_induction T hf (fun A r ↦ mass G (Realizes T G A r) ≤ ((A.card : ℚ)-1)*Fintype.card W) ?_ ?_ ?_ A r hr
  · intro r; rw [mass_zero G (fun u v _ S _ ↦ Realizes.single T G r u S)]; simp
  · intro B r s hr hs hadj ih
    apply (mass_unary G (fun _ _ _ hsub h ↦ h.mono hsub) (P := Realizes T G B s) ?_).trans
    · rw [Finset.card_insert_of_notMem hr]
      push_cast; linarith
    · intro u v huv S hS h
      apply Realizes.addRoot hr hs hadj huv _ h
      exact fun hu ↦ by simpa [ground] using hS hu
  · intro A B r hrA hrB hcap hc ihA ihB
    apply (mass_merge G (P := Realizes T G A r) (Q := Realizes T G B r) ?_).trans
    · have h := card_union_add_card_inter A B
      rw [hcap, card_singleton] at h
      have h' : ((A∪B).card : ℚ)+1 = A.card+B.card := by exact_mod_cast h
      nlinarith
    · intro u v huv S hS Z hZ hA hB
      simpa only [union_sdiff_of_subset hZ] using (Realizes.merge hrA hrB hcap hc disjoint_sdiff hA hB)

theorem dense_contains (n k : ℕ) (hk : k+1≤n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    let y : Fin n := ⟨0, by omega⟩
    haveI : Subsingleton (Fin (0 + 1)) := (inferInstance : Subsingleton (Fin 1))
    exact ⟨⟨⟨fun _ ↦ y, fun {u v} huv ↦ (huv.ne (Subsingleton.elim ..)).elim⟩,
      fun _ _ _ ↦ Subsingleton.elim ..⟩⟩
  | succ k =>
    by_contra hf
    obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, hp, hpu⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    let A := univ.erase l
    have hA (x) : x ∈ A ↔ x ≠ l := by simp [A]
    have hr : p ∈ A := (hA _).2 hp.ne.symm
    have hfree (u v) (huv : G.Adj u v) (S) (hs : S ⊆ ground u v) : ¬Realizes T G A p u S := by
      intro h
      have hlA : l ∉ A := by simp [A]
      have h' := Realizes.addRoot hlA hr (fun x _ hx ↦ hpu x hx) huv.symm
        (show v ∉ S from fun hv ↦ by simpa [ground] using hs hv) h
      apply hf
      apply Realizes.of_univ
      simpa only [A, insert_erase (mem_univ _)] using h'
    have hh := rooted_bound T G hT.isAcyclic A p hr
    rw [mass_full G hfree, Fintype.card_fin] at hh
    have hcard : A.card = k+1 := by simp [A]
    rw [hcard] at hh
    push_cast at H hh; nlinarith

end Erdos548
