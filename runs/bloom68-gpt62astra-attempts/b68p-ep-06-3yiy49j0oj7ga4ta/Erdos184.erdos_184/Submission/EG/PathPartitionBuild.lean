import Submission.EG.PathPartitionForest
import Submission.EG.PathPartitionPivot

/-! # Restoring cycles and constructing a balanced partition

Restore a circuit in order, using the current vertex as the pivot and taking an
end from the next vertex. Relative to the original end multiset, the only
possible deficit is at the pivot itself, never at one of its neighbours.
-/
namespace EG.PathPartition

private theorem restore_walk {S : Finset ℕ} {E : Edges ℕ} (hOn : On E S)
    {K : Multiset ℕ} (hb : Balanced S K) (a : ℕ) {u b : ℕ} (p : (graph E).Walk u b)
    (P : Family) (hp : Sound S P) (he : used P + ↑p.edges = E.val)
    (ht : ends P + {u} = K + {a}) :
    ∃ Q, Sound S Q ∧ used Q = E.val ∧ ends Q + {b} = K + {a} := by
  induction p generalizing P with
  | nil => exact ⟨P, hp, by simpa using he, ht⟩
  | @cons u v b had p ih =>
    have huv : s(u,v) ∈ E := had.1
    obtain ⟨hu,hv,hne⟩ := hOn _ _ huv
    have supplied {x : ℕ} (hx : x ∈ S) (hne' : x ≠ u) : x ∈ ends P := by
      have hx' : x ∈ ends P + {u} := ht ▸ Multiset.mem_add.mpr (.inl (Multiset.count_pos.mp (hb x hx).1))
      simpa [hne'] using hx'
    have hsplit : used P + (s(u,v) ::ₘ ↑p.edges) = E.val := he
    have nd := Multiset.nodup_add.mp (hsplit.symm ▸ E.nodup)
    have hm : s(u,v) ∉ used P := fun h => Multiset.disjoint_left.mp nd.2.2 h (by simp)
    have supply (w : ℕ) (hw : s(u,w) ∈ used P) : w ≠ u ∧ w ∈ ends P := by
      have hwE : s(u,w) ∈ E.val := hsplit ▸ Multiset.mem_add.mpr (.inl hw)
      obtain ⟨_, hws, hwne⟩ := hOn _ _ hwE
      exact ⟨hwne.symm, supplied hws hwne.symm⟩
    obtain ⟨Q,hQ,eqE,eqT⟩ := add_at_pivot hp hu hne.symm hm nd.1 (supplied hv hne.symm) supply
    apply ih Q hQ _ (eqT.trans ht)
    rw [eqE, add_assoc, Multiset.singleton_add, hsplit]

/-- A partition with temporary singletons. Each vertex of `S`, including
isolates, has either one or two ends, counting a singleton twice. -/
theorem balanced_partition {E : Edges ℕ} {S : Finset ℕ} (hOn : On E S) :
    ∃ P, Sound S P ∧ used P = E.val ∧ Balanced S (ends P) := by
  induction E using Finset.strongInductionOn generalizing S with | _ E ih
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact empty_family S
  by_cases ha : (graph E).IsAcyclic
  · obtain ⟨u,v,he,leaf⟩ := leaf_of_forest hOn ha hne
    obtain ⟨P,hp,hed,hb⟩ := ih _ (Finset.erase_ssubset he) (on_erase_leaf hOn leaf)
    exact add_leaf hOn he hp hed hb
  · unfold SimpleGraph.IsAcyclic at ha
    push Not at ha
    obtain ⟨a,p,hp⟩ := ha
    let C := p.edges.toFinset
    have hC : C ⊆ E := walk_edges_sub p
    have hvC : C.val = ↑p.edges := by simp [C, hp.edges_nodup.dedup]
    have hpos : C.Nonempty := by
      apply Finset.card_pos.mp
      change 0 < p.edges.toFinset.card
      rw [List.toFinset_card_of_nodup hp.edges_nodup, p.length_edges]; have := hp.three_le_length; omega
    have hOn' : On (E \ C) S := fun x y h => hOn x y (Finset.mem_sdiff.mp h).1
    obtain ⟨P,hs,he,hb⟩ := ih _ (Finset.sdiff_ssubset hC hpos) hOn'
    have hsum : used P + ↑p.edges = E.val := by
      rw [he, Finset.sdiff_val, ← hvC, Multiset.sub_add_cancel (Finset.val_le_iff.mpr hC)]
    obtain ⟨Q,hs',he',ht⟩ := restore_walk hOn hb a p P hs hsum rfl
    exact ⟨Q,hs',he', (add_right_cancel ht : ends Q = ends P) ▸ hb⟩

end EG.PathPartition
