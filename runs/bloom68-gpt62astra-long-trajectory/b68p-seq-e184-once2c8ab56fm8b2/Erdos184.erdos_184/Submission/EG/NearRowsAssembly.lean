import Submission.EG.NearRowsAllocate

/-! Turn a run into a row and check the local cycle and simplicity conditions. -/

namespace EG.NearRows

def asRow (t : Run) : Row := t.1 :: t.2.map word

private theorem tracks_chain {f : ℕ → ℕ} {p z : List ℕ} {bs : List Edge}
    (ht : Tracks f (f (p.getLastD 0)) bs (f (z.headD 0))) :
    (p :: (bs.map word ++ [z])).IsChain (fun a b => f (a.getLastD 0) = f (b.headD 0)) := by
  induction bs generalizing p with
  | nil => exact List.isChain_cons_cons.mpr ⟨ht, .singleton _⟩
  | cons b bs ih => exact List.isChain_cons_cons.mpr ⟨ht.1, ih (p := word b) ht.2⟩

private theorem port_in {R : Finset ℕ} {E : Edges} {b : Edge} (h : BridgeOK R E b) :
    ∀ x ∈ word b, x ∈ R := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h.left
  · obtain rfl := List.mem_singleton.mp hx
    exact h.right

theorem row_valid {D R : Finset ℕ} {E : Edges} {f : ℕ → ℕ} {L : ℕ} {t : Run}
    (hdr : Disjoint D R) (h : RunOK R E f L t)
    (hp : t.1.Nodup ∧ 2 ≤ t.1.length ∧ t.1.toFinset ⊆ D) :
    asRow t ≠ [] ∧ (asRow t).flatten.Nodup ∧ Joined f (asRow t) ∧ (asRow t).length ≤ L + 1 ∧
      ∀ p ∈ asRow t, 2 ≤ p.length ∧ p.toFinset ⊆ D ∪ R := by
  refine ⟨List.cons_ne_nil _ _, ?_, tracks_chain h.tracks, ?_, ?_⟩
  · change (t.1 ++ (t.2.map word).flatten).Nodup
    rw [← List.flatMap_def]
    refine List.nodup_append'.mpr ⟨hp.1, h.ports, ?_⟩
    intro x hx hport
    obtain ⟨b, hb, hx'⟩ := List.mem_flatMap.mp hport
    exact Finset.disjoint_left.mp hdr (hp.2.2 (List.mem_toFinset.mpr hx)) (port_in (h.good b hb) x hx')
  · simpa only [asRow, List.length_cons, List.length_map] using Nat.succ_le_succ h.len
  · intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨hp.2.1, hp.2.2.trans Finset.subset_union_left⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem
      exact ⟨by rfl, fun x hx => Finset.mem_union_right _ (port_in (h.good _ hb) x (List.mem_toFinset.mp hx))⟩

/-- Flattening the rows only interleaves the original paths with the bridges.
The permutation lets us account for both families separately. -/
theorem segments_perm (ts : List Run) : (ts.map asRow).flatten.Perm
    (ts.map Prod.fst ++ (ts.flatMap Prod.snd).map word) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    simp only [List.map_cons, List.flatten_cons, asRow, List.cons_append, List.flatMap_cons, List.map_append]
    exact ((ih.append_left (t.2.map word)).trans (List.perm_append_comm_assoc _ _ _)).cons _

theorem Allocation.all_good {P ts R E f L} (a : Allocation R E f L P ts) :
    ∀ b ∈ ts.flatMap Prod.snd, BridgeOK R E b := by
  intro b hb
  obtain ⟨t, ht, hb⟩ := List.mem_flatMap.mp hb
  exact (a.runs t ht).good _ hb

end EG.NearRows
