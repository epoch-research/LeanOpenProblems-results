import Submission.PatchLiftSupport

namespace Apex571.PatchLift
open Finset SimpleGraph Function
open scoped Classical

/-- The two apices and all old branches, including isolated ones. -/
structure Stars {V E W : Type} [Fintype V] (B : Bi V E) (G : SimpleGraph W)
    (near : Option V → W) (t : Finset W) where
  apex : Bool → W
  branch : V → W
  reserved : Finset W
  budget : reserved.card ≤ 2 * Fintype.card V + 3
  left : ∀ e, branch (B.left e) = near (some (B.left e))
  right : ∀ e, branch (B.right e) ∈ t
  adj : ∀ v, G.Adj (apex (B.color v)) (branch v)
  apexMem : ∀ a, apex a ∈ reserved
  branchMem : ∀ v, branch v ∈ reserved
  apexInj : Injective apex
  branchInj : Injective branch
  separate : ∀ a v, apex a ≠ branch v

/-- Select a fresh second apex and distinct right labels in its neighborhood. Reserving all
near labels (even the auxiliary one) lets the support sides overlap in the host. -/
theorem embed_stars {V E W : Type} [Fintype V] {G : SimpleGraph W} (B : Bi V E)
    {j L D C M : ℕ} (P : Patch (Option V) W G j L D C) (H : Support G P.far M) (b : Bool)
    (hM : 2 * Fintype.card V + 2 ≤ M) : Nonempty (Stars B G P.near (H.side b)) := by
  classical
  let O := insert P.pivot (univ.image P.near)
  have hO : O.card ≤ Fintype.card V + 2 := calc
    _ ≤ (univ.image P.near).card + 1 := card_insert_le ..
    _ ≤ Fintype.card (Option V) + 1 := Nat.add_le_add_right (card_image_le.trans_eq (card_univ)) _
    _ = _ := by simp
  have hpO : P.pivot ∈ O := mem_insert_self ..
  have hnO (i) : P.near i ∈ O := mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  obtain ⟨z, hz, hzO⟩ := exists_mem_notMem_of_card_lt_card (s := O) ((by omega : O.card ≤ M).trans_lt (H.large (!b)))
  let N := (H.side b).filter (G.Adj z)
  have hN : M < N.card := by simpa only [N, Bool.not_not] using H.nbr (!b) z hz
  let T := N \ O
  have hT : Fintype.card V ≤ Fintype.card T := by
    rw [Fintype.card_coe]
    exact (by omega : Fintype.card V ≤ N.card - O.card).trans (le_card_sdiff ..)
  obtain ⟨r'⟩ := Embedding.nonempty_iff_card_le.mpr hT
  let r : V ↪ W := r'.trans (Embedding.subtype _)
  have hr (v) : r v ∈ H.side b ∧ G.Adj z (r v) ∧ r v ∉ O := by
    obtain ⟨h, hO⟩ := mem_sdiff.mp (r' v).property
    obtain ⟨ht, he⟩ := mem_filter.mp h
    exact ⟨ht, he, hO⟩
  let A : Bool → W := fun a => if a then z else P.pivot
  let f : V → W := fun v => if B.color v then r v else P.near (some v)
  let S := insert z O ∪ univ.image r
  have old (w) (hw : w ∈ O) : w ∈ S := mem_union_left _ (mem_insert_of_mem hw)
  have zr : z ∈ S := mem_union_left _ (mem_insert_self ..)
  have rr (v) : r v ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ v))
  refine ⟨{apex := A, branch := f, reserved := S, budget := ?_, left := ?_, right := ?_,
           adj := ?_, apexMem := ?_, branchMem := ?_, apexInj := ?_, branchInj := ?_, separate := ?_}⟩
  · have h := card_union_le (insert z O) (univ.image r)
    have := card_insert_le z O
    have : (univ.image r).card ≤ Fintype.card V := card_image_le.trans_eq card_univ
    dsimp only [S]; omega
  · intro e; simp [f, B.cleft]
  · intro e; simpa [f, B.cright] using (hr (B.right e)).1
  · intro v; cases hv : B.color v
    · simpa [A, f, hv] using P.adj (some v)
    · simpa [A, f, hv] using (hr v).2.1
  · intro a; cases a
    · exact old _ hpO
    · exact zr
  · intro v; cases hv : B.color v
    · simpa [f, hv] using old _ (hnO (some v))
    · simpa [f, hv] using rr v
  · intro a b he
    have hpz := ne_of_mem_of_not_mem hpO hzO
    cases a <;> cases b
    · rfl
    · exact (hpz he).elim
    · exact (hpz he.symm).elim
    · rfl
  · intro v w he
    cases hv : B.color v <;> cases hw : B.color w
    · exact Option.some.inj (P.near.injective (by simpa [f, hv, hw] using he))
    · exact (ne_of_mem_of_not_mem (hnO (some v)) (hr w).2.2 (by simpa [f,hv,hw] using he)).elim
    · exact (ne_of_mem_of_not_mem (hnO (some w)) (hr v).2.2 (by simpa [f,hv,hw] using he.symm)).elim
    · exact r.injective (by simpa [f, hv, hw] using he)
  · intro a v
    cases a <;> cases hv : B.color v
    · simpa [A, f, hv] using (P.adj (some v)).ne
    · simpa [A, f, hv] using ne_of_mem_of_not_mem hpO (hr v).2.2
    · simpa [A, f, hv] using (ne_of_mem_of_not_mem (hnO (some v)) hzO).symm
    · simpa [A, f, hv] using (hr v).2.1.ne

end Apex571.PatchLift
