import Submission.EG.FringeSlice

/-! The representative at an outside vertex is unique *per primary color*.
Conversely, all the neighbors of an unpinned working vertex come from its
own slice. In particular its compression degree bound is not tripled. -/
namespace EG.Fringe

lemma compress_remainder {N : ℕ} {S U Z : Finset ℕ} {G O : Edges ℕ} {col : ℕ → Fin 3}
    {B : Fin 3 → Finset Batch} {Q : Fin 3 → Finset ℕ} {M : Fin 3 → Edges ℕ}
    (hU : U ⊆ S) (hZ : Z ⊆ S \ U) (hd : Disjoint U Z) (hb : Between G U Z) (ho : On O (S \ U))
    (h : ∀ i, Slice N (part G U Z col i) (side U col i) Z U col (B i) (Q i) (M i)) :
    Compressible S U (Finset.univ.biUnion Q) col ((Finset.univ.biUnion M) ∪ O) N := by
  let pins := Finset.univ.biUnion Q
  let rest := Finset.univ.biUnion M ∪ O
  have sub (i) : M i ⊆ part G U Z col i := (Finset.union_subset_iff.mp (h i).cover.subset).2
  have shape (i) : Between (M i) (side U col i) Z := fun x z he =>
    part_between hd hb i x z (sub i he)
  have live {x : ℕ} (hx : x ∈ U \ pins) : x ∈ side U col (col x) \ Q (col x) := by
    obtain ⟨hxU, hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨mem_side.mpr ⟨hxU, rfl⟩, fun hq =>
      hn (Finset.mem_biUnion.mpr ⟨col x, Finset.mem_univ _, hq⟩)⟩
  -- The literal exterior has no edge at x. In the boundary the working
  -- endpoint determines the only slice in which an edge at x can occur.
  have own {x z : ℕ} (hx : x ∈ U) (he : s(x,z) ∈ rest) : z ∈ Z ∧ s(x,z) ∈ M (col x) := by
    have hm := (Finset.mem_union.mp he).resolve_right fun heO =>
      (Finset.mem_sdiff.mp (ho x z heO).1).2 hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨hxI, hz⟩ := oriented hd (shape i) hx hi
    exact ⟨hz, (mem_side.mp hxI).2.symm ▸ hi⟩
  refine ⟨?_, hU, Finset.biUnion_subset.mpr (fun i _ => (h i).pins.trans side_sub), ?_, ?_, ?_⟩
  · have hUS : U ∪ Z ⊆ S := Finset.union_subset hU (hZ.trans Finset.sdiff_subset)
    intro x y he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨hx, hy, hne⟩ := Long.on_between hb hd x y (part_sub (sub i hi))
      exact ⟨hUS hx, hUS hy, hne⟩
    · obtain ⟨hx, hy, hne⟩ := ho x y he
      exact ⟨Finset.sdiff_subset hx, Finset.sdiff_subset hy, hne⟩
  · intro x hx y hy he
    exact Finset.disjoint_left.mp hd hy (own (Finset.mem_sdiff.mp hx).1 he).1
  · intro x hx y hy z _ hcol hex hey
    obtain ⟨hz, ex⟩ := own (Finset.mem_sdiff.mp hx).1 hex
    have ey := (own (Finset.mem_sdiff.mp hy).1 hey).2
    have hy' := live hy
    rw [← hcol] at ey hy'
    apply Finset.card_le_one_iff.mp ((h (col x)).one z hz)
    · exact Finset.mem_filter.mpr ⟨live hx, by rw [Sym2.eq_swap]; exact ex⟩
    · exact Finset.mem_filter.mpr ⟨hy', by rw [Sym2.eq_swap]; exact ey⟩
  · intro x hx
    have adj : adjIn rest x S ⊆ adjIn (M (col x)) x Z := fun _ hz =>
      Finset.mem_filter.mpr (own (Finset.mem_sdiff.mp hx).1 (Finset.mem_filter.mp hz).2)
    exact (Nat.cast_le.mpr (Finset.card_le_card adj)).trans ((h (col x)).cap x (live hx))

end EG.Fringe
