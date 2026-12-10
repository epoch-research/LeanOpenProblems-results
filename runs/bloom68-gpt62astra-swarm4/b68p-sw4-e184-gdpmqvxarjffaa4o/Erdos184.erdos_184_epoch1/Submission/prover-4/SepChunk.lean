import Submission.SepWalk
import Submission.SepBlocks

/-! # Extracting a medium-weight chunk when cycles are short -/

namespace EG184.Sep

open SimpleGraph

variable {V : Type*}

/-- Closure of `A` under adjacency within the ambient set `T`. -/
private def ClosedIn (G : SimpleGraph V) (T A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ T, G.Adj x y → y ∈ A

private theorem mem_border [DecidableEq V] {G : SimpleGraph V} {s A : Finset V} {z : V} :
    z ∈ border G s A ↔ (z ∈ s ∧ z ∉ A) ∧ ∃ y ∈ A, G.Adj z y := by
  classical
  simp only [border, Finset.mem_filter, Finset.mem_sdiff]

private theorem nonempty_of_weight [DecidableEq V] {B w : Finset V} {r : ℕ}
    (hr : 0 < r) (hwt : r ≤ (B ∩ w).card) : B.Nonempty :=
  (Finset.card_pos.mp (hr.trans_le hwt)).mono Finset.inter_subset_left

/-- Closure in `C.erase u` means there can be only one new border vertex, `u`. -/
private theorem border_after_erase [DecidableEq V] {G : SimpleGraph V} {s C A : Finset V} {u z : V}
    (hAC : A ⊆ C) (hclosed : ClosedIn G (C.erase u) A) (hz : z ∈ border G s A) :
    z = u ∨ z ∈ border G s C := by
  obtain ⟨⟨hzs, hzA⟩, y, hy, hzy⟩ := mem_border.mp hz
  by_cases hzC : z ∈ C
  · exact Or.inl (Finset.eq_of_mem_of_notMem_erase hzC
        (fun hz' => hzA (hclosed y hy z hz' hzy.symm)))
  · exact Or.inr (mem_border.mpr ⟨⟨hzs, hzC⟩, y, hAC hy, hzy⟩)

variable [Fintype V] [DecidableEq V]

/-- Either a connected block carries enough weight, or some union of blocks
already has the desired weight. In both cases the set is closed within `T`. -/
private theorem split_blocks (G : SimpleGraph V) (T w : Finset V) (r : ℕ)
    (hr : 0 < r) (ht : r ≤ (T ∩ w).card) :
    (∃ B ⊆ T, ConnIn G B ∧ ClosedIn G T B ∧ r ≤ (B ∩ w).card) ∨
    (∃ A ⊆ T, r ≤ (A ∩ w).card ∧ (A ∩ w).card ≤ 2*r ∧ ClosedIn G T A) := by
  classical
  obtain ⟨D, hD, hcover⟩ := exists_blocks G T
  by_cases heavy : ∃ B ∈ D, r ≤ (B ∩ w).card
  · obtain ⟨B, hB, hwt⟩ := heavy
    obtain ⟨hBT, hc, hclosed⟩ := hD B hB
    exact Or.inl ⟨B, hBT, hc, hclosed, hwt⟩
  · have hU : D.biUnion id = T := Finset.Subset.antisymm
        (Finset.biUnion_subset.mpr fun B hB => (hD B hB).1)
        (fun x hx => Finset.mem_biUnion.mpr (hcover x hx))
    obtain ⟨E, hED, hlo, hhi⟩ := exists_medium_union D w r hr (by rwa [hU])
        (fun B hB => lt_of_not_ge (fun h => heavy ⟨B, hB, h⟩))
    refine Or.inr ⟨E.biUnion id, Finset.biUnion_subset.mpr (fun B hB => (hD B (hED hB)).1),
      hlo, hhi, ?_⟩
    intro x hx y hy hxy
    obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨B, hB, (hD B (hED hB)).2.2 x hxB y hy hxy⟩

/-- A border witnessed along the path is contained in its short prefix, even
if `A` is only a subset of the connected core. -/
private theorem border_card_of_path {G : SimpleGraph V} {L : ℕ} (hL : ShortCycles G L)
    {s C A : Finset V} (hc : ConnIn G C) (hAC : A ⊆ C) {u b : V} (hu : u ∈ C)
    (p : G.Walk u b) (hp : p.IsPath) (hout : ∀ a ∈ p.support.tail, a ∉ C)
    (hbd : ∀ z ∈ border G s A, z ∈ p.support) : (border G s A).card ≤ L + 2 := by
  classical
  have hsub : border G s A ⊆ (p.support.take (L + 2)).toFinset := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := (mem_border.mp hz).2
    exact List.mem_toFinset.mpr (neighbor_mem_prefix G hL hc hu p hp hout (hbd z hz) (hAC hy) hzy)
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (List.length_take_le _ _))

/-- Descend through heavy connected cores. The path records their exposed
vertices: its tail misses the current core and its support contains the border. -/
private theorem chunk_of_core (G : SimpleGraph V) {L : ℕ} (hL : ShortCycles G L)
    (s w : Finset V) (r : ℕ) (hr : 0 < r) (C : Finset V) :
    C ⊆ s → r ≤ (C ∩ w).card → ConnIn G C →
    ∀ u ∈ C, ∀ (b : V) (p : G.Walk u b), p.IsPath →
      (∀ a ∈ p.support.tail, a ∉ C) → (∀ z ∈ border G s C, z ∈ p.support) →
      ∃ A ⊆ s, r ≤ (A ∩ w).card ∧ (A ∩ w).card ≤ 2*r ∧ (border G s A).card ≤ L+2 := by
  classical
  induction C using Finset.strongInduction with | H C ih
  intro hCs hwt hc u hu b p hp hout hbd
  by_cases hmed : (C ∩ w).card ≤ 2*r
  · exact ⟨C, hCs, hwt, hmed, border_card_of_path hL hc (Finset.Subset.refl _) hu p hp hout hbd⟩
  -- Erasing the root costs at most one marked vertex.
  have hrem : r ≤ (C.erase u ∩ w).card := by
    rw [Finset.erase_inter]
    exact (show r ≤ (C ∩ w).card - 1 by omega).trans Finset.pred_card_le_card_erase
  have hnew {A : Finset V} (hA : A ⊆ C.erase u) (hclosed : ClosedIn G (C.erase u) A) :
      ∀ z ∈ border G s A, z ∈ p.support := by
    intro z hz
    rcases border_after_erase (hA.trans (Finset.erase_subset _ _)) hclosed hz with he | hb
    · rw [he]
      exact p.start_mem_support
    · exact hbd z hb
  rcases split_blocks G (C.erase u) w r hr hrem with
    ⟨B, hB, hcB, hclosed, hwtB⟩ | ⟨A, hA, hlo, hhi, hclosed⟩
  · -- Enter the heavy block at a neighbor of the root and prepend the new edge.
    obtain ⟨x, hx, hxu⟩ := exists_port G C B u hc hu (nonempty_of_weight hr hwtB) hB hclosed
    have hmiss : ∀ a ∈ p.support, a ∉ B := by
      intro a ha haB
      obtain ⟨hne, haC⟩ := Finset.mem_erase.mp (hB haB)
      exact (p.mem_support_iff.mp ha).elim hne (fun h => hout a h haC)
    apply ih B (Finset.ssubset_iff_exists_subset_erase.mpr ⟨u, hu, hB⟩)
      (hB.trans ((Finset.erase_subset _ _).trans hCs)) hwtB hcB x hx b (Walk.cons hxu p)
      (hp.cons (fun ha => hmiss x ha hx)) hmiss
    exact fun z hz => p.support_subset_support_cons hxu (hnew hB hclosed z hz)
  · -- The union of light blocks adds at most the root to the old border.
    have hAC := hA.trans (Finset.erase_subset _ _)
    exact ⟨A, hAC.trans hCs, hlo, hhi, border_card_of_path hL hc hAC hu p hp hout (hnew hA hclosed)⟩

/-- Short cycles force a chunk of weight between `r` and `2*r` with at most
`L+2` neighbors outside the chunk in the original set. -/
theorem chunk_of_short (G : SimpleGraph V) (L : ℕ) (hL : ShortCycles G L) : ChunkProp G L := by
  classical
  intro s w r hr hs
  have hempty {A : Finset V} (hclosed : ClosedIn G s A) : border G s A = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro z hz
    obtain ⟨⟨hzs, hzA⟩, y, hy, hzy⟩ := mem_border.mp hz
    exact hzA (hclosed y hy z hzs hzy.symm)
  rcases split_blocks G s w r hr hs with
    ⟨C, hCs, hc, hclosed, hwt⟩ | ⟨A, hAs, hlo, hhi, hclosed⟩
  · obtain ⟨u, hu⟩ := nonempty_of_weight hr hwt
    exact chunk_of_core G hL s w r hr C hCs hwt hc u hu u Walk.nil Walk.IsPath.nil
      (by simp) (by simp [hempty hclosed])
  · exact ⟨A, hAs, hlo, hhi, by simp [hempty hclosed]⟩

end EG184.Sep
