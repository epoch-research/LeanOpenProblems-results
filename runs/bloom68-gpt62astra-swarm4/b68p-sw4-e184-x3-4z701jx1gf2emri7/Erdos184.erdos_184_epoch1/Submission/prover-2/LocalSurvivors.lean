import Submission.LocalEdges
import Submission.LocalParameters

/-! Regrowing each terminal core after the porter has supplied its used edge set.
The growth proof uses only the unspent internal edges and the original owner's links. -/

namespace E184.Local

theorem spent_subset {v : Nodes} {e : Edges} {cs : List Nodes} {r : ℕ} {used : Edges}
    (hu : used ⊆ inner e cs) : spent v e cs r used ⊆ e :=
  Finset.union_subset (Finset.union_subset (cut_subset ..) (cut_subset ..)) (hu.trans (inner_sub e cs))

/-- The remaining graph lives on the covered vertices plus rich outsiders. It is
not an induced graph: in particular all edges between outsiders have been removed. -/
theorem remaining_graph {v : Nodes} {e used : Edges} {cs : List Nodes} {r : ℕ} (hg : IsGraph v e) :
    IsGraph (carriers cs ∪ RichSet v e cs r) (e \ spent v e cs r used) := by
  intro x y hxy
  obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp hxy
  obtain ⟨hx, hy, hne⟩ := hg he
  simp only [spent, Finset.mem_union, outside, mem_internal, active, mem_cut_pair, mem_poor,
    Finset.mem_sdiff, he, hx, hy, true_and] at hn
  simp only [Finset.mem_union]
  tauto

private theorem keep_inside {v : Nodes} {e used : Edges} {cs : List Nodes} {r x y : ℕ}
    (hx : x ∈ carriers cs) (hy : y ∈ carriers cs) (hxy : s(x,y) ∈ e \ used) :
    s(x,y) ∈ e \ spent v e cs r used := by
  obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp hxy
  refine Finset.mem_sdiff.mpr ⟨he, ?_⟩
  simp only [spent, Finset.mem_union, not_or]
  exact ⟨⟨fun ho => (Finset.mem_sdiff.mp (mem_internal.mp ho).2.1).2 hx,
    active_not_inside hx hy⟩, hn⟩

private theorem keep_rich {v : Nodes} {e used : Edges} {cs : List Nodes} {r x y : ℕ}
    (hu : used ⊆ inner e cs) (hx : x ∈ RichSet v e cs r) (hy : y ∈ carriers cs)
    (he : s(x,y) ∈ e) : s(x,y) ∈ e \ spent v e cs r used := by
  have hxS := (Enrich.mem_rich.mp hx).2.1
  refine Finset.mem_sdiff.mpr ⟨he, ?_⟩
  simp only [spent, Finset.mem_union, not_or]
  refine ⟨⟨fun ho => (Finset.mem_sdiff.mp (mem_internal.mp ho).2.2).2 hy, ?_⟩,
    fun h => hxS (bank_ends (hu h)).1⟩
  intro ha
  rcases (mem_cut_pair.mp ha).2 with ⟨hs, _⟩ | ⟨_, hp⟩
  · exact hxS hs
  · exact (mem_poor.mp hp).2 hx

/-- The owner's degree test was made on `e`, not on the residual graph. Its witnesses
all survive, while the disjoint old cores lose at most half their expansion. -/
theorem remaining_family {v : Nodes} {e used : Edges} {cs : List Nodes} {q : ℕ}
    (F : CoreFamily v e (v.card/q) cs) (hq : 1000 ≤ q) (hqN : q ≤ v.card)
    (hu : used ⊆ inner e cs) (hdeg : ∀ z ∈ v, (nbrs v used z).card ≤ (v.card/q)/2) :
    let r := v.card/q^30
    CoreFamily (carriers cs ∪ RichSet v e cs r) (e \ spent v e cs r used) (v.card/q^34)
      (Enrich.augment v e cs r) := by
  let r := v.card/q^30
  let h := v.card/q
  let remn := e \ spent v e cs r used
  have A := (enrich_step (N := v.card) le_rfl (show 3 ≤ q by omega) F).1
  have hW := Enrich.carriers_augment v e cs r
  refine ⟨A.pairwise_disjoint, fun d hd => hW ▸ sub_carrier hd, A.two, ?_⟩
  intro d hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  have hold : Expand c remn (h - h/2) := by
    apply expand_transfer (expand_sdiff (F.expansion c hc) (k := h/2) ?_)
    · intro x hx y hy
      exact keep_inside (sub_carrier hc hx) (sub_carrier hc hy)
    · intro x hx
      exact (Finset.card_le_card (nbrs_mono (F.sub c hc) (Finset.Subset.rfl (s := used)))).trans
        (hdeg x (F.sub c hc hx))
  obtain ⟨hr, hbound⟩ := growth_budget hq hqN
  apply expand_grow hold Finset.subset_union_left
    (Finset.card_le_card (A.sub _ (List.mem_map_of_mem hc))) _
    ((Nat.sub_le h (h/2)).trans (Nat.div_le_self ..)) hr hbound
  intro y hy
  obtain ⟨hyd, hyc⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hyY, ho⟩ := (Enrich.mem_enlarge.mp hyd).resolve_left hyc
  apply (Enrich.owner_spec ho).2.trans (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨hzc, he⟩ := mem_nbrs.mp hz
  exact mem_nbrs.mpr ⟨hzc, keep_rich hu hyY (sub_carrier hc hzc) he⟩

set_option exponentiation.threshold 10000 in
/-- Solve the whole residual edge set, with an exact charge to the augmented carrier. -/
theorem solve_remaining (dense : DenseSolver) {v : Nodes} {e used : Edges} {cs : List Nodes} {q : ℕ}
    (hg : IsGraph v e) (F : CoreFamily v e (v.card/q) cs) (hq : 1000 ≤ q)
    (hbig : (4*q^34)^10000 ≤ (carriers cs).card) (hu : used ⊆ inner e cs)
    (hdeg : ∀ z ∈ v, (nbrs v used z).card ≤ (v.card/q)/2) :
    let r := v.card/q^30
    HasParts (e \ spent v e cs r used) (dense.choose * ((carriers cs).card + (RichSet v e cs r).card)) := by
  let r := v.card/q^30
  let W := carriers cs ∪ RichSet v e cs r
  have hq0 : 0 < q := by omega
  have hq34 : q^34 ≤ v.card := calc
    _ ≤ 4*q^34 := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ (4*q^34)^10000 := Nat.le_self_pow (by decide) _
    _ ≤ (carriers cs).card := hbig
    _ ≤ v.card := Finset.card_le_card (Enrich.carriers_subset F)
  have hqN := (Nat.le_self_pow (by decide : 34 ≠ 0) q).trans hq34
  have hcard : W.card = (carriers cs).card + (RichSet v e cs r).card :=
    Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right (Enrich.rich_subset_outside ..))
  have hv : W ⊆ v := Finset.union_subset (Enrich.carriers_subset F)
    ((Enrich.rich_subset_outside ..).trans Finset.sdiff_subset)
  change HasParts _ (dense.choose * ((carriers cs).card + (RichSet v e cs r).card))
  rw [← hcard]
  apply dense.choose_spec W _ (v.card/q^34) (4*q^34) (Enrich.augment v e cs r)
    (remaining_graph hg) (remaining_family F hq hqN hu hdeg) (Enrich.carriers_augment ..)
  · calc W.card ≤ v.card := Finset.card_le_card hv
         _ ≤ (v.card/q^34)*(2*q^34) := floor_cover (pow_pos hq0 _) hq34
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
  · rw [hcard]; omega

end E184.Local
