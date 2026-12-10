import Submission.EG.Defs

/-! # Reserving color interiors and assigning body colors

Disjoint vertex colors imply that the two endpoints of an unordered edge
can hit at most two colors. The fibers of a choice of missing color partition
any supplied edge set; in the final application this set is the remainder
*after* removing all arms and all individual interiors.
-/
namespace EG.Arms

/-- The vertex support of all three reservoirs. -/
def support (U : Fin 3 → VSet) : VSet := Finset.univ.biUnion U

/-- The union of *individual* induced graphs, not the induced graph on their union. -/
noncomputable def interiors (E : Edges) (U : Fin 3 → VSet) : Edges :=
  Finset.univ.biUnion (fun i => inside E (U i))

theorem interiors_subset (E : Edges) (U : Fin 3 → VSet) : interiors E U ⊆ E := by
  classical
  exact Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset ..

theorem inside_subset_interiors (E : Edges) (U : Fin 3 → VSet) (i) : inside E (U i) ⊆ interiors E U :=
  Finset.subset_biUnion_of_mem (fun j => inside E (U j)) (Finset.mem_univ i)

theorem interiors_pairwise (E : Edges) {U : Fin 3 → VSet} (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    Pairwise (fun i j => Disjoint (inside E (U i)) (inside E (U j))) := by
  classical
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro e hi hj
  induction e using Sym2.inductionOn with | _ x y =>
    exact Finset.disjoint_left.mp (hd hij) ((Finset.mem_filter.mp hi).2 x (Sym2.mem_mk_left ..))
      ((Finset.mem_filter.mp hj).2 x (Sym2.mem_mk_left ..))

theorem support_card_le {U : Fin 3 → VSet} {c : ℝ} (hc : ∀ i, ((U i).card : ℝ) ≤ c) :
    ((support U).card : ℝ) ≤ 3*c := calc
  _ ≤ ∑ i, ((U i).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := U))
  _ ≤ ∑ _i : Fin 3, c := Finset.sum_le_sum fun i _ => hc i
  _ = 3*c := by simp

/-- For an arbitrary edge, including one joining two different reservoirs. -/
theorem exists_avoiding_color {U : Fin 3 → VSet} (hd : Pairwise fun i j => Disjoint (U i) (U j)) (e : Edge) :
    ∃ i, ∀ v ∈ e, v ∉ U i := by
  let hit (v : ℕ) := Finset.univ.filter (fun i => v ∈ U i)
  have one (v) : (hit v).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    by_contra hij
    exact Finset.disjoint_left.mp (hd hij) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  induction e using Sym2.inductionOn with | _ x y =>
    have hcard : (hit x ∪ hit y).card < (Finset.univ : Finset (Fin 3)).card := by
      rw [Finset.card_fin]
      have := Finset.card_union_le (hit x) (hit y)
      have := one x; have := one y; omega
    obtain ⟨i, hi, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨i, fun v hv hvU => hfree ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hvU⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hvU⟩)

/-- Partition exactly `F`, leaving both ends of each class outside its color. -/
theorem partition_bodies {S : VSet} {F : Edges} {U : Fin 3 → VSet} (onF : On S F)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) : ∃ B : Fin 3 → Edges,
      (∀ i, On (S \ U i) (B i)) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧ Finset.univ.biUnion B = F := by
  classical
  let color (e : Edge) := (exists_avoiding_color hd e).choose
  let B (i : Fin 3) := F.filter (fun e => color e = i)
  refine ⟨B, ?_, ?_, Finset.biUnion_filter_eq_of_maps_to (fun _ _ => Finset.mem_univ _)⟩
  · intro i x y hxy
    obtain ⟨hF, hc⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx, hy, hne⟩ := onF hF
    have havoid : ∀ v ∈ s(x,y), v ∉ U i := hc ▸ (exists_avoiding_color hd s(x,y)).choose_spec
    exact ⟨Finset.mem_sdiff.mpr ⟨hx, havoid x (Sym2.mem_mk_left ..)⟩,
      Finset.mem_sdiff.mpr ⟨hy, havoid y (Sym2.mem_mk_right ..)⟩, hne⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun e hi hj =>
      hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

end EG.Arms
