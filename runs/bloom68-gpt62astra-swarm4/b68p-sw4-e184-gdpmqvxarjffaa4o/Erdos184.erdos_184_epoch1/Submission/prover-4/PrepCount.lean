import Submission.PrepDefs
import Submission.CoreCut
import Submission.CoreSeed

/-! # Counting the boundary and restricting the core -/

namespace EG184.Prep

variable {V : Type*}

/-- Inclusion of the ordered pairs counted by two cuts, allowing different graphs. -/
private theorem cross_le_of_edges {F G : SimpleGraph V} {S T S' T' : Finset V}
    (h : ∀ {u x : V}, u ∈ S → x ∈ T → F.Adj u x → u ∈ S' ∧ x ∈ T' ∧ G.Adj u x) :
    cross F S T ≤ cross G S' T' := by
  classical
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpST, ha⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu, hx⟩ := Finset.mem_product.mp hpST
  obtain ⟨hu', hx', ha'⟩ := h hu hx ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu', hx'⟩, ha'⟩

variable [Fintype V] [DecidableEq V]

/-- Orient the boundary edges toward `C`. Their outer ends avoid `H`. -/
theorem frontier_of_le (G : SimpleGraph V) (C H : Finset V) (F : SimpleGraph V)
    (hf : F ≤ boundaryGraph G C H) : cross F C Cᶜ ≤ cross G (Cᶜ \ H) C := by
  rw [cross_comm F C Cᶜ]
  apply cross_le_of_edges
  intro u x hu hx ha
  have hb := hf ha
  have hu' : u ∈ Cᶜ \ H := (hb.2.resolve_right (fun hr => Finset.mem_compl.mp hu hr.2)).1
  exact ⟨hu', hx, hb.1.1⟩

/-- Each overloaded row pays for one copy of the size of the core. -/
theorem over_count (F : SimpleGraph V) (C : Finset V) (t : ℕ) :
    (overloaded F C t).card * C.card ≤ t^20 * cross F C Cᶜ := by
  classical
  let O := overloaded F C t
  have hO : O ⊆ C := Finset.filter_subset _ _
  calc
    _ = ∑ _ ∈ O, C.card := by simp [O]
    _ ≤ ∑ x ∈ O, t^20 * (Cᶜ.filter (F.Adj x)).card :=
      Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2.le
    _ = t^20 * cross F O Cᶜ := by rw [cross_eq_sum, Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (cross_mono F hO (by rfl))

/-- Count only the surviving adjacencies, not all potential outer vertices. -/
theorem surviving_cross (G P : SimpleGraph V) (C H K : Finset V) (hK : K ⊆ C)
    (h : ∀ {u x : V}, u ∉ K → x ∈ K → P.Adj u x → u ∉ C ∧ u ∉ H ∧ G.Adj u x) :
    cross P Kᶜ K ≤ cross G (Cᶜ \ H) C := by
  apply cross_le_of_edges
  intro u x hu hx ha
  obtain ⟨huC, huH, ha'⟩ := h (Finset.mem_compl.mp hu) hx ha
  exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr huC, huH⟩, hK hx, ha'⟩

/-- Restrict a cut-dense core to `K`, paying only for the vertices of `C \ K`. -/
theorem restricted_density {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C K : Finset V} {t : ℕ}
    (hc : CutDense (G.induce (C : Set V)) t) (hK : K ⊆ C)
    (hsmall : 4*t*(C \ K).card ≤ C.card) : CutDense (G.induce (K : Set V)) (2*t) := by
  classical
  let i : (K : Set V) ↪ (C : Set V) := ⟨Set.inclusion hK, Set.inclusion_injective _⟩
  let U := Finset.univ.map i
  have hsize : 4 * t * (0 + Uᶜ.card) ≤ Fintype.card (C : Set V) := by
    simpa only [U, zero_add, Finset.card_compl, Finset.card_map, Finset.card_univ,
      Finset.coe_sort_coe, Fintype.card_coe, Finset.card_sdiff_of_subset hK] using hsmall
  apply cutDense_of_small_cuts
  intro S hS
  -- View the two shores of this cut as subsets of the original core.
  let A := S.map i
  let B := Sᶜ.map i
  have hAB : A ∪ B = U := by simp only [A, B, U, ← Finset.map_union, Finset.union_compl]
  have hB : B ⊆ Aᶜ := Finset.subset_compl_iff_disjoint_left.mpr <|
    (Finset.disjoint_map i).mpr disjoint_compl_right
  have hA : A.card ≤ Aᶜ.card :=
    (show A.card ≤ B.card by simpa only [A, B, Finset.card_map] using hS).trans
      (Finset.card_le_card hB)
  have hcover : Aᶜ ⊆ B ∪ Uᶜ := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Finset.mem_union_left _ <|
        (Finset.mem_union.mp (hAB.symm ▸ hxU)).resolve_left (Finset.mem_compl.mp hx)
    · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hxU)
  -- The only loss is from the deleted columns `Uᶜ`; no edges change between `A` and `B`.
  have kept := hc.cut_le_twice_of_loss (H := G.induce (C : Set V)) (d := 0)
    A B Uᶜ hA hB hcover (fun _ _ => by simp) hsize
  have hi : i.trans (Function.Embedding.subtype (· ∈ (C : Set V))) =
      Function.Embedding.subtype (· ∈ (K : Set V)) := rfl
  simpa only [A, B, Finset.card_map, cross_induce, Finset.map_map, hi] using kept

end EG184.Prep
