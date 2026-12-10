import Submission.RtState
import Submission.RtSearch
import Submission.RtBudget

/-! Pay for the bans and find the next join. No ordering assumption on the batches is needed. -/
namespace EG.Rt
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [Fintype I] {G U : SimpleGraph V} {s M L : ℝ} {P : Finset V}
    {batch : I → ℕ} {x y : I → V} {S : Finset I} {p : ∀ i, G.Walk (x i) (y i)}

theorem next_join (H : Hyp G s M L P batch x y) (g : Good s L P batch S U p) {i : I}
    (hi : i ∉ S) : ∃ q, JoinOK s L P batch S U p i q := by
  classical
  let T := (univ.filter (fun j => batch j = batch i)).erase i
  let R := T.biUnion (region S p)
  let tip : Finset V := {x i, y i}
  let B := sat U s \ tip
  let Z := P ∪ B ∪ R
  have memT (j : I) : j ∈ T ↔ j ≠ i ∧ batch j = batch i := by simp [T]
  have region_le (j : I) : ((region S p j).card : ℝ) ≤ L + 1 := by
    by_cases hj : j ∈ S
    · simp only [region, if_pos hj]
      have hc : ((p j).support.toFinset.card : ℝ) ≤ (p j).length + 1 := by
        exact_mod_cast (p j).support.toFinset_card_le.trans_eq (p j).length_support
      linarith only [hc, g.short j hj]
    · simp only [region, if_neg hj]
      have hc := card_insert_le (x j) ({y j} : Finset V)
      rw [card_singleton] at hc
      have hc' : (({x j, y j} : Finset V).card : ℝ) ≤ 2 := by exact_mod_cast hc
      linarith only [hc', H.long]
  have hT : (T.card : ℝ) ≤ 2 + M/Fintype.card V :=
    (show (T.card : ℝ) ≤ _ by exact_mod_cast card_le_card (erase_subset i
      (univ.filter (fun j => batch j = batch i)))).trans (H.batchSize _)
  have hr : (R.card : ℝ) ≤ (2 + M/Fintype.card V)*(L+1) := calc
    _ ≤ ∑ j ∈ T, ((region S p j).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ ∈ T, (L+1) := sum_le_sum fun j _ => region_le j
    _ = T.card * (L+1) := by simp [mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right hT (by linarith only [H.long])
  have hS : (S.card : ℝ) ≤ M := (by exact_mod_cast card_le_univ S : (S.card : ℝ) ≤ Fintype.card I) |>.trans H.requests
  have hsat : ((sat U s).card : ℝ) * (s/16) ≤ 2*M*L := by
    linarith only [sat_budget U s, g.edgeBound, mul_le_mul_of_nonneg_right hS (by linarith only [H.long] : 0 ≤ L)]
  have hz : (Z.card : ℝ) ≤ P.card + (sat U s).card + R.card := by
    have hb : B.card ≤ (sat U s).card := card_le_card sdiff_subset
    have hu := card_union_le P B
    have hu' := card_union_le (P ∪ B) R
    exact_mod_cast (by dsimp [Z]; omega : Z.card ≤ P.card + (sat U s).card + R.card)
  have hZ := ban_budget H.spos H.sb H.nonnegM H.long H.budget H.protect hr hsat hz
  have dis : Disjoint tip R := by
    apply Finset.disjoint_left.mpr
    intro v hv hvr
    obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hvr
    obtain ⟨hji, hb⟩ := (memT j).mp hj
    exact Finset.disjoint_left.mp (g.regions i j hji.symm hb.symm) (by simpa [region,hi,tip] using hv) hvj
  have allowed (v : V) (hv : v ∈ tip) (hvP : v ∉ P) : v ∉ Z := by
    intro h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact hvP h
      · exact (mem_sdiff.mp h).2 hv
    · exact (Finset.disjoint_left.mp dis hv) h
  obtain ⟨q,hq,hlen,hsupp,hedge⟩ := find_path H.exp H.spos (d := s/4)
    (fun v => by rw [← deg_eq]; exact g.degree_cap H v) Z (by linarith only [hZ])
    (H.ends i).1 (allowed _ (by simp [tip]) (H.ends i).2.1)
    (allowed _ (by simp [tip]) (H.ends i).2.2)
  refine ⟨q, hq, hlen.trans H.enough, hsupp.mono_right ((subset_union_left).trans subset_union_left), hedge, ?_, ?_⟩
  · intro j hne hb
    apply hsupp.mono_right
    exact (subset_biUnion_of_mem (region S p) ((memT j).mpr ⟨hne.symm, hb.symm⟩)).trans subset_union_right
  · intro v hv he
    by_contra! hge
    have ht : v ∉ tip := by simpa [tip, eq_comm] using he
    have hB : v ∈ B := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hge⟩, ht⟩
    exact Finset.disjoint_left.mp hsupp (List.mem_toFinset.mpr hv)
      (mem_union_left _ (mem_union_right _ hB))

end
end EG.Rt
