import Submission.StreamEdges

/-! # Locating all key loops in the row of the midpoint

A loop has both summands in the same physical cell: their keys have the same
`stage` field. The cells are intervals, so this cell contains the *integer*
midpoint, even for odd targets. We do not require the midpoint to be accepted.
-/

namespace Erdos66.Stream.Configuration

open Finset ProductBernoulli

variable (C : Configuration)

/-- Correct stage on every occupied cell, not just on accepted integers. -/
def ValidCellIndex (j : ℕ → ℕ) : Prop := ∀ i x, x ∈ C.cell i → j x = i

lemma ValidCellIndex.validIndex {C : Configuration} {j : ℕ → ℕ} (hj : C.ValidCellIndex j) :
    C.ValidIndex j := fun i x hx ↦ hj i x hx.1

lemma idx_validCellIndex (hp : Monotone (place C.B)) : C.ValidCellIndex C.idx := by
  intro i x hx
  have h : ∃ k, x ∈ C.cell k := ⟨i, hx⟩
  simp only [idx, dif_pos h]
  exact C.cell_unique hp h.choose_spec hx

/-- The diagonal physical loop row, definitionally `Erdos66.Stream.loopPairs C i i n`
when `Submission.StreamLoop` is imported. This is an ordered family of integer pairs. -/
noncomputable def physicalLoopRow (i n : ℕ) : Finset (ℕ × ℕ) :=
  (C.rawPairs i i n).filter fun z => C.key i z.1 = C.key i z.2

lemma midpoint_mem_cell_of_raw_diag {i n : ℕ} {z : ℕ × ℕ} (hz : z ∈ C.rawPairs i i n) :
    n / 2 ∈ C.cell i := by
  obtain ⟨hs, ha, hb⟩ := mem_rawPairs.mp hz
  obtain ⟨hal, hau⟩ := mem_Ico.mp ha.1
  obtain ⟨hbl, hbu⟩ := mem_Ico.mp hb.1
  apply mem_Ico.mpr
  omega

/-- Any nonempty physical loop row for `n` must have this one stage. -/
lemma physicalLoopRow_stage {j : ℕ → ℕ} (hj : C.ValidCellIndex j) {i n : ℕ}
    (h : (C.physicalLoopRow i n).Nonempty) : i = j (n / 2) := by
  obtain ⟨z, hz⟩ := h
  exact (hj i _ (C.midpoint_mem_cell_of_raw_diag (mem_filter.mp hz).1)).symm

variable (j : ℕ → ℕ) (R : ℕ × ℕ → Prop) (n : ℕ)

/-- Exact description for an arbitrary retained-row predicate, not necessarily symmetric. -/
theorem mem_loopPairs_at_mid_iff (hj : C.ValidCellIndex j) {z : ℕ × ℕ} :
    z ∈ C.loopPairs j R n ↔ z ∈ C.physicalLoopRow (j (n / 2)) n ∧ R (j (n / 2), j (n / 2)) := by
  have hmem : z ∈ C.loopPairs j R n ↔
      z ∈ C.rows j n R ∧ C.key (j z.1) z.1 = C.key (j z.2) z.2 := mem_filter
  rw [hmem, C.mem_rows]
  constructor
  · rintro ⟨⟨hs, ha, hb, hr⟩, he⟩
    have hstage : j z.1 = j z.2 := congrArg Key.stage he
    have hraw : z ∈ C.rawPairs (j z.1) (j z.1) n :=
      mem_rawPairs.mpr ⟨hs, ha, by simpa only [← hstage] using hb⟩
    rw [hj _ _ (C.midpoint_mem_cell_of_raw_diag hraw)]
    exact ⟨mem_filter.mpr ⟨hraw, by simpa only [← hstage] using he⟩,
      by simpa only [rowIndex, ← hstage] using hr⟩
  · rintro ⟨hz, hr⟩
    obtain ⟨hraw, he⟩ := mem_filter.mp hz
    obtain ⟨hs, ha, hb⟩ := mem_rawPairs.mp hraw
    simp only [rowIndex, hj _ _ ha.1, hj _ _ hb.1]
    exact ⟨⟨hs, ha, hb, hr⟩, he⟩

theorem loopPairs_subset_at_mid (hj : C.ValidCellIndex j) :
    C.loopPairs j R n ⊆ C.physicalLoopRow (j (n / 2)) n :=
  fun _ hz ↦ ((C.mem_loopPairs_at_mid_iff j R n hj).mp hz).1

open scoped Classical in
theorem loopPairs_eq_at_mid (hj : C.ValidCellIndex j) :
    C.loopPairs j R n = if R (j (n / 2), j (n / 2)) then C.physicalLoopRow (j (n / 2)) n else ∅ := by
  ext z
  by_cases hr : R (j (n / 2), j (n / 2)) <;> simp [C.mem_loopPairs_at_mid_iff j R n hj, hr]

theorem loopPairs_eq_empty_of_mid_notMem (hj : C.ValidCellIndex j)
    (hm : n / 2 ∉ C.cell (j (n / 2))) : C.loopPairs j R n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact hm (C.midpoint_mem_cell_of_raw_diag (mem_filter.mp (C.loopPairs_subset_at_mid j R n hj hz)).1)

/-- Apply any physical row bound at the single relevant stage. No row estimate is
needed when the midpoint belongs to no cell. -/
theorem loopCount_le_at_mid (hj : C.ValidCellIndex j) {b : ℕ}
    (hrow : n / 2 ∈ C.cell (j (n / 2)) → (C.physicalLoopRow (j (n / 2)) n).card ≤ b) :
    (C.loopPairs j R n).card ≤ b := by
  by_cases hm : n / 2 ∈ C.cell (j (n / 2))
  · exact (card_le_card (C.loopPairs_subset_at_mid j R n hj)).trans (hrow hm)
  · simp [C.loopPairs_eq_empty_of_mid_notMem j R n hj hm]

lemma loopHits_le_card (A : Finset Key) : C.loopHits j R n A ≤ ((C.loopPairs j R n).card : ℝ) := by
  calc
    _ ≤ ∑ _z ∈ C.loopPairs j R n, (1 : ℝ) := sum_le_sum fun z _ ↦ hit_le_one ..
    _ = _ := by simp

/-- Untrimmed residual inequality for any symmetric row selection. The budgets can
come from `loopCount_le_at_mid` and `farHits_le_two_sum_activeRawRow`, respectively. -/
theorem sumRep_le_weighted_hits (hj : C.ValidIndex j) (hR : ∀ i l, R (i,l) → R (l,i))
    (A : Finset Key) {L F : ℝ} (hL : ((C.loopPairs j R n).card : ℝ) ≤ L)
    (hF : C.farHits j R n A ≤ F) :
    (AdditiveCombinatorics.sumRep (C.toSet A) n : ℝ) ≤
      2 * (∑ e ∈ C.graphKeys j R n, (1 + C.extra j R n e) * hit e A) + L + F := by
  rw [C.sumRep_active j R n hj hR A]
  have hw : (∑ e ∈ C.activeKeys j R n A, (C.keyMult j R n e : ℝ)) =
      ∑ e ∈ C.graphKeys j R n, (1 + C.extra j R n e) * hit e A := by
    rw [activeKeys, sum_filter]
    apply sum_congr rfl
    intro e he
    rw [C.one_add_extra j R n he]
    by_cases h : e ⊆ A <;> simp [hit, h]
  rw [hw]
  exact add_le_add (add_le_add le_rfl ((C.loopHits_le_card j R n A).trans hL)) hF

end Erdos66.Stream.Configuration
