import Submission.E101.Process.WireStrip
import Submission.E101.Process.EncodeWitness

/-! # Identification with the finite distinct-name budget

A finite set of first representatives is its own negative-bit witness.
Conversely, canonicalization is injective on a witness, even when the first
flags are far outside its window. The strict intercept inequality is
preserved exactly by `same_data` in this direction.
-/

namespace E101.Process
open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section

/-- Extended number of used names with `|off| < M`. In particular `M` is
not rounded and endpoints are excluded, just as in `FinsetWitness`. -/
def stripCount (x : Code) (M : ℝ) : ℝ≥0∞ := wireStrip x {r | |r| < M} fun _ ↦ 1

@[fun_prop] theorem measurable_stripCount (M : ℝ) : Measurable (fun x ↦ stripCount x M) :=
  measurable_wireStrip measurable_id (measurableSet_lt measurable_id.abs measurable_const) fun _ ↦ measurable_const

theorem stripCount_eq_tsum (x : Code) (M : ℝ) :
    stripCount x M = ∑' i : Flag, if isRep x i ∧ |x.off i| < M then 1 else 0 := by
  rw [stripCount, wireStrip, wireSum_eq_tsum]; apply tsum_congr; intro i
  by_cases hi : isRep x i <;> simp [hi]

theorem stripCount_eq_count (x : Code) (M : ℝ) :
    stripCount x M = Measure.count {i : Flag | isRep x i ∧ |x.off i| < M} := by
  rw [stripCount_eq_tsum, Measure.count, Measure.sum_apply _ (Set.to_countable _).measurableSet]
  apply tsum_congr; intro i; rw [Measure.dirac_apply, Set.indicator_apply]; rfl

theorem stripCount_lt_top_iff (x : Code) (M : ℝ) :
    stripCount x M < ∞ ↔ {i : Flag | isRep x i ∧ |x.off i| < M}.Finite := by
  rw [stripCount_eq_count, Measure.count_apply_lt_top]

private theorem stripCount_eq_iSup_card (x : Code) (M : ℝ) : stripCount x M =
    ⨆ F : Finset Flag, ((F.filter (fun i ↦ isRep x i ∧ |x.off i| < M)).card : ℝ≥0∞) := by
  simp only [stripCount_eq_tsum, ENNReal.tsum_eq_iSup_sum, Finset.sum_boole]

/-- There is no assumption of metric separation (or of positive gap). -/
theorem stripCount_le_iSup_distinct {x : Code} (h : NameLaw x) (M : ℝ) :
    stripCount x M ≤ ⨆ F : Finset Flag, (distinct x M F : ℝ≥0∞) := by
  rw [stripCount_eq_iSup_card]; apply iSup_mono; intro F
  apply Nat.cast_le.mpr; apply (le_distinct_iff ..).mpr
  refine ⟨_, filter_subset .., ⟨?_, ?_⟩, le_rfl⟩
  · intro i hi; obtain ⟨_, hr, lt⟩ := mem_filter.mp hi; exact ⟨hr.1, lt⟩
  · intro i hi j hj ne; exact Bool.eq_false_iff.mpr fun e ↦ ne <|
      h.eq_of_isRep_same (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1 e

theorem FinsetWitness.injOn_repOf {x : Code} {M : ℝ} {A : Finset Flag}
    (w : FinsetWitness x M A) (h : NameLaw x) : Set.InjOn (repOf x) (A : Set Flag) := by
  intro i hi j hj e; by_contra ne
  exact Bool.eq_false_iff.mp (w.2 hi hj ne) ((h.same_iff_repOf_eq (w.1 i hi).1 (w.1 j hj).1).mpr e)

theorem distinct_le_stripCount {x : Code} (h : NameLaw x) (M : ℝ) (F : Finset Flag) :
    (distinct x M F : ℝ≥0∞) ≤ stripCount x M := by
  obtain ⟨A, _, w, le⟩ := (le_distinct_iff x M F _).mp le_rfl
  let R := A.image (repOf x)
  have allR (j) (hj : j ∈ R) : isRep x j ∧ |x.off j| < M := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨live, inside⟩ := w.1 i hi
    exact ⟨h.isRep_repOf live, (h.same_data (h.same_repOf live)).2.2.2 ▸ inside⟩
  rw [stripCount_eq_iSup_card]
  refine le_trans ?_ (le_iSup _ R)
  rw [filter_eq_self.mpr allR, show R.card = A.card from card_image_of_injOn (w.injOn_repOf h)]
  exact Nat.cast_le.mpr le

/-- Exact on the entire name-law locus, including infinitely many strip names. -/
theorem stripCount_eq_iSup_distinct {x : Code} (h : NameLaw x) (M : ℝ) :
    stripCount x M = ⨆ F : Finset Flag, (distinct x M F : ℝ≥0∞) :=
  le_antisymm (stripCount_le_iSup_distinct h M) (iSup_le (distinct_le_stripCount h M))

theorem stripCount_mono (x : Code) {M N : ℝ} (h : M ≤ N) : stripCount x M ≤ stripCount x N := by
  unfold stripCount wireStrip; apply wireSum_mono; intro i
  by_cases hi : |x.off i| < M
  · simp only [Set.mem_ofPred_eq, if_pos hi, if_pos (hi.trans_le h), le_rfl]
  · simp [hi]

/-- A sampler need only bound its marks on the representatives that survive
its own strip test. A missing representative outside that strip costs nothing. -/
theorem wireStrip_le_mul_stripCount {x : Code} {s : Set ℝ} {M : ℝ} {C : ℝ≥0∞} {w : Flag → ℝ≥0∞}
    (hs : s ⊆ {r | |r| < M}) (hw : ∀ i : Rep x, x.off i ∈ s → w i ≤ C) :
    wireStrip x s w ≤ C * stripCount x M := by
  unfold stripCount wireStrip; rw [← wireSum_const_mul]; apply wireSum_mono; intro i
  by_cases hi : x.off i ∈ s
  · simp only [if_pos hi, if_pos (hs hi), mul_one]; exact hw i hi
  · simp [hi]

end
end E101.Process
