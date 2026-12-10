import Submission.E101.Process.CoreRetention
import Submission.E101.Process.CoreRank

/-! # Positive-density finite spatial sources for full-parent rank tests

`exists_source` takes just an active drawing with positive gap. `Q.cells n z`
is the actual finite peeled selection in the original sample, `Q.keep` its
bits. It is chosen *once* before rerooting. `Q.translated` works for all
integer origins, including those outside the crop, and all finite lists in
a single conull event. This file has no dependency on a thinning or limit
theorem; `CoreLimit` is the optional client of `Stationary.Keep`.

With `Record`, `MotionCore` and `Keep` built, from `kernel/`:
```
./build.sh E101/Process/Core{Window,Moment,Slab,Peel,Retention,Flags,Rank} E101/Process/Core{,Limit,Audit}
```
-/
namespace E101.Process.Core
open MeasureTheory Filter
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}

/-- The data to be chosen are just two constants. All the selections, bits
and the common rank ceiling are fixed functions of them and the parent. -/
structure Source (D : IsDrawing μ gap X) where
  B : ℝ
  θ : ℝ
  B_pos : 0 < B
  θ_pos : 0 < θ
  gap_pos : 0 < gap
  expected : ∀ᶠ n : ℕ in atTop, (2*(∫ z, liveAtZero (X z) ∂μ)) * (n : ℝ)^2 ≤
    ∫ z, ((crop gap B θ n (X z)).card : ℝ) ∂μ

/-- No standard Borel hypothesis on the base is needed for the finite source. -/
theorem exists_source [IsProbabilityMeasure μ] [MeasurableConstVAdd Cell Ω] (D : IsDrawing μ gap X)
    (hg : 0 < gap) : Nonempty (Source D) := by
  obtain ⟨B,hB,θ,hθ,hd⟩ := exists_dense_crops D
  exact ⟨⟨B,θ,hB,hθ,hg,hd⟩⟩

namespace Source
variable {D : IsDrawing μ gap X} (Q : Source D)

abbrev cells (n : ℕ) (z : Ω) := crop gap Q.B Q.θ n (X z)
def keep (n : ℕ) (z : Ω) (p : Cell) : Bool := decide (p ∈ Q.cells n z)
abbrev rank := rankBound gap Q.B Q.θ

@[simp] theorem keep_iff {n : ℕ} {z : Ω} {p : Cell} : Q.keep n z p = true ↔ p ∈ Q.cells n z := by simp [keep]

theorem measurable_cells (n : ℕ) : Measurable (Q.cells n) := (measurable_crop ..).comp D.measurable

theorem measurable_keep (n : ℕ) : Measurable (Q.keep n) := by
  apply measurable_pi_lambda; intro p
  exact Measurable.ite ((measurableSet_mem_finset p).preimage (Q.measurable_cells n)) measurable_const measurable_const

theorem sub_liveRows (n : ℕ) (z : Ω) : Q.cells n z ⊆ liveRows n (X z) := crop_sub Q.θ_pos.le ..

theorem located {n : ℕ} {z : Ω} {p : Cell} (h : Q.keep n z p = true) :
    p ∈ square n ∧ (X z).live p = true := mem_liveRows.mp (Q.sub_liveRows n z (Q.keep_iff.mp h))

theorem empty_of_fail {n : ℕ} {z : Ω} (h : ¬ Pass gap Q.B Q.θ n (X z)) : Q.cells n z = ∅ := crop_of_fail h

theorem pass_of_nonempty {n : ℕ} {z : Ω} (h : (Q.cells n z).Nonempty) : Pass gap Q.B Q.θ n (X z) :=
  Classical.byContradiction fun hf => h.ne_empty (Q.empty_of_fail hf)

/-- On a passing crop the *entire* parent-square line count fits the budget,
not merely the number of columns left after peeling. -/
theorem empty_of_oversize {n : ℕ} {z : Ω} (h : ENNReal.ofReal (Q.B*n) < crossingCount n (X z)) :
    Q.cells n z = ∅ := Q.empty_of_fail fun hp => h.not_ge hp.crossing_le

theorem trace_of_pass {n : ℕ} {z : Ω} (h : Pass gap Q.B Q.θ n (X z)) :
    Peels (table n (X z)) (Q.θ*n) (liveRows n (X z)) (Q.cells n z) := by
  rw [cells,crop,if_pos h]; exact peel_trace ..

theorem width (n : ℕ) (z : Ω) : ((names (table n (X z)) (Q.cells n z)).card : ℝ) ≤ Q.B*n :=
  crop_name_bound Q.B_pos.le Q.θ_pos.le ..

theorem degree (n : ℕ) (z : Ω) (i : Flag) (hi : i ∈ names (table n (X z)) (Q.cells n z)) :
    Q.θ*n ≤ ((hits (table n (X z)) (Q.cells n z) i).card : ℝ) := crop_rich Q.θ_pos.le n (X z) i hi

/-- Positive density after normalizing by the (slightly padded) generic
uniform rooting window. Support of the chosen bits is inside this window. -/
theorem root_density : ∀ᶠ n : ℕ in atTop, (2*(∫ z, liveAtZero (X z) ∂μ))/49 ≤
    (∫ z, ((Q.cells n z).card : ℝ) ∂μ) / (rootWindow n).card := by
  filter_upwards [Q.expected,eventually_ge_atTop 1] with n hn h₁
  have hW : 0 < ((rootWindow n).card : ℝ) := by exact_mod_cast (rootWindow_nonempty n).card_pos
  have hb : ((rootWindow n).card : ℝ) ≤ 49*(n : ℝ)^2 := by exact_mod_cast (rootWindow_card_bounds h₁).2
  apply (le_div_iff₀ hW).mpr
  calc _ ≤ ((2*(∫ z, liveAtZero (X z) ∂μ))/49) * (49*(n : ℝ)^2) :=
             mul_le_mul_of_nonneg_left hb (div_nonneg (mul_nonneg (by norm_num) D.active.le) (by norm_num))
       _ = (2*(∫ z, liveAtZero (X z) ∂μ)) * (n : ℝ)^2 := by ring
       _ ≤ _ := hn

/-- Simultaneous base predicates on the translated *original full parent*.
`q` ranges over every length, choice of sites, roles and components. -/
theorem translated : ∀ᵐ z ∂μ, ∀ (n : ℕ) (g : Cell) (q : Test),
    (∀ p ∈ testCells q, Q.keep n z (g+p) = true) → g +ᵥ z ∈ Good X Q.rank q := by
  filter_upwards [ae_translated_rank D Q.gap_pos Q.B_pos Q.θ_pos] with z hz n g q h
  exact hz n g q fun p hp => Q.keep_iff.mp (h p hp)

/-- `List` spelling of the translated rank rule, without a coding convention
for ordering the cells, names or components of the test. -/
theorem translated_list : ∀ᵐ z ∂μ, ∀ (n : ℕ) (g : Cell) (l : List Motion.FlagSlot),
    (∀ a ∈ l, Q.keep n z (g+a.1.1) = true) →
    Motion.restrictionRank (Motion.flagRows (X (g +ᵥ z))) l.get ≤ Q.rank := by
  filter_upwards [Q.translated] with z hz n g l hl
  apply hz n g ⟨l.length,l.get⟩
  apply (List.forall_mem_ofFn_iff (f := fun i => (l.get i).1.1) (P := fun p => Q.keep n z (g+p) = true)).mpr
  exact fun i => hl _ (l.get_mem i)

end Source
end
end E101.Process.Core
