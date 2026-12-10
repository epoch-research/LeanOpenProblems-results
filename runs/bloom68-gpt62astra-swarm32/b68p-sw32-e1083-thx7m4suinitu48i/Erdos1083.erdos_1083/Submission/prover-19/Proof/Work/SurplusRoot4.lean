import Submission.Proof.SurplusInput18
import Submission.Proof.Work.WittPacking5

/-! # Ordinary matrix cover on every nonsingular compressed bare Witt parent -/
noncomputable section
namespace Erdos1083.SurplusRoot4
open SurplusInput WittFrame5

/-- The 32 charts cover the true flags on the original two populations, using the
same endpoint names across all charts and the same witness on both shores. -/
theorem nonsingular_covered {a b : ℕ} (ha : 2 ≤ a) (i : Input a b)
    (hr : i.A.Q.radical = ⊥) : Covered (F := Fam a b) i (SurplusColumns.degreeBudget a b) 32 := by
  classical
  let r := root ha i hr
  let C (k : Fin 32) : Frame (Fam a b) i (SurplusColumns.degreeBudget a b) := {
    x := r.x, y := r.y, x_inj := r.x_inj, y_inj := r.y_inj,
    x_norm := r.x_norm, y_norm := r.y_norm, Q := r.nativeQ,
    Q_ne := r.nativeQ_ne hr, y_null := r.y_null, exact_iff := r.exact_iff,
    M := r.M (axisIndex.symm k), degree := r.degree (axisIndex.symm k),
    independent := r.independent (axisIndex.symm k) }
  refine ⟨r.mask (eligible i), fun k ↦ ⟨r.mask_sub .., C k, fun z ↦ (r.pick z).2,
    fun _ hz ↦ r.mask_spec (Finset.Subset.refl _) hz⟩, ?_⟩
  intro z hz
  exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩

/-- Uniform order: the degree and number of charts are chosen before the parent. -/
theorem nonsingular_uniform {a b : ℕ} (ha : 2 ≤ a) : ∃ D T : ℕ,
    ∀ i : Input a b, i.A.Q.radical = ⊥ → Covered (F := Fam a b) i D T :=
  ⟨SurplusColumns.degreeBudget a b, 32, nonsingular_covered ha⟩

end Erdos1083.SurplusRoot4
