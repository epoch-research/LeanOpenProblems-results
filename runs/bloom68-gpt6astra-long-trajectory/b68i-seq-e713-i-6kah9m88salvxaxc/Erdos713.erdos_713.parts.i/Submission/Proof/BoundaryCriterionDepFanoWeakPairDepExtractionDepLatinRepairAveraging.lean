import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCompletion
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairAlgebra

/-!
# Selection of a base row and an original base column

Both choices use finite, non-strict averaging. The denominator in the column
choice is positive under `delta + 5 eps < 1`, including zero defect.
-/
noncomputable section
namespace LatinRepair
open LatinRepairCore
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {X : Type*} [Fintype X] [Nonempty X]
namespace PartialLatin.RowCompletion
variable {L : PartialLatin X} (C : L.RowCompletion)

def baseError (s : X) : ℝ :=
  avg (fun r => ham (C.relative s r * C.relative s r) 1) + L.rowHole s

lemma exists_baseRow {eps delta : ℝ}
    (hH : (L.H : ℝ) ≤ eps * (Fintype.card X : ℝ) ^ 2)
    (hB : (L.B : ℝ) ≤ delta * (Fintype.card X : ℝ) ^ 3) :
    ∃ r₀, C.baseError r₀ ≤ delta + 5 * eps := by
  apply exists_le_of_avg_le
  · intro s
    exact add_nonneg (avg_nonneg fun _ => ham_nonneg _ _) (L.rowHole_nonneg s)
  · unfold baseError
    rw [avg_add, L.mean_rowHole]
    have h₁ := C.relativeMean_le hH hB
    have h₂ := L.holeMass_le hH
    change avg (fun s => avg (fun r => ham (C.relative s r * C.relative s r) 1)) ≤ _ at h₁
    linarith

lemma base_square_le {r₀ : X} {t : ℝ} (h : C.baseError r₀ ≤ t) :
    avg (fun r => ham (C.relative r₀ r * C.relative r₀ r) 1) ≤ t := by
  have hw := L.rowHole_nonneg r₀
  unfold baseError at h
  linarith

lemma base_weight_le {r₀ : X} {t : ℝ} (h : C.baseError r₀ ≤ t) :
    L.rowHole r₀ ≤ t := by
  have hs := avg_nonneg (fun r => ham_nonneg (C.relative r₀ r * C.relative r₀ r) 1)
  unfold baseError at h
  linarith

@[simp] lemma relative_self (r : X) : C.relative r r = 1 := by simp [relative]

lemma relative_relative (r₀ s r : X) :
    (C.relative r₀ s)⁻¹ * C.relative r₀ r = C.relative s r := by
  simp [relative, mul_assoc]

/-- The normalized row permutations have commutator mean at most `3δ+14ε`. -/
lemma commMean_relative_le {eps delta : ℝ} {r₀ : X}
    (hH : (L.H : ℝ) ≤ eps * (Fintype.card X : ℝ) ^ 2)
    (hB : (L.B : ℝ) ≤ delta * (Fintype.card X : ℝ) ^ 3)
    (hbase : C.baseError r₀ ≤ delta + 5 * eps) :
    commMean (C.relative r₀) ≤ 3 * delta + 14 * eps := by
  have hb := C.relativeMean_le hH hB
  have hs := C.base_square_le hbase
  calc
    commMean (C.relative r₀) ≤ avg (fun s => avg (fun r =>
        ham (C.relative r₀ s * C.relative r₀ s) 1 +
        ham (C.relative s r * C.relative s r) 1 +
        ham (C.relative r₀ r * C.relative r₀ r) 1)) := by
      apply avg_mono
      intro s
      apply avg_mono
      intro r
      rw [ham_comm (C.relative r₀ s * C.relative r₀ r)]
      simpa only [C.relative_relative] using ham_commutator_le (C.relative r₀ r) (C.relative r₀ s)
    _ = 2 * avg (fun r => ham (C.relative r₀ r * C.relative r₀ r) 1) + C.relativeMean := by
      simp only [avg_add, avg_const, relativeMean]
      ring
    _ ≤ _ := by linarith

/-- A good original base column exists; no column of the filled table is
assumed to be a permutation. -/
lemma exists_baseColumn (r₀ : X) {eps kappa t : ℝ}
    (heps : 0 ≤ eps) (hkappa : 0 ≤ kappa) (ht : t < 1)
    (hholes : L.holeMass ≤ eps) (hweight : L.rowHole r₀ ≤ t)
    (hcomm : commMean (C.relative r₀) ≤ kappa) :
    ∃ z, L.dom r₀ z ∧
      mass (fun p : X × X => C.relative r₀ p.1 (C.relative r₀ p.2 z) ≠
        C.relative r₀ p.2 (C.relative r₀ p.1 z)) + 2 * L.colHole z ≤
          (kappa + 2 * eps) / (1 - t) := by
  let f : X → ℝ := fun z =>
    mass (fun p : X × X => C.relative r₀ p.1 (C.relative r₀ p.2 z) ≠
      C.relative r₀ p.2 (C.relative r₀ p.1 z)) + 2 * L.colHole z
  have hf : ∀ z, 0 ≤ f z := fun z => add_nonneg (mass_nonneg _)
    (mul_nonneg (by norm_num) (L.colHole_nonneg z))
  have hm : avg f ≤ kappa + 2 * eps := by
    dsimp [f]
    rw [avg_add, avg_mul, ← commMean_eq_columnMean, L.mean_colHole]
    linarith
  have hP : 1 - t ≤ mass (L.dom r₀) := by
    have hh : L.rowHole r₀ = 1 - mass (L.dom r₀) := mass_compl (L.dom r₀)
    rw [hh] at hweight
    linarith
  have hd : 0 < 1 - t := by linarith
  have hg : 0 ≤ (kappa + 2 * eps) / (1 - t) := by positivity
  apply exists_le_on hf (lt_of_lt_of_le hd hP)
  calc
    avg f ≤ kappa + 2 * eps := hm
    _ = ((kappa + 2 * eps) / (1 - t)) * (1 - t) := (div_mul_cancel₀ _ hd.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hP hg

/-- The original base-column assignment is a partial injection and therefore
extends to a row-label permutation. -/
lemma exists_rowLabel (r₀ z : X) :
    ∃ α : Equiv.Perm X, ∀ r, L.dom r z → α r = C.relative r₀ r z := by
  apply exists_perm_extension (fun r => L.dom r z) (fun r => C.relative r₀ r z)
  intro r s hr hs h
  apply L.col_injective r s z hr hs
  have hh := congrArg (C.π r₀) h
  simpa [relative, Equiv.Perm.mul_apply, C.agrees r z hr, C.agrees s z hs] using hh

end PartialLatin.RowCompletion
end LatinRepair
