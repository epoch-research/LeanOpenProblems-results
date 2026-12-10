import Submission.WRootTables

/-! # Certified zero in the radius-10⁻¹³ box

The integer linear forms in the certificate encode columns of the scaled
Jacobian. Multiplying a preconditioner row against a column therefore takes
only two or four integer products, even though the preconditioner is dense.
Here we transfer the checked integer inequalities back to `QuadCert.RowOK`.
-/

namespace E97Cert
namespace RootCert

open QuadCert

private def P : Mat 56 ℚ := fun i k => (invRow i k : ℚ) / 10000
private def bounds : Bounds := ⟨radius, 1/8, 3000000000, 1/100000000000000⟩

private theorem intDot (p : IRow) (l : LForm) :
    ∑ k, p k * entry l k = evalInt p l := by
  induction l with
  | nil => simp [entry, evalInt]
  | cons t l ih =>
    obtain ⟨a,j⟩ := t
    simp only [entry, evalInt, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ih]
    rw [mul_comm]

/-- One denominator-clearing rule for the residual, defect and quadratic mass checks. -/
private theorem scaledDot (p : IRow) (l : LForm) (s t : ℚ) :
    qsum (fun k => ((p k : ℚ) / s) * ((entry l k : ℚ) / t)) =
      (evalInt p l : ℚ) / (s*t) := by
  rw [qsum_eq, ← intDot]
  simp only [div_mul_div_comm, ← Finset.sum_div, Int.cast_sum, Int.cast_mul]

private theorem transferAbs {z b : ℤ} {d e : ℚ} (h : |z| ≤ b)
    (he : (b : ℚ) / |d| ≤ e) : |(z : ℚ) / d| ≤ e := by
  rw [abs_div]
  have hb : |(z : ℚ)| ≤ (b : ℚ) := by exact_mod_cast h
  exact (div_le_div_of_nonneg_right hb (abs_nonneg _)).trans he

private theorem jac_entry (i j : Fin 56) :
    qsys.jac center i j = (entry (jacCols j) i : ℚ) / 100000000000000 := (checked i).1 j

private theorem value_entry (i : Fin 56) :
    qsys.value center i = (entry residual i : ℚ) / 10000000000000000000000000000 := by
  simpa [System.value, qsys, qsum_eq] using (checked i).2.1

private theorem mass_entry (i : Fin 56) : (qsys.Q i).mass = (entry masses i : ℚ) :=
  (checked i).2.2.1

private theorem rawOK (i : Fin 56) : IntOK (invRow i) i := (checked i).2.2.2

private theorem center_bound (i : Fin 56) : |mv P (qsys.value center) i| ≤ bounds.e := by
  unfold mv P
  simp only [value_entry, scaledDot]
  exact transferAbs (rawOK i).1 (by norm_num [bounds])

private theorem defect_scaled (i j : Fin 56) :
    defect P (qsys.jac center) i j =
      (((if i = j then (1000000000000000000 : ℤ) else 0) -
        evalInt (invRow i) (jacCols j) : ℤ) : ℚ) / (10000 * 100000000000000) := by
  unfold defect P
  simp only [jac_entry, scaledDot, Int.cast_sub]
  split_ifs <;> norm_num <;> ring

private theorem defect_bound (i : Fin 56) :
    qsum (fun j => |defect P (qsys.jac center) i j|) ≤ bounds.a := by
  rw [qsum_eq]
  calc
    _ ≤ ∑ _j : Fin 56, (1/500 : ℚ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [defect_scaled]
      exact transferAbs ((rawOK i).2.1 j) (by norm_num)
    _ ≤ _ := by norm_num [bounds]

private theorem quad_scaled (i : Fin 56) :
    quadBound P qsys.Q i = (evalInt (fun k => |invRow i k|) masses : ℚ) / 10000 := by
  unfold quadBound P
  simpa only [mass_entry, abs_div, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 10000),
    Int.cast_abs, mul_one, div_one] using scaledDot (fun k => |invRow i k|) masses 10000 1

private theorem rowsOK (i : Fin 56) : RowOK P (qsys.jac center) (qsys.value center) qsys.Q bounds i := by
  refine ⟨center_bound i, defect_bound i, ?_⟩
  rw [quad_scaled]
  have h : (evalInt (fun k => |invRow i k|) masses : ℚ) ≤ 30000000000000 := by
    exact_mod_cast (rawOK i).2.2
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℚ) ≤ 10000)).trans (by norm_num [bounds])

end RootCert

/-- The exact 56-variable distance system has a real solution in the certified box. -/
theorem certifiedRoot : ∃ u : V, (∀ i, |u i - (center i : ℝ)| ≤ (radius : ℝ)) ∧ qsys.eval u = 0 :=
  qsys.exists_root center RootCert.P RootCert.bounds (by decide +kernel) RootCert.rowsOK

#print axioms certifiedRoot

end E97Cert
