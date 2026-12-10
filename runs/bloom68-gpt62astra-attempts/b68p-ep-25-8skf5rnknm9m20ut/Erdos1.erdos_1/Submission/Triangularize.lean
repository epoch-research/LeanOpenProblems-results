import Submission.LatticeDefs

/-! Triangularization by determinant-one integer changes of the column basis. -/

namespace Erdos1.Construction

open Matrix

private abbrev Sq (d : ℕ) (R : Type*) := Matrix (Fin d) (Fin d) R

variable {d : ℕ}

/-- All the indicated rows are zero strictly to the left of the diagonal. -/
private def Cleared (A : Sq d ℤ) (s : Finset (Fin d)) : Prop :=
  ∀ r ∈ s, ∀ k, k < r → A r k = 0

private theorem cleared_transvection {A : Sq d ℤ} {s : Finset (Fin d)}
    (hA : Cleared A s) {i : Fin d} (hi : ∀ r ∈ s, i < r) (j : Fin d) (q : ℤ) :
    Cleared (A * transvection i j q) s := by
  intro r hr k hkr
  obtain rfl | hkj := eq_or_ne k j
  · simp [hA r hr _ hkr, hA r hr _ (hi r hr)]
  · simp [hkj, hA r hr _ hkr]

/-- With row entries `a` in column `j` and `b` in column `i`, take `q = b / a`.
The first addition makes the pivot entry `a + b % a`; subtracting its column
from column `j` then leaves `-(b % a)` there. -/
private def columnStep (i j : Fin d) (q : ℤ) : Sq d ℤ :=
  transvection j i (1 - q) * transvection i j (-1)

private theorem columnStep_det {i j : Fin d} (hji : j < i) (q : ℤ) :
    (columnStep i j q).det = 1 := by
  simp [columnStep, hji.ne, hji.ne']

private theorem cleared_columnStep {A : Sq d ℤ} {s : Finset (Fin d)} (hA : Cleared A s)
    {i j : Fin d} (hi : ∀ r ∈ s, i < r) (hji : j < i) (q : ℤ) :
    Cleared (A * columnStep i j q) s := by
  rw [columnStep, ← Matrix.mul_assoc]
  exact cleared_transvection (cleared_transvection hA (fun r hr => hji.trans (hi r hr)) i _) hi j _

/-- A natural-valued measure that ignores the pivot column. -/
private def rowWeight (A : Sq d ℤ) (i : Fin d) : ℕ :=
  ∑ k ∈ Finset.Iio i, (A i k).natAbs

private theorem columnStep_decreases (A : Sq d ℤ) {i j : Fin d} (hji : j < i)
    (ha : A i j ≠ 0) :
    rowWeight (A * columnStep i j (A i i / A i j)) i < rowWeight A i := by
  have he : (A * columnStep i j (A i i / A i j)) i j = -(A i i % A i j) := by
    simp [columnStep, ← Matrix.mul_assoc, hji.ne, Int.emod_def]
    ring
  have hlt : ((A * columnStep i j (A i i / A i j)) i j).natAbs < (A i j).natAbs := by
    rw [he, Int.natAbs_neg]
    exact EuclideanDomain.mod_lt _ ha
  apply Finset.sum_lt_sum _ ⟨j, Finset.mem_Iio.mpr hji, hlt⟩
  intro k hk
  obtain rfl | hkj := eq_or_ne k j
  · exact hlt.le
  · have hki := (Finset.mem_Iio.mp hk).ne
    simp [columnStep, ← Matrix.mul_assoc, hkj, hki]

/-- Clear the rows of `s` starting at the bottom. Among admissible changes
that already clear the lower rows, one of least weight in the new row must
clear that row too: any nonzero entry to the left gives a descent step. -/
private theorem clearRows (A : Sq d ℤ) (s : Finset (Fin d)) :
    ∃ U : Sq d ℤ, U.det = 1 ∧ Cleared (A * U) s := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨1, det_one, by simp [Cleared]⟩
  | insert i s hi ih =>
    obtain ⟨U, hmin⟩ := exists_minimalFor_of_wellFoundedLT
      (fun U : Sq d ℤ => U.det = 1 ∧ Cleared (A * U) s)
      (fun U => rowWeight (A * U) i) ih
    obtain ⟨hU, hs⟩ := hmin.prop
    refine ⟨U, hU, ?_⟩
    intro r hr j hj
    rcases Finset.mem_insert.mp hr with hri | hrs
    · subst r
      by_contra ha
      let q := (A * U) i i / (A * U) i j
      have hdet : (U * columnStep i j q).det = 1 := by
        rw [det_mul, hU, columnStep_det hj, one_mul]
      have hkeep : Cleared (A * (U * columnStep i j q)) s := by
        rw [← Matrix.mul_assoc]
        exact cleared_columnStep hs hi hj q
      apply hmin.not_lt (j := U * columnStep i j q) ⟨hdet, hkeep⟩
      simpa only [← Matrix.mul_assoc] using columnStep_decreases (A * U) hj ha
    · exact hs r hrs j hj

/-- One common denominator suffices for all entries. It is only used for the
Euclidean descent, not as a change of lattice basis. -/
private theorem clearDenominators (M : Sq d ℚ) :
    ∃ b : ℚ, b ≠ 0 ∧ ∃ A : Sq d ℤ, (Int.castRingHom ℚ).mapMatrix A = b • M := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin d × Fin d => M p.1 p.2)
  choose a ha using fun p => (Rat.isLocalizationIsInteger_iff _).mp (hb p)
  refine ⟨((b : ℤ) : ℚ), ?_, of (fun i j => a (i, j)), ?_⟩
  · exact_mod_cast nonZeroDivisors.ne_zero b.prop
  · ext i j
    simpa [zsmul_eq_mul] using ha (i, j)

/-- A nonsingular chart obtained by taking integer combinations of the old
columns still satisfies the chart condition. -/
private theorem chartOK_mul_integer {M : Sq d ℚ} (hok : ChartOK M) (U : Sq d ℤ)
    (hn : (M * (Int.castRingHom ℚ).mapMatrix U).det ≠ 0) :
    ChartOK (M * (Int.castRingHom ℚ).mapMatrix U) := by
  have hU : U.det ≠ 0 := by
    intro h
    exact hn (by rw [det_mul, ← RingHom.map_det, h, map_zero, mul_zero])
  intro z hz hs
  have he : (M * (Int.castRingHom ℚ).mapMatrix U) *ᵥ (fun j => (z j : ℚ)) =
      M *ᵥ fun j => ((U *ᵥ z) j : ℚ) := by
    rw [← mulVec_mulVec]
    congr 1
    exact funext fun i => ((Int.castRingHom ℚ).map_mulVec U z i).symm
  rw [he] at hz hs
  exact eq_zero_of_mulVec_eq_zero hU (hok _ hz hs)

/-- Triangularize using only an integral change of column basis. In fact the
change has determinant `1`, so even the signed determinant is unchanged. -/
theorem triangularize {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (hn : M.det ≠ 0)
    (hok : ChartOK M) : ∃ T : Matrix (Fin d) (Fin d) ℚ,
      (∀ i j, j < i → T i j = 0) ∧ |T.det| = |M.det| ∧ ChartOK T := by
  obtain ⟨b, hb, A, hA⟩ := clearDenominators M
  obtain ⟨U, hU, hu⟩ := clearRows A Finset.univ
  have hd : (M * (Int.castRingHom ℚ).mapMatrix U).det = M.det := by
    rw [det_mul, ← RingHom.map_det, hU, map_one, mul_one]
  refine ⟨M * (Int.castRingHom ℚ).mapMatrix U, ?_, congrArg abs hd,
    chartOK_mul_integer hok U (hd.trans_ne hn)⟩
  intro i j hji
  have h : ((Int.castRingHom ℚ).mapMatrix (A * U)) i j = 0 := by
    change (((A * U) i j : ℤ) : ℚ) = 0
    rw [hu i (Finset.mem_univ _) j hji, Int.cast_zero]
  rw [map_mul, hA, Matrix.smul_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hb

end Erdos1.Construction
