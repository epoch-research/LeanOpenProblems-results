import Submission.Proof.SeedSeparatorBox
import Submission.Proof.SeedSeparatorDifference
import Mathlib.RingTheory.Nullstellensatz

/-! # Bounded-degree separators of isolated affine roots, including multiple roots

The open set in `IsIsolatedRoot` is a principal Zariski open in the ambient affine
space. Its equation is **not** degree bounded. We never cut down the input to a
square system. Instead form a rectangular difference matrix `M` and multiply it
on the left by an ideal-membership matrix `B` depending only on the local variables.
The residue of `det (B M)` gives a scalar separator of the required degree.
-/
namespace Audit104.SeedSeparator
noncomputable section
open MvPolynomial Matrix
open scoped Classical

/-- The root `v` is the only common zero on some principal open containing it.
Equivalently `{v}` is relatively Zariski open in the zero locus. -/
def IsIsolatedRoot {ι L : Type*} [Field L] {h : ℕ} (f : ι → Poly h L) (v : Fin h → L) : Prop :=
  (∀ i, eval v (f i) = 0) ∧ ∃ q : Poly h L, eval v q ≠ 0 ∧
    ∀ w : Fin h → L, (∀ i, eval w (f i) = 0) → eval w q ≠ 0 → w = v

private theorem local_power_rows {ι L : Type*} [Fintype ι] [Field L] [IsAlgClosed L] {h : ℕ}
    {f : ι → Poly h L} {v : Fin h → L} (hv : IsIsolatedRoot f v) :
    ∃ (m : Fin h →₀ ℕ) (u : Fin h → Poly h L) (B : Matrix (Fin h) ι (Poly h L)),
      (∀ i, constantCoeff (u i) ≠ 0) ∧
      B *ᵥ (fun l ↦ eval₂Hom C (fun j ↦ X j + C (v j)) (f l)) =
        fun i ↦ u i * X i ^ (m i + 1) := by
  obtain ⟨_, q, hq, huniq⟩ := hv
  let I := Ideal.span (Set.range f)
  have hrad (i : Fin h) : q * (X i - C (v i)) ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    intro w hw
    have hf (l : ι) : eval w (f l) = 0 := hw _ (Ideal.subset_span ⟨l, rfl⟩)
    simp only [aeval_eq_eval, map_mul, map_sub, eval_X, eval_C]
    by_cases h : eval w q = 0
    · simp [h]
    · simp [huniq w hf h]
  have rows (i : Fin h) : ∃ (n : ℕ) (b : ι → Poly h L),
      ∑ l, b l * f l = (q * (X i - C (v i))) ^ (n + 1) := by
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (hrad i)
    refine ⟨n, Ideal.mem_span_range_iff_exists_fun.mp ?_⟩
    rw [pow_succ]; exact I.mul_mem_right _ hn
  choose n b hb using rows
  let τ := eval₂Hom (C : L →+* Poly h L) (fun j ↦ X j + C (v j))
  have hτ : constantCoeff.comp τ = eval v := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [τ]
  refine ⟨Finsupp.equivFunOnFinite.symm n, fun i ↦ τ q ^ (n i + 1), fun i l ↦ τ (b i l),
    fun i ↦ ?_, ?_⟩
  · rw [map_pow]; exact pow_ne_zero _ (show constantCoeff (τ q) ≠ 0 from (DFunLike.congr_fun hτ q) ▸ hq)
  · funext i
    simpa [τ, mulVec, dotProduct, mul_pow] using congrArg τ (hb i)

/-- The normalized separator equals `1` at `v` and `0` at *every* other common
root, including all points of any extraneous components. Multiplicity is unrestricted. -/
theorem exists_separator {ι L : Type*} [Fintype ι] [Field L] [IsAlgClosed L] {h D : ℕ}
    (f : ι → Poly h L) (hdeg : ∀ l, (f l).totalDegree ≤ D) (v : Fin h → L)
    (hv : IsIsolatedRoot f v) :
    ∃ p : Poly h L, p.totalDegree ≤ h * (D - 1) ∧ eval v p = 1 ∧
      ∀ w : Fin h → L, (∀ l, eval w (f l) = 0) → w ≠ v → eval w p = 0 := by
  obtain ⟨m,u,B,hu,hB⟩ := local_power_rows hv
  let y (i : Fin h) : Poly h L := X i + C (v i)
  let τ := eval₂Hom (C : L →+* Poly h L) y
  choose M hd hM using fun l ↦ divided_difference (C : L →+* Poly h L) y (f l)
  let A : Matrix (Fin h) (Fin h) (Poly h (Poly h L)) := B.map C * (Matrix.of M)
  let ev (w : Fin h → L) := eval ((C : L →+* Poly h L) ∘ w)
  have he (w : Fin h → L) (hw : ∀ l, eval w (f l) = 0) :
      (ev w).mapMatrix A *ᵥ (fun i ↦ X i + C (v i - w i)) = fun i ↦ u i * X i ^ (m i + 1) := by
    have hsub (j : Fin h) : y j - C (w j) = X j + C (v j - w j) := by simp [y, add_sub_assoc]
    have hrow : ((Matrix.of M).map (ev w)) *ᵥ (fun i ↦ X i + C (v i - w i)) =
        fun l ↦ τ (f l) := by
      funext l
      have hh := congrArg (ev w) (hM l)
      simpa only [ev, map_sub, eval_C, ← map_eval, hw, map_zero, sub_zero, map_sum, map_mul,
        eval_X, Function.comp_apply, hsub, τ, mulVec, dotProduct, Matrix.map_apply, of_apply] using hh.symm
    have hmat : (ev w).mapMatrix A = B * (Matrix.of M).map (ev w) := by
      ext i j; simp [ev, A, Matrix.mul_apply, RingHom.mapMatrix_apply]
    rw [hmat, ← mulVec_mulVec, hrow]; exact hB
  let p := sliceCoeff m A.det
  have hdA : A.det.totalDegree ≤ h * (D-1) := by
    apply (degree_det_le A (d := D-1) ?_).trans_eq (by simp)
    intro i j; apply totalDegree_finsetSum_le
    intro l _
    exact (totalDegree_mul ..).trans (by simpa using (hd l j).trans (Nat.sub_le_sub_right (hdeg l) 1))
  have hp : eval v p ≠ 0 := by
    rw [show eval v p = coeff m ((ev v).mapMatrix A).det by rw [← RingHom.map_det]; exact eval_sliceCoeff ..]
    have h := box_residue m ((ev v).mapMatrix A) u (by simpa using he v hv.1) 1
    simp only [one_mul, map_one] at h
    exact h.trans_ne (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hu i))
  refine ⟨C (eval v p)⁻¹ * p, (totalDegree_mul ..).trans (by simpa using (degree_sliceCoeff_le m A.det).trans hdA),
    by simp [hp], fun w hw hne ↦ ?_⟩
  obtain ⟨j,hj⟩ : ∃ j, v j - w j ≠ 0 := by
    by_contra! hh; exact hne (funext (fun i ↦ (sub_eq_zero.mp (hh i)).symm))
  have h := box_residue_off m ((ev w).mapMatrix A) u _ (he w hw) hj
  have hz : eval w p = 0 := (eval_sliceCoeff ..).trans ((congrArg (coeff m) ((ev w).map_det A)).trans h)
  simp [hz]

end
end Audit104.SeedSeparator
