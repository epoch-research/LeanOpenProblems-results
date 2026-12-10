import Submission.Proof.LinePolyDefs

/-! # A bounded eliminant for intersections with an irreducible curve -/

namespace Audit104.LineSweep.CommonProof

open Polynomial

lemma value_mul (F G : Bi) (x y : ℂ) : value (F * G) x y = value F x y * value G x y := by
  simp only [value, Polynomial.map_mul, eval_mul]

private lemma value_add (F G : Bi) (x y : ℂ) : value (F + G) x y = value F x y + value G x y := by
  simp only [value, Polynomial.map_add, eval_add]

lemma value_C (P : Polynomial ℂ) (x y : ℂ) : value (C P) x y = P.eval x := by
  simp only [value, map_C, eval_C, coe_evalRingHom]

private lemma det_degree_le {n d : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (hM : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ n * d := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  calc
    _ ≤ (∏ i, M (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul]
      · rw [h, Units.neg_smul, one_smul, natDegree_neg]
    _ ≤ ∑ i, (M (σ i) i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _ : Fin n, d := Finset.sum_le_sum fun i _ ↦ hM (σ i) i
    _ = _ := by simp

private lemma resultant_degree_le {d : ℕ} {G F : Bi} (hG : BoxDeg d G) (hF : BoxDeg d F) :
    (G.resultant F).natDegree ≤ 2 * d * d := by
  have he (i j : Fin (G.natDegree + F.natDegree)) :
      ((G.sylvester F G.natDegree F.natDegree) i j).natDegree ≤ d := by
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact hF.2 _
      · simp
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact hG.2 _
      · simp
  exact (det_degree_le _ he).trans (Nat.mul_le_mul_right d (by
    rw [two_mul]; exact Nat.add_le_add hG.1 hF.1))

/-- Positive outer degree makes the irreducible polynomial primitive. Gauss's lemma
then lets us detect non-divisibility, hence nonvanishing of the resultant, over ℂ(x). -/
private lemma resultant_ne {G F : Bi} (hirr : Irreducible G) (hpos : 0 < G.natDegree)
    (hn : ¬ G ∣ F) : G.resultant F ≠ 0 := by
  let φ := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hprim := hirr.isPrimitive hpos.ne'
  have hi : Irreducible (G.map φ) := hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
  have hc : IsCoprime (G.map φ) (F.map φ) := hi.coprime_iff_not_dvd.mpr
    (fun h ↦ hn (hprim.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc ℂ) h))
  have h := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ, resultant_map_map] at h
  exact fun e ↦ h (by rw [e, map_zero])

/-- Every common zero projects to a root of a single nonzero polynomial of degree at
most `2*d*d`. The Bézout identity is taken *before* specializing the coefficients,
so this also covers specializations at which one or both leading terms disappear. -/
lemma exists_eliminant {d : ℕ} {G F : Bi} (hirr : Irreducible G) (hpos : 0 < G.natDegree)
    (hG : BoxDeg d G) (hF : BoxDeg d F) (hn : ¬ G ∣ F) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ Q.natDegree ≤ 2 * d * d ∧
      ∀ x y : ℂ, value G x y = 0 → value F x y = 0 → Q.eval x = 0 := by
  refine ⟨G.resultant F, resultant_ne hirr hpos hn, resultant_degree_le hG hF, ?_⟩
  obtain ⟨P, R, _, _, hid⟩ := exists_mul_add_mul_eq_C_resultant G F le_rfl le_rfl (Or.inl hpos.ne')
  intro x y hg hf
  simpa only [value_add, value_mul, value_C, hg, hf, zero_mul, add_zero] using
    congrArg (fun H : Bi ↦ value H x y) hid.symm

end Audit104.LineSweep.CommonProof
