import Submission.ContactCount
open Polynomial IntermediateField
namespace Erdos104.ScalarFibers
noncomputable section
variable {k : Type*} [Field k]
abbrev Plane (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k
def shear (a b : k) : Plane k →ₐ[k] k[X][X] := MvPolynomial.aeval
  ![X,C (C b⁻¹)*(C X-C (C a)*X)]
lemma shear_injective (a : k) {b : k} (hb : b ≠ 0) : Function.Injective (shear a b) := by
  let x : Plane k := MvPolynomial.X 0
  let y : Plane k := MvPolynomial.X 1
  let ρ := aevalAeval (R := k) (MvPolynomial.C a*x+MvPolynomial.C b*y) x
  have h : ρ.comp (shear a b) = AlgHom.id k (Plane k) := by
    ext j
    fin_cases j
    · simp [ρ,x,shear]
    · simp [ρ,x,y,shear,hb,← mul_assoc,← MvPolynomial.C_mul]
  apply Function.Injective.of_comp (f := ρ)
  exact (show Function.Injective ⇑(ρ.comp (shear a b)) from h ▸ Function.injective_id)
lemma degree_linear_aeval {R ι : Type*} [CommSemiring R] [Algebra k R]
    (g : ι → R[X]) (hg : ∀ i, (g i).natDegree ≤ 1) (p : MvPolynomial ι k) :
    (MvPolynomial.aeval g p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => arg 1; arg 2; rw [p.as_sum]
  rw [map_sum]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  calc
    _ ≤ (algebraMap k R[X] (MvPolynomial.coeff d p)).natDegree + (∏ j ∈ d.support, g j ^ d j).natDegree := natDegree_mul_le
    _ ≤ 0 + ∑ j ∈ d.support, (g j ^ d j).natDegree := Nat.add_le_add (by simp) (natDegree_prod_le ..)
    _ ≤ d.sum (fun _ e ↦ e) := by
      rw [zero_add]; exact Finset.sum_le_sum fun j _ ↦ natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d j) (hg j))
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hd
lemma shear_degree (a b : k) (p : Plane k) : (shear a b p).natDegree ≤ p.totalDegree := by
  apply degree_linear_aeval
  intro i; fin_cases i
  · simp
  · exact (natDegree_mul_le (p := C (C b⁻¹)) (q := C X-C (C a)*X)).trans (by
      simp only [natDegree_C,zero_add]; exact (natDegree_sub_le ..).trans (max_le (by simp) (natDegree_mul_le.trans (by simp))))
variable {E L : Type*} [Field E] [Field L] [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
theorem exists_fibre_poly {f : Plane k} (hf : f ≠ 0) (a b : k) (hb : b ≠ 0)
    (s : E) (hs : Transcendental k s) (z w : L)
    (he : algebraMap E L s = algebraMap k L a*z+algebraMap k L b*w)
    (h : MvPolynomial.aeval ![z,w] f = 0) :
    ∃ p : E[X], p ≠ 0 ∧ p.natDegree ≤ f.totalDegree ∧ aeval z p = 0 := by
  let p := (shear a b f).map (aeval s).toRingHom
  refine ⟨p,?_,natDegree_map_le.trans (shear_degree ..),?_⟩
  · exact (map_ne_zero_iff (Polynomial.mapRingHom _) (Polynomial.map_injective _ (transcendental_iff_injective.mp hs))).mpr
      ((map_ne_zero_iff _ (shear_injective a hb)).mpr hf)
  · let ρ : k[X][X] →ₐ[k] L := ((aeval z : E[X] →ₐ[E] L).restrictScalars k).comp (mapAlgHom (aeval s))
    have hmap : ρ.comp (shear a b) = MvPolynomial.aeval ![z,w] := by
      ext j
      fin_cases j
      · simp [ρ,shear]
      · simp [ρ,shear,he,hb,← IsScalarTower.algebraMap_apply]
    exact (DFunLike.congr_fun hmap f).trans h
theorem adjoin_bound {d : ℕ} {t : L} (poly : ∃ p : E[X], p ≠ 0 ∧ p.natDegree ≤ d ∧ aeval t p = 0) :
    FiniteDimensional E E⟮t⟯ ∧ Module.finrank E E⟮t⟯ ≤ d := by
  obtain ⟨p,hp,hd,he⟩ := poly
  have ht : IsAlgebraic E t := ⟨p,hp,he⟩
  exact ⟨adjoin.finiteDimensional ht.isIntegral,(adjoin.finrank ht.isIntegral).le.trans
    ((natDegree_le_of_dvd (minpoly.dvd E t he) hp).trans hd)⟩
end
end Erdos104.ScalarFibers
