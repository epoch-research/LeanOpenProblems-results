import Submission.ClineBranches
import Submission.ClinePlacement
import Submission.ClinePolys
import Submission.ClineSelect
set_option autoImplicit false
namespace Erdos104.ClineFold
noncomputable section
open scoped ComplexConjugate PowerSeries
def quadratic {A : Type*} [CommRing A] [Algebra ℂ A] (g : Cline) (u v h : A) : A :=
  let a := coeff g u v
  a.1*h^2+a.2.1*h+a.2.2
theorem map_quadratic {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (g : Cline) (u v h : A) :
    φ (quadratic g u v h) = quadratic g (φ u) (φ v) (φ h) := by
  cases g <;> simp [quadratic, coeff]
def tagScalar {E : Type*} [Field E] [Algebra ℂ E] (α β : ℂ) (u v h : E) : E :=
  algebraMap ℂ E α*(u+h)+algebraMap ℂ E β*(v+h⁻¹)
private theorem map_scalar {A B : Type*} [Field A] [Field B] [Algebra ℂ A] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (α β : ℂ) (u v h : A) :
    φ (tagScalar α β u v h) = tagScalar α β (φ u) (φ v) (φ h) := by simp [tagScalar]
open PowerSeries in
private theorem map_read {K Ω : Type*} [Field K] [Field Ω] [Algebra ℂ K] [Algebra ℂ Ω]
    (j : K⟦X⟧ →ₐ[ℂ] Ω) {p : K⟦X⟧} (hp : constantCoeff p ≠ 0) (q r : K) (α β : ℂ) :
    j (readSeries q r α β p) = tagScalar α β (j (C q)) (j (C r+X^2)) (j p) := by
  have hinv := congrArg j (PowerSeries.inv_mul_cancel p hp)
  simp only [map_mul, map_one] at hinv
  have h : j p⁻¹ = (j p)⁻¹ := eq_inv_of_mul_eq_one_left hinv
  have hc (v : ℂ) : j (C (algebraMap ℂ K v)) = algebraMap ℂ Ω v := by
    simpa only [PowerSeries.algebraMap_apply] using j.commutes v
  simp [tagScalar, readSeries, h, hc]
theorem fold_of_placement {I K Ω E : Type*} [Field K] [Field Ω] [Field E] [IsAlgClosed K]
    [CharZero K] [Algebra ℂ E] [Algebra ℂ K] [Algebra ℂ Ω] (σ : E →ₐ[ℂ] Ω)
    (j : K⟦X⟧ →ₐ[ℂ] Ω) (hj : Function.Injective j) (gs : I → Cline) (i₀ : I)
    (gc : ∀ i, Good (gs i)) {sg : ℝ} (hg : sg=1 ∨ sg= -1)
    (hsep : ∀ i, i ≠ i₀ → gs i ≠ gs i₀ ∧ Separate (gs i₀) sg (gs i))
    (α β : I → ℂ) (hs : ∀ i, ScalarGood (α i) (β i) (gs i)) {t : K} (ht : Transcendental ℂ t)
    {u v : E} (hu : σ u = j (PowerSeries.C (offZ (gs i₀) t)))
    (hv : σ v = j (PowerSeries.C (offW (gs i₀) sg t)+PowerSeries.X^2))
    (h : I → E) (hh : ∀ i, quadratic (gs i) u v (h i) = 0) :
    ∃ S : I → K⟦X⟧, (∀ i, j (S i) = σ (tagScalar (α i) (β i) u v (h i))) ∧
      (∀ i, Transcendental ℂ (PowerSeries.constantCoeff (S i))) ∧
      (∀ i, PowerSeries.coeff 1 (S i) ≠ 0 ↔ i = i₀) ∧
      ∀ H : MvPolynomial I ℂ, MvPolynomial.aeval S H = 0 ↔
        MvPolynomial.aeval (fun i => tagScalar (α i) (β i) u v (h i)) H = 0 := by
  classical
  let q := offZ (gs i₀) t
  let r := offW (gs i₀) sg t
  have H (i : I) : ∃ s : K⟦X⟧, j s = σ (tagScalar (α i) (β i) u v (h i)) ∧
      Transcendental ℂ (PowerSeries.constantCoeff s) ∧ (PowerSeries.coeff 1 s ≠ 0 ↔ i=i₀) := by
    have hiff : gs i = gs i₀ ↔ i=i₀ := ⟨fun eq ↦ by_contra fun hn ↦ (hsep _ hn).1 eq,
      congrArg gs⟩
    obtain ⟨p,m,sp,info⟩ := vertical_branches (gc i₀) (gc i) hg (by
      rcases eq_or_ne i i₀ with rfl | hn; exact Or.inl rfl; exact Or.inr (hsep _ hn).2) ht (hs i)
    have hr := congrArg σ (hh i)
    rw [map_quadratic, map_zero, hu, hv] at hr
    have hjc : let w := vertical (gs i) q r
        j w.1*(σ (h i))^2 + j w.2.1*σ (h i) + j w.2.2 = 0 := by
      cases ge : gs i with
      | line n d => simpa [ge, vertical, quadratic, coeff, q, r] using hr
      | circle o R => simpa [ge, vertical, quadratic, coeff, q, r] using hr
    obtain ⟨s, hChoices, hs'⟩ : ∃ s : K⟦X⟧, (s=p ∨ s=m) ∧ σ (h i) = j s := by
      rcases (sp.map_root_iff j.toRingHom _).mp hjc with hp | hm
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨m, Or.inr rfl, hm⟩
    have hh' := info _ hChoices
    exact ⟨readSeries q r (α i) (β i) s,
      by rw [map_read j hh'.1, map_scalar, hs', hu, hv], hh'.2.1, hh'.2.2.trans hiff⟩
  choose S he ht heq using H
  refine ⟨S, he, ht, heq, fun P ↦ ?_⟩
  have eq := (MvPolynomial.comp_aeval_apply S j P).trans (by
    simp_rw [he]; exact (MvPolynomial.comp_aeval_apply _ σ P).symm)
  exact ⟨fun h ↦ σ.toRingHom.injective (eq.symm.trans ((congrArg j h).trans ((map_zero j).trans (map_zero σ).symm))),
         fun h ↦ hj (eq.trans ((congrArg σ h).trans ((map_zero σ).trans (map_zero j).symm)))⟩
private theorem contact_alg {E : Type*} [Field E] [Algebra ℂ E] {u v : E}
    (hi : AlgebraicIndependent ℂ ![u,v]) (g : Cline) (hg : Good g) (h : E)
    (hh : quadratic g u v h = 0) : IsAlgebraic (IntermediateField.adjoin ℂ (Set.range ![u,v])) h := by
  let B := IntermediateField.adjoin ℂ (Set.range ![u, v])
  let u' : B := ⟨u, IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩⟩
  let v' : B := ⟨v, IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩⟩
  let w := coeff g u' v'
  have hlead : w.1 ≠ 0 := by
    cases g with
    | line n d =>
      have hn : n ≠ 0 := by intro h; have ht := hg.1; simp [h] at ht
      change algebraMap ℂ B (lineM n) ≠ 0
      simp [lineM, hn]
    | circle o rad =>
      have ht : Transcendental ℂ v := hi.transcendental (1 : Fin 2)
      change v'-algebraMap ℂ B (star o) ≠ 0
      intro h
      have eq : v = algebraMap ℂ E (star o) := congrArg B.val (sub_eq_zero.mp h)
      exact ht (eq ▸ isAlgebraic_algebraMap _)
  let p := Polynomial.C w.1 * Polynomial.X^2 + Polynomial.C w.2.1*Polynomial.X + Polynomial.C w.2.2
  refine ⟨p, ?_, ?_⟩
  · intro hz; exact hlead (by simpa [p, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C] using congrArg (fun y : Polynomial B => y.coeff 2) hz)
  · change (Polynomial.aeval (R := B) h) p = 0
    cases g <;> simpa [quadratic, coeff, w, p, u', v', B] using hh
theorem series_of_tag {I K E : Type*} [Field K] [Field E] [IsAlgClosed K] [CharZero K]
    [Algebra ℂ E] [Algebra ℂ K] (gs : I → Cline) (i₀ : I) (gc : ∀ i, Good (gs i))
    {sg : ℝ} (hg : sg=1 ∨ sg= -1) (hsep : ∀ i, i ≠ i₀ → gs i ≠ gs i₀ ∧ Separate (gs i₀) sg (gs i))
    (α β : I → ℂ) (hs : ∀ i, ScalarGood (α i) (β i) (gs i)) (t : K) (ht : Transcendental ℂ t)
    {u v : E} (hi : AlgebraicIndependent ℂ ![u,v]) (h : I → E) (hn : ∀ i, h i ≠ 0)
    (hc : ∀ i, (splitPoly (gs i)).eval₂ (Polynomial.aeval (u+h i)).toRingHom (v+(h i)⁻¹)=0) :
    ∃ S : I → K⟦X⟧, (∀ i, Transcendental ℂ (PowerSeries.constantCoeff (S i))) ∧
      (∀ i, PowerSeries.coeff 1 (S i) ≠ 0 ↔ i=i₀) ∧
      ∀ H : MvPolynomial I ℂ, MvPolynomial.aeval S H = 0 ↔
        MvPolynomial.aeval (fun i => tagScalar (α i) (β i) u v (h i)) H = 0 := by
  classical
  let Ω := AlgebraicClosure (FractionRing K⟦X⟧)
  let j := foldSeriesHom ℂ K Ω
  have hj : Function.Injective j := foldSeriesHom_injective
  have hh (i : I) : quadratic (gs i) u v (h i) = 0 := (splitPoly_contact_iff _ _ _ _ (hn i)).mp (hc i)
  obtain ⟨B, hu, hv, σ, hsub, hu', hv'⟩ := exists_center_placement_for_data hi (Set.range h)
    (by rintro _ ⟨i,rfl⟩; exact contact_alg hi _ (gc i) _ (hh i)) (offZ_transcendental (gc i₀) ht)
    (offW (gs i₀) sg t) j hj
  let HB (i : I) : B := ⟨h i, hsub (Set.mem_range_self i)⟩
  let UB : B := ⟨u,hu⟩
  let VB : B := ⟨v,hv⟩
  have hB (i : I) : quadratic (gs i) UB VB (HB i) = 0 := by
    apply Subtype.ext
    change B.val (quadratic (gs i) UB VB (HB i)) = 0
    rw [map_quadratic]; exact hh i
  obtain ⟨S,-,htrans,hfirst,hkern⟩ := fold_of_placement σ j hj gs i₀ gc hg hsep α β hs ht
    (u := UB) (v := VB) hu' hv' HB hB
  refine ⟨S,htrans,hfirst,fun P ↦ (hkern P).trans ?_⟩
  constructor
  · intro hP
    have eq := congrArg B.val hP
    simpa only [MvPolynomial.comp_aeval_apply, map_scalar, map_zero, UB, VB, HB, IntermediateField.val_mk] using eq
  · intro hP
    apply Subtype.ext
    change B.val (MvPolynomial.aeval _ P) = 0
    rw [MvPolynomial.comp_aeval_apply]; simpa only [map_scalar, UB, VB, HB, IntermediateField.val_mk] using hP
end
end Erdos104.ClineFold
