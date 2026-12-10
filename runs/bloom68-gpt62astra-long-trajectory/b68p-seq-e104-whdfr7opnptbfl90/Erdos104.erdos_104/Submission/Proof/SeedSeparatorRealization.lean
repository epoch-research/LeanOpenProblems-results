import Submission.Proof.SeedSeparatorField
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Isolation in a geometric overfield implies finiteness

An actual realization is required to rule out a vacuous universal over an
empty set of embeddings. Even if the algebraically closed realization field
is larger than the algebraic closure of the coefficient field, an isolated
point descends to the relative algebraic closure.
-/
namespace Audit104.SeedSeparator
noncomputable section
open MvPolynomial Module Submodule
open scoped Classical

section Density
variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω] [IsAlgClosed E] {h : ℕ}

/-- Density in the form needed here: one inequation with arbitrary coefficients
in `Ω`, and equations over the algebraically closed field `E`. -/
private theorem exists_ground_root {ι : Type*} (f : ι → Poly h E) (q : Poly h Ω) (v : Fin h → Ω)
    (hf : ∀ l, aeval v (f l) = 0) (hq : eval v q ≠ 0) :
    ∃ w : Fin h → E, (∀ l, eval w (f l) = 0) ∧ eval (algebraMap E Ω ∘ w) q ≠ 0 := by
  let V := span E (Set.range fun m : q.support ↦ coeff m.1 q)
  have : FiniteDimensional E V := Module.Finite.span_of_finite E (Set.finite_range _)
  let b := Module.finBasis E V
  let c (m : q.support) : V := ⟨coeff m.1 q, subset_span ⟨m,rfl⟩⟩
  let g (i : Fin (finrank E V)) : Poly h E := ∑ m : q.support, monomial m.1 (b.repr (c m) i)
  have decomp (z : Fin h → Ω) : eval z q = ∑ i, aeval z (g i) * (b i : Ω) := by
    have hc (m : q.support) : ∑ i, algebraMap E Ω (b.repr (c m) i) * (b i : Ω) = coeff m.1 q := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def]
        using congrArg Subtype.val (b.sum_repr (c m))
    rw [eval_eq', ← Finset.sum_coe_sort]
    simp only [g, map_sum, aeval_monomial, Finsupp.prod_pow, Finset.sum_mul]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _
    rw [← hc, Finset.sum_mul]; exact Finset.sum_congr rfl (fun j _ ↦ mul_right_comm ..)
  obtain ⟨i,hi⟩ : ∃ i, aeval v (g i) ≠ 0 := by
    by_contra! hn; exact hq (by simp [decomp, hn])
  let I := Ideal.span (Set.range f)
  have hv : v ∈ zeroLocus Ω I := by simp [I, zeroLocus_span, hf]
  obtain ⟨w, hw, hwg⟩ : ∃ w ∈ zeroLocus E I, aeval w (g i) ≠ 0 := by
    by_contra! hn
    have hr : g i ∈ I.radical := by rw [← vanishingIdeal_zeroLocus_eq_radical (K := E)]; exact hn
    exact hi (radical_le_vanishingIdeal_zeroLocus I hr v hv)
  refine ⟨w, fun l ↦ hw _ (Ideal.subset_span ⟨l,rfl⟩), fun he ↦ hwg ?_⟩
  have heval (j) : aeval (algebraMap E Ω ∘ w) (g j) = algebraMap E Ω (eval w (g j)) := by
    exact (DFunLike.congr_fun (comp_aeval w (Algebra.ofId E Ω)) (g j)).symm
  rw [decomp] at he
  apply Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ eval w (g j)) _ i
  apply Subtype.val_injective
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def, heval, ZeroMemClass.coe_zero] using he

end Density

/-- No algebraicity hypothesis on a geometric realization of an isolated root. -/
theorem isIntegral_of_isolated {ι K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {h : ℕ} (f : ι → Poly h K) (v : Fin h → Ω)
    (hv : IsIsolatedRoot (fun l ↦ map (algebraMap K Ω) (f l)) v) (i : Fin h) : IsIntegral K (v i) := by
  let E := algebraicClosure K Ω
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  let f' (l : ι) := map (algebraMap K E) (f l)
  have he (z : Fin h → Ω) (l : ι) : aeval z (f' l) = eval z (map (algebraMap K Ω) (f l)) := by
    dsimp only [f']; rw [aeval_map_algebraMap, eval_map]; rfl
  obtain ⟨hr,q,hq,huniq⟩ := hv
  obtain ⟨w,hw,hwq⟩ := exists_ground_root f' q v (fun l ↦ (he v l).trans (hr l)) hq
  have hz : algebraMap E Ω ∘ w = v := huniq _ (fun l ↦ by
    rw [← he]; exact (DFunLike.congr_fun (comp_aeval w (Algebra.ofId E Ω)) (f' l)).symm.trans
      ((congrArg (algebraMap E Ω) (hw l)).trans (map_zero _))) hwq
  rw [← hz]; exact mem_algebraicClosure_iff'.mp (w i).2

/-- A generating seed list with even one isolated geometric realization gives a
finite extension. This also handles the empty list. -/
theorem finiteDimensional_of_isolated {ι K F Ω : Type*} [Field K] [Field F] [Field Ω]
    [Algebra K F] [Algebra K Ω] [IsAlgClosed Ω] {h : ℕ}
    (f : ι → Poly h K) (s : Fin h → F) (hg : IntermediateField.adjoin K (Set.range s) = ⊤)
    (e : F →ₐ[K] Ω) (hv : IsIsolatedRoot (fun l ↦ map (algebraMap K Ω) (f l)) (fun i ↦ e (s i))) :
    FiniteDimensional K F := by
  have hf := IntermediateField.finiteDimensional_adjoin (S := Set.range s)
    (fun _ ⟨i,hi⟩ ↦ hi ▸ (isIntegral_algHom_iff e e.injective).mp (isIntegral_of_isolated f _ hv i))
  rw [hg] at hf
  exact FiniteDimensional.of_surjective IntermediateField.topEquiv.toLinearMap IntermediateField.topEquiv.surjective

/-- Characteristic-zero bridge in a possibly transcendental ambient closed
field. Neither finite-dimensionality nor separability has to be supplied. -/
theorem finite_and_span_of_isolated {ι K F Ω : Type*} [Fintype ι] [Field K] [CharZero K] [Field F] [Field Ω]
    [Algebra K F] [Algebra K Ω] [IsAlgClosed Ω] {h D : ℕ}
    (f : ι → Poly h K) (hd : ∀ l, (f l).totalDegree ≤ D) (s : Fin h → F)
    (hg : IntermediateField.adjoin K (Set.range s) = ⊤) (realized : Nonempty (F →ₐ[K] Ω))
    (hiso : ∀ e : F →ₐ[K] Ω, IsIsolatedRoot (fun l ↦ map (algebraMap K Ω) (f l)) (fun i ↦ e (s i))) :
    FiniteDimensional K F ∧ span K (boundedValues s (h * (D-1))) = ⊤ := by
  let e := realized.some
  have := finiteDimensional_of_isolated f s hg e (hiso e)
  exact ⟨this, span_boundedValues f hd s hg hiso⟩

end
end Audit104.SeedSeparator
