import Mathlib

open Set Polynomial
open scoped ComplexConjugate

namespace HN

lemma isIntegral_rat_complex_I : IsIntegral ℚ Complex.I := by
  refine ⟨X^2+1, ?_, by simp [Complex.I_sq]⟩
  simpa using (Polynomial.monic_X_pow_add_C (1:ℚ) (by norm_num : 2 ≠ 0))

/-- A finite collection of complex algebraic numbers is contained in a finite-dimensional,
conjugation-stable intermediate field containing `I`. -/
theorem enclose_complex_algebraics (s : Finset ℂ) (hs : ∀ x∈s, IsIntegral ℚ x) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ (∀ x∈s, x∈K) ∧
      (∀ z∈K, conj z ∈ K) ∧ Complex.I∈K := by
  classical
  let t := insert Complex.I s
  let g : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.restrictScalars ℚ).toAlgHom
  let u : Finset ℂ := t ∪ t.image conj
  let K := IntermediateField.adjoin ℚ (u : Set ℂ)
  have ht : ∀ x∈t, IsIntegral ℚ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact isIntegral_rat_complex_I
    · exact hs x hx
  have hu : ∀ x∈u, IsIntegral ℚ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact ht x hx
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
      exact IsIntegral.map g (ht w hw)
  have hcu : ∀ x∈u, conj x ∈ u := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _ (by simpa using hw)
  have hKt : ∀ x ∈ t, x∈K := fun x hx => IntermediateField.subset_adjoin _ _ (Finset.mem_union_left _ hx)
  refine ⟨K, IntermediateField.finiteDimensional_adjoin hu, fun x hx => hKt _ (Finset.mem_insert_of_mem hx), ?_, hKt _ (Finset.mem_insert_self ..)⟩
  intro z hz
  exact IntermediateField.adjoin_induction (F := ℚ) (p := fun x _ => conj x∈K)
    (fun x hx => IntermediateField.subset_adjoin _ _ (hcu x hx))
    (fun x => by simpa [eq_ratCast] using K.ratCast_mem x)
    (fun _ _ _ _ h₁ h₂ => by simpa using K.add_mem h₁ h₂)
    (fun _ _ h₁ => by simpa using K.inv_mem h₁)
    (fun _ _ _ _ h₁ h₂ => by simpa using K.mul_mem h₁ h₂) hz

end HN
