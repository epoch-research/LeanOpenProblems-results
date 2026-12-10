import Submission.Proof.Work.FiniteImage6

/-! # Preserve the same clean blue piece through any ambient affine embedding

The readout may, for example, be the affine section chart `F z = x₀ + A z` followed
by a linear ambient equivalence. No reclassification of high parameters on a different
cover is needed. One output size is chosen before all chart coefficients.
-/
namespace Erdos1083.AffineClean6
open MvPolynomial Set RealRank RQE FiniteImage6 LinearGate6
noncomputable section
variable {ι τ ρ : Type*} [Fintype ι] [Fintype τ]

def aff (o : τ → ℝ) (A : (ι → ℝ) →ₗ[ℝ] (τ → ℝ)) (x : ι → ℝ) : τ → ℝ := o + A x

omit [Fintype ι] [Fintype τ] in
lemma aff_injective (o : τ → ℝ) (A : (ι → ℝ) →ₗ[ℝ] (τ → ℝ)) (ha : Function.Injective A) :
    Function.Injective (aff o A) := fun _ _ h ↦ ha (add_left_cancel h)

omit [Fintype τ] in
lemma aff_semi (o : τ → ℝ) (A : (ι → ℝ) →ₗ[ℝ] (τ → ℝ)) (i : τ) :
    Semiscalar (RingHom.id ℝ) (fun x ↦ aff o A x i) := by
  classical
  change Semiscalar _ (fun x ↦ o i + A x i)
  simp_rw [← A.toMatrix'_mulVec]
  exact (Semiscalar.realConst (o i)).add _ (Semiscalar.mulVec _ i
    (fun j ↦ Semiscalar.realConst (A.toMatrix' i j)) (fun j ↦ Semiscalar.coord _ j))

/-- Dimension is unchanged even on an arbitrary clipped semialgebraic subpiece. -/
theorem dim_image {S : Set (ι → ℝ)} (hS : Semialgebraic (RingHom.id ℝ) S)
    (o : τ → ℝ) (A : (ι → ℝ) →ₗ[ℝ] (τ → ℝ)) (ha : Function.Injective A) :
    dim (aff o A '' S) = dim S := dim_image_eq hS _ (aff_semi o A) (fun _ ↦
      Set.Subsingleton.finite (fun _ hx _ hy ↦ aff_injective o A ha (hx.2.trans hy.2.symm)))

/-- The support bits, coefficients, and whole affine readout vary; the image dictionary
is uniformly bounded before they are supplied. -/
theorem uniform_image (ι τ : Type*) [Fintype ι] [Fintype τ] (n : ℕ) : ∃ B,
    ∀ S : Set (ι → ℝ), HasFormat (RingHom.id ℝ) S n → ∀ (o : τ → ℝ) (A : (ι → ℝ) →ₗ[ℝ] (τ → ℝ)),
      HasFormat (RingHom.id ℝ) (aff o A '' S) B := by
  classical
  let U := universal ι n
  let P (w : (Slots ι n ⊕ (τ ⊕ τ × ι)) ⊕ τ → ℝ) : Prop := ∃ x : ι → ℝ,
    U (Sum.elim (fun i ↦ w (.inl (.inl i))) x) ∧ ∀ i : τ,
      w (.inl (.inr (.inl i))) + ∑ j : ι, w (.inl (.inr (.inr (i,j)))) * x j = w (.inr i)
  have hP : Semialgebraic (Int.castRingHom ℝ) P := by
    dsimp only [P]
    real_semialgebraic [(semialgebraic_universal ι n).preimage (Int.castRingHom ℝ)]
  obtain ⟨B,H⟩ := hP.uniform_real_fiberDictionary _
  refine ⟨B,fun S hS o A ↦ ?_⟩
  obtain ⟨a,he⟩ := (hasFormat_iff_exists_code _ _ _).mp hS
  let c := Sum.elim a (Sum.elim o (Function.uncurry A.toMatrix'))
  have h : fiberSet P c = aff o A '' S := by
    ext y
    change (∃ x, U (Sum.elim a x) ∧ ∀ i, o i + ∑j, A.toMatrix' i j * x j = y i) ↔ _
    have hU x : U (Sum.elim a x) ↔ x∈S := by rw [← he]; rfl
    simp only [hU,← Matrix.mulVec_apply_eq_sum,A.toMatrix'_mulVec,← Pi.add_apply,← funext_iff]
    rfl
  rw [← h]
  exact H c

end
end Erdos1083.AffineClean6
