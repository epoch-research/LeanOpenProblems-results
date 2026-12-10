import Submission.Proof.Work.BareEndpointRank

/-! # Exact finite-slot transport for the split endpoint scene

A coordinate equivalence preserves the same dimension and the same sign-dictionary
budget. The degree-one tests below act on the transported point, in either shore.
-/
noncomputable section
namespace Erdos1083.BareReindex8
open MvPolynomial BareRankGlue RealRank RQE
variable {ι σ τ ν K : Type*} [CommRing K]

/-- Reading coordinates in the order prescribed by `e` (new slot to old slot). -/
abbrev recode (e : τ ≃ σ) (x : σ → ℝ) : τ → ℝ := x ∘ e

@[simp] theorem mem_project_iff (e : τ ≃ σ) (S : Set (σ → ℝ)) (v : τ → ℝ) :
    v ∈ project e S ↔ recode e.symm v ∈ S := by
  constructor
  · rintro ⟨x,hx,rfl⟩; simpa [recode,Function.comp_def] using hx
  · intro h; exact ⟨_,h,funext fun j => congrArg v (e.symm_apply_apply j)⟩

/-- Projection cannot raise rank, without any regularity hypothesis on the set. -/
theorem dim_project_le [Fintype σ] [Fintype τ] (e : τ ↪ σ) (S : Set (σ → ℝ)) :
    dim (project e S) ≤ dim S := by
  apply Finset.sup_le
  intro J hJ
  obtain ⟨f,hf⟩ := (hasOpen_iff_active (project e S) J.card).mpr ⟨J,hJ,rfl⟩
  apply HasOpen.le_dim
  refine ⟨f.trans e, ?_⟩
  simpa only [project,Set.image_image,Function.comp_def,Function.Embedding.trans_apply] using hf

/-- A permutation of coordinate slots preserves the actual coordinate-open rank. -/
theorem dim_project [Fintype σ] [Fintype τ] (e : τ ≃ σ) (S : Set (σ → ℝ)) :
    dim (project e S) = dim S := by
  apply le_antisymm (dim_project_le e.toEmbedding S)
  have h := dim_project_le e.symm.toEmbedding (project e S)
  have he : project e.symm (project e S) = S := by
    ext v; simp [recode,Function.comp_def]
  change dim (project e.symm (project e S)) ≤ dim (project e S) at h
  rwa [he] at h

/-- Reindex an actual bounded sign dictionary with *no* QE or budget inflation. -/
theorem format_project (e : τ ≃ σ) {B : ℕ} {g : K →+* ℝ} {S : Set (σ → ℝ)}
    (h : HasFormat g S B) : HasFormat g (project e S) B := by
  classical
  obtain ⟨T,hT⟩ := h
  let f := (rename (⇑e.symm) : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
  refine ⟨T.image f,Finset.card_image_le.trans hT.card_le,?_,?_⟩
  · rintro _ hq; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact (totalDegree_rename_le ..).trans (hT.degree_le p hp)
  · intro x y hxy
    rw [mem_project_iff,mem_project_iff]
    apply hT.controls
    intro p hp
    simpa only [f,eval₂_rename,recode] using hxy (f p) (Finset.mem_image_of_mem f hp)

variable [Fintype ι]

/-- Single degree-one scalar test in the actual new slots. -/
def test (e : τ ≃ ι ⊕ ι) (y : ι ⊕ ι → ℝ) : MvPolynomial τ ℝ :=
  ∑ i : ι, (C (y (.inr i)) * X (e.symm (.inl i)) + C (y (.inl i)) * X (e.symm (.inr i)))

theorem eval_test (e : τ ≃ ι ⊕ ι) (x y : ι ⊕ ι → ℝ) :
    eval (recode e x) (test e y) = BarePolarWitness.eval x y := by
  simp [test,BarePolarWitness.eval,dotProduct,recode,Finset.sum_add_distrib,mul_comm]

theorem eval_test_swap (e : τ ≃ ι ⊕ ι) (x y : ι ⊕ ι → ℝ) :
    eval (recode e x) (test e y) = BarePolarWitness.eval y x :=
  (eval_test e x y).trans (BareEndpointRank.eval_comm x y)

theorem test_degree (e : τ ≃ ι ⊕ ι) (y : ι ⊕ ι → ℝ) : (test e y).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (IsHomogeneous.add (isHomogeneous_C_mul_X ..) (isHomogeneous_C_mul_X ..)).totalDegree_le

end Erdos1083.BareReindex8
