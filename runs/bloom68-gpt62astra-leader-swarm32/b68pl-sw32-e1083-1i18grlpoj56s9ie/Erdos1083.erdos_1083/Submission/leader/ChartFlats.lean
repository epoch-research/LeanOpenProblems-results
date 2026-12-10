import Submission.DimensionCap

/-! Uniform bounds for whole flat rows in Euclidean and spherical pin charts. -/

namespace Erdos1083.ChartFlats

open scoped EuclideanGeometry RealInnerProductSpace
attribute [local instance low] Classical.propDecidable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A unit pin in an ambient space of dimension `d + 1` has a `d`-dimensional tangent space. -/
theorem tangent_finrank {d : ℕ} {p : E} (hp : ‖p‖ = 1) (hd : Module.finrank ℝ E = d + 1) :
    Module.finrank ℝ (ℝ ∙ p)ᗮ = d := by
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  apply Submodule.finrank_add_finrank_orthogonal'
  rw [finrank_span_singleton hp₀, hd, Nat.add_comm]

/-- One constant bounds every whole Euclidean row on an affine flat through its pin. -/
theorem euclidean {k : ℕ} (h : DimensionCap.Euclidean k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : Finset E), ∀ p ∈ P, ∀ U : Submodule ℝ E,
      Module.finrank ℝ U ≤ k →
        ((P.filter fun x => x - p ∈ U).card : ℝ) ≤
          C * ((distinctDistances P : ℝ) + 1) ^ ((k : ℝ) / 2 + ε) := by
  obtain ⟨C, hC, cap⟩ := h.flat_bounds (E := E) hε
  refine ⟨C, hC, ?_⟩
  intro P p _ U hU
  exact cap P _ (Finset.filter_subset ..) p U hU (fun _ hx => (Finset.mem_filter.mp hx).2)

/-- One constant bounds every whole spherical row whose tangent projections belong to a flat
of dimension at most `k`. The flat is a submodule of the tangent space, not of the ambient space. -/
theorem spherical {k : ℕ} (h : DimensionCap.Spherical k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : Finset E), (∀ x ∈ P, ‖x‖ = 1) → ∀ p ∈ P,
      ∀ U : Submodule ℝ ((ℝ ∙ p)ᗮ : Submodule ℝ E), Module.finrank ℝ U ≤ k →
        ((P.filter fun x => (ℝ ∙ p)ᗮ.orthogonalProjectionOnto x ∈ U).card : ℝ) ≤
          C * ((distinctDistances P : ℝ) + 1) ^ ((k : ℝ) / 2 + ε) := by
  obtain ⟨C, hC, cap⟩ := h.tangent_bounds (E := E) hε
  refine ⟨C, hC, ?_⟩
  intro P hP p hp U hU
  let V : Submodule ℝ E := (ℝ ∙ p)ᗮ
  apply cap P _ (Finset.filter_subset ..) (fun x hx => hP x (Finset.mem_filter.mp hx).1)
    p (U.map V.subtype) (by simpa only [Submodule.finrank_map_subtype_eq] using hU)
  intro x hx
  refine ⟨V.orthogonalProjectionOnto x, (Finset.mem_filter.mp hx).2, ?_⟩
  change (ℝ ∙ p)ᗮ.starProjection x = x - ⟪p, x⟫ • p
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ (hP p hp)]

end Erdos1083.ChartFlats
