import Submission.DistanceEstimateImports

/-! # Gnomonic Line Cap and its supporting estimates -/

section File_GnomonicLineCap
/-  # Passing spherical square-root pruning to ordinary affine lines in a gnomonic chart -/
namespace Erdos1083.GnomonicLineCap
open Module MvPolynomial
private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev V (d : ℕ) := Fin d → ℝ
noncomputable def site {d : ℕ} (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) (p : E (d+1)) : V d :=
  ((R p) 0)⁻¹ • (fun i ↦ (R p) i.succ)
theorem inverse_line {d : ℕ} (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) (a b : V d) :
    ∃ U : Submodule ℝ (E (d+1)), finrank ℝ U ≤ 2 ∧ ∀ p : E (d+1), (R p) 0 ≠ 0 →
      (∃ t : ℝ, site R p = b + t • a) → p ∈ U := by
  classical
  let o : E (d+1) := R.symm (WithLp.toLp 2 (Fin.cons 1 b))
  let u : E (d+1) := R.symm (WithLp.toLp 2 (Fin.cons 0 a))
  let S : Finset (E (d+1)) := {o,u}
  let U : Submodule ℝ (E (d+1)) := Submodule.span ℝ (↑S : Set (E (d+1)))
  refine ⟨U, (finrank_span_finset_le_card S).trans Finset.card_le_two, ?_⟩
  rintro p hp ⟨t,ht⟩
  let c := (R p) 0
  have hev : c • o + (c*t) • u = p := by
    apply R.injective; rw [map_add,map_smul,map_smul]
    simp only [o,u,LinearIsometryEquiv.apply_symm_apply]
    apply (WithLp.ofLp_injective 2); ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [c,PiLp.add_apply,PiLp.smul_apply]
    · simp only [PiLp.add_apply,PiLp.smul_apply,Fin.cons_succ,smul_eq_mul]
      have e := congrFun ht j
      change c⁻¹ * (R p) j.succ = b j + t * a j at e
      field_simp [show c ≠ 0 from hp] at e
      linarith
  rw [← hev]
  exact U.add_mem (U.smul_mem c (Submodule.subset_span (show o ∈ S by simp [S])))
    (U.smul_mem (c*t) (Submodule.subset_span (show u ∈ S by simp [S])))
open Classical in
theorem incidence_le {d : ℕ} (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) (Q : Finset (E (d+1))) {M : ℕ}
    (hchart : ∀ q ∈ Q, (R q) 0 ≠ 0)
    (hcap : ∀ U : Submodule ℝ (E (d+1)), finrank ℝ U ≤ 2 → (Q.filter (· ∈ U)).card ≤ M)
    (a b : V d) : (Q.filter fun p ↦ ∃ t : ℝ, site R p = b + t • a).card ≤ M := by
  classical
  obtain ⟨U,hU,hmem⟩ := inverse_line R a b
  refine (Finset.card_mono ?_).trans (hcap U hU)
  intro x hx
  obtain ⟨hq,he⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hq,hmem x (hchart x hq) he⟩
end Erdos1083.GnomonicLineCap
end File_GnomonicLineCap

