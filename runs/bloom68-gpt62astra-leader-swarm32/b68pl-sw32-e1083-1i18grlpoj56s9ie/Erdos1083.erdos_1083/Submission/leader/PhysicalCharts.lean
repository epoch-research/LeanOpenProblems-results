import Submission.PhysicalReal

/-! # Exact physical chart rank bounds on Euclidean space and the unit sphere -/

namespace Erdos1083.PhysicalRank

open MvPolynomial Finset Module Erdos1083.BaseSupport

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def gnomonic {d : ℕ} (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) (p : E (d+1)) : Fin d → ℝ :=
  ((R p) 0)⁻¹ • fun i ↦ (R p) i.succ

lemma gnomonic_eq_or_neg {d : ℕ} (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) {p q : E (d+1)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hp' : (R p) 0 ≠ 0) (hq' : (R q) 0 ≠ 0)
    (he : gnomonic R p = gnomonic R q) : p = q ∨ p = -q := by
  let t := (R p) 0 / (R q) 0
  have ht : R p = t • R q := by
    apply PiLp.ext
    intro i; induction i using Fin.cases with
    | zero => change _ = ((R p) 0 / (R q) 0) * _; field_simp; rfl
    | succ j =>
      have := congrFun he j
      change ((R p) 0)⁻¹ * (R p) j.succ = ((R q) 0)⁻¹ * (R q) j.succ at this
      change _ = ((R p) 0 / (R q) 0) * (R q) j.succ
      field_simp at this ⊢; nlinarith
  have hn := congrArg norm ht
  rw [norm_smul, R.norm_map, R.norm_map, hp, hq, Real.norm_eq_abs, mul_one] at hn
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hn.symm with h|h
  · exact Or.inl (R.injective (by simpa [h] using ht))
  · exact Or.inr (R.injective (by simpa [h] using ht))

theorem euclidean_rank {d : ℕ} (L : Type*) [Field L] [Algebra ℝ L]
    (P T : Finset (E d)) (hTP : T ⊆ P) {D k C : ℕ} {B : ℝ}
    (hD : 0 < D) (hk : 0 < k) (hB : B ≤ (k : ℝ)*D) (hsize : T.card ≤ 2*k*D^2)
    (hcurve : RealCurveCap L (fun a : E d ↦ a.ofLp) P B)
    (hu : ∀ Q : Ideal (MvPolynomial (Fin d) L), Q.IsPrime → Erdos1083.Affine.Upper Q (Erdos1083.Affine.degree Q))
    (hslice : SliceBound L (Fin d) D C) :
    T.card ≤ (rankConstant d C * k) *
      finrank ℝ (Submodule.span ℝ ((fun a : E d ↦ row D a.ofLp) '' (T : Set (E d)))) := by
  classical
  have hf (a : E d) (_ : a ∈ P) : (sites (fun p : E d ↦ p.ofLp) P (pointIdeal a.ofLp)).card ≤ 2 := by
    apply (le_trans · (by decide : 1 ≤ 2))
    apply card_le_one.mpr
    intro x hx y hy
    have h1 := eq_of_pointIdeal_le (mem_sites.mp hx).2
    have h2 := eq_of_pointIdeal_le (mem_sites.mp hy).2
    exact WithLp.ext_iff _ |>.mpr (h1.symm.trans h2)
  simpa only [Fintype.card_fin] using rank_real L _ P T hTP hD hk hB hsize hcurve hf hu hslice

/-- All charts that miss infinity on the cloud work. Both hemispheres may be present;
antipodal labels never introduce more than two copies of a projective coordinate. -/
theorem gnomonic_rank {d : ℕ} (L : Type*) [Field L] [Algebra ℝ L]
    (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) (P T : Finset (E (d+1)))
    (hP : ∀ p ∈ P, ‖p‖ = 1) (hR : ∀ p ∈ P, (R p) 0 ≠ 0) (hTP : T ⊆ P)
    {D k C : ℕ} {B : ℝ} (hD : 0 < D) (hk : 0 < k) (hB : B ≤ (k : ℝ)*D) (hsize : T.card ≤ 2*k*D^2)
    (hcurve : RealCurveCap L (gnomonic R) P B)
    (hu : ∀ Q : Ideal (MvPolynomial (Fin d) L), Q.IsPrime → Erdos1083.Affine.Upper Q (Erdos1083.Affine.degree Q))
    (hslice : SliceBound L (Fin d) D C) :
    T.card ≤ (rankConstant d C * k) *
      finrank ℝ (Submodule.span ℝ ((fun a ↦ row D (gnomonic R a)) '' (T : Set (E (d+1))))) := by
  classical
  have hf (a) (ha : a ∈ P) : (sites (gnomonic R) P (pointIdeal (gnomonic R a))).card ≤ 2 := by
    have hs : sites (gnomonic R) P (pointIdeal (gnomonic R a)) ⊆ ({a,-a} : Finset _) := by
      intro b hb
      obtain ⟨hp,he⟩ := mem_sites.mp hb
      rcases gnomonic_eq_or_neg R (hP _ hp) (hP _ ha) (hR _ hp) (hR _ ha) (eq_of_pointIdeal_le he).symm with rfl|rfl <;> simp
    exact (card_le_card hs).trans ((card_insert_le a {-a}).trans (by simp))
  simpa only [Fintype.card_fin] using rank_real L _ P T hTP hD hk hB hsize hcurve hf hu hslice

end Erdos1083.PhysicalRank
