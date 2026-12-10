import FormalConjecturesUtil

/-! # Passing spherical square-root pruning to ordinary affine lines in a gnomonic chart -/
namespace Erdos1083.GnomonicLineCap
open Module MvPolynomial

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev V (d : ℕ) := Fin d → ℝ

/-- The tail coordinates of `R p`, normalized so that the zeroth coordinate is one. -/
noncomputable def site {d : ℕ} (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) (p : E (d+1)) : V d :=
  ((R p) 0)⁻¹ • (fun i ↦ (R p) i.succ)

/-- The entire inverse image of any affine line on the affine chart lies in a single
at-most-two-dimensional linear plane through the origin of the ambient real space. -/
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
/-- Preserves multiplicities of points in the chart, even if antipodal points have
identical sites. No injectivity of the chart or well-definedness at `p₀=0` is needed
after the explicit finite nonzero-coordinate assumption. -/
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

/-- Degree-one field representation transfers to every specialization, with the same
real affine line for all sites. The base parameter `T` is any polynomial, e.g. the
first linear normalizing form of a curve model. -/
theorem affine_line_of_aeval {d : ℕ} {L : Type*} [Field L] [Algebra ℝ L]
    (x : Fin d → L) (T : MvPolynomial (Fin d) ℝ)
    (linear : ∀ i, ∃ A B : ℝ, x i = algebraMap ℝ L A * aeval x T + algebraMap ℝ L B) :
    ∃ a b : V d, ∀ y : V d, RingHom.ker (aeval x) ≤ RingHom.ker (aeval y : _ →ₐ[ℝ] ℝ) →
      y = b + aeval y T • a := by
  classical
  choose a b eq using linear
  refine ⟨a,b,fun y hy ↦ ?_⟩
  funext i
  have he : (X i - (C (a i)*T + C (b i)) : MvPolynomial (Fin d) ℝ) ∈ RingHom.ker (aeval x) := by
    rw [RingHom.mem_ker]; simp only [map_sub,map_add,map_mul,aeval_X,aeval_C]; rw [eq i,sub_self]
  have h := RingHom.mem_ker.mp (hy he)
  simpa only [map_sub,map_add,map_mul,aeval_X,aeval_C,Algebra.algebraMap_self_apply,
    sub_eq_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm,add_comm] using h

open Classical in
/-- Convenient input for a contracted-real prime curve whose degree-one equations are
given in its field of fractions. All sites tested against the full complex ideal may
be a smaller subset, by monotonicity. -/
theorem specialized_card {d : ℕ} {L : Type*} [Field L] [Algebra ℝ L]
    (x : Fin d → L) (T : MvPolynomial (Fin d) ℝ)
    (lin : ∀ i, ∃ A B : ℝ, x i = algebraMap ℝ L A * aeval x T + algebraMap ℝ L B)
    (R : E (d+1) ≃ₗᵢ[ℝ] E (d+1)) (Q : Finset (E (d+1))) {M : ℕ}
    (hchart : ∀ q ∈ Q, (R q) 0 ≠ 0)
    (hcap : ∀ U : Submodule ℝ (E (d+1)), finrank ℝ U ≤ 2 → (Q.filter (· ∈ U)).card ≤ M) :
    (Q.filter fun p ↦ RingHom.ker (aeval x : _ →ₐ[ℝ] L) ≤ RingHom.ker (aeval (site R p) : _ →ₐ[ℝ] ℝ)).card ≤ M := by
  classical
  obtain ⟨a,b,hab⟩ := affine_line_of_aeval x T lin
  refine (Finset.card_mono ?_).trans (incidence_le R Q hchart hcap a b)
  intro p hp
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hx,_,hab _ he⟩

end Erdos1083.GnomonicLineCap
