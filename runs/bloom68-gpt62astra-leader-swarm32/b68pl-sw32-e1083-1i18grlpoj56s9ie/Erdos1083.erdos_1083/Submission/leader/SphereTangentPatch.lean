import Submission.SphericalAngular

/-! # From gnomonic slopes to actual unit tangent marginals

At a fixed physical pin the gnomonic differential has kernel the pin line;
hence its restriction to the physical tangent is injective. This supplies the
full-coordinate condition for lifting plane affine-patch selectors of radial
lines to arbitrary unit (oriented, antipodes allowed) tangent directions.
-/

namespace Erdos1083.SphericalCoordinates
open AngularFieldRank
open scoped RealInnerProductSpace
variable {d : ℕ}

/-- The projection onto gnomonic slopes kills precisely the pin line. -/
theorem siteSlope_eq_zero_iff (R : Frame d) (p x : E (d+1)) (hp : R p 0 ≠ 0) :
    siteSlope R p x = 0 ↔ ∃ c : ℝ, x = c • p := by
  constructor
  · intro hx
    refine ⟨R x 0 / R p 0, R.injective ?_⟩
    rw [map_smul]
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change R x 0 = (R x 0 / R p 0)* R p 0; field_simp
    · have hj := congrFun hx j
      change R x j.succ - R x 0*((R p 0)⁻¹ * R p j.succ) = 0 at hj
      change R x j.succ = (R x 0 / R p 0) * R p j.succ
      rw [div_eq_mul_inv,mul_assoc]; exact sub_eq_zero.mp hj
  · rintro ⟨c,rfl⟩; rw [map_smul,siteSlope_self R p hp,smul_zero]

/-- On the tangent at a unit pin the slope map is injective, without any
arbitrary choice of tangent basis. -/
theorem siteSlope_inj_tangent (R : Frame d) (p : E (d+1)) (hu : ‖p‖=1)
    (hp : R p 0 ≠ 0) {v w : E (d+1)} (hv : ⟪p,v⟫=0) (hw : ⟪p,w⟫=0)
    (h : siteSlope R p v = siteSlope R p w) : v=w := by
  obtain ⟨c,hc⟩ := (siteSlope_eq_zero_iff R p (v-w) hp).mp (by rw [map_sub,h,sub_self])
  have ht : ⟪p,v-w⟫ = 0 := by rw [inner_sub_right,hv,hw,sub_self]
  rw [hc,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at ht
  have hz : c=0 := by simpa using ht
  exact sub_eq_zero.mp (by simpa [hz] using hc)

@[simp] theorem inner_radial_eq_zero {p : E (d+1)} (hu : ‖p‖=1) (q : E (d+1)) :
    ⟪p,radial p q⟫=0 := by
  simp [radial,residual,real_inner_smul_right,inner_sub_right,hu]

section Patch
variable {ι τ : Type*}

/-- Arbitrary linear affine-chart coordinate rows `(denominator,numerators)`.
The coordinates describe a projective point and are invariant under all nonzero
rescalings of the input. -/
noncomputable def quotientCoords (L : V d →ₗ[ℝ] (ℝ × (τ → ℝ))) (v : V d) : τ → ℝ :=
  ((L v).1)⁻¹ • (L v).2

@[simp] theorem quotientCoords_nonzero_smul (L : V d →ₗ[ℝ] (ℝ × (τ → ℝ))) (v : V d)
    {c : ℝ} (hc : c ≠ 0) : quotientCoords L (c • v) = quotientCoords L v := by
  ext j
  change ((L (c • v)).1)⁻¹ * (L (c • v)).2 j = _
  rw [map_smul]
  change (c * (L v).1)⁻¹ * (c * (L v).2 j) = ((L v).1)⁻¹ * (L v).2 j
  rw [mul_inv_rev]; field_simp

private lemma normalized_eq (L : V d →ₗ[ℝ] (ℝ × (τ → ℝ))) (hL : Function.Injective L)
    {v w : V d} (hv : (L v).1 ≠ 0) (hw : (L w).1 ≠ 0)
    (he : quotientCoords L v = quotientCoords L w) : (L v).1⁻¹ • v = (L w).1⁻¹ • w := by
  apply hL; rw [map_smul,map_smul]; apply Prod.ext _ he
  change (L v).1⁻¹*(L v).1 = (L w).1⁻¹*(L w).1
  rw [inv_mul_cancel₀ hv,inv_mul_cancel₀ hw]

/-- Actual S³ (or higher-dimensional) radial selector interface from an arbitrary
projective chart of the measured gnomonic displacements; the source points need
not be distinct and the two unit tangent signs need not be removed. -/
theorem radial_marginal_of_site_patch (R : Frame d) (p : E (d+1)) (hp : R p 0≠0)
    (hu : ‖p‖ = 1) (q : ι → E (d+1)) (hq : ∀i, R (q i) 0 ≠ 0)
    (hr : ∀i, residual p (q i) ≠ 0) (L : V d →ₗ[ℝ] (ℝ × (τ → ℝ)))
    (hL : Function.Injective L) (hden : ∀i, (L (site R (q i)-site R p)).1 ≠ 0) {D : ℕ}
    (hSites : Marginal (fun i => quotientCoords L (site R (q i) - site R p)) D) :
    Marginal (fun i => (radial p (q i)).ofLp) (D+1) := by
  let u (i : ι) := radial p (q i)
  let s (i : ι) := site R (q i) - site R p
  let z (i : ι) := siteSlope R p (u i)
  let c (i : ι) := ‖residual p (q i)‖⁻¹ * R (q i) 0
  have hspec (i) : z i = c i • s i := siteSlope_radial R p _ hp (hq i)
  have hc (i) : c i ≠ 0 := mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hr i))) (hq i)
  have hne (i) : (L (z i)).1 ≠ 0 := by rw [hspec,map_smul]; exact mul_ne_zero (hc i) (hden i)
  let e := WithLp.linearEquiv 2 ℝ (V (d+1))
  let T := (L.comp (siteSlope R p)).comp e.symm.toLinearMap
  let δ := (LinearMap.fst ℝ ℝ (τ → ℝ)).comp T
  let g (j : τ) := (LinearMap.proj j).comp ((LinearMap.snd ℝ ℝ (τ → ℝ)).comp T)
  have hpatch (i) : patch δ g (u i).ofLp = quotientCoords L (s i) := by
    change quotientCoords L (z i) = _
    rw [hspec,quotientCoords_nonzero_smul _ _ (hc i)]
  apply marginal_of_patch (fun i => (u i).ofLp) (fun i => radial_sum_sq (hr i)) δ g
    (fun i => hne i) ?_ (by simpa only [hpatch] using hSites)
  intro i l he
  change quotientCoords L (z l) = quotientCoords L (z i) at he
  have hz := normalized_eq L hL (hne l) (hne i) he
  apply same_of_full_coordinates (radial_sum_sq (hr l)) (radial_sum_sq (hr i)) (hne l)
  change e ((L (z l)).1⁻¹ • u l) = e ((L (z i)).1⁻¹ • u i)
  apply congrArg e
  apply siteSlope_inj_tangent R p hu hp
  · rw [real_inner_smul_right,inner_radial_eq_zero hu,mul_zero]
  · rw [real_inner_smul_right,inner_radial_eq_zero hu,mul_zero]
  · rw [map_smul,map_smul]; exact hz
/-- First coordinate denominator, all remaining indices as numerators. In `d=2`
these are exactly the two ordinary affine variables for directions in the
three-dimensional gnomonic site chart. -/
theorem radial_marginal_of_ratios (R : Frame (d+1)) (p : E ((d+1)+1)) (hp : R p 0≠0)
    (hu : ‖p‖ = 1) (q : ι → E ((d+1)+1)) (hq : ∀i, R (q i) 0 ≠ 0)
    (hr : ∀i, residual p (q i) ≠ 0)
    (hden : ∀i, site R (q i) 0 - site R p 0 ≠ 0) {D : ℕ}
    (hSites : Marginal (fun i (j : Fin d) => (site R (q i) j.succ - site R p j.succ) /
      (site R (q i) 0 - site R p 0)) D) :
    Marginal (fun i => (radial p (q i)).ofLp) (D+1) := by
  let e := (Fin.consLinearEquiv ℝ (fun _ : Fin (d+1) => ℝ)).symm
  apply radial_marginal_of_site_patch R p hp hu q hq hr e.toLinearMap e.injective hden
  convert hSites using 1
  ext i j
  change (site R (q i) 0 - site R p 0)⁻¹ * (site R (q i) j.succ - site R p j.succ) = _
  rw [div_eq_mul_inv,mul_comm]
end Patch
end Erdos1083.SphericalCoordinates
