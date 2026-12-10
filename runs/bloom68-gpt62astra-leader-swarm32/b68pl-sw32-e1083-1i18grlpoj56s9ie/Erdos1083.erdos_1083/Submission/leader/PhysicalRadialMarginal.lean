import Submission.PlaneRadialMarginal
import Submission.SphereTangentPatch

/-! # Low-degree physical angular selectors for good pins in E³ and S³

The input is the endpoint chart cap and an arbitrary retained row, on which the
denominator is nonzero. Euclidean selectors are on the actual unit displacements
and spherical selectors are on the actual unit tangent directions, not on the
complexified site image. -/

noncomputable section
open MvPolynomial Finset
open scoped Classical RealInnerProductSpace

namespace Erdos1083.PhysicalRadialMarginal
open AngularFieldRank RadialForms PlaneRadialMarginal SphericalCoordinates

variable {ι α L : Type*} [Field L]

/-- On a physical Euclidean row, passing from affine ratios to actual
normalized vectors costs one degree, whether or not both signs occur. -/
theorem euclidean_of_ratios {d D : ℕ} (z : ι → E (d+1)) (hopen : ∀i, z i 0 ≠ 0)
    (h : Marginal (fun i => affineDir (z i).ofLp) D) :
    Marginal (fun i => (‖z i‖⁻¹ • z i).ofLp) (D+1) := by
  let x (i : ι) := ‖z i‖⁻¹ • z i
  let δ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d+1) => ℝ) 0
  let g (j : Fin d) := LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d+1) => ℝ) j.succ
  have hn (i) : z i ≠ 0 := fun he => hopen i (he ▸ rfl)
  have hd (i) : x i 0 ≠ 0 := mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hn i))) (hopen i)
  have hpatch (i) : patch δ g (x i).ofLp = affineDir (z i).ofLp := by
    ext j
    change (‖z i‖⁻¹ * z i 0)⁻¹ * (‖z i‖⁻¹ * z i j.succ) = z i j.succ / z i 0
    have ht := norm_ne_zero_iff.mpr (hn i)
    field_simp
  have hsq (i) : ∑ j, (x i j)^2 = 1 := by
    have h1 : ‖x i‖ = 1 := by simp [x, norm_smul, hn i]
    have he := real_inner_self_eq_norm_sq (x i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, h1] at he
    simpa [dotProduct,sq] using he
  apply marginal_of_patch (fun i => (x i).ofLp) hsq δ g hd ?_ (by simpa only [hpatch] using h)
  intro i l he
  apply same_of_full_coordinates (hsq l) (hsq i) (hd l)
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · change (x l 0)⁻¹ * (x l 0) = (x i 0)⁻¹ * (x i 0)
    simp [hd]
  · exact congrFun he k

/-- A single application works for either margin of a row of endpoint pairs.
`u` is the three-dimensional displacement in the capped coordinates; the actual
physical displacements need only occur somewhere in that list. -/
theorem euclidean (ρ : ℝ →+* L) {P : Finset α} {u : α → Fin 3 → L} {B : ℕ}
    (hc : Cap P u B) (p : E 3) (q : ι → E 3) (hopen : ∀ i, (q i-p) 0 ≠ 0)
    (hq : ∀ i, ∃ a ∈ P, u a = ρ ∘ (q i-p).ofLp) :
    Marginal (fun i => (‖q i-p‖⁻¹ • (q i-p)).ofLp) (16*(B+1)+1) := by
  apply euclidean_of_ratios (d := 2) (fun i => q i-p) hopen
  exact marginal_of_displacements ρ hc _ hopen hq

/-- The corresponding spherical consumer on the original unit tangent chart.
Its numerator and denominator in the capped coordinates are *gnomonic site
differences*, not the four homogeneous radial coordinates. -/
theorem spherical (ρ : ℝ →+* L) {P : Finset α} {u : α → Fin 3 → L} {B : ℕ}
    (hc : Cap P u B) (R : Frame 3) (p : E 4) (hp : R p 0 ≠ 0) (hu : ‖p‖ = 1)
    (q : ι → E 4) (hR : ∀ i, R (q i) 0 ≠ 0) (hr : ∀ i, residual p (q i) ≠ 0)
    (hopen : ∀ i, (site R (q i) - site R p) 0 ≠ 0)
    (hq : ∀ i, ∃ a ∈ P, u a = ρ ∘ (site R (q i) - site R p)) :
    Marginal (fun i => (radial p (q i)).ofLp) (16*(B+1)+1) := by
  apply radial_marginal_of_ratios (d := 2) R p hp hu q hR hr hopen
  exact marginal_of_displacements ρ hc (fun i => site R (q i) - site R p) hopen hq

/-- Good pin, retained Euclidean subrow, with an endpoint-tagged cap as in
`simultaneous_chart_bound`. The tags in the requested row are arbitrary. -/
theorem euclidean_row (ρ : ℝ →+* L) {P : Finset (E 3)} (p : E 3) {B : ℕ}
    (hc : Cap P (fun q => ρ ∘ (q-p).ofLp) B) (q : ι → E 3)
    (hq : ∀ i, q i ∈ P) (hopen : ∀ i, (q i-p) 0 ≠ 0) :
    Marginal (fun i => (‖q i-p‖⁻¹ • (q i-p)).ofLp) (16*(B+1)+1) :=
  euclidean ρ hc p q hopen (fun i => ⟨q i,hq i,rfl⟩)

/-- Spherical retained subrow, with the regularity predicates of the spherical
physical rank theorem. No residual or tangent injectivity hypotheses to supply. -/
theorem spherical_row (ρ : ℝ →+* L) {P : Finset (E 4)} (hu : UnitCloud P)
    (hn : NoAntipodes P) {R : Frame 3} (hR : Good R P) {p : E 4} (hp : p ∈ P) {B : ℕ}
    (hc : Cap P (fun q => ρ ∘ (site R q - site R p)) B) (q : ι → E 4)
    (hq : ∀ i, q i ∈ P) (hopen : ∀ i, (site R (q i) - site R p) 0 ≠ 0) :
    Marginal (fun i => (radial p (q i)).ofLp) (16*(B+1)+1) := by
  apply spherical ρ hc R p (hR.site p hp) (hu p hp) q (fun i => hR.site _ (hq i)) ?_ hopen
    (fun i => ⟨q i,hq i,rfl⟩)
  intro i
  apply residual_ne_zero hu hn hp (hq i)
  rintro rfl
  simpa using hopen i

/-- Site differences taken after embedding the two endpoints, as in the
`RadialScope`/`finite_radial` chart cap. -/
theorem sub_maps (ρ : ℝ →+* L) (b a : Fin 3 → ℝ) :
    (ρ ∘ b) - (ρ ∘ a) = ρ ∘ (b-a) := funext fun j => (map_sub ρ (b j) (a j)).symm

/-- Capped complex (or other extension-field) rows in exactly the chart used to
select physical E³ edges. Nonzero pivots are checked in the capped field. -/
theorem euclidean_kept (ρ : ℝ →+* L) {P : Finset (E 3)} (p : E 3) {B : ℕ}
    (hc : Cap P (fun x => (ρ ∘ x.ofLp) - (ρ ∘ p.ofLp)) B) (q : ι → E 3)
    (hq : ∀ i, q i ∈ P) (hopen : ∀ i, ρ (q i 0) - ρ (p 0) ≠ 0) :
    Marginal (fun i => (‖q i-p‖⁻¹ • (q i-p)).ofLp) (16*(B+1)+1) := by
  apply euclidean ρ hc p q ?_ (fun i => ⟨q i,hq i,sub_maps ρ (q i).ofLp p.ofLp⟩)
  intro i
  change (q i 0 - p 0) ≠ 0
  simpa only [← map_sub, map_ne_zero] using hopen i

/-- Same-form consumer in S³; the extension-field cap is on gnomonic sites,
while the conclusion is on the unmodified physical four-coordinate tangents. -/
theorem spherical_kept (ρ : ℝ →+* L) {P : Finset (E 4)} (hu : UnitCloud P)
    (hn : NoAntipodes P) {R : Frame 3} (hR : Good R P) {p : E 4} (hp : p ∈ P) {B : ℕ}
    (hc : Cap P (fun x => (ρ ∘ site R x) - (ρ ∘ site R p)) B) (q : ι → E 4)
    (hq : ∀ i, q i ∈ P) (hopen : ∀ i, ρ (site R (q i) 0) - ρ (site R p 0) ≠ 0) :
    Marginal (fun i => (radial p (q i)).ofLp) (16*(B+1)+1) := by
  apply spherical_row ρ hu hn hR hp (fun f hf => ?_) q hq
  · intro i
    change site R (q i) 0 - site R p 0 ≠ 0
    simpa only [← map_sub, map_ne_zero] using hopen i
  · simpa only [sub_maps] using hc f hf

end Erdos1083.PhysicalRadialMarginal
