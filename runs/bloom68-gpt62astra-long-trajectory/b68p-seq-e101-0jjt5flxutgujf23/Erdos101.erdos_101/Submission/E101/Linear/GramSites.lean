import Mathlib
import Submission.E101.Linear.GramRows

/-!
# Four triple equations at a labelled affine incidence

Roles are `Fin 4`. Row `o` omits role `o` and uses the other three in increasing
order. A site embeds its roles into the *common* set of wire names. At a true
incidence this matrix differentiates the actual determinants, and its kernel
is exactly the space of profiles affine in the four incident velocities.
-/

namespace E101.Gram

open Finset Matrix

noncomputable section

/-- Cofactors of the height column of the four triples `(1,v,h)`. -/
def tripleWeights (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, v 3 - v 2, v 1 - v 3, v 2 - v 1;
     v 3 - v 2, 0, v 0 - v 3, v 2 - v 0;
     v 3 - v 1, v 0 - v 3, 0, v 1 - v 0;
     v 2 - v 1, v 0 - v 2, v 1 - v 0, 0]

/-- The actual `3 × 3` incidence minor omitting `o`. -/
def tripleDet (v h : Fin 4 → ℝ) (o : Fin 4) : ℝ :=
  (!![1, v (o.succAbove 0), h (o.succAbove 0);
      1, v (o.succAbove 1), h (o.succAbove 1);
      1, v (o.succAbove 2), h (o.succAbove 2)] : Matrix (Fin 3) (Fin 3) ℝ).det

theorem tripleDet_eq (v h : Fin 4 → ℝ) (o : Fin 4) :
    tripleDet v h o = (tripleWeights v *ᵥ h) o := by
  fin_cases o <;> simp [tripleDet, det_fin_three, tripleWeights, mulVec, dotProduct,
    Fin.sum_univ_four, Fin.succAbove] <;> ring

private lemma tripleDet_deriv (v h a k : Fin 4 → ℝ) (y t : ℝ)
    (hh : ∀ i, h i = y - v i * t) (o : Fin 4) :
    HasDerivAt (fun z : ℝ => tripleDet (fun i => v i + z * a i) (fun i => h i + z * k i) o)
      ((tripleWeights v *ᵥ fun i => k i + t * a i) o) 0 := by
  let F := (tripleWeights v *ᵥ fun i => k i + t * a i) o
  let G := (tripleWeights a *ᵥ k) o
  have hpoly (z : ℝ) : tripleDet (fun i => v i + z * a i) (fun i => h i + z * k i) o =
      z * F + z ^ 2 * G := by
    rw [tripleDet_eq]
    fin_cases o <;> simp [F, G, tripleWeights, mulVec, dotProduct, Fin.sum_univ_four, hh] <;> ring
  simp_rw [hpoly]
  simpa [Pi.add_def, F] using! (((hasDerivAt_id (0 : ℝ)).mul_const F).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const G))

private lemma weights_kill_affine (v : Fin 4 → ℝ) (b a : ℝ) :
    tripleWeights v *ᵥ (fun j => b + a * v j) = 0 := by
  funext o; fin_cases o <;> simp [tripleWeights, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Two distinct base velocities suffice for the interpolation interpretation. -/
theorem tripleWeights_kernel_iff (v m : Fin 4 → ℝ) (hv : v 0 ≠ v 1) :
    tripleWeights v *ᵥ m = 0 ↔ ∃ b a : ℝ, ∀ j, m j = b + a * v j := by
  constructor
  · intro hm
    let a := (m 1 - m 0) / (v 1 - v 0)
    let b := m 0 - a * v 0
    let z := fun j => b + a * v j
    have ha : a * (v 1 - v 0) = m 1 - m 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr hv.symm)
    have h0 : (m - z) 0 = 0 := by change m 0 - (m 0 - a * v 0 + a * v 0) = 0; ring
    have h1 : (m - z) 1 = 0 := by change m 1 - (m 0 - a * v 0 + a * v 1) = 0; linarith only [ha]
    have hz : tripleWeights v *ᵥ (m - z) = 0 := by rw [mulVec_sub, hm, weights_kill_affine, sub_self]
    have h2 := congrFun hz 3
    have h3 := congrFun hz 2
    change m 0 - z 0 = 0 at h0
    change m 1 - z 1 = 0 at h1
    simp [mulVec, dotProduct, Fin.sum_univ_four, tripleWeights, h0, h1] at h2 h3
    have h2' := h2.resolve_left (sub_ne_zero.mpr hv.symm)
    have h3' := h3.resolve_left (sub_ne_zero.mpr hv.symm)
    refine ⟨b, a, fun j => sub_eq_zero.mp ?_⟩
    change (m - z) j = 0
    fin_cases j <;> assumption
  · rintro ⟨b, a, h⟩; rw [funext h, weights_kill_affine]

variable {σ ι : Type*} (L : σ → Fin 4 ↪ ι) (v : ι → ℝ)

/-- Put the signed coefficients in the columns for the four labels, zero elsewhere. -/
def siteWeights : Matrix (σ × Fin 4) ι ℝ := fun so =>
  Function.extend (L so.1) (tripleWeights (v ∘ L so.1) so.2) (fun _ => 0)

@[simp] theorem siteWeights_on (s : σ) (o a : Fin 4) :
    siteWeights L v (s,o) (L s a) = tripleWeights (v ∘ L s) o a :=
  (L s).injective.extend_apply _ _ _

theorem siteWeights_off (s : σ) (o : Fin 4) {i : ι} (hi : i ∉ Set.range (L s)) :
    siteWeights L v (s,o) i = 0 := Function.extend_apply' _ _ _ hi

/-- The full labelled Jacobian: four scalar rows per site, two columns per wire. -/
def fourJacobian (u : σ → ℝ) : Matrix (σ × Fin 4) (ι × Fin 2) ℝ :=
  affineRows (siteWeights L v) fun so => u so.1

variable [Fintype ι] (u : σ → ℝ) (x : ι × Fin 2 → ℝ)

/-- Action of one row on the normal motions `xᵢ₀ + uₛ xᵢ₁`. -/
theorem fourJacobian_mulVec (s : σ) (o : Fin 4) :
    (fourJacobian L v u *ᵥ x) (s,o) = (tripleWeights (v ∘ L s) *ᵥ
      (fun j => x (L s j,0) + u s * x (L s j,1))) o := by
  classical
  rw [fourJacobian, affineRows_mulVec]
  let f i := siteWeights L v (s,o) i * (x (i,0) + u s * x (i,1))
  calc
    _ = ∑ i ∈ univ.map (L s), f i := by
      apply (sum_subset (subset_univ _) ?_).symm
      intro i _ hi
      have h : i ∉ Set.range (L s) := fun ⟨a, ha⟩ => hi (mem_map.mpr ⟨a, mem_univ _, ha⟩)
      simp [siteWeights_off L v s o h]
    _ = _ := by simp [f, sum_map, mulVec, dotProduct]

/-- In a lab with `hᵢ = yₛ − vᵢ uₛ` at the observations, this is the directional
derivative of each true incidence minor, not just a matrix with the same support. -/
theorem fourJacobian_hasDerivAt (h : ι → ℝ) (s : σ) (o : Fin 4) (y : ℝ)
    (hinc : ∀ j, h (L s j) = y - v (L s j) * u s) :
    HasDerivAt (fun z : ℝ => tripleDet (fun j => v (L s j) + z * x (L s j,1))
      (fun j => h (L s j) + z * x (L s j,0)) o) ((fourJacobian L v u *ᵥ x) (s,o)) 0 := by
  rw [fourJacobian_mulVec]
  exact tripleDet_deriv _ _ _ _ y (u s) hinc o

/-- The kernel computed by the bound consists exactly of the simultaneous
extendible profiles on this table. Do not recompute it on individual fans. -/
theorem mem_ker_fourJacobian_iff (hv : ∀ s, v (L s 0) ≠ v (L s 1)) :
    x ∈ LinearMap.ker (fourJacobian L v u).mulVecLin ↔ ∀ s, ∃ b a : ℝ, ∀ j,
      x (L s j,0) + u s * x (L s j,1) = b + a * v (L s j) := by
  change fourJacobian L v u *ᵥ x = 0 ↔ _
  constructor
  · intro h s
    apply (tripleWeights_kernel_iff _ _ (hv s)).mp
    funext o
    exact (fourJacobian_mulVec L v u x s o).symm.trans (congrFun h (s,o))
  · intro h
    funext ⟨s,o⟩
    exact (fourJacobian_mulVec L v u x s o).trans
      (congrFun ((tripleWeights_kernel_iff _ _ (hv s)).mpr (h s)) o)

end

end E101.Gram
