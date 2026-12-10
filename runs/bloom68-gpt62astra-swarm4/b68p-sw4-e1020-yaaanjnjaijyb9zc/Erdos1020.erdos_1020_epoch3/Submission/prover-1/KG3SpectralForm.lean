import Submission.KG3SpectralSpaces

/-! # Orthogonal decomposition of the Kneser quadratic form

Work with the normalized Euclidean inner product, so the resulting
quadratic forms are precisely the `dot` of `KG3Base`. The induction splits
off the highest orthogonal layer and uses its exact eigenvalue.
-/
namespace K3Flags.Johnson
open Finset
noncomputable section
variable {n r j : ℕ}

def form (x y : E n r) : ℝ := inner ℝ x y / (n.choose r : ℝ)

lemma form_dot (x y : E n r) : form x y = dot x.ofLp y.ofLp := by
  simp only [form, dot, mean, PiLp.inner_apply, Real.inner_apply]

lemma form_comm (x y : E n r) : form x y = form y x := by
  rw [form, real_inner_comm, ← form]

lemma form_nonneg (x : E n r) : 0 ≤ form x x :=
  div_nonneg real_inner_self_nonneg (Nat.cast_nonneg _)

@[simp] lemma form_add_left (x y z : E n r) : form (x+y) z = form x z + form y z := by
  simp only [form, inner_add_left, add_div]

@[simp] lemma form_add_right (x y z : E n r) : form x (y+z) = form x y + form x z := by
  simp only [form, inner_add_right, add_div]

@[simp] lemma form_sub_left (x y z : E n r) : form (x-y) z = form x z - form y z := by
  simp only [form, inner_sub_left, sub_div]

@[simp] lemma form_sub_right (x y z : E n r) : form x (y-z) = form x y - form x z := by
  simp only [form, inner_sub_right, sub_div]

@[simp] lemma form_smul_left (c : ℝ) (x y : E n r) : form (c • x) y = c * form x y := by
  simp [form, inner_smul_left, mul_div_assoc]

@[simp] lemma form_smul_right (x : E n r) (c : ℝ) (y : E n r) : form x (c • y) = c * form x y := by
  simp only [form, inner_smul_right, mul_div_assoc]

@[simp] lemma form_sum_left {ι : Type*} (s : Finset ι) (v : ι → E n r) (x : E n r) :
    form (∑ i ∈ s, v i) x = ∑ i ∈ s, form (v i) x := by
  simp only [form, sum_inner, sum_div]

@[simp] lemma form_sum_right {ι : Type*} (x : E n r) (s : Finset ι) (v : ι → E n r) :
    form x (∑ i ∈ s, v i) = ∑ i ∈ s, form x (v i) := by
  simp only [form, inner_sum, sum_div]

lemma form_symmetric (x y : E n r) : form (op n r x) y = form x (op n r y) := by
  rw [form, op_symmetric x y, ← form]

lemma form_zero_of_orthogonal {V : Submodule ℝ (E n r)} {x y : E n r} (hx : x ∈ V) (hy : y ∈ Vᗮ) :
    form x y = 0 := by rw [form, Submodule.inner_right_of_mem_orthogonal hx hy, zero_div]

/-- Pythagoras for both the norm squared and the Kneser quadratic form. -/
lemma split_forms (hj : j ≤ r) {x y : E n r} (hx : x ∈ space n r j) (hy : y ∈ (space n r j)ᗮ) :
    form (x+y) (x+y) = form x x + form y y ∧
    form (x+y) (op n r (x+y)) = form x (op n r x) + form y (op n r y) := by
  have hxy := form_zero_of_orthogonal hx hy
  have hyx := (form_comm y x).trans hxy
  have hk := form_zero_of_orthogonal (op_mem hj hx) hy
  have hk₁ := (form_symmetric x y).symm.trans hk
  have hk₂ := (form_comm y (op n r x)).trans hk
  simp [hxy, hyx, hk₁, hk₂]

/-- Bounds on the higher eigenvalues imply the corresponding Rayleigh bounds on
    the orthogonal complement of the first `k` degrees. -/
theorem rayleigh_tail {k : ℕ} (hk : k ≤ r) {lo hi : ℝ}
    (bounds : ∀ j, k < j → j ≤ r → lo ≤ eigen n r j ∧ eigen n r j ≤ hi)
    (x : E n r) (hx : x ∈ (space n r k)ᗮ) :
    lo * form x x ≤ form x (op n r x) ∧ form x (op n r x) ≤ hi * form x x := by
  suffices h : ∀ j, k ≤ j → j ≤ r → ∀ v ∈ space n r j, v ∈ (space n r k)ᗮ →
      lo * form v v ≤ form v (op n r v) ∧ form v (op n r v) ≤ hi * form v v from
    h r hk le_rfl x (mem_space_rank x) hx
  intro j hkj
  induction j, hkj using Nat.le_induction with
  | base =>
    intro _ v hv ho
    have he : v = 0 := inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hv ho)
    simp [he, form]
  | succ j hkj ih =>
    intro hj v hv ho
    obtain ⟨y,hy,z,hz,he⟩ := (space n r j).exists_add_mem_mem_orthogonal v
    have hzo := Submodule.orthogonal_le (space_mono hkj) hz
    have hyo : y ∈ (space n r k)ᗮ := by
      simpa [he] using (space n r k)ᗮ.sub_mem ho hzo
    have hzs : z ∈ space n r (j+1) := by
      simpa [he] using (space n r (j+1)).sub_mem hv (space_mono (Nat.le_succ j) hy)
    obtain ⟨hyL,hyU⟩ := ih (by omega) y hy hyo
    obtain ⟨hs,hq⟩ := split_forms (by omega) hy hz
    rw [he, hs, hq, op_on_layer hj hzs hz, form_smul_right]
    obtain ⟨hL,hU⟩ := bounds (j+1) (by omega) hj
    constructor
    · linarith only [hyL, mul_le_mul_of_nonneg_right hL (form_nonneg z)]
    · linarith only [hyU, mul_le_mul_of_nonneg_right hU (form_nonneg z)]

end
end K3Flags.Johnson
