import Submission.GMSpatialData

/-! # Conformal changes of variables on the spatial grid

Factor multiplication by a complex number into two affine changes of one
coordinate at a time, after a possible quarter-turn of the input grid. The
one-dimensional estimates use integrals only to compare two finite sums.
-/

noncomputable section
namespace E773.GM
open Filter Finset

private def mesh (n : ℕ) (t : ℤ) : ℝ := (t : ℝ) / n

/-- Error in the left sample on a cell of length `a/n`, scaled by `n`. -/
private lemma cell_bound {n : ℕ} (hn : 0 < n) {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    {f : ℝ → ℂ} (hc : Continuous f) (hf : ∀ x y, ‖f x - f y‖ ≤ L * |x-y|)
    {x y : ℝ} (hd : y-x = a / n) :
    ‖(a : ℂ) * f x - n * (∫ t in x..y, f t)‖ ≤ L * a^2 / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hxy : x ≤ y := sub_nonneg.mp (hd.symm ▸ (by positivity : 0 ≤ a / n))
  have h : ‖∫ t in x..y, f x - f t‖ ≤ L * (a/n) * |y-x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hxy] at ht
    refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht.1), ← hd]
    exact sub_le_sub_right ht.2 x
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, Complex.real_smul, hd, abs_of_pos (by positivity)] at h
  calc
    _ = ‖(n : ℂ) * (((a/n : ℝ) : ℂ) * f x - ∫ t in x..y, f t)‖ := by
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Complex.ofReal_div, Complex.ofReal_natCast, mul_sub, ← mul_assoc,
        mul_div_cancel₀ _ hnC]
    _ ≤ (n : ℝ) * (L * (a/n) * (a/n)) := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left h hn'.le
    _ = _ := by field_simp

/-- Affine meshes with the support in their interior approximate the same
integral. The support condition is in the *input* coordinate. -/
private lemma mesh_integral {n : ℕ} (hn : 0 < n) {a b L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    {f : ℝ → ℂ} (hf : ∀ x y, ‖f x - f y‖ ≤ L * |x-y|)
    (hs : ∀ t, f (a*t+b) ≠ 0 → |t| ≤ 3) :
    ‖(a : ℂ) * ∑ t ∈ bs (20*n), f (a * mesh n t + b) - n * (∫ x, f x)‖ ≤
      40 * L * a^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : Continuous f := by
    apply LipschitzWith.continuous (K := ⟨L,hL⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    exact hf x y
  have hi := hc.intervalIntegrable (μ := MeasureTheory.volume)
  let m := 20*n
  let p (t : ℤ) := a * mesh n t + b
  let F (t : ℤ) := (n : ℂ) * (∫ x in 0..p t, f x)
  have hpos : mesh n m = 20 := by
    unfold mesh m
    push_cast
    field_simp
  have hneg : mesh n (-(m : ℤ)) = -20 := by
    rw [mesh, Int.cast_neg, neg_div, ← mesh, hpos]
  have htop : f (p m) = 0 := by
    by_contra h
    have ht := hs (mesh n m) h
    norm_num [hpos] at ht
  have hsub : Function.support f ⊆ Set.Ioc (p (-(m : ℤ))) (p m) := by
    intro x hx
    have he : a * ((x-b)/a) + b = x := by field_simp; ring
    obtain ⟨hl,hu⟩ := abs_le.mp (hs ((x-b)/a) (by rw [he]; exact hx))
    change a * mesh n (-(m : ℤ)) + b < x ∧ x ≤ a * mesh n m + b
    rw [hneg, hpos, ← he]
    constructor
    · gcongr; linarith
    · gcongr; linarith
  have hsum : ∑ t ∈ Ico (-(m : ℤ)) m, (F (t+1) - F t) = n * (∫ x, f x) := by
    have ht := sum_Ico_int_sub m F
    rw [sum_sub_distrib] at ht
    rw [sum_sub_distrib, ← neg_sub, ht, neg_sub]
    unfold F
    rw [← mul_sub, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _),
      intervalIntegral.integral_eq_integral_of_support_subset hsub]
  change ‖(a : ℂ) * ∑ t ∈ Icc (-(m : ℤ)) m, f (p t) - _‖ ≤ _
  rw [← sum_Ico_add_eq_sum_Icc (by omega : -(m : ℤ) ≤ m), htop, add_zero,
    ← hsum, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _t ∈ Ico (-(m : ℤ)) m, L * a^2 / n := by
      apply norm_sum_le_of_le
      intro t _
      unfold F
      rw [← mul_sub, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
      apply cell_bound hn ha hL hc hf
      unfold p mesh
      push_cast
      ring
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Int.card_Ico, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by omega)]
      unfold m
      push_cast
      field_simp
      ring

private lemma change_mesh {n : ℕ} (hn : 0 < n) {L Z a b : ℝ} (hL : 0 ≤ L) (hZ : 1 ≤ Z)
    (ha : 0 < a) (hu : a ≤ 2*Z) {f : ℝ → ℂ}
    (hf : ∀ x y, ‖f x - f y‖ ≤ 2*L * |x-y|)
    (hs : ∀ t, f (a*t+b) ≠ 0 → |t| ≤ 3) (hs' : ∀ t, f t ≠ 0 → |t| ≤ 3) :
    ‖(a : ℂ) * ∑ t ∈ bs (20*n), f (a * mesh n t + b) - ∑ t ∈ bs (20*n), f (mesh n t)‖ ≤
      400 * L * Z^2 := by
  have hl := mesh_integral hn ha (by positivity) hf hs
  have hr := mesh_integral (a := 1) (b := 0) hn zero_lt_one (by positivity) hf (by simpa)
  simp only [one_mul, add_zero, Complex.ofReal_one, one_pow, mul_one] at hr
  rw [norm_sub_rev] at hr
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hl hr).trans ?_)
  have hz0 : 0 ≤ Z := by linarith
  calc
    _ ≤ 40 * (2*L) * (2*Z)^2 + 40 * (2*L) * Z^2 := by
      exact add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hZ))
    _ = _ := by ring

open Complex (I)

private def pt (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

private lemma plane_pt (n : ℕ) (u v : ℤ) :
    plane n (u,v) = pt (mesh n u) (mesh n v) := by
  simp only [plane, emb, pt, mesh, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_natCast]
  ring

private lemma on_disk {K L x y : ℝ} {f : ℂ → ℂ} (hf : Reg K L f) (h : f (pt x y) ≠ 0) :
    |x| ≤ 3 ∧ |y| ≤ 3 := by
  have hp : ‖pt x y‖ ≤ 3 := le_of_not_gt fun h' => h (hf.2.2 _ h')
  constructor
  · simpa [pt] using (Complex.abs_re_le_norm _).trans hp
  · simpa [pt] using (Complex.abs_im_le_norm _).trans hp

private lemma in_disk {K L x y : ℝ} {f : ℂ → ℂ} (hf : Reg K L f)
    {z : ℂ} (hz : 1 ≤ ‖z‖) (h : f (z * pt x y) ≠ 0) : |x| ≤ 3 ∧ |y| ≤ 3 := by
  have hp : ‖z * pt x y‖ ≤ 3 := le_of_not_gt fun h' => h (hf.2.2 _ h')
  rw [norm_mul] at hp
  have hxy := (le_mul_of_one_le_left (norm_nonneg _) hz).trans hp
  constructor
  · simpa [pt] using (Complex.abs_re_le_norm _).trans hxy
  · simpa [pt] using (Complex.abs_im_le_norm _).trans hxy

/- For `z = c + id`, `c > 0`, the first affine map replaces `u` by
`x = cu - dy`.  The other replaces `y` by `(|z|² / c)y + (d/c)x`. -/
private def height (z : ℂ) : ℝ := ‖z‖^2 / z.re

private def shear (z : ℂ) (x y : ℝ) : ℂ := pt x (height z * y + z.im / z.re * x)

private lemma shear_eval {z : ℂ} (hc : 0 < z.re) (u y : ℝ) :
    shear z (z.re * u + -(z.im * y)) y = z * pt u y := by
  apply Complex.ext <;> simp [shear, pt, height, Complex.sq_norm, Complex.normSq_apply] <;>
    field_simp <;> ring

private lemma shear_inv {z : ℂ} (hc : 0 < z.re) (x y : ℝ) :
    shear z x y = z * pt ((x + z.im*y) / z.re) y := by
  rw [← shear_eval hc, mul_div_cancel₀ _ hc.ne', add_neg_cancel_right]

private lemma shear_lip {z : ℂ} (hc : 0 < z.re) (ho : |z.im| ≤ z.re) (x u y : ℝ) :
    ‖shear z x y - shear z u y‖ ≤ 2 * |x-u| := by
  have hp : |z.im / z.re| ≤ 1 := by
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc, one_mul]
    exact ho
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp [shear, pt, ← mul_sub, abs_mul, two_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hp

private lemma horizontal {n : ℕ} (hn : 0 < n) {K L : ℝ} (hL : 0 ≤ L)
    {f : ℂ → ℂ} (hf : Reg K L f) {z : ℂ} (hz : 1 ≤ ‖z‖) (hc : 0 < z.re)
    (ho : |z.im| ≤ z.re) (y : ℝ) :
    ‖(z.re : ℂ) * ∑ i ∈ bs (20*n), f (z * pt (mesh n i) y) -
      ∑ i ∈ bs (20*n), f (shear z (mesh n i) y)‖ ≤ 400 * L * ‖z‖^2 := by
  have hu : z.re ≤ 2*‖z‖ := by linarith [Complex.re_le_norm z]
  have h := change_mesh hn hL hz hc hu (b := -(z.im*y)) (f := fun x => f (shear z x y))
  simp only [shear_eval hc] at h
  apply h
  · intro x u
    refine (hf.2.1 _ _).trans ?_
    rw [mul_comm 2 L, mul_assoc]
    exact mul_le_mul_of_nonneg_left (shear_lip hc ho x u y) hL
  · exact fun t ht => (in_disk hf hz ht).1
  · exact fun t ht => (on_disk hf ht).1

private lemma vertical {n : ℕ} (hn : 0 < n) {K L : ℝ} (hL : 0 ≤ L)
    {f : ℂ → ℂ} (hf : Reg K L f) {z : ℂ} (hz : 1 ≤ ‖z‖) (hc : 0 < z.re)
    (hu : height z ≤ 2*‖z‖) (x : ℝ) :
    ‖(height z : ℂ) * ∑ i ∈ bs (20*n), f (shear z x (mesh n i)) -
      ∑ i ∈ bs (20*n), f (pt x (mesh n i))‖ ≤ 400 * L * ‖z‖^2 := by
  have hp : 0 < height z := div_pos (pow_pos (by linarith : 0 < ‖z‖) _) hc
  refine change_mesh hn hL hz hp hu (f := fun y => f (pt x y)) (b := z.im / z.re * x) ?_ ?_ ?_
  · intro t u
    have ht : ‖pt x t - pt x u‖ ≤ |t-u| := by
      simpa [pt] using Complex.norm_le_abs_re_add_abs_im (pt x t - pt x u)
    exact (hf.2.1 _ _).trans (mul_le_mul (by linarith) ht (norm_nonneg _) (by positivity))
  · intro t h
    change f (shear z x t) ≠ 0 at h
    rw [shear_inv hc] at h
    exact (in_disk hf hz h).2
  · exact fun t ht => (on_disk hf ht).2

/-- Add bounds on complete rows (or columns) with grid normalization. -/
private lemma rows_bound {n : ℕ} (hn : 0 < n) {F G : ℤ → ℤ → ℂ} {c : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i, ‖c * ∑ j ∈ bs (20*n), F i j - ∑ j ∈ bs (20*n), G i j‖ ≤ B) :
    ‖c * (((n : ℂ)^2)⁻¹ * ∑ i ∈ bs (20*n), ∑ j ∈ bs (20*n), F i j) -
      ((n : ℂ)^2)⁻¹ * ∑ i ∈ bs (20*n), ∑ j ∈ bs (20*n), G i j‖ ≤ 60 * B / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [mul_left_comm, ← mul_sub, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ((n : ℝ)^2)⁻¹ * ∑ _i ∈ bs (20*n), B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact norm_sum_le_of_le _ fun i _ => h i
    _ ≤ ((n : ℝ)^2)⁻¹ * (60 * n * B) := by
      rw [sum_const, nsmul_eq_mul, card_bs]
      push_cast
      gcongr
      linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
    _ = _ := by field_simp

/-- Compare along the two axes in succession. The product of mesh factors
`z.re` and `height z` gives exactly the conformal Jacobian. -/
private lemma oriented_bound {n : ℕ} (hn : 0 < n) {K L : ℝ} (hL : 0 ≤ L)
    {f : ℂ → ℂ} (hf : Reg K L f) {z : ℂ} (hz : 1 ≤ ‖z‖) (ho : |z.im| ≤ z.re) :
    ‖(‖z‖ : ℂ)^2 * grid n (fun x => f (z*x)) - grid n f‖ ≤ 72000 * L * ‖z‖^3 / n := by
  have hr : ‖z‖ ≤ 2*z.re := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg ((abs_nonneg _).trans ho)] at h
    linarith
  have hc : 0 < z.re := by linarith
  have hu : height z ≤ 2*‖z‖ := by
    rw [height, div_le_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left hr (norm_nonneg z)]
  have hp : 0 < height z := div_pos (pow_pos (by linarith : 0 < ‖z‖) _) hc
  have he : (‖z‖ : ℂ)^2 = (height z : ℂ) * (z.re : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, height, div_mul_cancel₀ _ hc.ne']
  let g : Field2 := fun p => f (shear z (mesh n p.1) (mesh n p.2))
  let B : ℝ := 60 * (400 * L * ‖z‖^2) / n
  have hB : 0 ≤ B := by unfold B; positivity
  have h₁ : ‖(z.re : ℂ) * grid n (fun x => f (z*x)) - lattice n g‖ ≤ B := by
    simp only [B, grid, lattice, box, sum_product_right, g, plane_pt]
    apply rows_bound hn (by positivity)
    exact fun i => horizontal hn hL hf hz hc ho (mesh n i)
  have h₂ : ‖(height z : ℂ) * lattice n g - grid n f‖ ≤ B := by
    simp only [B, grid, lattice, box, sum_product, g, plane_pt]
    apply rows_bound hn (by positivity)
    exact fun i => vertical hn hL hf hz hc hu (mesh n i)
  rw [he, mul_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((height z : ℂ) * lattice n g) _).trans ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  calc
    _ ≤ 2*‖z‖ * B + B := add_le_add (mul_le_mul hu h₁ (norm_nonneg _) (by positivity)) h₂
    _ ≤ 2*‖z‖ * B + ‖z‖ * B := add_le_add le_rfl (le_mul_of_one_le_left hB hz)
    _ = _ := by unfold B; ring

/-- Quarter-turns permute the square lattice window exactly. -/
private lemma grid_turn (n : ℕ) (f : ℂ → ℂ) : grid n (fun x => f (I*x)) = grid n f := by
  unfold grid lattice
  congr 1
  refine sum_bij' (fun p _ => turn p) (fun p _ => (p.2, -p.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simpa [turn, mem_box, mem_bs, and_comm] using hp
  · intro p hp
    simpa [mem_box, mem_bs, and_comm] using hp
  · intro p _
    simp [turn]
  · intro p _
    simp [turn]
  · intro p _
    have h : emb (turn p) = I * emb p := by
      simp only [turn, emb, Int.cast_neg, mul_add, mul_left_comm I (p.2 : ℂ), Complex.I_mul_I]
      ring
    rw [plane, plane, h, mul_div_assoc]

private lemma by_turn {P : ℂ → Prop} (ht : ∀ z, P (z*I) → P z)
    (h : ∀ z, |z.im| ≤ z.re → P z) : ∀ z, P z := by
  have h' (z : ℂ) (hz : |z.im| ≤ |z.re|) : P z := by
    rcases le_total 0 z.re with hp|hn
    · rw [abs_of_nonneg hp] at hz
      exact h z hz
    · apply ht
      apply ht
      rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
      apply h
      rw [Complex.neg_im, Complex.neg_re, abs_neg]
      rwa [abs_of_nonpos hn] at hz
  intro z
  rcases le_total |z.im| |z.re| with a|a
  · exact h' z a
  · apply ht
    apply h'
    rwa [Complex.mul_I_im, Complex.mul_I_re, abs_neg]

private lemma grid_bound {n : ℕ} (hn : 0 < n) {K L : ℝ} (hL : 0 ≤ L)
    {f : ℂ → ℂ} (hf : Reg K L f) : ∀ z : ℂ, 1 ≤ ‖z‖ →
    ‖(‖z‖ : ℂ)^2 * grid n (fun x => f (z*x)) - grid n f‖ ≤ 72000 * L * ‖z‖^3 / n := by
  apply by_turn
  · intro z hz
    have ht : grid n (fun x => f (z*I*x)) = grid n (fun x => f (z*x)) := by
      simpa only [mul_assoc] using grid_turn n (fun x => f (z*x))
    rwa [norm_mul, Complex.norm_I, mul_one, ht] at hz
  · intro z ho hz
    exact oriented_bound hn hL hf hz ho

private lemma conform_at [Scale] (d : ℕ) (hd : d+5*3 ≤ 190000)
    (z : ℕ → ℂ) (K : ℕ → ℝ) (f : ℕ → ℂ → ℂ) (hK : Mild (val K))
    (hz : ∀ᶠ i in U, 1 ≤ ‖z i‖ ∧ ‖z i‖ ≤ (R i : ℝ)^5)
    (hf : ∀ᶠ i in U, Reg (K i) (K i * (R i : ℝ)^d) (f i)) :
    Close (fun i => (‖z i‖ : ℂ)^2 * grid (N i) (fun x => f i (z i * x)))
      (fun i => grid (N i) (f i)) := by
  have ht : Tiny (rc 72000 * val K * (rH^(d+5*3) / nH)) :=
    ((mild_const 72000).mul hK).mul_tiny (tiny_rH_div_nH hd)
  apply ht.mono (vc_nonneg _)
  to_ev
  filter_upwards [hz, hf, N_pos] with i hi hfi hn
  have hk : 0 ≤ K i := (norm_nonneg _).trans (hfi.1 0)
  have hL : 0 ≤ K i * (R i : ℝ)^d := by positivity
  refine (grid_bound hn hL hfi (z i) hi.1).trans ?_
  calc
    _ ≤ 72000 * (K i * (R i : ℝ)^d) * ((R i : ℝ)^5)^3 / (N i : ℝ) := by
      gcongr
      exact hi.2
    _ = _ := by
      rw [← pow_mul, ← mul_assoc, mul_assoc (72000 * K i), ← pow_add, mul_div_assoc]

/-- Uniform spatial quadrature under a complex zoom and rotation. -/
theorem conform [Scale] : Conform := conform_at 15000 (by decide)

end E773.GM
