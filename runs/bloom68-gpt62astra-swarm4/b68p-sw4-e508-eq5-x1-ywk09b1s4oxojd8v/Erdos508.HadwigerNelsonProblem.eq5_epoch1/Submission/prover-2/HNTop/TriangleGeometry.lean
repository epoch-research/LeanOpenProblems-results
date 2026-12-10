import Submission.HNTop.Link

/-! # Euclidean ingredients for excluding triangular clean links

`dir` always denotes an actual unit direction. All supports are closures in the plane.
The transverse-contact lemma uses a distance derivative and a robust directed lune;
it never takes the closure of a restriction of an open color to a circle.
-/

namespace HNTop.Triangle
open Set Filter
open scoped Topology ComplexConjugate

noncomputable def dir (t : ℝ) : ℂ := Circle.exp t
noncomputable def step : ℝ := Real.pi / 3

@[continuity, fun_prop] theorem dir_cont : Continuous dir := continuous_subtype_val.comp Circle.exp.continuous
@[simp] theorem dir_norm (t : ℝ) : ‖dir t‖ = 1 := (Circle.exp t).norm_coe
@[simp] theorem dir_re (t : ℝ) : (dir t).re = Real.cos t := Complex.exp_ofReal_mul_I_re _
@[simp] theorem dir_im (t : ℝ) : (dir t).im = Real.sin t := Complex.exp_ofReal_mul_I_im _
theorem step_pos : 0 < step := by dsimp [step]; positivity

theorem hex_sum (t : ℝ) : dir (t+step) + dir (t-step) = dir t := by
  apply Complex.ext <;> simp [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, step, Real.cos_pi_div_three] <;> ring

theorem norm_sum_sq (u v : ℝ) : ‖dir u + dir v‖ ^ 2 = 2 + 2 * Real.cos (u-v) := by
  rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm]
  simp [Complex.mul_re, Real.cos_sub]; ring

theorem cross_plus (t : ℝ) : Real.sin (t - (t + 2 * step)) ≠ 0 := by
  have hp := Real.pi_pos
  rw [show t - (t + 2 * step) = -(2 * step) by ring, Real.sin_neg, neg_ne_zero]
  apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne' <;> dsimp [step] <;> linarith

theorem cross_minus (t : ℝ) : Real.sin (t - (t - 2 * step)) ≠ 0 := by
  rw [show t - (t - 2 * step) = 2 * step by ring]
  apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne' <;> dsimp [step] <;> linarith [Real.pi_pos]

/-- A transverse unit neighbor of the interior of a closed color arc cannot even
belong to that same ambient closed color. `v` is the second summand, not the sum. -/
theorem arc_sum_exclusion {U : Set ℂ} (ho : IsOpen U)
    (hp : ∀ a ∈ U, ∀ b ∈ U, dist a b ≠ 1) {z : ℂ} {t v : ℝ}
    (hg : ∀ᶠ s in 𝓝 t, z + dir s ∈ closure U) (hcross : Real.sin (t-v) ≠ 0) :
    z + dir t + dir v ∉ closure U := by
  let w := z + dir t + dir v
  let a := Real.cos t + Real.cos v
  let b := Real.sin t + Real.sin v
  let f (s : ℝ) := (Real.cos s - a)^2 + (Real.sin s - b)^2
  have fd (s : ℝ) : dist (z + dir s) w ^ 2 = f s := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    simp [f, a, b, w]; ring
  have fe : f t = 1 := by simp [f, a, b]
  have der : HasStrictDerivAt f (2 * Real.sin (t-v)) t := by
    have dc : HasStrictDerivAt (fun s ↦ Real.cos s - a) (-Real.sin t) t := (Real.hasStrictDerivAt_cos t).sub_const a
    have ds : HasStrictDerivAt (fun s ↦ Real.sin s - b) (Real.cos t) t := (Real.hasStrictDerivAt_sin t).sub_const b
    dsimp [f]; simp only [pow_two]
    convert (dc.mul dc).add (ds.mul ds) using 1
    all_goals first | rfl | (simp [a, b, Real.sin_sub]; ring)
  have hm := der.map_nhds_eq (mul_ne_zero (by norm_num) hcross)
  obtain ⟨l,r,hlt,hsub⟩ := hg.exists_Ioo_subset
  have him : f '' Ioo l r ∈ 𝓝 (1 : ℝ) := by
    rw [← fe, ← hm]; exact image_mem_map (Ioo_mem_nhds hlt.1 hlt.2)
  obtain ⟨i,j,hij,hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.mp him
  obtain ⟨i',hi,hi'⟩ := exists_between hij.1
  obtain ⟨j',hj,hj'⟩ := exists_between hij.2
  obtain ⟨p, hpI, heP⟩ := hsub' (show i' ∈ Ioo i j from ⟨hi, hi'.trans hij.2⟩)
  obtain ⟨q, hqI, heQ⟩ := hsub' (show j' ∈ Ioo i j from ⟨hij.1.trans hj, hj'⟩)
  let K := (fun s : ℝ ↦ z + dir s) '' Ioo l r
  have hk : K ⊆ closure U := image_subset_iff.mpr hsub
  have hc : IsPreconnected K := isPreconnected_Ioo.image _ (by fun_prop)
  have hL : w ∈ directedLune (z+dir p) (z+dir q) := by
    have h1 := fd p; have h2 := fd q
    rw [heP] at h1; rw [heQ] at h2
    constructor <;> rw [dist_comm]
    · nlinarith [dist_nonneg (x := z+dir p) (y := w)]
    · nlinarith [dist_nonneg (x := z+dir q) (y := w)]
  intro hw
  obtain ⟨k,hL',hkU⟩ := mem_closure_iff.mp hw _ (isOpen_directedLune _ _) hL
  exact notMem_color_of_directedLune ho hp hk hc (mem_image_of_mem _ hpI) (mem_image_of_mem _ hqI)
    hL' hkU

/-- For `0<h<π/3` the two singly-perturbed sums are strictly inside and outside
the root unit circle respectively. At `h=0` they coincide by `hex_sum`. -/
theorem split_arcs (t : ℝ) {h : ℝ} (h0 : 0 < h) (h1 : h < step) :
    ‖dir (t+step) + dir (t-step-h)‖ < 1 ∧ 1 < ‖dir (t+step-h) + dir (t-step)‖ := by
  have hp := Real.pi_pos
  have hi : 2*step ∈ Icc (0:ℝ) Real.pi := by dsimp [step]; constructor <;> linarith
  have him : 2*step - h ∈ Icc (0:ℝ) Real.pi := by dsimp [step] at *; constructor <;> linarith
  have hip : 2*step + h ∈ Icc (0:ℝ) Real.pi := by dsimp [step] at *; constructor <;> linarith
  have hcos : Real.cos (2*step) = -(1/2 : ℝ) := by
    rw [show 2*step = Real.pi - Real.pi/3 by dsimp [step]; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsmall := Real.strictAntiOn_cos hi hip (lt_add_of_pos_right _ h0)
  have hbig := Real.strictAntiOn_cos him hi (sub_lt_self _ h0)
  rw [hcos] at hsmall hbig
  have s1 := norm_sum_sq (t+step) (t-step-h)
  have s2 := norm_sum_sq (t+step-h) (t-step)
  rw [show t+step - (t-step-h) = 2*step+h by ring] at s1
  rw [show t+step-h - (t-step) = 2*step-h by ring] at s2
  constructor <;> nlinarith [norm_nonneg (dir (t+step) + dir (t-step-h)),
    norm_nonneg (dir (t+step-h) + dir (t-step))]

/-- Two fixed unit circles with distinct centers `z+u,z+v` passing through `z`
have only one possible second point, `z+u+v` (including the tangent case). -/
theorem two_pins {z x u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v)
    (hp : dist x (z+u) = 1) (hq : dist x (z+v) = 1) : x = z ∨ x = z+u+v := by
  let w := x-z
  have hnorm {a : ℂ} (h : ‖a‖ = 1) : a * conj a = 1 := by rw [Complex.mul_conj', h]; norm_num
  have U := hnorm hu; have V := hnorm hv
  have h1 := hnorm (a := w-u) (by simpa only [w, ← sub_add_eq_sub_sub, dist_eq_norm] using hp)
  have h2 := hnorm (a := w-v) (by simpa only [w, ← sub_add_eq_sub_sub, dist_eq_norm] using hq)
  rw [map_sub] at h1 h2
  have A : w*conj w = w*conj u + u*conj w := by linear_combination h1-U
  have B : w*conj w = w*conj v + v*conj w := by linear_combination h2-V
  have E : (u-v)*(w - u*v*conj w) = 0 := by
    linear_combination u*v*(A-B) + v*w*U - u*w*V
  rcases mul_eq_zero.mp E with h|h
  · exact (hne (sub_eq_zero.mp h)).elim
  have T : (w - u - v) * conj w = 0 := by linear_combination A + conj u * h + v*conj w*U
  rcases mul_eq_zero.mp T with h|h
  · exact Or.inr (by dsimp [w] at h; linear_combination h)
  · have e : w = 0 := by simpa using h
    exact .inl (sub_eq_zero.mp e)

#print axioms arc_sum_exclusion
#print axioms split_arcs
#print axioms two_pins
end HNTop.Triangle
