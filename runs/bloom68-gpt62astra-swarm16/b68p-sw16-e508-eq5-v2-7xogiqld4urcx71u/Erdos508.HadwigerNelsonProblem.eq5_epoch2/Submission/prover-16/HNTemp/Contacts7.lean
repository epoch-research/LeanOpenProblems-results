import Mathlib
import Submission.HNTemp.RibbonDomain

/-! # Virtual-arc contacts (f70 §§5–7)
Standalone contact geometry; no ribbon, coloring, or gap-existence assumptions. -/

/-! Common definitions for the virtual-arc incidence lemmas. The two parameters of `O` and `I`
are respectively the narrow-gap angle `s` and wide-gap angle `t`; the latter ranges in `(-L,0)`.
Squares of distances are expressed with `Complex.normSq`, so negative/positive residuals
mean strictly below/above unit distance. -/
namespace Erdos508.Contact

noncomputable section
open Set
noncomputable def E (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩
noncomputable def R : ℂ := ⟨1/2, Real.sqrt 3 / 2⟩
noncomputable def S : ℂ := star R
noncomputable def h : ℂ := ⟨5/6, Real.sqrt 11 / 6⟩
noncomputable def O (s t : ℝ) : ℂ := R * E t + S * E s
noncomputable def I (s t : ℝ) : ℂ := S * E t + R * E s
noncomputable def Q (t : ℝ) : ℂ := (1-h) * E t
noncomputable def F (z w : ℂ) : ℝ := Complex.normSq (z-w) - 1

@[simp] theorem E_zero : E 0 = 1 := by apply Complex.ext <;> simp [E]
@[simp] theorem R_add_S : R + S = 1 := by apply Complex.ext <;> norm_num [R,S]
@[simp] theorem S_add_R : S + R = 1 := by rw [add_comm, R_add_S]
@[simp] theorem O_zero : O 0 0 = 1 := by simp [O]
@[simp] theorem I_zero : I 0 0 = 1 := by simp [I]
@[simp] theorem Q_zero : Q 0 = 1-h := by simp [Q]
@[fun_prop] theorem continuous_E : Continuous E := by exact Complex.equivRealProdCLM.symm.continuous.comp (Real.continuous_cos.prodMk Real.continuous_sin)
@[fun_prop] theorem continuous_O : Continuous (Function.uncurry O) := by unfold Function.uncurry O; fun_prop
@[fun_prop] theorem continuous_I : Continuous (Function.uncurry I) := by unfold Function.uncurry I; fun_prop
@[fun_prop] theorem continuous_Q : Continuous Q := by unfold Q; fun_prop
@[fun_prop] theorem continuous_F : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
end
end Erdos508.Contact

/-! # Strict unit-distance tests between neighboring virtual arcs

The parameters `s`, `s'` approach zero from the right, whereas the test angles are
strictly inside the open interval `(-L, 0)`. -/
namespace Erdos508.Contact

noncomputable section
open Filter Set
open scoped Topology

private theorem one_sub_rotation : 1 - R = S := sub_eq_iff_eq_add.mpr S_add_R.symm

private theorem rotation_mul_conj : R * S = 1 := by
  apply Complex.ext <;> norm_num [R, S, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]

private theorem normSq_conj_rotation : Complex.normSq S = 1 := by
  norm_num [Complex.normSq_apply, S, R]
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]

private theorem deriv_ray_E (a : ℝ) :
    HasDerivAt (fun x : ℝ => E (a * x)) (⟨0, a⟩ : ℂ) 0 := by
  have hlin : HasDerivAt (fun x : ℝ => a * x) a 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul a
  have hc : HasDerivAt (fun x : ℝ => Real.cos (a * x)) 0 0 := by simpa using hlin.cos
  have hs : HasDerivAt (fun x : ℝ => Real.sin (a * x)) a 0 := by simpa using hlin.sin
  simpa [E, Complex.mk_eq_add_mul_I] using!
    hc.ofReal_comp.add (hs.ofReal_comp.mul_const Complex.I)

/-- With `t = -τ` and `d = -kτ`, the signed first-order residual at the
zero-gap configuration is `(1-k)√3`. The choice `k=0` will also test O against O. -/
private theorem deriv_neighbor_ray (k : ℝ) :
    HasDerivAt (fun τ : ℝ => F (O 0 (-τ)) (R * I 0 (-k * τ)))
      ((1 - k) * Real.sqrt 3) 0 := by
  let v : ℂ := R * ⟨0, -1⟩ - ⟨0, -k⟩
  have hd : HasDerivAt (fun τ : ℝ => O 0 (-τ) - R * I 0 (-k * τ)) v 0 := by
    simpa only [O, I, v, neg_one_mul, ← mul_assoc, rotation_mul_conj, one_mul] using!
      ((((deriv_ray_E (-1)).const_mul R).add_const (S * E 0)).sub
        ((((deriv_ray_E (-k)).const_mul S).add_const (R * E 0)).const_mul R))
  have hz : O 0 (-(0 : ℝ)) - R * I 0 (-k * 0) = S := by simp [one_sub_rotation]
  have hv : 2 * inner ℝ S v = (1 - k) * Real.sqrt 3 := by
    simp [Complex.inner, v, S, R, Complex.mul_re, Complex.mul_im]
    ring
  simpa only [F, Complex.normSq_eq_norm_sq, hz, hv] using hd.norm_sq.sub_const 1

private theorem zero_neighbor_ray (k : ℝ) : F (O 0 (-(0 : ℝ))) (R * I 0 (-k * 0)) = 0 := by
  simp [F, one_sub_rotation, normSq_conj_rotation]

private theorem positive_right {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0)
    (ha : 0 < a) (hz : f 0 = 0) : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < f x := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  filter_upwards [ht.eventually (eventually_gt_nhds ha), self_mem_nhdsWithin] with x hxs hx
  exact pos_of_slope_pos hx hxs hz

private theorem negative_right {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0)
    (ha : a < 0) (hz : f 0 = 0) : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < 0 := by
  simpa only [Pi.neg_apply, neg_pos] using
    positive_right hf.neg (neg_pos.mpr ha) (by simp [hz])

private theorem near_neg {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h : f 0 < 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), f x < 0 := hf.eventually (eventually_lt_nhds h)

private theorem near_pos {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h : 0 < f 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), 0 < f x := hf.eventually (eventually_gt_nhds h)

/-- **A, fixed witnesses.** All three interior test angles can be chosen before `s`. -/
theorem neighbor_OI_fixed {L : ℝ} (hL : 0 < L) :
    ∃ t ∈ Ioo (-L) 0, ∃ d₁ ∈ Ioo (-L) 0, ∃ d₂ ∈ Ioo (-L) 0,
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        F (O s t) (R * I s d₁) < 0 ∧ 0 < F (O s t) (R * I s d₂) := by
  have hr : 0 < Real.sqrt 3 := by positivity
  have hneg := negative_right (deriv_neighbor_ray 2) (by linarith) (zero_neighbor_ray 2)
  have hpos := positive_right (deriv_neighbor_ray (1/2)) (by linarith) (zero_neighbor_ray _)
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 (L/2) := Ioo_mem_nhdsGT (half_pos hL)
  obtain ⟨τ, ⟨hτ₀, hτL⟩, hn, hp⟩ := (hsmall.and (hneg.and hpos)).exists
  refine ⟨-τ, ⟨by linarith, by linarith⟩, -2 * τ, ⟨by linarith, by linarith⟩,
    -(1/2 : ℝ) * τ, ⟨by linarith, by linarith⟩, ?_⟩
  apply nhdsWithin_le_nhds
  exact (near_neg (f := fun s => F (O s (-τ)) (R * I s (-2 * τ)))
    (by unfold F O I; fun_prop) hn).and
    (near_pos (f := fun s => F (O s (-τ)) (R * I s (-(1/2 : ℝ) * τ)))
      (by unfold F O I; fun_prop) hp)

/-- **A.** The fixed-witness result in eventual/existential form. -/
theorem neighbor_OI {L : ℝ} (hL : 0 < L) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ t ∈ Ioo (-L) 0, ∃ d₁ ∈ Ioo (-L) 0, ∃ d₂ ∈ Ioo (-L) 0,
      F (O s t) (R * I s d₁) < 0 ∧ 0 < F (O s t) (R * I s d₂) := by
  obtain ⟨t, ht, d₁, hd₁, d₂, hd₂, hs⟩ := neighbor_OI_fixed hL
  exact hs.mono fun _ h => ⟨t, ht, d₁, hd₁, d₂, hd₂, h⟩

private theorem rotation_square : R * R = -S := by
  linear_combination R * R_add_S - rotation_mul_conj + R_add_S

/-- When the second narrow angle and the first wide angle vanish, the displacement
is a unit rotation of `E w + E s - 1`. -/
theorem neighbor_OO_boundary_normSq (s w : ℝ) :
    F (O s 0) (R * O 0 w) = Complex.normSq (E w + E s - 1) - 1 := by
  have h : O s 0 - R * O 0 w = S * (E w + E s - 1) := by
    simp only [O, E_zero, mul_one, mul_add, ← mul_assoc, rotation_square, rotation_mul_conj]
    linear_combination R_add_S
  rw [F, h, Complex.normSq_mul, normSq_conj_rotation, one_mul]

/-- Exact half-angle factorization of the boundary residual (no Taylor error). -/
theorem neighbor_OO_boundary (s w : ℝ) :
    F (O s 0) (R * O 0 w) =
      8 * Real.sin (w/2) * Real.sin (s/2) * Real.cos ((w-s)/2) := by
  rw [neighbor_OO_boundary_normSq]
  calc
    _ = 2 * (1 + Real.cos (w-s) - (Real.cos w + Real.cos s)) := by
      simp [Complex.normSq_apply, E, Real.cos_sub]
      linear_combination Real.sin_sq_add_cos_sq w + Real.sin_sq_add_cos_sq s
    _ = _ := by
      have hd := Real.cos_two_mul ((w-s)/2)
      rw [show 2 * ((w-s)/2) = w-s by ring] at hd
      have hss := Real.two_mul_sin_mul_sin (w/2) (s/2)
      rw [← sub_div, ← add_div] at hss
      rw [hd, Real.cos_add_cos]
      linear_combination -4 * Real.cos ((w-s)/2) * hss

/-- The first test is strictly negative away from the two vanishing-angle faces. -/
theorem neighbor_OO_boundary_neg {s w : ℝ} (hw : w ∈ Ioo (-(Real.pi/2)) 0)
    (hs : s ∈ Ioo 0 (Real.pi/2)) : F (O s 0) (R * O 0 w) < 0 := by
  obtain ⟨hwπ, hw₀⟩ := hw
  obtain ⟨hs₀, hsπ⟩ := hs
  have hn : Real.sin (w/2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])
  have hp : 0 < Real.sin (s/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos ((w-s)/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [neighbor_OO_boundary]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hn) hp) hc

/-- **B, fixed outer witnesses.** The angle `w` and positive test angle `t₂` are
fixed first. For each sufficiently small positive `s`, the negative test angle
`t₁` can be chosen before letting `s'` approach zero. -/
theorem neighbor_OO_fixed {L : ℝ} (hL : 0 < L) :
    ∃ w ∈ Ioo (-L) 0, ∃ t₂ ∈ Ioo (-L) 0,
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ t₁ ∈ Ioo (-L) 0,
        ∀ᶠ s' in 𝓝[>] (0 : ℝ),
          F (O s t₁) (R * O s' w) < 0 ∧ 0 < F (O s t₂) (R * O s' w) := by
  -- Move to the positive side at zero narrow angles and `w = 0`.
  have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < F (O 0 (-τ)) (R * O 0 0) := by
    simpa only [neg_zero, zero_mul, I_zero, O_zero] using
      positive_right (deriv_neighbor_ray 0) (by positivity) (zero_neighbor_ray 0)
  have hτL : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 L := Ioo_mem_nhdsGT hL
  obtain ⟨τ, ⟨hτ₀, hτ⟩, hpτ⟩ := (hτL.and hpos).exists
  -- Move `w` strictly inside both required intervals, retaining this positive test.
  have hwpos : ∀ᶠ w in 𝓝[<] (0 : ℝ), 0 < F (O 0 (-τ)) (R * O 0 w) :=
    nhdsWithin_le_nhds (near_pos (f := fun w => F (O 0 (-τ)) (R * O 0 w))
      (by unfold F O; fun_prop) hpτ)
  have hL' : ∀ᶠ w in 𝓝[<] (0 : ℝ), w ∈ Ioo (-L) 0 := Ioo_mem_nhdsLT (neg_lt_zero.mpr hL)
  have hπ' : ∀ᶠ w in 𝓝[<] (0 : ℝ), w ∈ Ioo (-(Real.pi/2)) 0 :=
    Ioo_mem_nhdsLT (neg_lt_zero.mpr (half_pos Real.pi_pos))
  obtain ⟨w, hwL, hwπ, hpw⟩ := (hL'.and (hπ'.and hwpos)).exists
  refine ⟨w, hwL, -τ, ⟨by linarith, by linarith⟩, ?_⟩
  have hspos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < F (O s (-τ)) (R * O 0 w) :=
    nhdsWithin_le_nhds (near_pos (f := fun s => F (O s (-τ)) (R * O 0 w))
      (by unfold F O; fun_prop) hpw)
  filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos), hspos] with s hsπ hps
  -- At this `s`, the negative boundary value persists at an interior `t₁`.
  have htneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), F (O s t) (R * O 0 w) < 0 :=
    nhdsWithin_le_nhds (near_neg (f := fun t => F (O s t) (R * O 0 w))
      (by unfold F O; fun_prop) (neighbor_OO_boundary_neg hwπ hsπ))
  obtain ⟨t₁, ht₁, hn₁⟩ := (hL'.and htneg).exists
  refine ⟨t₁, ht₁, ?_⟩
  apply nhdsWithin_le_nhds
  exact (near_neg (f := fun s' => F (O s t₁) (R * O s' w)) (by unfold F O; fun_prop) hn₁).and
    (near_pos (f := fun s' => F (O s (-τ)) (R * O s' w)) (by unfold F O; fun_prop) hps)

/-- **B.** The second smallness threshold may depend on the first positive angle `s`. -/
theorem neighbor_OO {L : ℝ} (hL : 0 < L) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᶠ s' in 𝓝[>] (0 : ℝ),
      ∃ w ∈ Ioo (-L) 0, ∃ t₁ ∈ Ioo (-L) 0, ∃ t₂ ∈ Ioo (-L) 0,
        F (O s t₁) (R * O s' w) < 0 ∧ 0 < F (O s t₂) (R * O s' w) := by
  obtain ⟨w, hw, t₂, ht₂, hs⟩ := neighbor_OO_fixed hL
  filter_upwards [hs] with s h
  obtain ⟨t₁, ht₁, hs'⟩ := h
  exact hs'.mono fun _ h' => ⟨w, hw, t₁, ht₁, t₂, ht₂, h'⟩

end
end Erdos508.Contact

#print axioms Erdos508.Contact.neighbor_OI_fixed
#print axioms Erdos508.Contact.neighbor_OI
#print axioms Erdos508.Contact.neighbor_OO_boundary_normSq
#print axioms Erdos508.Contact.neighbor_OO_boundary
#print axioms Erdos508.Contact.neighbor_OO_boundary_neg
#print axioms Erdos508.Contact.neighbor_OO_fixed
#print axioms Erdos508.Contact.neighbor_OO

/-! # Unit contacts at a seam

The wide angles used as witnesses lie strictly in `(-L, 0)`. The zero wide
angle is used only to establish which sign persists at an interior point.
-/

namespace Erdos508.Contact

noncomputable section
open Filter Set
open scoped Topology

private theorem seam_displacement : Q 0 - 1 = -h := by rw [Q_zero]; ring

private theorem seam_zero : F (Q 0) 1 = 0 := by
  rw [F, seam_displacement, Complex.normSq_neg]
  norm_num [Complex.normSq_apply, h]
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (11 : ℝ))]

private theorem deriv_E_zero : HasDerivAt E Complex.I 0 := by
  change HasDerivAt (fun x : ℝ => E x) Complex.I 0
  simpa [E, Complex.mk_eq_add_mul_I] using!
    (Real.hasDerivAt_cos 0).ofReal_comp.add ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const Complex.I)

private theorem seam_deriv_theta :
    HasDerivAt (fun θ : ℝ => F (Q θ) 1) (-2 * h.im) 0 := by
  have hd : HasDerivAt (fun θ : ℝ => Q θ - 1) ((1 - h) * Complex.I) 0 :=
    (deriv_E_zero.const_mul (1 - h)).sub_const (1 : ℂ)
  have hv : 2 * inner ℝ (-h) ((1 - h) * Complex.I) = -2 * h.im := by
    simp [Complex.inner, Complex.mul_re, Complex.mul_im]
    ring
  simpa only [F, Complex.normSq_eq_norm_sq, seam_displacement, hv] using hd.norm_sq.sub_const 1

/-- For `(C,D) = (R,S)` or `(S,R)`, differentiate in the wide angle. -/
private theorem seam_deriv_wide (C D : ℂ) (hCD : C + D = 1) :
    HasDerivAt (fun t : ℝ => F (Q 0) (C * E t + D * E 0))
      (2 * (h.im * C.re - h.re * C.im)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => Q 0 - (C * E t + D * E 0)) (-(C * Complex.I)) 0 :=
    (((deriv_E_zero.const_mul C).add_const (D * E 0)).const_sub (Q 0))
  have hz : Q 0 - (C * E 0 + D * E 0) = -h := by
    simpa only [E_zero, mul_one, hCD] using seam_displacement
  have hv : 2 * inner ℝ (-h) (-(C * Complex.I)) = 2 * (h.im * C.re - h.re * C.im) := by
    simp [Complex.inner, Complex.mul_re, Complex.mul_im]
    ring
  simpa only [F, Complex.normSq_eq_norm_sq, hz, hv] using hd.norm_sq.sub_const 1

private theorem sides_of_deriv_neg {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (hd0 : d < 0) (h0 : f 0 = 0) :
    (∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < f t) ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), f t < 0) := by
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  constructor
  · filter_upwards [hl.eventually (eventually_lt_nhds hd0), self_mem_nhdsWithin] with t hs ht
    rw [slope_comm f 0 t] at hs
    simpa only [h0] using (slope_neg_iff_of_le (f := f) (show t ≤ 0 from le_of_lt ht)).mp hs
  · filter_upwards [hr.eventually (eventually_lt_nhds hd0), self_mem_nhdsWithin] with t hs ht
    simpa only [h0] using (slope_neg_iff_of_le (f := f) (show 0 ≤ t from le_of_lt ht)).mp hs

private theorem theta_sides :
    (∀ᶠ θ in 𝓝[<] (0 : ℝ), 0 < F (Q θ) 1) ∧ (∀ᶠ θ in 𝓝[>] (0 : ℝ), F (Q θ) 1 < 0) :=
  sides_of_deriv_neg seam_deriv_theta
    (mul_neg_of_neg_of_pos (by norm_num) (show 0 < Real.sqrt 11 / 6 by positivity)) seam_zero

/-- Choose the far test `v` first, then the near test `u ∈ (v,0)` for each
`θ`. Both signs persist for small `s`, with the same two interior witnesses. -/
theorem transverse_boundary {L : ℝ} (hL : 0 < L) {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (g : ℝ × ℝ × ℝ → ℝ) (hg : Continuous g)
    (hθ : ∀ᶠ θ in l, g (θ, 0, 0) < 0) (ht : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < g (0, 0, t)) :
    ∃ v ∈ Ioo (-L) 0, ∀ᶠ θ in l, ∃ u ∈ Ioo v 0,
      ∀ᶠ s in 𝓝[>] (0 : ℝ), g (θ, s, u) < 0 ∧ 0 < g (θ, s, v) := by
  have hL' : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Ioo (-L) 0 := Ioo_mem_nhdsLT (neg_lt_zero.mpr hL)
  obtain ⟨v, hv, hvpos⟩ := (hL'.and ht).exists
  refine ⟨v, hv, ?_⟩
  have hθv : Tendsto (fun θ => g (θ, 0, v)) l (𝓝 (g (0, 0, v))) :=
    (show Continuous (fun θ : ℝ => g (θ, 0, v)) by fun_prop).continuousAt.tendsto.mono_left hl
  filter_upwards [hθ, hθv.eventually (eventually_gt_nhds hvpos)] with θ hnear hfar
  have htv : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Ioo v 0 := Ioo_mem_nhdsLT hv.2
  have htθ : Tendsto (fun t => g (θ, 0, t)) (𝓝[<] (0 : ℝ)) (𝓝 (g (θ, 0, 0))) :=
    (show Continuous (fun t : ℝ => g (θ, 0, t)) by fun_prop).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  obtain ⟨u, hu, huneg⟩ := (htv.and (htθ.eventually (eventually_lt_nhds hnear))).exists
  have hs (t : ℝ) : Tendsto (fun s => g (θ, s, t)) (𝓝[>] (0 : ℝ)) (𝓝 (g (θ, 0, t))) :=
    (show Continuous (fun s : ℝ => g (θ, s, t)) by fun_prop).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  exact ⟨u, hu, ((hs u).eventually (eventually_lt_nhds huneg)).and
    ((hs v).eventually (eventually_gt_nhds hfar))⟩

/-- On the outer arc, the far positive-residual witness is independent even of `θ`;
for each small positive `θ`, a nearer negative-residual witness works for all small `s`. -/
theorem seam_O_fixed_far {L : ℝ} (hL : 0 < L) :
    ∃ v ∈ Ioo (-L) 0, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∃ u ∈ Ioo v 0,
      ∀ᶠ s in 𝓝[>] (0 : ℝ), F (Q θ) (O s u) < 0 ∧ 0 < F (Q θ) (O s v) := by
  have hd : 2 * (h.im * R.re - h.re * R.im) < 0 := by
    have h₃ : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h₁₁ : Real.sqrt 11 < 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    change 2 * (Real.sqrt 11 / 6 * (1 / 2) - 5 / 6 * (Real.sqrt 3 / 2)) < 0
    linarith
  have hw := (sides_of_deriv_neg (seam_deriv_wide R S R_add_S) hd (by simpa using seam_zero)).1
  exact transverse_boundary hL nhdsWithin_le_nhds (fun p => F (Q p.1) (O p.2.1 p.2.2))
    (by unfold F O; fun_prop) (by simpa only [O_zero] using theta_sides.2) hw

/-- On the inner arc, the far negative-residual witness is independent even of `θ`;
for each small negative `θ`, a nearer positive-residual witness works for all small `s`. -/
theorem seam_I_fixed_far {L : ℝ} (hL : 0 < L) :
    ∃ u ∈ Ioo (-L) 0, ∀ᶠ θ in 𝓝[<] (0 : ℝ), ∃ v ∈ Ioo u 0,
      ∀ᶠ s in 𝓝[>] (0 : ℝ), F (Q θ) (I s u) < 0 ∧ 0 < F (Q θ) (I s v) := by
  have hd : -(2 * (h.im * S.re - h.re * S.im)) < 0 := by
    change -(2 * (Real.sqrt 11 / 6 * (1 / 2) - 5 / 6 * (-(Real.sqrt 3 / 2)))) < 0
    rw [mul_neg, sub_neg_eq_add, neg_lt_zero]
    positivity
  have hw := (sides_of_deriv_neg (seam_deriv_wide S R S_add_R).neg hd (by simpa using seam_zero)).1
  obtain ⟨u, hu, hθ⟩ := transverse_boundary hL (l := 𝓝[<] (0 : ℝ)) nhdsWithin_le_nhds
    (fun p => -F (Q p.1) (I p.2.1 p.2.2)) (by unfold F I; fun_prop)
    (by simpa only [I_zero, neg_lt_zero] using theta_sides.1) hw
  refine ⟨u, hu, ?_⟩
  filter_upwards [hθ] with θ ⟨v, hv, hs⟩
  exact ⟨v, hv, hs.mono fun _ h => ⟨neg_pos.mp h.2, neg_lt_zero.mp h.1⟩⟩

/-- On the positive side of the seam, `Q θ` tests strictly below and above
unit distance on the outer arc at strictly negative wide angles. -/
theorem seam_O {L : ℝ} (hL : 0 < L) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ u ∈ Ioo (-L) 0, ∃ v ∈ Ioo (-L) 0,
      F (Q θ) (O s u) < 0 ∧ 0 < F (Q θ) (O s v) := by
  obtain ⟨v, hv, hθ⟩ := seam_O_fixed_far hL
  filter_upwards [hθ] with θ ⟨u, hu, hs⟩
  exact hs.mono fun _ h => ⟨u, ⟨hv.1.trans hu.1, hu.2⟩, v, hv, h⟩

/-- On the negative side of the seam the inner arc supplies the two tests;
the far wide angle now gives the negative residual, the near one the positive. -/
theorem seam_I {L : ℝ} (hL : 0 < L) :
    ∀ᶠ θ in 𝓝[<] (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ u ∈ Ioo (-L) 0, ∃ v ∈ Ioo (-L) 0,
      F (Q θ) (I s u) < 0 ∧ 0 < F (Q θ) (I s v) := by
  obtain ⟨u, hu, hθ⟩ := seam_I_fixed_far hL
  filter_upwards [hθ] with θ ⟨v, hv, hs⟩
  exact hs.mono fun _ h => ⟨u, hu, v, ⟨hu.1.trans hv.1, hv.2⟩, h⟩

/-- The seam triangle, with vertices at the even powers `0`, `2`, `4` of `R`. -/
def T (j : ℕ) (θ : ℝ) : ℂ := (1 - h) * R ^ (2 * j) * E θ

private theorem triangle_scale (θ : ℝ) : Complex.normSq (Q θ) = 1 / 3 := by
  have he : Complex.normSq (E θ) = 1 := by
    simp only [E, Complex.normSq_mk, ← sq]
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [Q, Complex.normSq_mul, he, mul_one]
  norm_num [h, Complex.normSq_apply]
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (11 : ℝ))]

/-- Factoring out `Q θ` turns a squared chord of length `3` on the unit
circle into a squared chord of length `1` on the triangle. -/
private theorem triangle_contact_of_chord (θ : ℝ) {j k : ℕ}
    (hc : Complex.normSq (R ^ (2 * j) - R ^ (2 * k)) = 3) :
    F (T j θ) (T k θ) = 0 := by
  have hz : T j θ - T k θ = Q θ * (R ^ (2 * j) - R ^ (2 * k)) := by unfold T Q; ring
  rw [F, hz, Complex.normSq_mul, triangle_scale, hc]
  norm_num

/-- All three distinct vertex pairs have zero unit-distance residual. -/
theorem seam_triangle_contacts (θ : ℝ) :
    F (T 0 θ) (T 1 θ) = 0 ∧ F (T 0 θ) (T 2 θ) = 0 ∧ F (T 1 θ) (T 2 θ) = 0 := by
  have h₂ : R ^ 2 = R - 1 := by
    apply Complex.ext <;> norm_num [R, sq, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
  have h₄ : R ^ 4 = -R := by linear_combination (R ^ 2 + R) * h₂
  refine ⟨triangle_contact_of_chord θ ?_, triangle_contact_of_chord θ ?_,
    triangle_contact_of_chord θ ?_⟩ <;>
    simp only [Nat.reduceMul, pow_zero, h₂, h₄] <;>
    norm_num [Complex.normSq_apply, R] <;>
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]

/-- The three seam points form an equilateral triangle of side exactly one. -/
theorem seam_triangle_dist (θ : ℝ) :
    dist (T 0 θ) (T 1 θ) = 1 ∧ dist (T 0 θ) (T 2 θ) = 1 ∧ dist (T 1 θ) (T 2 θ) = 1 := by
  have convert_contact {z w : ℂ} (hf : F z w = 0) : dist z w = 1 := by
    rw [dist_eq_norm, Complex.norm_def, Real.sqrt_eq_one]
    exact sub_eq_zero.mp hf
  obtain ⟨h₀₁, h₀₂, h₁₂⟩ := seam_triangle_contacts θ
  exact ⟨convert_contact h₀₁, convert_contact h₀₂, convert_contact h₁₂⟩

end
end Erdos508.Contact

#print axioms Erdos508.Contact.seam_O_fixed_far
#print axioms Erdos508.Contact.seam_I_fixed_far
#print axioms Erdos508.Contact.seam_O
#print axioms Erdos508.Contact.seam_I
#print axioms Erdos508.Contact.seam_triangle_contacts
#print axioms Erdos508.Contact.seam_triangle_dist

/-! # Strict contacts with controlled wide angles

For the outer–outer test the negative angle can be taken on a single ray
`t₁ = -k * s`, with `k > 0` chosen before either narrow angle. At either
side of the seam both wide angles can be chosen before the narrow angle `s`.
-/
namespace Erdos508.Contact

noncomputable section
open Filter Set
open scoped Topology

/-- Differentiate the half-angle boundary formula in the first narrow angle. -/
private theorem boundary_deriv (w : ℝ) :
    HasDerivAt (fun s => F (O s 0) (R * O 0 w)) (2 * Real.sin w) 0 := by
  simp_rw [neighbor_OO_boundary]
  have hs := ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin
  have hc := (((hasDerivAt_id' (0 : ℝ)).const_sub w).div_const 2).cos
  have hd := (hs.const_mul (8 * Real.sin (w / 2))).mul hc
  have hw := Real.sin_two_mul (w / 2)
  rw [show 2 * (w / 2) = w by ring] at hw
  apply hd.congr_deriv
  simp [hw]
  ring

/-- Strict negativity of the axial derivative persists on some ray of negative
wide angles: the derivative on that ray is the differential applied to `(1,-k)`. -/
private theorem exists_negative_ray {G : ℝ × ℝ → ℝ} {a : ℝ}
    (hG : DifferentiableAt ℝ G (0, 0)) (hz : G (0, 0) = 0)
    (haxis : HasDerivAt (fun s => G (s, 0)) a 0) (ha : a < 0) :
    ∃ k > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), G (s, -k * s) < 0 := by
  let D := fderiv ℝ G (0, 0)
  have hray (k : ℝ) : HasDerivAt (fun s => G (s, -k * s)) (D (1, -k)) 0 := by
    have hline : HasDerivAt (fun s : ℝ => (s, -k * s)) (1, -k) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).prodMk ((hasDerivAt_id' (0 : ℝ)).const_mul (-k))
    exact hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have haxis' : HasDerivAt (fun s => G (s, 0)) (D (1, 0)) 0 := by simpa using hray 0
  have hD : Continuous (fun k : ℝ => D (1, -k)) := by fun_prop
  have hkneg : ∀ᶠ k in 𝓝[>] (0 : ℝ), D (1, -k) < 0 := by
    apply nhdsWithin_le_nhds
    exact hD.continuousAt.eventually (eventually_lt_nhds (by simpa [haxis'.unique haxis] using ha))
  obtain ⟨k, hdk, hk⟩ := (hkneg.and self_mem_nhdsWithin).exists
  refine ⟨k, hk, ?_⟩
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp (hray k)).2
  filter_upwards [self_mem_nhdsWithin, hslope.eventually (eventually_lt_nhds hdk)] with s hs hsl
  simpa [hz] using (slope_neg_iff_of_le (show 0 ≤ s from le_of_lt hs)).mp hsl

/-- The ratio `k`, the other arc's test angle `w`, and the positive-residual
witness `t₂` are fixed before `s`. The negative test uses exactly `-k * s`;
the smallness threshold for `s'` is allowed to depend on `s`. -/
theorem neighbor_OO_fixed_ratio {L : ℝ} (hL : 0 < L) :
    ∃ k > (0 : ℝ), ∃ w ∈ Ioo (-L) 0, ∃ t₂ ∈ Ioo (-L) 0,
      ∀ᶠ s in 𝓝[>] (0 : ℝ), -k * s ∈ Ioo (-L) 0 ∧
        ∀ᶠ s' in 𝓝[>] (0 : ℝ),
          F (O s (-k * s)) (R * O s' w) < 0 ∧ 0 < F (O s t₂) (R * O s' w) := by
  -- Keep the fixed positive test, restricting `w` to `(-π,0)` for its sine sign.
  obtain ⟨w, hw, t₂, ht₂, htests⟩ := neighbor_OO_fixed (lt_min hL Real.pi_pos)
  have widen {t : ℝ} (ht : t ∈ Ioo (-(min L Real.pi)) 0) : t ∈ Ioo (-L) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1, ht.2⟩
  have hsin : Real.sin w < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hw.2
    ((neg_le_neg (min_le_right _ _)).trans_lt hw.1)
  let G : ℝ × ℝ → ℝ := fun p => F (O p.1 p.2) (R * O 0 w)
  have hG : DifferentiableAt ℝ G (0, 0) := by
    simp only [G, F, O, Complex.normSq_apply, E, Complex.mk_eq_add_mul_I]
    fun_prop
  have hz : G (0, 0) = 0 := by
    change F (O 0 0) (R * O 0 w) = 0
    rw [neighbor_OO_boundary]
    simp
  obtain ⟨k, hk, hneg⟩ := exists_negative_ray hG hz (boundary_deriv w)
    (mul_neg_of_pos_of_neg (by norm_num) hsin)
  refine ⟨k, hk, w, widen hw, t₂, widen ht₂, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hL hk), hneg, htests] with s hs hn ht
  refine ⟨⟨?_, mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) hs.1⟩, ?_⟩
  · simpa only [neg_mul, mul_comm k s] using neg_lt_neg ((lt_div_iff₀ hk).mp hs.2)
  · obtain ⟨_, _, hs'⟩ := ht
    have hc : ContinuousAt (fun s' => F (O s (-k * s)) (R * O s' w)) 0 := by
      unfold F O; fun_prop
    have hn' : ∀ᶠ s' in 𝓝[>] (0 : ℝ), F (O s (-k * s)) (R * O s' w) < 0 :=
      nhdsWithin_le_nhds (hc.eventually (eventually_lt_nhds hn))
    exact hn'.and (hs'.mono fun _ h => h.2)

/-- On the positive side of the seam, both outer-arc angles are fixed before `s`. -/
theorem seam_O_fixed {L : ℝ} (hL : 0 < L) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∃ u ∈ Ioo (-L) 0, ∃ v ∈ Ioo (-L) 0,
      ∀ᶠ s in 𝓝[>] (0 : ℝ), F (Q θ) (O s u) < 0 ∧ 0 < F (Q θ) (O s v) := by
  obtain ⟨v, hv, hθ⟩ := seam_O_fixed_far hL
  filter_upwards [hθ] with θ ⟨u, hu, hs⟩
  exact ⟨u, ⟨hv.1.trans hu.1, hu.2⟩, v, hv, hs⟩

/-- On the negative side of the seam, both inner-arc angles are fixed before `s`. -/
theorem seam_I_fixed {L : ℝ} (hL : 0 < L) :
    ∀ᶠ θ in 𝓝[<] (0 : ℝ), ∃ u ∈ Ioo (-L) 0, ∃ v ∈ Ioo (-L) 0,
      ∀ᶠ s in 𝓝[>] (0 : ℝ), F (Q θ) (I s u) < 0 ∧ 0 < F (Q θ) (I s v) := by
  obtain ⟨u, hu, hθ⟩ := seam_I_fixed_far hL
  filter_upwards [hθ] with θ ⟨v, hv, hs⟩
  exact ⟨u, hu, v, ⟨hu.1.trans hv.1, hv.2⟩, hs⟩

end
end Erdos508.Contact

#print axioms Erdos508.Contact.neighbor_OO_fixed_ratio
#print axioms Erdos508.Contact.seam_O_fixed
#print axioms Erdos508.Contact.seam_I_fixed

/-! # Near-origin directional tests on the two virtual arcs
For each fixed non-tangent ray and sufficiently small *positive* distance along it, a
pair of wide test angles strictly straddles unit distance. The test angles are chosen
before the narrow gap, so even a nontrivial vanishing cutoff can be imposed later. -/
namespace Erdos508.Contact
noncomputable section
open Set Filter
open scoped Topology

private lemma deriv_E : HasDerivAt E Complex.I 0 := by
  change HasDerivAt (fun t : ℝ => E t) Complex.I 0
  simpa [E, Complex.mk_eq_add_mul_I] using!
    (Real.hasDerivAt_cos 0).ofReal_comp.add ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const Complex.I)

private lemma deriv_ray (ξ : ℂ) :
    HasDerivAt (fun r : ℝ => F ((r:ℂ)*ξ) 1) (-2*ξ.re) 0 := by
  have hd : HasDerivAt (fun r : ℝ => (r:ℂ)*ξ-1) ξ 0 := by
    simpa using! (Complex.ofRealCLM.hasDerivAt.mul_const ξ).sub_const 1
  simpa [F, Complex.normSq_eq_norm_sq, Complex.inner] using! hd.norm_sq.sub_const 1

private lemma deriv_arc (C D : ℂ) (hsum : C+D=1) :
    HasDerivAt (fun t => F 0 (C*E t+D*E 0)) (-2*C.im) 0 := by
  have hd : HasDerivAt (fun t => C*E t+D*E 0) (C*Complex.I) 0 := (deriv_E.const_mul C).add_const _
  simp only [F, zero_sub, Complex.normSq_neg]
  simpa [Complex.normSq_eq_norm_sq, hsum, Complex.inner] using! hd.norm_sq.sub_const 1

private lemma neg_sides {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) (ha : a < 0) (h₀ : f 0=0) :
    (∀ᶠ t in 𝓝[<] 0, 0<f t) ∧ (∀ᶠ t in 𝓝[>] 0, f t<0) := by
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hf
  constructor
  · filter_upwards [hl.eventually (eventually_lt_nhds ha), self_mem_nhdsWithin] with t h ht
    rw [slope_comm f 0 t] at h
    simpa [h₀] using (slope_neg_iff_of_le (f:=f) (show t≤0 from le_of_lt ht)).mp h
  · filter_upwards [hr.eventually (eventually_lt_nhds ha), self_mem_nhdsWithin] with t h ht
    simpa [h₀] using (slope_neg_iff_of_le (f:=f) (show 0≤t from le_of_lt ht)).mp h

private lemma Fzero : F 0 1 = 0 := by simp [F]

theorem visible_O {L:ℝ} (hL:0<L) {ξ:ℂ} (hξ:0<ξ.re) :
    ∀ᶠ (r:ℝ) in 𝓝[>] (0:ℝ), ∃ u∈Ioo (-L) 0, ∃ v∈Ioo (-L) 0,
       ∀ᶠ s in 𝓝[>] (0:ℝ), F ((r:ℂ)*ξ) (O s u)<0 ∧ 0<F ((r:ℂ)*ξ) (O s v) := by
  have h1 := (neg_sides (deriv_ray ξ) (by linarith) (by simpa using Fzero)).2
  have h2 := (neg_sides (deriv_arc R S R_add_S) (by change -2*(Real.sqrt 3/2)<0; linarith [Real.sqrt_pos.2 (by norm_num : 0<(3:ℝ))])
    (by simpa using Fzero)).1
  obtain ⟨v,hv,ht⟩ := transverse_boundary hL nhdsWithin_le_nhds
    (fun p => F ((p.1:ℂ)*ξ) (O p.2.1 p.2.2)) (by unfold F O; fun_prop)
    (by simpa using h1) (by simpa [O,I] using h2)
  filter_upwards [ht] with r ⟨u,hu,hs⟩
  exact ⟨u,⟨hv.1.trans hu.1,hu.2⟩,v,hv,hs⟩

theorem visible_I {L:ℝ} (hL:0<L) {ξ:ℂ} (hξ:ξ.re<0) :
    ∀ᶠ (r:ℝ) in 𝓝[>] (0:ℝ), ∃ u∈Ioo (-L) 0, ∃ v∈Ioo (-L) 0,
       ∀ᶠ s in 𝓝[>] (0:ℝ), F ((r:ℂ)*ξ) (I s u)<0 ∧ 0<F ((r:ℂ)*ξ) (I s v) := by
  have h1 := (neg_sides (deriv_ray ξ).neg (by linarith) (by simpa using Fzero)).2
  have h2 := (neg_sides (deriv_arc S R S_add_R).neg (by change -(-2*(-(Real.sqrt 3/2)))<0; linarith [Real.sqrt_pos.2 (by norm_num : 0<(3:ℝ))])
    (by simpa using Fzero)).1
  obtain ⟨u,hu,ht⟩ := transverse_boundary hL nhdsWithin_le_nhds
    (fun p => -F ((p.1:ℂ)*ξ) (I p.2.1 p.2.2)) (by unfold F I; fun_prop)
    (by simpa using h1) (by simpa [O,I] using h2)
  filter_upwards [ht] with r ⟨v,hv,hs⟩
  refine ⟨u,hu,v,⟨hu.1.trans hv.1,hv.2⟩,?_⟩
  exact hs.mono fun _ hs' => ⟨neg_pos.mp hs'.2, neg_lt_zero.mp hs'.1⟩
end
end Erdos508.Contact
#print axioms Erdos508.Contact.visible_O
#print axioms Erdos508.Contact.visible_I

/-! ## Rotations, metric interpretation, and the quadratic cutoff -/
namespace Erdos508.Contact
open Filter Set
open scoped Topology

theorem R_pow_six : R ^ 6 = 1 := by
  have h₃ : R ^ 3 = -1 := by
    rw [show R ^ 3 = R * R * R by ring, rotation_square, neg_mul, mul_comm S R, rotation_mul_conj]
  calc R ^ 6 = (R ^ 3) ^ 2 := by ring
       _ = 1 := by rw [h₃]; norm_num

theorem normSq_R_pow (j : ℕ) : Complex.normSq (R ^ j) = 1 := by
  have hR : Complex.normSq R = 1 := by simpa [S] using normSq_conj_rotation
  rw [map_pow, hR, one_pow]

theorem F_rotate (j : ℕ) (z w : ℂ) : F (R ^ j * z) (R ^ j * w) = F z w := by
  simp only [F, ← mul_sub, Complex.normSq_mul, normSq_R_pow, one_mul]

theorem T_eq_rotate (j : ℕ) (θ : ℝ) : T j θ = R ^ (2 * j) * Q θ := by unfold T Q; ring

theorem F_lt_zero_iff_dist_lt_one (z w : ℂ) : F z w < 0 ↔ dist z w < 1 := by
  rw [F, sub_neg, Complex.normSq_eq_norm_sq, dist_eq_norm, sq_lt_one_iff₀ (norm_nonneg _)]

theorem F_pos_iff_one_lt_dist (z w : ℂ) : 0 < F z w ↔ 1 < dist z w := by
  rw [F, sub_pos, Complex.normSq_eq_norm_sq, dist_eq_norm, one_lt_sq_iff₀ (norm_nonneg _)]

/-- Every fixed interior test angle eventually clears the ribbon's upper cutoff. -/
theorem fixed_lt_cutoff {t : ℝ} (ht : t < 0) (C : ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), t < -C * s ^ 2 := by
  have hc : ContinuousAt (fun s : ℝ => -C * s ^ 2) 0 := by fun_prop
  exact nhdsWithin_le_nhds (hc.eventually (eventually_gt_nhds (by simpa using ht)))

/-- The moving negative test of `neighbor_OO_fixed_ratio` clears the same cutoff. -/
theorem ray_lt_cutoff {k : ℝ} (hk : 0 < k) (C : ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), -k * s < -C * s ^ 2 := by
  have hc : ContinuousAt (fun s : ℝ => C * s) 0 := by fun_prop
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), C * s < k :=
    nhdsWithin_le_nhds (hc.eventually (eventually_lt_nhds (by simpa using hk)))
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hs₀
  nlinarith [mul_lt_mul_of_pos_right hs (show 0 < s from hs₀)]

end Erdos508.Contact
