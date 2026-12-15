import Submission.HN.Core
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Exact transverse contacts on a unit rim. All exclusions use connected arcs of
closed supports, not an independence assertion about the whole closed support. -/

open Set Metric Filter Function Complex ComplexConjugate
open scoped Topology

namespace HN.Rim

noncomputable section

/-- The point of the rim of `p` in the unit direction `a`. -/
def site (p : ℂ) (a : Circle) : ℂ := p + (a : ℂ)

/-- The angular parameterization of a rim interval about `a`. -/
def turn (a : Circle) (t : ℝ) : Circle := a * Circle.exp t

/-- The common exact unit contact of the sites at `a` and `b`. -/
def contact (p : ℂ) (a b : Circle) : ℂ := p + (a : ℂ) + (b : ℂ)

@[fun_prop] theorem continuous_circleCoe : Continuous ((↑) : Circle → ℂ) :=
  continuous_subtype_val

@[fun_prop] theorem continuous_site (p : ℂ) : Continuous (site p) :=
  continuous_const.add continuous_circleCoe

@[fun_prop] theorem continuous_turn (a : Circle) : Continuous (turn a) :=
  continuous_const.mul Circle.exp.continuous

@[fun_prop] theorem continuous_contact (p : ℂ) : Continuous (fun z : Circle × Circle ↦
    contact p z.1 z.2) := by unfold contact; fun_prop

@[simp] theorem turn_zero (a : Circle) : turn a 0 = a := by simp [turn]

@[simp] theorem dist_site_root (p : ℂ) (a : Circle) : dist (site p a) p = 1 := by
  rw [site, dist_eq_norm, add_sub_cancel_left, Circle.norm_coe]

@[simp] theorem dist_contact_site_left (p : ℂ) (a b : Circle) :
    dist (contact p a b) (site p a) = 1 := by
  rw [show contact p a b = site (site p a) b by rfl, dist_site_root]

theorem contact_comm (p : ℂ) (a b : Circle) : contact p a b = contact p b a := by
  unfold contact; abel

@[simp] theorem dist_contact_site_right (p : ℂ) (a b : Circle) :
    dist (contact p a b) (site p b) = 1 := by
  rw [contact_comm, dist_contact_site_left]

@[simp] theorem contact_neg (p : ℂ) (a : Circle) : contact p a (-a) = p := by
  simp [contact]

private theorem normSq_sub_site (w p : ℂ) (a : Circle) :
    normSq (w - site p a) = normSq (w - p) + 1 - 2 * ((w - p) * conj (a : ℂ)).re := by
  rw [show w - site p a = (w - p) - (a : ℂ) by unfold site; abel,
    Complex.normSq_sub, Circle.normSq_coe]

theorem normSq_sub_turn (d : ℂ) (a : Circle) (t : ℝ) :
    normSq (d - (turn a t : ℂ)) = normSq d + 1 -
      2 * (((d * conj (a : ℂ)).re * Real.cos t) + ((d * conj (a : ℂ)).im * Real.sin t)) := by
  rw [Complex.normSq_sub, Circle.normSq_coe, turn, Circle.coe_mul, map_mul,
    ← mul_assoc, Complex.mul_re]
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

set_option backward.isDefEq.respectTransparency false in
/-- Angular derivative of the squared distance at the interior of a source arc. -/
theorem hasDerivAt_sqDist_turn (p w : ℂ) (a : Circle) :
    HasDerivAt (fun t : ℝ ↦ normSq (w - site p (turn a t)))
      (-2 * ((w - p) * conj (a : ℂ)).im) 0 := by
  simp only [site, sub_add_eq_sub_sub, normSq_sub_turn]
  let z := (w - p) * conj (a : ℂ)
  have hc : HasDerivAt (fun t : ℝ ↦ z.re * Real.cos t) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).const_mul z.re
  have hs : HasDerivAt (fun t : ℝ ↦ z.im * Real.sin t) z.im 0 := by
    simpa using (Real.hasDerivAt_sin 0).const_mul z.im
  have h : HasDerivAt (fun t : ℝ ↦ z.re * Real.cos t + z.im * Real.sin t) z.im 0 := by
    simpa only [zero_add] using hc.fun_add hs
  simpa only [neg_mul] using (h.const_mul 2).const_sub (normSq (w - p) + 1)

private theorem normSq_sub_eq_dist_sq (w z : ℂ) : normSq (w-z) = dist w z ^ 2 := by
  rw [dist_eq_norm, Complex.normSq_eq_norm_sq]

private theorem sqDist_lt_one {w z : ℂ} (h : normSq (w-z) < 1) : dist w z < 1 := by
  rw [normSq_sub_eq_dist_sq] at h
  nlinarith [dist_nonneg (x := w) (y := z)]

private theorem one_lt_sqDist {w z : ℂ} (h : 1 < normSq (w-z)) : 1 < dist w z := by
  rw [normSq_sub_eq_dist_sq] at h
  by_contra! hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (dist_nonneg (x := w) (y := z))]

/-- Vanishing of the angular derivative at an exact contact is possible only
at the center and the radially opposite tangency `p + 2*a`. -/
theorem transverse_of_exact {p w : ℂ} {a : Circle} (hd : dist w (site p a) = 1)
    (hp : w ≠ p) (ht : w ≠ p + 2 * (a : ℂ)) : ((w - p) * conj (a : ℂ)).im ≠ 0 := by
  intro hi
  let z := (w - p) * conj (a : ℂ)
  change z.im = 0 at hi
  have ha : conj (a : ℂ) * (a : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have haz : z * (a : ℂ) = w - p := by simp [z, mul_assoc, ha]
  have hz : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
  have hsq : normSq (w - site p a) = 1 := by simp [normSq_sub_eq_dist_sq, hd]
  have hsub : (z - 1) * (a : ℂ) = w - site p a := by
    rw [sub_mul, haz, one_mul, site, sub_add_eq_sub_sub]
  rw [← hsub, Complex.normSq_mul, Circle.normSq_coe, mul_one, hz, Complex.normSq_sub,
    Complex.normSq_ofReal] at hsq
  simp at hsq
  have hv : z.re * (z.re - 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp hv with h | h
  · apply hp
    apply sub_eq_zero.mp
    rw [← haz, hz, h, Complex.ofReal_zero, zero_mul]
  · have h' : z.re = 2 := sub_eq_zero.mp h
    apply ht
    have he := haz
    rw [hz, h', Complex.ofReal_ofNat] at he
    exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)

private theorem exists_strict_signs {f : ℝ → ℝ} {k : ℝ} (hf : HasDerivAt f k 0)
    (hk : k ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ Icc (-ε) ε, ∃ v ∈ Icc (-ε) ε, f u < f 0 ∧ f 0 < f v := by
  obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hf
  have hI : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Icc (-ε) ε := by
    exact Filter.mem_of_superset (Ioo_mem_nhds (by linarith) hε) Ioo_subset_Icc_self
  have hL : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Icc (-ε) ε ∧ t < 0 :=
    (hI.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hR : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc (-ε) ε ∧ 0 < t :=
    (hI.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have : (𝓝[<] (0 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rcases lt_or_gt_of_ne hk with hk | hk
  · obtain ⟨u, ⟨hu, hu0⟩, hs⟩ := (hR.and (hr.eventually_lt_const hk)).exists
    obtain ⟨v, ⟨hv, hv0⟩, hs'⟩ := (hL.and (hl.eventually_lt_const hk)).exists
    rw [slope_def_field, sub_zero, div_neg_iff] at hs hs'
    exact ⟨u, hu, v, hv, sub_neg.mp (hs.resolve_left (fun h ↦ hu0.not_gt h.2)).1,
      sub_pos.mp (hs'.resolve_right (fun h ↦ hv0.not_gt h.2)).1⟩
  · obtain ⟨u, ⟨hu, hu0⟩, hs⟩ := (hL.and (hl.eventually_const_lt hk)).exists
    obtain ⟨v, ⟨hv, hv0⟩, hs'⟩ := (hR.and (hr.eventually_const_lt hk)).exists
    rw [slope_def_field, sub_zero, div_pos_iff] at hs hs'
    exact ⟨u, hu, v, hv, sub_neg.mp (hs.resolve_left (fun h ↦ hu0.not_gt h.2)).1,
      sub_pos.mp (hs'.resolve_right (fun h ↦ hv0.not_gt h.2)).1⟩

/-- The two strict witnesses can be taken in any prescribed angular interval
of positive radius. This is a statement about exact contacts. -/
theorem straddling_of_transverse {p w : ℂ} {a : Circle} (hd : dist w (site p a) = 1)
    (ht : ((w - p) * conj (a : ℂ)).im ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    w ∈ HNOpenTopology.straddling ((fun t ↦ site p (turn a t)) '' Icc (-ε) ε) := by
  have hk : -2 * ((w - p) * conj (a : ℂ)).im ≠ 0 := mul_ne_zero (by norm_num) ht
  obtain ⟨u, hu, v, hv, hl, hr⟩ := exists_strict_signs (hasDerivAt_sqDist_turn p w a) hk hε
  have h1 : normSq (w - site p (turn a 0)) = 1 := by
    rw [turn_zero, normSq_sub_eq_dist_sq, hd, one_pow]
  rw [h1] at hl hr
  exact ⟨_, mem_image_of_mem _ hu, _, mem_image_of_mem _ hv, sqDist_lt_one hl, one_lt_sqDist hr⟩

/-- A neighborhood of zero contains a closed angular interval of positive radius. -/
theorem interval_of_eventually {f : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, f t) :
    ∃ ε > 0, ∀ t ∈ Icc (-ε) ε, f t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ / 2, by positivity, fun t ht ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A whole neighborhood of source angles is in the support. No exclusion is
inferred merely from membership at the one contact angle. -/
theorem no_F_of_transverse (P : Paint) {p w : ℂ} {i : Label} {a : Circle}
    (harc : ∀ᶠ b in 𝓝 a, site p b ∈ P.F i) (hd : dist w (site p a) = 1)
    (hp : w ≠ p) (ht : w ≠ p + 2 * (a : ℂ)) : w ∉ P.F i := by
  have hc : Tendsto (turn a) (𝓝 0) (𝓝 a) := by
    rw [show 𝓝 a = 𝓝 (turn a 0) by rw [turn_zero]]
    exact (continuous_turn a).continuousAt
  have h : ∀ᶠ t in 𝓝 0, site p (turn a t) ∈ P.F i := hc.eventually harc
  obtain ⟨ε, hε, hI⟩ := interval_of_eventually h
  exact P.strict_no_F
    (isPreconnected_Icc.image _ (((continuous_site p).comp (continuous_turn a)).continuousOn))
    (image_subset_iff.mpr hI) (straddling_of_transverse hd (transverse_of_exact hd hp ht) hε)

private theorem contact_ne_root {p : ℂ} {a b : Circle} (h : a ≠ -b) : contact p a b ≠ p := by
  intro he
  apply h
  apply Circle.ext
  simp only [Circle.coe_neg]
  unfold contact at he
  apply (eq_neg_iff_add_eq_zero).2
  linear_combination he

private theorem contact_ne_tangent {p : ℂ} {a b : Circle} (h : a ≠ b) :
    contact p a b ≠ p + 2 * (a : ℂ) := by
  intro he
  apply h
  apply Circle.ext
  unfold contact at he
  linear_combination -he

/-- Two independent angles, with the two genuine source arcs as hypotheses. -/
theorem contact_excludes_left (P : Paint) {p : ℂ} {a b : Circle} {i : Label}
    (ha : ∀ᶠ v in 𝓝 a, site p v ∈ P.F i) (hab : a ≠ b) (hop : a ≠ -b) :
    contact p a b ∉ P.F i :=
  no_F_of_transverse P ha (dist_contact_site_left p a b) (contact_ne_root hop)
    (contact_ne_tangent hab)

theorem contact_excludes_right (P : Paint) {p : ℂ} {a b : Circle} {i : Label}
    (hb : ∀ᶠ v in 𝓝 b, site p v ∈ P.F i) (hab : a ≠ b) (hop : a ≠ -b) :
    contact p a b ∉ P.F i := by
  rw [contact_comm]
  apply contact_excludes_left P hb hab.symm
  intro h
  exact hop (by rw [h, neg_neg])

/-- Independent source windows for an open target window and transverse contacts. -/
theorem contact_windows {p : ℂ} {a b : Circle} {V : Set ℂ} (hV : IsOpen V)
    (hx : contact p a b ∈ V) (hab : a ≠ b) (hop : a ≠ -b) :
    ∃ U W : Set Circle, IsOpen U ∧ IsOpen W ∧ a ∈ U ∧ b ∈ W ∧
      ∀ a' ∈ U, ∀ b' ∈ W, contact p a' b' ∈ V ∧ a' ≠ b' ∧ a' ≠ -b' := by
  let Z : Set (Circle × Circle) := {z | contact p z.1 z.2 ∈ V ∧ z.1 ≠ z.2 ∧ z.1 ≠ -z.2}
  have hZ : IsOpen Z := (hV.preimage (continuous_contact p)).inter
    ((isOpen_ne_fun continuous_fst continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd.neg))
  obtain ⟨U, W, hU, hW, ha, hb, hsub⟩ := isOpen_prod_iff.mp hZ a b ⟨hx, hab, hop⟩
  exact ⟨U, W, hU, hW, ha, hb, fun a' ha' b' hb' ↦ hsub (mk_mem_prod ha' hb')⟩

/-- The one-step rotation of the regular unit hexagon. -/
def hexStep : Circle := Circle.exp (Real.pi / 3)

/-- Rotation by `π/3`, on the angular circle. -/
def rotate : Circle ≃ₜ Circle := Homeomorph.mulLeft hexStep

/-- The preceding slot. -/
def prev : Circle → Circle := rotate.symm

theorem rotate_apply (a : Circle) : rotate a = hexStep * a := rfl
theorem prev_apply (a : Circle) : prev a = hexStep⁻¹ * a := rfl

@[simp] theorem rotate_prev (a : Circle) : rotate (prev a) = a := rotate.apply_symm_apply _
@[simp] theorem prev_rotate (a : Circle) : prev (rotate a) = a := rotate.symm_apply_apply _

theorem iterate_rotate (j : ℕ) (a : Circle) : (rotate^[j]) a = hexStep ^ j * a := by
  induction j with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply', rotate_apply, ih, pow_succ', mul_assoc]

private theorem hexStep_cube_coe : ((hexStep ^ 3 : Circle) : ℂ) = -1 := by
  rw [hexStep, ← Circle.exp_natCast_mul, show (↑(3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by
    push_cast; ring, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem iterate_rotate_three (a : Circle) : (rotate^[3]) a = -a := by
  apply Circle.ext
  rw [iterate_rotate, Circle.coe_mul, hexStep_cube_coe, neg_one_mul, Circle.coe_neg]

theorem iterate_rotate_six (a : Circle) : (rotate^[6]) a = a := by
  rw [show (6 : ℕ) = 3+3 by decide, iterate_add_apply, iterate_rotate_three,
    iterate_rotate_three, neg_neg]

private theorem hexStep_re : (hexStep : ℂ).re = 1/2 := by
  rw [hexStep, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]

private theorem hexStep_add_inv : (hexStep : ℂ) + (hexStep⁻¹ : Circle) = 1 := by
  rw [Circle.coe_inv_eq_conj]
  apply Complex.ext
  · norm_num [hexStep_re]
  · simp

@[simp] theorem dist_adjacent (p : ℂ) (a : Circle) : dist (site p (rotate a)) (site p a) = 1 := by
  have h : Complex.normSq ((hexStep : ℂ) - 1) = 1 := by
    rw [Complex.normSq_sub, Circle.normSq_coe, Complex.normSq_one]
    simp [hexStep_re]
    try norm_num
  rw [site, site, dist_add_left, dist_eq_norm, rotate_apply, Circle.coe_mul]
  rw [show (hexStep : ℂ) * (a : ℂ) - (a : ℂ) = ((hexStep : ℂ) - 1) * (a : ℂ) by ring,
    norm_mul, Circle.norm_coe, mul_one]
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg ((hexStep : ℂ) - 1)]

/-- Persistent support at a slot excludes that support at the next slot. -/
theorem adjacent_excludes (P : Paint) {p : ℂ} {a : Circle} {i : Label}
    (ha : ∀ᶠ b in 𝓝 a, site p b ∈ P.F i) : site p (rotate a) ∉ P.F i := by
  refine no_F_of_transverse P ha (dist_adjacent p a) (fun h ↦ ?_) (fun h ↦ ?_)
  · have h' := dist_site_root p (rotate a)
    rw [h, dist_self] at h'; norm_num at h'
  · have he := congrArg (fun z : ℂ ↦ ‖z-p‖) h
    simp [site, Circle.norm_coe] at he

@[simp] theorem contact_prev_rotate (p : ℂ) (t : Circle) :
    contact p (prev t) (rotate t) = site p t := by
  simp only [contact, site, prev_apply, rotate_apply, Circle.coe_mul, add_assoc]
  rw [← add_mul, add_comm _ (hexStep : ℂ), hexStep_add_inv, one_mul]

private theorem crossing_slots (t : Circle) : prev t ≠ rotate t ∧ prev t ≠ -rotate t := by
  have h := contact_prev_rotate 0 t
  simp only [contact, site, zero_add] at h
  constructor
  · intro he
    rw [he, ← two_mul] at h
    have hn := congrArg norm h
    norm_num [norm_mul, Circle.norm_coe] at hn
  · intro he
    rw [he, Circle.coe_neg, neg_add_cancel] at h
    exact Circle.coe_ne_zero t h.symm

/-- The windows about the two source slots that straddle the target slot. -/
theorem crossing_windows (p : ℂ) (t : Circle) {V : Set ℂ} (hV : IsOpen V) (ht : site p t ∈ V) :
    ∃ U W : Set Circle, IsOpen U ∧ IsOpen W ∧ prev t ∈ U ∧ rotate t ∈ W ∧
      ∀ a ∈ U, ∀ b ∈ W, contact p a b ∈ V ∧ a ≠ b ∧ a ≠ -b :=
  contact_windows hV (by simpa using ht) (crossing_slots t).1 (crossing_slots t).2

/-- A supported contact curve through the target slot crosses the unit rim
strictly. The hypothesis is *after* taking limits of transverse contacts. -/
theorem crossing_excludes_root (P : Paint) {p : ℂ} {t : Circle} {i : Label}
    (h : ∀ᶠ b in 𝓝 (rotate t), contact p (prev t) b ∈ P.F i) : p ∉ P.F i := by
  have hd : dist p (site (site p (prev t)) (rotate t)) = 1 := by
    rw [show site (site p (prev t)) (rotate t) = contact p (prev t) (rotate t) by rfl,
      contact_prev_rotate, dist_comm, dist_site_root]
  apply no_F_of_transverse P h hd
  · intro he
    have hd' := dist_site_root p (prev t)
    change p = site p (prev t) at he
    rw [← he, dist_self] at hd'; norm_num at hd'
  · intro he
    have hp : (prev t : ℂ) = -(2 * (rotate t : ℂ)) := by linear_combination -he
    have hn := congrArg norm hp
    norm_num [norm_mul, Circle.norm_coe] at hn

/-- Passing to a closed set by means of one local phase trace. -/
theorem mem_closed_of_locally {α : Type*} [TopologicalSpace α] {A C : Set α} {a : α}
    (ha : a ∈ closure A) (hC : IsClosed C) (h : ∀ᶠ x in 𝓝 a, x ∈ A → x ∈ C) : a ∈ C := by
  by_contra hn
  obtain ⟨x, hx, hA⟩ := mem_closure_iff_nhds.mp ha _
    (h.and (hC.isOpen_compl.mem_nhds hn))
  exact hx.2 (hx.1 hA)

/-- First close the independent `a`-sources, then use density in `b` to put
the **whole** crossing curve in the support. -/
theorem crossing_of_dense_forcing (P : Paint) {p : ℂ} {t : Circle} {i : Label}
    {G U W : Set Circle} (hG : Dense G) (hU : IsOpen U) (hW : IsOpen W)
    (ha : prev t ∈ U) (hb : rotate t ∈ W)
    (force : ∀ b ∈ W ∩ G, ∃ A : Set Circle, prev t ∈ closure A ∧
      ∀ a ∈ U ∩ A, contact p a b ∈ P.F i) : p ∉ P.F i := by
  have hc₁ (b : Circle) : Continuous (fun a ↦ contact p a b) := by
    exact (continuous_contact p).comp (continuous_id.prodMk continuous_const)
  have hc₂ : Continuous (fun b ↦ contact p (prev t) b) := by
    exact (continuous_contact p).comp (continuous_const.prodMk continuous_id)
  have every (b : Circle) (hb' : b ∈ W) : contact p (prev t) b ∈ P.F i := by
    change b ∈ (fun v ↦ contact p (prev t) v) ⁻¹' P.F i
    refine mem_closed_of_locally (hG b) ((P.isClosed_F i).preimage hc₂) ?_
    filter_upwards [hW.mem_nhds hb'] with b' hbW hbG
    obtain ⟨A, hcl, hforce⟩ := force b' ⟨hbW, hbG⟩
    change prev t ∈ (fun v ↦ contact p v b') ⁻¹' P.F i
    refine mem_closed_of_locally hcl ((P.isClosed_F i).preimage (hc₁ b')) ?_
    filter_upwards [hU.mem_nhds ha] with a haU haA
    exact hforce a ⟨haU, haA⟩
  exact crossing_excludes_root P (Filter.Eventually.mono (hW.mem_nhds hb) fun b hbW ↦ every b hbW)


/-- The real projection onto the unit direction `a`. -/
private def proj (d : ℂ) (a : Circle) : ℝ := (d * conj (a : ℂ)).re

private theorem normSq_radial (p d : ℂ) (a : Circle) (r : ℝ) :
    normSq ((p + (r : ℂ) * d) - site p a) = 1 - 2 * r * proj d a + r ^ 2 * normSq d := by
  rw [normSq_sub_site, add_sub_cancel_left, Complex.normSq_mul, Complex.normSq_ofReal, mul_assoc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, add_zero, sub_zero, proj]
  ring

private theorem radial_close {p d : ℂ} {a : Circle} (h : 0 < proj d a) :
    ∀ᶠ r : ℝ in 𝓝 0, 0 < r → dist (p + (r : ℂ) * d) (site p a) < 1 := by
  have hc : Continuous (fun r : ℝ ↦ r * normSq d) := continuous_id.mul continuous_const
  have hn : ∀ᶠ r : ℝ in 𝓝 0, r * normSq d < 2 * proj d a :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using mul_pos (by norm_num : 0 < (2:ℝ)) h)
  filter_upwards [hn] with r hr hrpos
  apply sqDist_lt_one
  rw [normSq_radial]
  nlinarith [mul_pos hrpos (sub_pos.mpr hr)]

private theorem radial_far {p d : ℂ} {a : Circle} (h : proj d a < 0) {r : ℝ} (hr : 0 < r) :
    1 < dist (p + (r : ℂ) * d) (site p a) := by
  apply one_lt_sqDist
  rw [normSq_radial]
  nlinarith [mul_neg_of_pos_of_neg hr h, mul_nonneg (sq_nonneg r) (Complex.normSq_nonneg d)]

private theorem proj_neg_left (d : ℂ) (a : Circle) : proj (-d) a = -proj d a := by simp [proj]
private theorem proj_neg_right (d : ℂ) (a : Circle) : proj d (-a) = -proj d a := by simp [proj]

theorem turn_neg (a : Circle) (t : ℝ) : turn (-a) t = -turn a t := by
  apply Circle.ext
  simp [turn]

private theorem proj_rotated (a : Circle) (δ c : ℝ) :
    proj ((a : ℂ) * ((c : ℂ) + I)) (turn a δ) = c * Real.cos δ + Real.sin δ := by
  have ha : (a : ℂ) * conj (a : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have he : ((a : ℂ) * ((c : ℂ) + I)) * conj (turn a δ : ℂ) =
      ((a : ℂ) * conj (a : ℂ)) * (((c : ℂ) + I) * conj (Circle.exp δ : ℂ)) := by
    simp only [turn, Circle.coe_mul, map_mul]
    ring
  unfold proj
  rw [he, ha, one_mul]
  simp [Complex.mul_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private theorem exists_cone_directions (a : Circle) {δ : ℝ} (hδ : 0 < δ) (hπ : δ < Real.pi) :
    ∃ d e : ℂ, 0 < proj d (turn a δ) ∧ proj d (turn a (-δ)) < 0 ∧
      0 < proj e (turn a δ) ∧ proj e (turn a (-δ)) < 0 ∧
      ∀ v : Circle, proj d v ≠ 0 ∨ proj e v ≠ 0 := by
  let D (c : ℝ) := (a : ℂ) * ((c : ℂ) + I)
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ hπ
  have hdpos : 0 < proj (D 0) (turn a δ) := by unfold D; rw [proj_rotated]; simpa using hsin
  have hdneg : proj (D 0) (turn a (-δ)) < 0 := by unfold D; rw [proj_rotated]; simpa using hsin
  have hc (b : Circle) : Continuous (fun c ↦ proj (D c) b) := by unfold proj D; fun_prop
  have hnear : ∀ᶠ c in 𝓝 0, 0 < proj (D c) (turn a δ) ∧ proj (D c) (turn a (-δ)) < 0 :=
    (continuousAt_const.eventually_lt (hc _).continuousAt hdpos).and
      ((hc _).continuousAt.eventually_lt continuousAt_const hdneg)
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨c, hcpos, hce⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and
    (hnear.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨D 0, D c, hdpos, hdneg, hce.1, hce.2, fun v ↦ ?_⟩
  by_contra! hn
  let z := (a : ℂ) * conj (v : ℂ)
  have hz : normSq z = 1 := by simp [z, Complex.normSq_mul]
  have hf (u : ℝ) : proj (D u) v = u * z.re - z.im := by
    unfold proj D
    rw [show ((a : ℂ) * ((u : ℂ) + I)) * conj (v : ℂ) = ((u : ℂ) + I) * z by unfold z; ring]
    simp [Complex.mul_re]
  rw [hf 0, hf c] at hn
  have hzIm : z.im = 0 := by linarith [hn.1]
  have hzRe : z.re = 0 := (mul_eq_zero.mp (by linarith [hn.2] : c * z.re = 0)).resolve_left hcpos.ne'
  simp [Complex.normSq_apply, hzRe, hzIm] at hz

/-- The two endpoint tests for an arc, with both signs of a transverse direction. -/
private theorem arc_both_rays {p d : ℂ} {u v : Circle} {K : Set ℂ}
    (hU : site p u ∈ K) (hV : site p v ∈ K)
    (hpos : 0 < proj d u) (hneg : proj d v < 0) :
    ∀ᶠ r : ℝ in 𝓝 0, r ≠ 0 → p + (r : ℂ) * d ∈ HNOpenTopology.straddling K := by
  have hneg' : 0 < proj (-d) v := by simpa [proj_neg_left] using neg_pos.mpr hneg
  have hpos' : proj (-d) u < 0 := by simpa [proj_neg_left] using neg_neg_of_pos hpos
  have hL : ∀ᶠ r : ℝ in 𝓝 0, 0 < -r → dist (p + ((-r : ℝ) : ℂ) * (-d)) (site p v) < 1 := by
    have hc : Tendsto (fun r : ℝ ↦ -r) (𝓝 0) (𝓝 0) := by
      have ht : Tendsto (fun r : ℝ ↦ -r) (𝓝 0) (𝓝 (-(0 : ℝ))) :=
        continuous_neg.continuousAt
      simpa only [neg_zero] using ht
    exact hc.eventually (radial_close (p := p) hneg')
  filter_upwards [radial_close (p := p) hpos, hL] with r hp hn hr
  rcases lt_or_gt_of_ne hr with hr | hr
  · have hm : p + ((-r : ℝ) : ℂ) * (-d) = p + (r : ℂ) * d := by simp
    exact ⟨_, hV, _, hU, hm ▸ hn (neg_pos.mpr hr), hm ▸ radial_far hpos' (neg_pos.mpr hr)⟩
  · exact ⟨_, hU, _, hV, hp hr, radial_far hneg hr⟩

private theorem line_rays_in_support (P : Paint) {p d : ℂ} {s : Label}
    (h : ∀ᶠ r : ℝ in 𝓝 0, r ≠ 0 → p + (r : ℂ) * d ∈ P.F s) :
    ∀ᶠ r : ℝ in 𝓝 0, p + (r : ℂ) * d ∈ P.F s := by
  have hc : Continuous (fun r : ℝ ↦ p + (r : ℂ) * d) := by fun_prop
  have hzero : (0 : ℝ) ∈ (fun r : ℝ ↦ p + (r : ℂ) * d) ⁻¹' P.F s := by
    refine mem_closed_of_locally (A := Ioi (0 : ℝ)) (a := (0 : ℝ)) ?_ ((P.isClosed_F s).preimage hc) ?_
    · simpa only [closure_Ioi, mem_Ici] using (le_rfl : (0 : ℝ) ≤ 0)
    · exact h.mono fun _ hr (hpos : (0 : ℝ) < _) ↦ hr (ne_of_gt hpos)
  exact h.mono fun r hr ↦ by
    by_cases he : r = 0
    · subst r; exact hzero
    · exact hr he

/-- Opposite pair arcs that between them exclude all labels except `s`
produce a full rim in the open complement of `F_s`. The arcs may be
arbitrarily short; the two crossing line segments are chosen afterwards. -/
theorem support_and_rim_of_antipodal_arcs (P : Paint) {p : ℂ} {a : Circle}
    (E B : Finset Label) (s : Label) (hcover : ∀ i : Label, i ≠ s → i ∈ E ∨ i ∈ B)
    (hE : ∀ᶠ b in 𝓝 a, ∀ i ∈ E, site p b ∈ P.F i)
    (hB : ∀ᶠ b in 𝓝 (-a), ∀ i ∈ B, site p b ∈ P.F i) :
    p ∈ P.F s ∧ ∀ v : Circle, site p v ∉ P.F s := by
  have ht (b : Circle) : Tendsto (turn b) (𝓝 0) (𝓝 b) := by
    rw [show 𝓝 b = 𝓝 (turn b 0) by rw [turn_zero]]
    exact (continuous_turn b).continuousAt
  have hnear := ((ht a).eventually hE).and ((ht (-a)).eventually hB)
  have hπ : ∀ᶠ t : ℝ in 𝓝 0, |t| < Real.pi := by
    simpa only [abs_zero] using
      (continuous_abs.continuousAt (x := (0:ℝ))).eventually_lt continuousAt_const
        (show |(0:ℝ)| < Real.pi by simp [Real.pi_pos])
  obtain ⟨δ, hδ, hI⟩ := interval_of_eventually (hnear.and hπ)
  have hδI : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have hnδI : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hδπ : δ < Real.pi := by simpa [abs_of_pos hδ] using (hI δ hδI).2
  obtain ⟨d, e, hd, hdn, he, hen, hspan⟩ := exists_cone_directions a hδ hδπ
  let K := (fun t ↦ site p (turn a t)) '' Icc (-δ) δ
  let L := (fun t ↦ site p (turn (-a) t)) '' Icc (-δ) δ
  have hK : IsPreconnected K :=
    isPreconnected_Icc.image _ (((continuous_site p).comp (continuous_turn a)).continuousOn)
  have hL : IsPreconnected L :=
    isPreconnected_Icc.image _ (((continuous_site p).comp (continuous_turn (-a))).continuousOn)
  have hKF (i : Label) (hi : i ∈ E) : K ⊆ P.F i := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hI t ht).1.1 i hi
  have hLF (i : Label) (hi : i ∈ B) : L ⊆ P.F i := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hI t ht).1.2 i hi
  have along (f : ℂ) (hf : 0 < proj f (turn a δ)) (hfn : proj f (turn a (-δ)) < 0) :
      ∀ᶠ r : ℝ in 𝓝 0, p + (r : ℂ) * f ∈ P.F s := by
    have shK := arc_both_rays (d := f) (K := K)
      (mem_image_of_mem _ hδI) (mem_image_of_mem _ hnδI) hf hfn
    have shL := arc_both_rays (d := f) (K := L)
      (mem_image_of_mem _ hnδI) (mem_image_of_mem _ hδI)
      (by simpa [turn_neg, proj_neg_right] using neg_pos.mpr hfn)
      (by simpa [turn_neg, proj_neg_right] using neg_neg_of_pos hf)
    apply line_rays_in_support P
    filter_upwards [shK, shL] with r hk hl hr
    obtain ⟨i, hi⟩ := P.cover (p + (r : ℂ) * f)
    by_cases his : i = s
    · simpa only [his] using hi
    · rcases hcover i his with hiE | hiB
      · exact (P.strict_no_F hK (hKF i hiE) (hk hr) hi).elim
      · exact (P.strict_no_F hL (hLF i hiB) (hl hr) hi).elim
  obtain ⟨ε, hε, hSeg⟩ := interval_of_eventually ((along d hd hdn).and (along e he hen))
  let C (f : ℂ) := (fun r : ℝ ↦ p + (r : ℂ) * f) '' Icc (-ε) ε
  have csub (f : ℂ) (hf : f = d ∨ f = e) : C f ⊆ P.F s := by
    rintro _ ⟨r, hr, rfl⟩
    rcases hf with rfl | rfl
    · exact (hSeg r hr).1
    · exact (hSeg r hr).2
  have ccon (f : ℂ) : IsPreconnected (C f) := by
    apply isPreconnected_Icc.image
    exact (show Continuous (fun r : ℝ ↦ p + (r : ℂ) * f) by fun_prop).continuousOn
  refine ⟨?_, ?_⟩
  · simpa using (hSeg 0 ⟨by linarith, hε.le⟩).1
  intro v
  have cross (f : ℂ) (hf : proj f v ≠ 0) : site p v ∈ HNOpenTopology.straddling (C f) := by
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hε' : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < ε :=
      (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      ((show ∀ᶠ r : ℝ in 𝓝 0, r < ε from Iio_mem_nhds hε).filter_mono nhdsWithin_le_nhds)
    have fmem {r : ℝ} (hr : 0 < r) (hrε : r < ε) :
        p + (r : ℂ) * f ∈ C f ∧ p + (r : ℂ) * (-f) ∈ C f := by
      exact ⟨⟨r, ⟨by linarith, hrε.le⟩, rfl⟩, ⟨-r, ⟨by linarith, by linarith⟩, by simp⟩⟩
    rcases lt_or_gt_of_ne hf with hn | hp
    · have hp' : 0 < proj (-f) v := by simpa only [proj_neg_left] using neg_pos.mpr hn
      obtain ⟨r, ⟨hr, hrε⟩, hc'⟩ :=
        (hε'.and ((radial_close (p := p) hp').filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨_, (fmem hr hrε).2, _, (fmem hr hrε).1, by rw [dist_comm]; exact hc' hr,
        by rw [dist_comm]; exact radial_far hn hr⟩
    · have hn' : proj (-f) v < 0 := by simpa only [proj_neg_left] using neg_neg_of_pos hp
      obtain ⟨r, ⟨hr, hrε⟩, hc'⟩ :=
        (hε'.and ((radial_close (p := p) hp).filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨_, (fmem hr hrε).1, _, (fmem hr hrε).2, by rw [dist_comm]; exact hc' hr,
        by rw [dist_comm]; exact radial_far hn' hr⟩
  rcases hspan v with h | h
  · exact P.strict_no_F (ccon d) (csub _ (Or.inl rfl)) (cross d h)
  · exact P.strict_no_F (ccon e) (csub _ (Or.inr rfl)) (cross e h)


/-- In particular, the excluded support misses the entire unit rim. -/
theorem rim_avoids_of_antipodal_arcs (P : Paint) {p : ℂ} {a : Circle}
    (E B : Finset Label) (s : Label) (hcover : ∀ i : Label, i ≠ s → i ∈ E ∨ i ∈ B)
    (hE : ∀ᶠ b in 𝓝 a, ∀ i ∈ E, site p b ∈ P.F i)
    (hB : ∀ᶠ b in 𝓝 (-a), ∀ i ∈ B, site p b ∈ P.F i) :
    ∀ v : Circle, site p v ∉ P.F s :=
  (support_and_rim_of_antipodal_arcs P E B s hcover hE hB).2

@[simp] theorem circle_exp_pi : Circle.exp Real.pi = -1 := by
  apply Circle.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

theorem turn_add_step (a : Circle) (t : ℝ) :
    turn a (t + Real.pi / 3) = rotate (turn a t) := by
  simp only [turn, rotate_apply, hexStep, Circle.exp_add]
  ac_rfl

/-- An open angular interval cannot be exhausted by finitely many exceptional directions. -/
theorem exists_avoiding_finite {O bad : Set Circle} (hO : IsOpen O) (hne : O.Nonempty)
    (hbad : bad.Finite) : (O ∩ badᶜ).Nonempty := by
  have single (a : Circle) : Dense ({a} : Set Circle)ᶜ := by
    apply dense_compl_singleton_iff_not_open.mpr
    intro ho
    rcases isClopen_iff.mp ⟨isClosed_singleton, ho⟩ with h | h
    · have h' : a ∈ ({a} : Set Circle) := by simp
      rw [h] at h'
      exact h'
    · have h' : -a ∈ ({a} : Set Circle) := h.symm ▸ mem_univ _
      exact a.neg_ne_self (mem_singleton_iff.mp h')
  have hd : Dense badᶜ := by
    induction bad, hbad using Set.Finite.induction_on with
    | empty => simp [dense_univ]
    | @insert a S ha hS ih =>
      rw [Set.insert_eq, compl_union]
      exact (single a).inter_of_isOpen_left ih isClosed_singleton.isOpen_compl
  exact hd.inter_open_nonempty _ hO hne

/-- Every point on the geometric unit sphere is a rim site. -/
theorem range_site (p : ℂ) : range (site p) = sphere p 1 := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    exact dist_site_root p a
  · intro hz
    let a : Circle := ⟨z - p, by
      change z - p ∈ sphere (0 : ℂ) 1
      exact mem_sphere_zero_iff_norm.mpr (by rw [← dist_eq_norm]; exact hz)⟩
    exact ⟨a, by change p + (z - p) = z; abel⟩


/-- A support disjoint from the unit rim misses a uniform open collar. -/
theorem collar_of_rim_avoids (P : Paint) {p : ℂ} {i : Label}
    (h : ∀ v : Circle, site p v ∉ P.F i) :
    ∃ ε > 0, thickening ε (sphere p 1) ⊆ (P.F i)ᶜ := by
  apply (isCompact_sphere p 1).exists_thickening_subset_open (P.isClosed_F i).isOpen_compl
  rw [← range_site]
  rintro _ ⟨v,rfl⟩
  exact h v

/-- The radial squared-distance derivative of the supported crossing curve
at its central contact is exactly `-√3`. -/
theorem hasDerivAt_crossing_sqRadius (p : ℂ) (t : Circle) :
    HasDerivAt (fun u : ℝ ↦ normSq (contact p (prev t) (turn (rotate t) u) - p))
      (-Real.sqrt 3) 0 := by
  have ht : (t : ℂ) * conj (t : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hquot : (prev t : ℂ) * conj (rotate t : ℂ) = -(hexStep : ℂ) := by
    simp only [prev_apply, rotate_apply, Circle.coe_mul, map_mul, ← Circle.coe_inv_eq_conj]
    have he : (↑hexStep⁻¹ * (t : ℂ)) * (↑hexStep⁻¹ * (↑t⁻¹ : ℂ)) =
        (↑hexStep⁻¹ : ℂ)^2 * ((t : ℂ) * conj (t : ℂ)) := by
      rw [Circle.coe_inv_eq_conj t]; ring
    rw [he, ht, mul_one]
    apply mul_right_cancel₀ (pow_ne_zero 2 (Circle.coe_ne_zero hexStep))
    rw [Circle.coe_inv, ← mul_pow, inv_mul_cancel₀ (Circle.coe_ne_zero hexStep), one_pow]
    have h := hexStep_cube_coe
    rw [Circle.coe_pow] at h
    rw [neg_mul, ← pow_succ', h, neg_neg]
  have him : (hexStep : ℂ).im = Real.sqrt 3 / 2 := by
    rw [hexStep, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
  have hc := hasDerivAt_sqDist_turn (site p (prev t)) p (rotate t)
  have hd : -2 * ((p - site p (prev t)) * conj (rotate t : ℂ)).im = -Real.sqrt 3 := by
    rw [show p - site p (prev t) = -(prev t : ℂ) by unfold site; abel,
      neg_mul (prev t : ℂ), Complex.neg_im, hquot, Complex.neg_im, him]
    ring
  rw [hd] at hc
  have hf : (fun u : ℝ ↦ normSq (contact p (prev t) (turn (rotate t) u) - p)) =
      (fun u : ℝ ↦ normSq (p - site (site p (prev t)) (turn (rotate t) u))) := by
    funext u
    rw [show site (site p (prev t)) (turn (rotate t) u) = contact p (prev t) (turn (rotate t) u) by rfl,
      ← normSq_neg (p - contact p (prev t) (turn (rotate t) u)), neg_sub]
  rwa [hf]

end
end HN.Rim
