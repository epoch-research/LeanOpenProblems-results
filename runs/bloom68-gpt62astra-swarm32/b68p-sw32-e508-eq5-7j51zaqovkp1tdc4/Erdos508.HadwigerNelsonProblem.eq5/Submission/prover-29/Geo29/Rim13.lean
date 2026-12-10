import Mathlib

/-! # A radius-√3 circle is not covered by two regular closed hues

A relative open arc of one hue excludes that hue at its transverse unit-chord
neighbors. Under a two-hue cover this exchanges the closed angular traces,
even when they overlap. Their periods then include both `2 * π` and twice the
unit-chord angle. These generate a dense additive subgroup at radius `√3`.

The public interfaces are `Rim13.not_sphere_subset_union` (with `Sweep`),
`Rim13.not_sphere_subset_regular`, and `Rim13.not_sphere_subset_open_closures`.
The parameterized forms are `Rim13.exists_missed_angle` and (in sixth-turn units)
`Rim13.exists_missed_adjacent_sum`.
-/

open Set Filter Topology

noncomputable section
namespace Rim13

/-- The strict sweep condition, definitionally `Square13.Sweep` from MatchArc. -/
def Sweep (K : Set ℂ) : Prop := ∀ (X : Set ℂ), X ⊆ K → IsPreconnected X → ∀ (z : ℂ),
  (∃ x ∈ X, dist z x < 1) → (∃ y ∈ X, 1 < dist z y) → z ∉ K

def ray (t : ℝ) : ℂ := Circle.exp t

def rim (p : ℂ) (r : ℝ) (t : ℝ) : ℂ := p + (r : ℂ) * ray t

private lemma continuous_rim (p : ℂ) (r : ℝ) : Continuous (rim p r) := by
  have h : Continuous ray := continuous_subtype_val.comp Circle.exp.continuous
  exact continuous_const.add (continuous_const.mul h)

private lemma rim_mem_sphere (p : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    rim p r t ∈ Metric.sphere p r := by
  simp [rim, ray, abs_of_nonneg hr]

private lemma rim_periodic (p : ℂ) (r : ℝ) : Function.Periodic (rim p r) (2 * Real.pi) := by
  intro t
  simp only [rim, ray, Circle.periodic_exp t]

/-- Squared chord length, in real angular coordinates. -/
lemma rim_dist_sq (p : ℂ) (r s t : ℝ) :
    dist (rim p r s) (rim p r t) ^ 2 = 2 * r ^ 2 * (1 - Real.cos (s - t)) := by
  have re (u : ℝ) : (ray u).re = Real.cos u := Complex.exp_ofReal_mul_I_re u
  have im (u : ℝ) : (ray u).im = Real.sin u := Complex.exp_ofReal_mul_I_im u
  simp only [rim, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
    mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, re, im, Real.cos_sub]
  linear_combination r ^ 2 * (Real.sin_sq_add_cos_sq s) + r ^ 2 * (Real.sin_sq_add_cos_sq t)

/-- The checking circle centered at the unit neighbor at angle `t+a` crosses the
supported open arc at `t`; it is not enough to just use the unit chord itself. -/
lemma exclude_shift {K : Set ℂ} (hS : Sweep K) (p : ℂ) {r a t : ℝ}
    (hu : 2 * r ^ 2 * (1 - Real.cos a) = 1) (hsin : Real.sin a ≠ 0)
    (hK : ∀ᶠ s in 𝓝 t, rim p r s ∈ K) : rim p r (t + a) ∉ K := by
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp hK
  let X := rim p r '' Metric.ball t d
  have hX : X ⊆ K := by rintro _ ⟨s, hs, rfl⟩; exact hsub hs
  have hc : IsPreconnected X := Metric.isPreconnected_ball.image _ (continuous_rim p r).continuousOn
  let F := fun s : ℝ ↦ 2 * r ^ 2 * (1 - Real.cos ((t + a) - s))
  have hF (s) : F s = dist (rim p r (t + a)) (rim p r s) ^ 2 := (rim_dist_sq ..).symm
  have h0 : F t = 1 := by simpa [F] using hu
  have hder : HasDerivAt F (-(2 * r ^ 2 * Real.sin a)) t := by
    simpa [F, Function.comp_def] using ((((Real.hasDerivAt_cos ((t + a) - t)).comp t
      ((hasDerivAt_id t).const_sub (t + a))).const_sub 1).const_mul (2 * r ^ 2))
  have dr : deriv F t ≠ 0 := by
    have hne : 2 * r ^ 2 ≠ 0 := fun h ↦ by rw [h] at hu; norm_num at hu
    rw [hder.deriv]
    exact neg_ne_zero.mpr (mul_ne_zero hne hsin)
  apply hS X hX hc
  · by_contra! H
    apply dr
    apply IsLocalMin.deriv_eq_zero
    filter_upwards [Metric.ball_mem_nhds t hd] with s hs
    rw [h0, hF]
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (H _ ⟨s, hs, rfl⟩) 2
  · by_contra! H
    apply dr
    apply IsLocalMax.deriv_eq_zero
    filter_upwards [Metric.ball_mem_nhds t hd] with s hs
    rw [h0, hF]
    simpa using pow_le_pow_left₀ dist_nonneg (H _ ⟨s, hs, rfl⟩) 2

/-- Unit-chord angle at radius `√3`. -/
def alpha : ℝ := Real.arccos (5 / 6)

lemma cos_alpha : Real.cos alpha = 5 / 6 := Real.cos_arccos (by norm_num) (by norm_num)

lemma sin_alpha_ne : Real.sin alpha ≠ 0 := by
  intro h
  have he := Real.sin_sq_add_cos_sq alpha
  norm_num [h, cos_alpha] at he

lemma irrational_alpha_div_pi : Irrational (alpha / Real.pi) := by
  rintro ⟨q, hq⟩
  have hn := niven (θ := alpha) ⟨q, (div_eq_iff Real.pi_ne_zero).mp hq.symm⟩
    ⟨(5 / 6 : ℚ), by norm_num [cos_alpha]⟩
  norm_num [cos_alpha] at hn

/-- A nonempty closed subset of the real line with two incommensurable periods is the whole line. -/
private lemma closed_periodic_all {S : Set ℝ} {u v : ℝ} (hS : IsClosed S) (hne : S.Nonempty)
    (hu : Function.Periodic (fun t ↦ t ∈ S) u) (hv : Function.Periodic (fun t ↦ t ∈ S) v)
    (hirr : Irrational (u / v)) : ∀ t, t ∈ S := by
  let periods : AddSubgroup ℝ := {
    carrier := {a | Function.Periodic (fun t ↦ t ∈ S) a}
    zero_mem' := fun t ↦ by simp
    add_mem' := fun ha hb ↦ ha.add_period hb
    neg_mem' := fun ha ↦ ha.neg }
  have hsub : AddSubgroup.closure {u, v} ≤ periods := by
    rw [AddSubgroup.closure_le]
    exact pair_subset_iff.mpr ⟨hu, hv⟩
  obtain ⟨b, hb⟩ := hne
  have hd : Dense ((fun x : ℝ ↦ b + x) ⁻¹' S) := (dense_addSubgroupClosure_pair_iff.mpr hirr).mono (by
    intro t ht
    have hp : Function.Periodic (fun t ↦ t ∈ S) t := hsub ht
    exact (hp b).symm.mp hb)
  intro t
  have ht := hd (t - b)
  have hC : IsClosed ((fun x : ℝ ↦ b + x) ⁻¹' S) := hS.preimage (by fun_prop)
  rw [hC.closure_eq] at ht
  change b + (t - b) ∈ S at ht
  simpa using ht

/-- Outside `L`, closedness supplies an open arc in the other hue, whose unit
neighbor is excluded by the strict sweep. -/
private lemma shift_hole {K L : Set ℂ} (hsK : Sweep K) (hcL : IsClosed L)
    (p : ℂ) {r a t : ℝ} (hu : 2 * r ^ 2 * (1 - Real.cos a) = 1) (hsin : Real.sin a ≠ 0)
    (cov : ∀ t, rim p r t ∈ K ∪ L) (ht : rim p r t ∉ L) : rim p r (t + a) ∉ K := by
  apply exclude_shift hsK p hu hsin
  have hnear : ∀ᶠ s in 𝓝 t, rim p r s ∉ L :=
    (hcL.isOpen_compl.preimage (continuous_rim p r)).mem_nhds ht
  filter_upwards [hnear] with s hs
  exact (cov s).resolve_right hs

/-- Exclusion holds in the reverse direction too, so translation swaps the
*closed* traces exactly, including angles that occur in both hues. -/
private lemma shift_mem_iff {K L : Set ℂ} (hcK : IsClosed K) (hcL : IsClosed L)
    (hsK : Sweep K) (hsL : Sweep L) (p : ℂ) {r a : ℝ}
    (hu : 2 * r ^ 2 * (1 - Real.cos a) = 1) (hsin : Real.sin a ≠ 0)
    (cov : ∀ t, rim p r t ∈ K ∪ L) (t : ℝ) :
    rim p r (t + a) ∈ K ↔ rim p r t ∈ L := by
  constructor
  · intro h1
    by_contra h2
    exact shift_hole hsK hcL p hu hsin cov h2 h1
  · intro h2
    by_contra h1
    have hh := shift_hole hsL hcK p (t := t+a) (a := -a) (by simpa using hu)
      (by simpa using hsin) (fun t ↦ (cov t).symm) h1
    exact hh (by simpa using h2)

/-- General angular form: a transverse unit chord whose angular size is an
irrational multiple of π obstructs coverage by two closed sweeping sets. -/
theorem not_cover_param_of_irrational {K L : Set ℂ} (hcK : IsClosed K) (hcL : IsClosed L)
    (hsK : Sweep K) (hsL : Sweep L) (p : ℂ) {r a : ℝ}
    (hu : 2 * r ^ 2 * (1 - Real.cos a) = 1) (hsin : Real.sin a ≠ 0) (hirr : Irrational (a / Real.pi)) :
    ¬ ∀ t, rim p r t ∈ K ∪ L := by
  intro cov
  have cov' (t) : rim p r t ∈ L ∪ K := (cov t).symm
  have hKn : {t | rim p r t ∈ K}.Nonempty := by
    by_contra h0
    have hL (t : ℝ) : rim p r t ∈ L := (cov t).resolve_left (fun ht ↦ h0 ⟨t, ht⟩)
    exact exclude_shift hsL p (t := 0) hu hsin (.of_forall hL) (hL _)
  have hper : Function.Periodic (fun t ↦ rim p r t ∈ K) (2 * a) := by
    intro t
    change (rim p r (t + 2 * a) ∈ K) = (rim p r t ∈ K)
    rw [show t + 2 * a = t + a + a by ring]
    exact propext ((shift_mem_iff hcK hcL hsK hsL p hu hsin cov (t + a)).trans
      (shift_mem_iff hcL hcK hsL hsK p hu hsin cov' t))
  have hall := closed_periodic_all (S := {t | rim p r t ∈ K})
    (hcK.preimage (continuous_rim p r)) hKn hper
    (v := 2 * Real.pi) (fun t ↦ congrArg (· ∈ K) (rim_periodic p r t))
    (by rwa [mul_div_mul_left _ _ (two_ne_zero' ℝ)])
  exact exclude_shift hsK p (t := 0) hu hsin (.of_forall hall) (hall _)

/-- For the radius-√3 rim, a missed point can be given by its real angle. -/
theorem exists_missed_angle {K L : Set ℂ} (hcK : IsClosed K) (hcL : IsClosed L)
    (hsK : Sweep K) (hsL : Sweep L) (p : ℂ) :
    ∃ t : ℝ, rim p (Real.sqrt 3) t ∉ K ∪ L := by
  apply Classical.not_forall.mp
  apply not_cover_param_of_irrational hcK hcL hsK hsL p (a := alpha) _ sin_alpha_ne irrational_alpha_div_pi
  rw [Real.sq_sqrt (by norm_num), cos_alpha]
  norm_num

/-- Split the radius-√3 vector into the two adjacent unit directions. -/
lemma rim_split (p : ℂ) (t : ℝ) : rim p (Real.sqrt 3) t =
    p + ray (t - Real.pi / 6) + ray (t + Real.pi / 6) := by
  have re (u : ℝ) : (ray u).re = Real.cos u := Complex.exp_ofReal_mul_I_re u
  have im (u : ℝ) : (ray u).im = Real.sin u := Complex.exp_ofReal_mul_I_im u
  apply Complex.ext <;>
    simp [rim, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, re, im,
      Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_pi_div_six,
      Real.sin_pi_div_six] <;> ring

/-- Adjacent-direction sum version, with angles in sixth-turns as in `Square13.wheel`. -/
theorem exists_missed_adjacent_sum {K L : Set ℂ} (hcK : IsClosed K) (hcL : IsClosed L)
    (hsK : Sweep K) (hsL : Sweep L) (p : ℂ) :
    ∃ x : ℝ, p + ray (x * Real.pi / 3) + ray ((x + 1) * Real.pi / 3) ∉ K ∪ L := by
  obtain ⟨t, ht⟩ := exists_missed_angle hcK hcL hsK hsL p
  rw [rim_split] at ht
  let x := 3 * t / Real.pi - 1 / 2
  have hx : x * Real.pi / 3 = t - Real.pi / 6 := by dsimp [x]; field_simp; ring
  have hx' : (x + 1) * Real.pi / 3 = t + Real.pi / 6 := by dsimp [x]; field_simp; ring
  exact ⟨x, by rwa [hx, hx']⟩

/-- Two closed sweeping hues cannot cover a radius-√3 circle. -/
theorem not_sphere_subset_union {K L : Set ℂ} (hcK : IsClosed K) (hcL : IsClosed L)
    (hsK : Sweep K) (hsL : Sweep L) (p : ℂ) :
    ¬ Metric.sphere p (Real.sqrt 3) ⊆ K ∪ L := by
  obtain ⟨t, ht⟩ := exists_missed_angle hcK hcL hsK hsL p
  exact fun h ↦ ht (h (rim_mem_sphere p (Real.sqrt_nonneg 3) t))

/-- The regularity-to-sweep implication (the same argument as in MatchArc). -/
theorem sweep_closure {O : Set ℂ} (h : ∀ x ∈ O, ∀ y ∈ closure O, dist x y ≠ 1) :
    Sweep (closure O) := by
  intro X hX hc z ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ hz
  have hboth : ∀ᶠ w in 𝓝 z, dist w x < 1 ∧ 1 < dist w y :=
    ((continuous_id.dist continuous_const).continuousAt.eventually_lt continuousAt_const hx').and
      (continuousAt_const.eventually_lt (continuous_id.dist continuous_const).continuousAt hy')
  obtain ⟨w, hwo, hw⟩ := (mem_closure_iff_frequently.mp hz |>.and_eventually hboth).exists
  obtain ⟨b, hb, hb'⟩ := hc.intermediate_value hx hy (continuous_const.dist continuous_id).continuousOn
    (show 1 ∈ Icc (dist w x) (dist w y) from ⟨hw.1.le, hw.2.le⟩)
  exact h w hwo b (hX hb) hb'

/-- Translate the first endpoint a little while approximating the second in `O`. -/
private lemma independent_against_closure {O : Set ℂ} (ho : IsOpen O)
    (hi : ∀ x ∈ O, ∀ y ∈ O, dist x y ≠ 1) : ∀ x ∈ O, ∀ y ∈ closure O, dist x y ≠ 1 := by
  intro x hx y hy hxy
  have hT : Continuous (fun z : ℂ ↦ x + (z - y)) := continuous_const.add (continuous_id.sub continuous_const)
  have hn : O ∈ 𝓝 (x + (y - y)) := by simpa only [sub_self, add_zero] using ho.mem_nhds hx
  have hnear : ∀ᶠ z in 𝓝 y, x + (z - y) ∈ O := hT.continuousAt.preimage_mem_nhds hn
  obtain ⟨z, hz, hxz⟩ := (mem_closure_iff_frequently.mp hy |>.and_eventually hnear).exists
  apply hi _ hxz _ hz
  rw [dist_eq_norm, show x + (z - y) - z = x - y by ring, ← dist_eq_norm]
  exact hxy

/-- Input interface for regular closed colors safe between their interior and support. -/
theorem not_sphere_subset_regular {K L : Set ℂ}
    (hK : K = closure (interior K)) (hL : L = closure (interior L))
    (huK : ∀ x ∈ interior K, ∀ y ∈ K, dist x y ≠ 1)
    (huL : ∀ x ∈ interior L, ∀ y ∈ L, dist x y ≠ 1) (p : ℂ) :
    ¬ Metric.sphere p (Real.sqrt 3) ⊆ K ∪ L := by
  have aux {A : Set ℂ} (hr : A = closure (interior A))
      (hu : ∀ x ∈ interior A, ∀ y ∈ A, dist x y ≠ 1) : IsClosed A ∧ Sweep A := by
    constructor
    · rw [hr]; exact isClosed_closure
    · rw [hr]; apply sweep_closure
      intro x hx y hy
      exact hu x hx y (by rwa [hr])
  exact not_sphere_subset_union (aux hK huK).1 (aux hL huL).1 (aux hK huK).2 (aux hL huL).2 p

/-- Direct open-set formulation. The two open sets need not be disjoint. -/
theorem not_sphere_subset_open_closures {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (huU : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1) (huV : ∀ x ∈ V, ∀ y ∈ V, dist x y ≠ 1)
    (p : ℂ) : ¬ Metric.sphere p (Real.sqrt 3) ⊆ closure U ∪ closure V :=
  not_sphere_subset_union isClosed_closure isClosed_closure
    (sweep_closure (independent_against_closure hU huU))
    (sweep_closure (independent_against_closure hV huV)) p

end Rim13
end

#print axioms Rim13.not_cover_param_of_irrational
#print axioms Rim13.exists_missed_angle
#print axioms Rim13.exists_missed_adjacent_sum
#print axioms Rim13.not_sphere_subset_union
#print axioms Rim13.not_sphere_subset_regular
#print axioms Rim13.not_sphere_subset_open_closures
