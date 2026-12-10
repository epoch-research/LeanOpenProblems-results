import FormalConjecturesUtil

/-!
# Local stability of two unit links in the complex plane
-/

open Set
open scoped Topology

namespace Reg29

/-- Move the second endpoint on the circle, avoiding the first endpoint and its antipode. -/
private theorem regularLink {V : Set ℂ} (hV : IsOpen V) {p q r : ℂ} (hr : r ∈ V)
    (hpq : dist p q = 1) (hrq : dist r q = 1) :
    ∃ r' ∈ V, dist r' q = 1 ∧ 0 < ‖r' - p‖ ∧ ‖r' - p‖ < 2 := by
  let b : Circle := ⟨p - q, mem_sphere_zero_iff_norm.mpr (by simpa [dist_eq_norm] using hpq)⟩
  let a : Circle := ⟨r - q, mem_sphere_zero_iff_norm.mpr (by simpa [dist_eq_norm] using hrq)⟩
  let f : Circle → ℂ := fun u => (u : ℂ) + q
  have hf : Continuous f := continuous_subtype_val.add continuous_const
  have ha : f a ∈ V := by simpa [f, a] using hr
  let : Nontrivial Circle := ⟨⟨_, _, Circle.exp_pi_ne_one⟩⟩
  have hInf := infinite_of_mem_nhds a ((hV.preimage hf).mem_nhds ha)
  obtain ⟨u, hu, havoid⟩ := hInf.exists_notMem_finite (t := {b, -b}) (by simp)
  have hne : u ≠ b ∧ u ≠ -b := by simpa using havoid
  have hd : 0 < ‖(u : ℂ) - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hne.1 (Circle.ext h))
  have hsum : (u : ℂ) + b ≠ 0 := fun h => hne.2 (Circle.ext (eq_neg_of_add_eq_zero_left h))
  have hpar := parallelogram_law_with_norm ℝ (u : ℂ) (b : ℂ)
  rw [Circle.norm_coe, Circle.norm_coe] at hpar
  have hlt : ‖(u : ℂ) - b‖ < 2 := by
    apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hsum)]
  have heq : f u - p = (u : ℂ) - b := by change ↑u + q - p = ↑u - (p - q); abel
  exact ⟨f u, hu, by simp [f, dist_eq_norm, Circle.norm_coe], heq ▸ hd, heq ▸ hlt⟩

private noncomputable def linkHeight (d : ℝ) : ℝ := Real.sqrt (1 / d ^ 2 - 1 / 4)

/-- In coordinates along the chord, the two unit-circle intersections have real part `1/2`. -/
private noncomputable def apex (s : ℝ) (v : ℂ × ℂ) : ℂ :=
  let d := v.2 - v.1
  v.1 + d * Complex.mk (1 / 2) (s * linkHeight ‖d‖)

private theorem radicand_pos {d : ℝ} (hd : 0 < d) (hlt : d < 2) :
    0 < 1 / d ^ 2 - 1 / 4 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ (sq_pos_of_pos hd)).mpr
  linarith [(sq_lt_sq₀ hd.le (by norm_num : (0 : ℝ) ≤ 2)).mpr hlt]

private theorem apex_links {x y : ℂ} {s : ℝ} (hs : s ^ 2 = 1)
    (hd : 0 < ‖y - x‖) (hlt : ‖y - x‖ < 2) :
    dist x (apex s (x, y)) = 1 ∧ dist y (apex s (x, y)) = 1 := by
  let d := y - x
  let c : ℂ := ⟨1 / 2, s * linkHeight ‖d‖⟩
  have hh : linkHeight ‖d‖ ^ 2 = 1 / ‖d‖ ^ 2 - 1 / 4 :=
    Real.sq_sqrt (radicand_pos hd hlt).le
  have hc : ‖c‖ ^ 2 = 1 / ‖d‖ ^ 2 := calc
    ‖c‖ ^ 2 = (1 / 2 : ℝ) ^ 2 + s ^ 2 * linkHeight ‖d‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]; ring
    _ = _ := by rw [hs, hh]; ring
  have hdc : ‖d * c‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.norm_mul, mul_pow, hc, one_div, mul_inv_cancel₀ (sq_pos_of_pos hd).ne', one_pow]
  have hconj : 1 - c = (starRingEnd ℂ) c := by
    apply Complex.ext <;> norm_num [c]
  constructor
  · rw [dist_comm, dist_eq_norm]
    change ‖x + d * c - x‖ = 1
    rwa [add_sub_cancel_left]
  · rw [dist_eq_norm]
    change ‖y - (x + d * c)‖ = 1
    rw [show y - (x + d * c) = d * (1 - c) by dsimp [d]; ring,
        hconj, Complex.norm_mul, Complex.norm_conj, ← Complex.norm_mul, hdc]

private theorem apex_ne {x y : ℂ} (hd : 0 < ‖y - x‖) (hlt : ‖y - x‖ < 2) :
    apex 1 (x, y) ≠ apex (-1) (x, y) := by
  have hh : 0 < linkHeight ‖y - x‖ := Real.sqrt_pos.2 (radicand_pos hd hlt)
  intro h
  have hc := mul_left_cancel₀ (norm_pos_iff.mp hd) (add_left_cancel h)
  have hi := congrArg Complex.im hc
  change 1 * linkHeight ‖y - x‖ = -1 * linkHeight ‖y - x‖ at hi
  linarith

private theorem apex_continuousAt (s : ℝ) {v : ℂ × ℂ} (hd : 0 < ‖v.2 - v.1‖) :
    ContinuousAt (apex s) v := by
  unfold apex linkHeight
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop (disch := positivity)

private theorem choose_apex {x y q : ℂ} (hx : dist x q = 1) (hy : dist y q = 1)
    (hd : 0 < ‖y - x‖) (hlt : ‖y - x‖ < 2) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ apex s (x, y) = q := by
  have hxy : x ≠ y := (sub_ne_zero.mp (norm_pos_iff.mp hd)).symm
  have hp := apex_links (s := 1) (by norm_num) hd hlt
  have hm := apex_links (s := -1) (by norm_num) hd hlt
  have hor := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    Complex.finrank_real_complex hxy (apex_ne hd hlt)
    ((dist_comm _ _).trans hp.1) ((dist_comm _ _).trans hm.1) ((dist_comm _ _).trans hx)
    ((dist_comm _ _).trans hp.2) ((dist_comm _ _).trans hm.2) ((dist_comm _ _).trans hy)
  rcases hor with h | h
  · exact ⟨1, by norm_num, h.symm⟩
  · exact ⟨-1, by norm_num, h.symm⟩

/-- After shrinking two open endpoint sets, each endpoint pair has a common unit neighbor in `W`. -/
theorem twoLinks {U V W : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    {q p r : ℂ} (hq : q ∈ W) (hp : p ∈ U) (hr : r ∈ V)
    (hpq : dist p q = 1) (hrq : dist r q = 1) :
    ∃ U' V' : Set ℂ, IsOpen U' ∧ IsOpen V' ∧ U'.Nonempty ∧ V'.Nonempty ∧
      U' ⊆ U ∧ V' ⊆ V ∧ ∀ x ∈ U', ∀ y ∈ V', ∃ z ∈ W, dist x z = 1 ∧ dist y z = 1 := by
  obtain ⟨r', hr', hr'q, hd, hlt⟩ := regularLink hV hr hpq hrq
  obtain ⟨s, hs, heq⟩ := choose_apex hpq hr'q hd hlt
  have hw : ∀ᶠ v in 𝓝 (p, r'), apex s v ∈ W :=
    (apex_continuousAt s hd).preimage_mem_nhds (hW.mem_nhds (heq ▸ hq))
  have hlen : Continuous (fun v : ℂ × ℂ => ‖v.2 - v.1‖) := by fun_prop
  have hd' : ∀ᶠ v in 𝓝 (p, r'), ‖v.2 - v.1‖ ∈ Ioo (0 : ℝ) 2 :=
    hlen.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hd, hlt⟩)
  have hgood : {v : ℂ × ℂ | ∃ z ∈ W, dist v.1 z = 1 ∧ dist v.2 z = 1} ∈ 𝓝 (p, r') := by
    filter_upwards [hw, hd'] with v hv hv'
    exact ⟨apex s v, hv, apex_links hs hv'.1 hv'.2⟩
  obtain ⟨A, B, hA, hpA, hB, hrB, hAB⟩ := mem_nhds_prod_iff'.mp hgood
  exact ⟨U ∩ A, V ∩ B, hU.inter hA, hV.inter hB, ⟨p, hp, hpA⟩, ⟨r', hr', hrB⟩,
    inter_subset_left, inter_subset_left, fun x hx y hy => hAB (a := (x, y)) ⟨hx.2, hy.2⟩⟩

end Reg29

#print axioms Reg29.twoLinks
