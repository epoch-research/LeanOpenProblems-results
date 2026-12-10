import Mathlib

/-!
# Transporting the parents of a unit triangle

In the frame rotating with `γ(t) = circleMap 0 1 t`, the displacement is encoded by
`z = 1 - h / γ(t)`. We split `-γ(t) z` into two unit vectors using its argument and the
half-angle of the chord. The first parent's change of angle is a function of `z` alone.
-/

namespace HNCat

noncomputable section

open Set Filter
open scoped Real Topology ComplexConjugate

local notation "γ" => circleMap 0 1

private theorem unit_add_angle (u v : ℝ) : γ (u + v) = γ u * γ v := by
  simpa using (circleMap_zero_mul 1 1 u v).symm

private theorem unit_symmetric_sum (u b : ℝ) :
    γ (u - b) + γ (u + b) = γ u * (2 * (Real.cos b : ℂ)) := by
  rw [sub_eq_add_neg, unit_add_angle, unit_add_angle, ← mul_add]
  congr 1
  apply Complex.ext
  · simp [circleMap_zero_re, Complex.cos_ofReal_re]; ring
  · simp [circleMap_zero_im]

private theorem unit_sixty_sum (t : ℝ) : γ t + γ (t + 2 * (π / 3)) = γ (t + π / 3) := by
  have hs := unit_symmetric_sum (t + π / 3) (π / 3)
  rw [add_sub_cancel_right, show t + π / 3 + π / 3 = t + 2 * (π / 3) by ring,
    Real.cos_pi_div_three] at hs
  simpa using hs

private def chartPoint (h : ℂ) (t : ℝ) : ℂ := 1 - h / γ t

private def halfAngle (z : ℂ) : ℝ := Real.arccos (‖z‖ / 2)

private def angleDrift (z : ℂ) : ℝ := z.arg + π / 3 - halfAngle z

private def firstParent (h : ℂ) (t : ℝ) : ℝ := t + angleDrift (chartPoint h t)

private def lastParent (h : ℂ) (t : ℝ) : ℝ :=
  t + (chartPoint h t).arg + π + halfAngle (chartPoint h t)

private theorem chart_dist (h : ℂ) (t : ℝ) : dist (chartPoint h t) 1 = ‖h‖ := by
  rw [dist_eq_norm, chartPoint, show 1 - h / γ t - 1 = -(h / γ t) by abel]
  simp

private theorem chart_slit {h : ℂ} (hh : ‖h‖ < 1) (t : ℝ) :
    chartPoint h t ∈ Complex.slitPlane :=
  Complex.ball_one_subset_slitPlane <| by rwa [Metric.mem_ball, chart_dist]

private theorem chart_small {h : ℂ} (hh : ‖h‖ < 1) (t : ℝ) : ‖chartPoint h t‖ < 2 := by
  have H : ‖chartPoint h t‖ ≤ 1 + ‖h‖ := by
    simpa [chartPoint, norm_div] using norm_sub_le (1 : ℂ) (h / γ t)
  linarith

private theorem continuous_chart (h : ℂ) : Continuous (chartPoint h) :=
  continuous_const.sub (continuous_const.div (continuous_circleMap 0 1)
    (fun _ => circleMap_ne_center one_ne_zero))

private theorem continuous_halfAngle : Continuous halfAngle := by
  unfold halfAngle
  fun_prop

private theorem continuousAt_drift {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousAt angleDrift z :=
  ((Complex.continuousAt_arg hz).add continuousAt_const).sub continuous_halfAngle.continuousAt

private theorem continuous_parents {h : ℂ} (hh : ‖h‖ < 1) :
    Continuous (firstParent h) ∧ Continuous (lastParent h) := by
  have hc := continuous_chart h
  constructor
  · apply continuous_iff_continuousAt.2
    intro t
    exact continuousAt_id.add ((continuousAt_drift (chart_slit hh t)).comp hc.continuousAt)
  · have ha : Continuous (fun t => (chartPoint h t).arg) :=
      continuous_iff_continuousAt.2 fun t =>
        (Complex.continuousAt_arg (chart_slit hh t)).comp hc.continuousAt
    exact ((continuous_id.add ha).add continuous_const).add (continuous_halfAngle.comp hc)

private theorem drift_one : angleDrift 1 = 0 := by
  have ha : Real.arccos (1 / 2) = π / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  simp only [angleDrift, halfAngle, Complex.arg_one, zero_add, norm_one, ha, sub_self]

private theorem eventually_close_first (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : ℂ), ∀ t, |firstParent h t - t| < ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1
    (continuousAt_drift Complex.one_mem_slitPlane) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with h hh t
  have hx : dist (chartPoint h t) 1 < δ := by
    simpa [chart_dist, Metric.mem_ball] using hh
  simpa [firstParent, drift_one, Real.dist_eq] using hd hx

private theorem parents_sum {h : ℂ} (hh : ‖h‖ < 1) (t : ℝ) :
    γ t + γ (firstParent h t + 2 * (π / 3)) + γ (lastParent h t) = h := by
  let z := chartPoint h t
  have hc : Real.cos (halfAngle z) = ‖z‖ / 2 :=
    Real.cos_arccos (by linarith [norm_nonneg z]) (by linarith [chart_small hh t])
  have hp : (‖z‖ : ℂ) * γ z.arg = z := by simp [circleMap]
  have hu : γ π = -1 := by simp [circleMap, Complex.exp_pi_mul_I]
  have hf : firstParent h t + 2 * (π / 3) = (t + z.arg + π) - halfAngle z := by
    dsimp [firstParent, angleDrift, z]; ring
  have hn : γ t ≠ 0 := circleMap_ne_center one_ne_zero
  have hz : γ t * z = γ t - h := by
    dsimp [z, chartPoint]; field_simp [hn]
  rw [hf, show lastParent h t = (t + z.arg + π) + halfAngle z from rfl, add_assoc,
    unit_symmetric_sum, unit_add_angle, unit_add_angle, hu, hc, Complex.ofReal_div]
  push_cast
  calc
    _ = γ t - γ t * ((‖z‖ : ℂ) * γ z.arg) := by ring
    _ = h := by rw [hp, hz]; abel

/-! A nonzero sum determines an unordered pair of unit summands: the product is also
forced, since `u * v * conj (u + v) = u + v`. -/

private theorem prod_conj_sum {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    u * v * conj (u + v) = u + v := by
  rw [map_add]
  calc
    _ = u * (v * conj v) + v * (u * conj u) := by ring
    _ = _ := by simp [Complex.mul_conj', hu, hv]

private theorem same_unit_pair {u v p q : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (he : u + v = p + q) (hn : u + v ≠ 0) :
    u = p ∨ u = q := by
  have hprod : u * v = p * q := by
    apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hn)
    rw [prod_conj_sum hu hv, he, prod_conj_sum hp hq]
  have hz : (u - p) * (u - q) = 0 := by linear_combination u * he - hprod
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp

/-- If fixing `f(t)` fixes one parent, the two remaining unit vectors have only two
possible orders. In particular the angles `t` form a countable set. -/
private theorem countable_parent_fiber {h : ℂ} (hh : ‖h‖ < 1)
    {f q : ℝ → ℝ} {P : ℝ → ℂ} (hP : ∀ v, ‖P v‖ = 1)
    (hs : ∀ t, γ t + γ (q t) + P (f t) = h) (v : ℝ) :
    {t | f t = v}.Countable := by
  rcases eq_empty_or_nonempty {t | f t = v} with hempty | ⟨b, hb⟩
  · rw [hempty]; exact countable_empty
  have he (t : ℝ) (ht : f t = v) : γ t + γ (q t) = h - P v := by
    apply eq_sub_of_add_eq
    simpa [ht] using hs t
  have hn : h - P v ≠ 0 := sub_ne_zero.mpr fun hEq => by
    rw [hEq, hP] at hh
    exact (lt_irrefl _ hh)
  have hc : ({γ b, γ (q b)} : Set ℂ).Countable := by simp
  apply (hc.preimage_circleMap 0 (R := 1) one_ne_zero).mono
  intro t ht
  change γ t ∈ ({γ b, γ (q b)} : Set ℂ)
  simp only [mem_insert_iff, mem_singleton_iff]
  exact same_unit_pair (by simp) (by simp) (by simp) (by simp)
    ((he t ht).trans (he b hb).symm) (by rwa [he t ht])

private theorem dense_preimage_of_countable_fibers {f : ℝ → ℝ} (hf : Continuous f)
    (hfib : ∀ v : ℝ, {t | f t = v}.Countable) {U : Set ℝ} (hU : Dense U) : Dense (f ⁻¹' U) := by
  apply dense_of_exists_between
  intro a b hab
  have himg : (f '' Ioo a b).Nontrivial := by
    by_contra htriv
    have hss := not_nontrivial_iff.mp htriv
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab
    have hsub : Ioo a b ⊆ {x | f x = f t} := fun _ hx =>
      hss (mem_image_of_mem f hx) (mem_image_of_mem f ht)
    exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((hfib (f t)).mono hsub))
  obtain ⟨x, hx, y, hy, hxy⟩ := himg.exists_lt
  obtain ⟨w, hw, hbetween⟩ := hU.exists_between hxy
  obtain ⟨t, ht, rfl⟩ := (isPreconnected_Ioo.image f hf.continuousOn).Icc_subset hx hy
    (Ioo_subset_Icc_self hbetween)
  exact ⟨t, hw, ht⟩

private theorem parents_pull_dense {h : ℂ} (hh : ‖h‖ < 1) {U : Set ℝ} (hU : Dense U) :
    Dense (firstParent h ⁻¹' U) ∧ Dense (lastParent h ⁻¹' U) := by
  obtain ⟨hf, hg⟩ := continuous_parents hh
  constructor
  · apply dense_preimage_of_countable_fibers hf _ hU
    apply countable_parent_fiber hh (q := lastParent h) (P := fun v => γ (v + 2 * (π / 3)))
      (fun _ => by simp)
    intro t
    simpa [add_right_comm] using parents_sum hh t
  · apply dense_preimage_of_countable_fibers hg _ hU
    exact countable_parent_fiber hh (q := fun t => firstParent h t + 2 * (π / 3))
      (P := γ) (fun _ => by simp) (parents_sum hh)

private theorem unit_parents_not_parallel {x y w h : ℂ} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1)
    (hs : x + y + w = h) (hh : ‖h‖ < 1) : y ≠ x ∧ y ≠ -x := by
  constructor
  · intro he
    have heq : h - w = 2 * x := by rw [← hs, add_sub_cancel_right, he, two_mul]
    have ht := norm_sub_le h w
    rw [heq, norm_mul, Complex.norm_two, hx, hw] at ht
    linarith
  · intro he
    have hwh : w = h := by simpa [he] using hs
    rw [← hwh, hw] at hh
    exact lt_irrefl _ hh

/-- Near the zero displacement, an entire circle of parent triangles can be transported
continuously. The second vertex is parametrized by a uniformly small drift of the original
parameter. Both transported parameters preserve dense opens under preimage. -/
theorem eventually_parent_transport (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : ℂ), ∃ f g : ℝ → ℝ,
      Continuous f ∧ Continuous g ∧
      (∀ t, circleMap 0 1 t + circleMap 0 1 (f t + 2 * (Real.pi / 3)) +
          circleMap 0 1 (g t) = h) ∧
      (∀ t, |f t - t| < ε) ∧
      (∀ U : Set ℝ, IsOpen U → Dense U →
        (IsOpen (f ⁻¹' U) ∧ Dense (f ⁻¹' U)) ∧
        (IsOpen (g ⁻¹' U) ∧ Dense (g ⁻¹' U))) ∧
      (∀ t, circleMap 0 1 (f t + 2 * (Real.pi / 3)) ≠ circleMap 0 1 t ∧
            circleMap 0 1 (f t + 2 * (Real.pi / 3)) ≠ -circleMap 0 1 t) ∧
      (∀ t, f t = t → dist h (circleMap 0 1 (t + Real.pi / 3)) = 1) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one, eventually_close_first ε hε]
    with h hball hclose
  have hh : ‖h‖ < 1 := by simpa [Metric.mem_ball] using hball
  obtain ⟨hf, hg⟩ := continuous_parents hh
  refine ⟨firstParent h, lastParent h, hf, hg, parents_sum hh, hclose, ?_, ?_, ?_⟩
  · intro U hU hd
    obtain ⟨hdf, hdg⟩ := parents_pull_dense hh hd
    exact ⟨⟨hU.preimage hf, hdf⟩, hU.preimage hg, hdg⟩
  · intro t
    exact unit_parents_not_parallel (by simp) (by simp) (parents_sum hh t) hh
  · intro t ht
    rw [dist_eq_norm, ← parents_sum hh t, ht, unit_sixty_sum, add_sub_cancel_left]
    simp

end

end HNCat
