import Mathlib

/-!
# A uniform obstruction to small color-preserving angle drift

Let `C0, C1 : Set ℝ` be the closed traces of two colors on the angle line. We only use
one consequence of regularity and antiperiodicity: densely often, `t` and `t + π / 3`
belong exclusively to opposite colors (`oppositeAngles`). Neither disjointness of the
closed traces nor a choice of color at a shared boundary point is required.

* On a compact interval with opposite exclusive endpoints, a sufficiently small
  continuous drift preserving both traces must have a fixed point. Use the **last**
  point of the left color and the **first** point of the right color. A small step
  cannot increase the former or decrease the latter, so the intermediate value
  theorem applies, regardless of the ordering of those two points.
* Apply this on three disjoint subarcs in a single turn. At a fixed point `s`, the
  hypothesis `dist h (circleMap 0 1 (s + π / 3)) = 1` puts the corresponding unit
  point on the unit circle centered at `h` as well. Two circles with distinct centers
  have at most two points in common. Thus the three fixed points force `h = 0`.

In particular, the tolerance for `|f t - t|` is independent of `h`; no rate of
convergence for the centers, convergence of their directions, or lower bound on the
drift is needed.
-/

namespace HNCat

open Set Filter
open scoped Real Topology

/-- Angles whose translate by `π / 3` has the opposite exclusive color. In particular,
any hypothesis with `t ∈ interior C` in place of `t ∈ C` implies this membership. -/
def oppositeAngles (C0 C1 : Set ℝ) : Set ℝ :=
  {t | (t ∈ C0 ∧ t ∉ C1 ∧ t + π / 3 ∈ C1 ∧ t + π / 3 ∉ C0) ∨
       (t ∈ C1 ∧ t ∉ C0 ∧ t + π / 3 ∈ C0 ∧ t + π / 3 ∉ C1)}

/-- Local fixed-point obstruction. At the left and right endpoints the exclusive colors
are `A` and `B`, respectively. Only the step bound and continuity *on the interval*
are needed. The tolerance is chosen before the map. -/
theorem exists_fixedPoint_tolerance_Icc {A B : Set ℝ} (hA : IsClosed A) (hB : IsClosed B)
    {l r : ℝ} (hlr : l ≤ r) (hlA : l ∈ A) (hlB : l ∉ B) (hrB : r ∈ B) (hrA : r ∉ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : ℝ → ℝ, ContinuousOn f (Icc l r) →
      (∀ t ∈ Icc l r, |f t - t| < ε) → MapsTo f A A → MapsTo f B B →
      ∃ t ∈ Icc l r, f t = t := by
  obtain ⟨x, hx⟩ := (isCompact_Icc.inter_right hA).exists_isGreatest
    ⟨l, left_mem_Icc.mpr hlr, hlA⟩
  obtain ⟨y, hy⟩ := (isCompact_Icc.inter_right hB).exists_isLeast
    ⟨r, right_mem_Icc.mpr hlr, hrB⟩
  have hxr : x < r := lt_of_le_of_ne hx.1.1.2 (fun e => hrA (e ▸ hx.1.2))
  have hly : l < y := lt_of_le_of_ne hy.1.1.1 (fun e => hlB (e ▸ hy.1.2))
  refine ⟨min (r - x) (y - l), lt_min (sub_pos.mpr hxr) (sub_pos.mpr hly), ?_⟩
  intro f hf hstep hfA hfB
  have hfx : f x ≤ x := by
    by_contra! h
    have hstepx := ((abs_lt.mp (hstep x hx.1.1)).2).trans_le (min_le_left _ _)
    exact h.not_ge (hx.2 ⟨⟨hx.1.1.1.trans h.le, by linarith⟩, hfA hx.1.2⟩)
  have hfy : y ≤ f y := by
    by_contra! h
    have hstepy := (neg_le_neg (min_le_right (r - x) (y - l))).trans_lt
      (abs_lt.mp (hstep y hy.1.1)).1
    exact h.not_ge (hy.2 ⟨⟨by linarith, h.le.trans hy.1.1.2⟩, hfB hy.1.2⟩)
  exact isPreconnected_Icc.intermediate_value₂ hx.1.1 hy.1.1 hf continuousOn_id hfx hfy

variable {C0 C1 : Set ℝ}

/-- Adapter when the regular angles are supplied with interior membership. -/
theorem dense_oppositeAngles_of_interior
    (hmix : Dense {t : ℝ |
      (t ∈ interior C0 ∧ t ∉ C1 ∧ t + π / 3 ∈ interior C1 ∧ t + π / 3 ∉ C0) ∨
      (t ∈ interior C1 ∧ t ∉ C0 ∧ t + π / 3 ∈ interior C0 ∧ t + π / 3 ∉ C1)}) :
    Dense (oppositeAngles C0 C1) := by
  apply hmix.mono
  rintro t (⟨h, h', k, k'⟩ | ⟨h, h', k, k'⟩)
  · exact Or.inl ⟨interior_subset h, h', interior_subset k, k'⟩
  · exact Or.inr ⟨interior_subset h, h', interior_subset k, k'⟩

/-- Fit a mixed pair strictly inside the given open third of a turn. -/
private theorem fixedPoint_in_third (h0 : IsClosed C0) (h1 : IsClosed C1)
    (hmix : Dense (oppositeAngles C0 C1)) (u : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : ℝ → ℝ, Continuous f → (∀ t, |f t - t| < ε) →
      MapsTo f C0 C0 → MapsTo f C1 C1 → ∃ s ∈ Ioo u (u + 2 * (π / 3)), f s = s := by
  have ha : 0 < π / 3 := by positivity
  obtain ⟨t, ht, hut, htu⟩ := hmix.exists_between (show u < u + π / 3 by linarith)
  have hle : t ≤ t + π / 3 := by linarith
  obtain ⟨ε, hε, block⟩ := Or.elim ht
    (fun ⟨p, q, r, s⟩ => exists_fixedPoint_tolerance_Icc h0 h1 hle p q r s)
    (fun ⟨p, q, r, s⟩ => by
      obtain ⟨δ, hδ, H⟩ := exists_fixedPoint_tolerance_Icc h1 h0 hle p q r s
      exact ⟨δ, hδ, fun f hf hstep hf0 hf1 => H f hf hstep hf1 hf0⟩)
  refine ⟨ε, hε, ?_⟩
  intro f hf hstep hf0 hf1
  obtain ⟨s, ⟨hts, hst⟩, hfix⟩ := block f hf.continuousOn (fun x _ => hstep x) hf0 hf1
  exact ⟨s, ⟨hut.trans_le hts, by linarith⟩, hfix⟩

/-- Three distinct unit points within one turn determine the center of the unit circle. -/
private theorem center_eq_zero_of_three_angles {h : ℂ} {x y z : ℝ}
    (hxy : x < y) (hyz : y < z) (hperiod : z < x + 2 * π)
    (hx : dist h (circleMap 0 1 x) = 1) (hy : dist h (circleMap 0 1 y) = 1)
    (hz : dist h (circleMap 0 1 z) = 1) : h = 0 := by
  have different {s t : ℝ} (hst : s < t) (hts : t < s + 2 * π) :
      circleMap 0 1 s ≠ circleMap 0 1 t := by
    intro e
    exact hst.ne (eq_of_circleMap_eq one_ne_zero
      (abs_lt.mpr ⟨by linarith, by linarith [Real.pi_pos]⟩) e)
  have unit (s : ℝ) : dist (circleMap 0 1 s) 0 = 1 := by simp
  by_contra hne
  rw [dist_comm h] at hx hy hz
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex
    hne (different hxy (by linarith)) hx hy hz (unit x) (unit y) (unit z) with e | e
  · exact different (hxy.trans hyz) hperiod e.symm
  · exact different hyz (by linarith) e.symm

/-- The uniform glue theorem: choose a single positive step tolerance depending only on
`C0` and `C1`. For *any* center `h`, a continuous map satisfying the displayed hypotheses
at this tolerance forces `h = 0`. In particular no bound on `‖h‖` is needed. -/
theorem exists_orbitDrift_tolerance (h0 : IsClosed C0) (h1 : IsClosed C1)
    (hmix : Dense (oppositeAngles C0 C1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (h : ℂ) (f : ℝ → ℝ), Continuous f → (∀ t, |f t - t| < ε) →
      MapsTo f C0 C0 → MapsTo f C1 C1 →
      (∀ t, f t = t → dist h (circleMap 0 1 (t + π / 3)) = 1) → h = 0 := by
  obtain ⟨ε₀, hε₀, H₀⟩ := fixedPoint_in_third h0 h1 hmix 0
  obtain ⟨ε₁, hε₁, H₁⟩ := fixedPoint_in_third h0 h1 hmix (2 * (π / 3))
  obtain ⟨ε₂, hε₂, H₂⟩ := fixedPoint_in_third h0 h1 hmix (4 * (π / 3))
  refine ⟨min ε₀ (min ε₁ ε₂), lt_min hε₀ (lt_min hε₁ hε₂), ?_⟩
  intro h f hf hstep hf0 hf1 hfix
  simp only [lt_min_iff] at hstep
  obtain ⟨x, ⟨hx₀, hx₁⟩, hfx⟩ := H₀ f hf (fun t => (hstep t).1) hf0 hf1
  obtain ⟨y, ⟨hy₀, hy₁⟩, hfy⟩ := H₁ f hf (fun t => (hstep t).2.1) hf0 hf1
  obtain ⟨z, ⟨hz₀, hz₁⟩, hfz⟩ := H₂ f hf (fun t => (hstep t).2.2) hf0 hf1
  exact center_eq_zero_of_three_angles (by linarith) (by linarith) (by linarith)
    (hfix x hfx) (hfix y hfy) (hfix z hfz)

/-- Predicate-on-centers form. The maps may depend on *both* `ε` and `h`, and the
punctured neighborhood in the hypothesis may shrink with `ε`. The conclusion is
that there is a punctured neighborhood of zero free of centers satisfying `P`. -/
theorem no_accum_orbitDrift_centers (h0 : IsClosed C0) (h1 : IsClosed C1)
    (hmix : Dense (oppositeAngles C0 C1)) {P : ℂ → Prop}
    (hP : ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[≠] (0 : ℂ), P h → ∃ f : ℝ → ℝ,
      Continuous f ∧ (∀ t, |f t - t| < ε) ∧ MapsTo f C0 C0 ∧ MapsTo f C1 C1 ∧
      (∀ t, f t = t → dist h (circleMap 0 1 (t + π / 3)) = 1)) :
    ∀ᶠ h in 𝓝[≠] (0 : ℂ), ¬ P h := by
  obtain ⟨ε, hε, H⟩ := exists_orbitDrift_tolerance h0 h1 hmix
  filter_upwards [hP ε hε, self_mem_nhdsWithin] with h hh hne hp
  obtain ⟨f, hf, hstep, hf0, hf1, hfix⟩ := hh hp
  exact hne (H h f hf hstep hf0 hf1 hfix)

/-- No sequence of nonzero centers tending to zero admits color-preserving maps whose
steps tend to zero uniformly in the angle and whose fixed points satisfy the unit-distance
condition. The center limit is included for applications; the uniform theorem is stronger. -/
theorem no_accum_orbitDrift (h0 : IsClosed C0) (h1 : IsClosed C1)
    (hmix : Dense (oppositeAngles C0 C1)) :
    ¬ ∃ (h : ℕ → ℂ) (f : ℕ → ℝ → ℝ), Tendsto h atTop (𝓝 0) ∧ (∀ n, h n ≠ 0) ∧
      (∀ n, Continuous (f n)) ∧ (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t, |f n t - t| < ε) ∧
      (∀ n, MapsTo (f n) C0 C0) ∧ (∀ n, MapsTo (f n) C1 C1) ∧
      (∀ n t, f n t = t → dist (h n) (circleMap 0 1 (t + π / 3)) = 1) := by
  rintro ⟨h, f, _, hnz, hf, hstep, hf0, hf1, hfix⟩
  obtain ⟨ε, hε, H⟩ := exists_orbitDrift_tolerance h0 h1 hmix
  obtain ⟨n, hn⟩ := (hstep ε hε).exists
  exact hnz n (H (h n) (f n) (hf n) hn (hf0 n) (hf1 n) (hfix n))

/-- Sequence form with the explicit bound `1 / ((n : ℝ) + 1)`. -/
theorem no_accum_orbitDrift_of_le_inv (h0 : IsClosed C0) (h1 : IsClosed C1)
    (hmix : Dense (oppositeAngles C0 C1)) :
    ¬ ∃ (h : ℕ → ℂ) (f : ℕ → ℝ → ℝ), Tendsto h atTop (𝓝 0) ∧ (∀ n, h n ≠ 0) ∧
      (∀ n, Continuous (f n)) ∧ (∀ n t, |f n t - t| ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n, MapsTo (f n) C0 C0) ∧ (∀ n, MapsTo (f n) C1 C1) ∧
      (∀ n t, f n t = t → dist (h n) (circleMap 0 1 (t + π / 3)) = 1) := by
  rintro ⟨h, f, hh, hnz, hf, hstep, hf0, hf1, hfix⟩
  apply no_accum_orbitDrift h0 h1 hmix
  refine ⟨h, f, hh, hnz, hf, ?_, hf0, hf1, hfix⟩
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
    with n hn t
  exact (hstep n t).trans_lt hn

end HNCat
