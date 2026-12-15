import FormalConjecturesUtil

/-! # Radial projection to the closed unit disk and intersection of unit circles -/

namespace Erdos508.Parity

/-- Project onto the closed unit disk centered at `p`, along rays from `p`. -/
noncomputable def clip (p x : ℂ) : ℂ :=
  p + (max (dist x p) 1)⁻¹ • (x - p)

lemma clip_inside {p x : ℂ} (h : dist p x ≤ 1) : clip p x = x := by
  rw [clip, dist_comm x p, max_eq_right h, inv_one, one_smul, add_comm, sub_add_cancel]

lemma clip_unit {p x : ℂ} (h : 1 ≤ dist p x) : dist p (clip p x) = 1 := by
  rw [clip, dist_self_add_right, dist_comm x p, max_eq_left h, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), ← dist_eq_norm_sub',
    inv_mul_cancel₀ (zero_lt_one.trans_le h).ne']

private lemma scale_clip (p x : ℂ) : max (dist x p) 1 • (clip p x - p) = x - p := by
  rw [clip, add_sub_cancel_left, smul_inv_smul₀ (by positivity : max (dist x p) 1 ≠ 0)]

/-- Keep the radial factor at `x` to get a sharper estimate far from the center. -/
private lemma clip_lip_scaled (p x y : ℂ) :
    max (dist x p) 1 * dist (clip p x) (clip p y) ≤ 2 * dist x y := by
  have hy : ‖clip p y - p‖ ≤ 1 := by
    rw [← dist_eq_norm_sub']
    rcases le_total (dist p y) 1 with h | h
    · rwa [clip_inside h]
    · exact (clip_unit h).le
  calc
    _ = dist (max (dist x p) 1 • (clip p x - p)) (max (dist x p) 1 • (clip p y - p)) := by
      rw [dist_smul₀, Real.norm_of_nonneg (by positivity), dist_sub_right]
    _ ≤ 2 * dist x y := by
      rw [two_mul]
      refine (dist_triangle _ (max (dist y p) 1 • (clip p y - p)) _).trans (add_le_add ?_ ?_)
      · rw [scale_clip, scale_clip, dist_sub_right]
      · rw [dist_eq_norm_sub', ← sub_smul, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans
          ((abs_max_sub_max_le_abs _ _ _).trans (abs_dist_sub_le x y p))

lemma clip_lip (p x y : ℂ) : dist (clip p x) (clip p y) ≤ 2 * dist x y :=
  (le_mul_of_one_le_left dist_nonneg (le_max_right _ _)).trans (clip_lip_scaled p x y)

lemma clip_far {δ R : ℝ} {p u : ℂ} (h : ‖p‖ ≤ 50) (hu : ‖u‖ = 1) (hr : 100 ≤ R)
    (hδ : 100 ≤ R * δ) : dist (clip p (R • u)) (p + u) ≤ δ := by
  have hR : 1 ≤ R := by linarith
  have hpos := zero_lt_one.trans_le hR
  have hd : dist (p + R • u) p = R := by
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hpos.le, hu, mul_one]
  have hx : clip p (p + R • u) = p + u := by
    rw [clip, hd, max_eq_left hR, add_sub_cancel_left, inv_smul_smul₀ hpos.ne']
  have bound := clip_lip_scaled p (p + R • u) (R • u)
  rw [hd, max_eq_left hR, hx, dist_comm (p + u), dist_add_self_left] at bound
  exact le_of_mul_le_mul_left (bound.trans (by linarith)) hpos

/-- On the circle about `p`, the points in the direction of `q` and opposite it
have distances to `q` on either side of one. -/
lemma unit_inter {p q : ℂ} (h : dist p q ≤ 2) :
    ∃ z : ℂ, dist p z = 1 ∧ dist q z = 1 := by
  obtain ⟨u, hu, hq⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ dist p q • u = q - p := by
    by_cases he : q = p
    · exact ⟨1, norm_one, by simp [he]⟩
    · rw [dist_eq_norm_sub']
      exact ⟨_, NormedSpace.norm_normalize (sub_ne_zero.mpr he),
        NormedSpace.norm_smul_normalize _⟩
  have hd (t : ℝ) : dist q (p + t • u) = |dist p q - t| := by
    rw [dist_eq_norm, ← sub_sub, ← hq, ← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one]
  have ha : p + (1 : ℝ) • u ∈ Metric.sphere p 1 := by
    rw [Metric.mem_sphere, one_smul, dist_self_add_left, hu]
  have hb : p + (-1 : ℝ) • u ∈ Metric.sphere p 1 := by
    rw [Metric.mem_sphere, neg_one_smul, dist_self_add_left, norm_neg, hu]
  have hs := isPreconnected_sphere (by simp) p 1
  obtain ⟨z, hz, hz'⟩ : (1 : ℝ) ∈ dist q '' Metric.sphere p 1 := by
    apply hs.intermediate_value ha hb (f := dist q) (continuous_const.dist continuous_id).continuousOn
    have hn : 0 ≤ dist p q := dist_nonneg
    rw [Set.mem_Icc, hd, hd, abs_le, abs_of_nonneg (by linarith : 0 ≤ dist p q - -1)]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  exact ⟨z, (dist_comm _ _).trans (Metric.mem_sphere.mp hz), hz'⟩

end Erdos508.Parity
