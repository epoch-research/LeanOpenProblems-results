import Submission.HNCat.SeamCore

/-!
# Adjacent binary collars rule out a jump

A unit chord from the first rim point can be moved into either side of the
second collar. Translates of this chord witness binary activity throughout
a one-sided polar rectangle at the first point.
-/

namespace HNCat

open Set Filter
open scoped Real Topology

/-- The sum of two unit vectors symmetric about the ray at `t + a`. -/
private theorem moving_chord (o : ℂ) (t a : ℝ) :
    circleMap o (2 * Real.cos a) (t + a) =
      circleMap o 1 t + circleMap 0 1 (t + a + a) := by
  have h : circleMap 0 1 (-a) + circleMap 0 1 a = ((2 * Real.cos a : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [circleMap_zero_re, Complex.cos_ofReal_re]; ring
    · simp [circleMap_zero_im]
  have mul_angle (x y : ℝ) : circleMap 0 1 x * circleMap 0 1 y = circleMap 0 1 (x + y) := by
    simpa using circleMap_zero_mul 1 1 x y
  calc
    _ = o + circleMap 0 1 (t + a) * ((2 * Real.cos a : ℝ) : ℂ) := by simp [circleMap, mul_comm]
    _ = o + (circleMap 0 1 t + circleMap 0 1 (t + a + a)) := by
      rw [← h, mul_add, mul_angle, mul_angle, add_neg_cancel_right]
    _ = _ := by simp [circleMap, add_assoc]

/-- Rotate the chord on the unit circle centered at the first point. The
    radius about `o` is `2 cos a`, strictly decreasing through one. -/
private theorem exists_chord_to_side (o : ℂ) (t : ℝ) {V : Set ℂ} (d : Bool)
    (hd : dist (circleMap o 1 t) (circleMap o 1 (t + π / 3)) = 1)
    (hV : IsOpen V) (hq : circleMap o 1 (t + π / 3) ∈ V) :
    ∃ y ∈ V ∩ Side o d, dist (circleMap o 1 t) y = 1 := by
  let Y (a : ℝ) := circleMap o (2 * Real.cos a) (t + a)
  have hY : Continuous Y := by dsimp only [Y]; fun_prop [circleMap]
  have he : Y (π / 3) = circleMap o 1 (t + π / 3) := by norm_num [Y, Real.cos_pi_div_three]
  have radius (a : ℝ) : dist (circleMap o 1 t) (Y a) = 1 := by
    calc
      _ = dist (circleMap o 1 t) (Y (π / 3)) := by simp only [Y, moving_chord,
        dist_self_add_right, norm_circleMap_zero]
      _ = 1 := he ▸ hd
  have ha₀ : (π / 3 : ℝ) ∈ Ioo 0 (π / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have near : ∀ᶠ a in 𝓝 (π / 3), Y a ∈ V ∧ a ∈ Ioo 0 (π / 2) :=
    ((hY.tendsto' _ _ he).eventually (hV.mem_nhds hq)).and (isOpen_Ioo.mem_nhds ha₀)
  have radial {a : ℝ} (ha : a ∈ Ioo 0 (π / 2)) : dist (Y a) o = 2 * Real.cos a :=
    circleMap_mem_sphere (c := o) (mul_nonneg (by norm_num)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩).le) _
  cases d with
  | false =>
    obtain ⟨a, hlt, ha, hi⟩ := near.exists_gt
    refine ⟨Y a, ⟨ha, ?_⟩, radius a⟩
    change dist (Y a) o < 1
    rw [radial hi]
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi ha₀.1.le (by linarith [hi.2, Real.pi_pos]) hlt
    linarith [Real.cos_pi_div_three]
  | true =>
    obtain ⟨a, hlt, ha, hi⟩ := near.exists_lt
    refine ⟨Y a, ⟨ha, ?_⟩, radius a⟩
    change 1 < dist (Y a) o
    rw [radial hi]
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hi.1.le (by linarith [Real.pi_pos]) hlt
    linarith [Real.cos_pi_div_three]

private theorem side_isOpen (o : ℂ) (d : Bool) : IsOpen (Side o d) := by
  cases d
  · exact isOpen_lt (continuous_id.dist continuous_const) continuous_const
  · exact isOpen_lt continuous_const (continuous_id.dist continuous_const)

/-- On the chosen side near the first rim point, every point has a unit
    neighbor in the binary open union. Thus its color is locally constant. -/
private theorem eventually_active_side {M : OpenModel} {o : ℂ} {l m : Digit}
    (act : BinaryActivity M) (t : ℝ)
    (hd : dist (circleMap o 1 t) (circleMap o 1 (t + π / 3)) = 1)
    (ht : BinaryCollar M o l m t) (hs : BinaryCollar M o l m (t + π / 3)) :
    ∃ d : Bool, ∀ᶠ x in 𝓝 (circleMap o 1 t), x ∈ Side o d →
      M.col x ∈ ({l, m} : Set Digit) ∧ ∀ᶠ z in 𝓝 x, M.col z = M.col x := by
  obtain ⟨U, d, hU, hp, binU⟩ := ht
  obtain ⟨V, e, hV, hq, binV⟩ := hs
  let p := circleMap o 1 t
  let W := (U ∩ Side o d) ∪ (V ∩ Side o e)
  have hW : IsOpen W := (hU.inter (side_isOpen o d)).union (hV.inter (side_isOpen o e))
  have binW (x : ℂ) (hx : x ∈ W) : M.col x ∈ ({l, m} : Set Digit) := hx.elim (binU x) (binV x)
  obtain ⟨y, hy, hpy⟩ := exists_chord_to_side o t e hd hV hq
  let f (x : ℂ) := x + (y - p)
  have hf : Continuous f := continuous_id.add continuous_const
  have hfW : ∀ᶠ x in 𝓝 p, f x ∈ W :=
    (hf.tendsto' p y (by dsimp [f]; abel)).eventually (hW.mem_nhds (Or.inr hy))
  refine ⟨d, ?_⟩
  filter_upwards [hU.mem_nhds hp, hfW] with x hx hfx hside
  have hxy : dist x (f x) = 1 := by
    dsimp only [f]; rw [dist_self_add_right, ← dist_eq_norm, dist_comm]; exact hpy
  exact ⟨binU x ⟨hx, hside⟩, act hW binW (Or.inl ⟨hx, hside⟩) hfx hxy⟩

/-- Cut an interval of positive radii out of a neighborhood of one, with
    one as an endpoint and all the intermediate radii on the requested side. -/
private theorem exists_radial_interval (o : ℂ) (d : Bool) {N : Set ℝ} (hN : N ∈ 𝓝 1) :
    ∃ a b : ℝ, a < b ∧ (1 : ℝ) ∈ Icc a b ∧ ∀ r ∈ Ioo a b,
      r ∈ N ∧ ∀ s : ℝ, circleMap o r s ∈ Side o d := by
  obtain ⟨u, v, h₁, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hN (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  cases d with
  | false =>
    refine ⟨u, 1, h₁.1, ⟨h₁.1.le, le_rfl⟩, ?_⟩
    intro r hr
    have h := hi ⟨hr.1, hr.2.trans h₁.2⟩
    refine ⟨h.1, fun s => ?_⟩
    exact (show dist (circleMap o r s) o = r from circleMap_mem_sphere o h.2.le s).trans_lt hr.2
  | true =>
    refine ⟨1, v, h₁.2, ⟨le_rfl, h₁.2.le⟩, ?_⟩
    intro r hr
    have h := hi ⟨h₁.1.trans hr.1, hr.2⟩
    refine ⟨h.1, fun s => ?_⟩
    exact hr.1.trans_eq (show dist (circleMap o r s) o = r from circleMap_mem_sphere o h.2.le s).symm

/-- The rectangle is in `(radius, angle)` coordinates. Local constancy on
    this preconnected set gives one color. Its closed support then contains
    the radius-one edge, including at angles not in the trace's regular set. -/
private theorem eventually_common_spare {M : OpenModel} {o : ℂ} {l m : Digit} {t : ℝ} {d : Bool}
    (active : ∀ᶠ x in 𝓝 (circleMap o 1 t), x ∈ Side o d →
      M.col x ∈ ({l, m} : Set Digit) ∧ ∀ᶠ z in 𝓝 x, M.col z = M.col x) :
    ∃ k ∈ ({l, m} : Set Digit), ∀ᶠ s in 𝓝 t, k ∈ allowed M (circleMap o 1 s) := by
  let F (u : ℝ × ℝ) := circleMap o u.1 u.2
  have hF : Continuous F := by dsimp only [F]; fun_prop [circleMap]
  have near := (hF.tendsto ((1 : ℝ), t)).eventually active
  obtain ⟨N, hN, A, hA, hbox⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨a, b, hab, h₁, hrad⟩ := exists_radial_interval o d hN
  obtain ⟨u, v, ht, hang⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  let R := Ioo a b ×ˢ Ioo u v
  have good (w : ℝ × ℝ) (hw : w ∈ R) :
      M.col (F w) ∈ ({l, m} : Set Digit) ∧ ∀ᶠ z in 𝓝 (F w), M.col z = M.col (F w) := by
    have h := hrad w.1 hw.1
    exact hbox (a := w) ⟨h.1, hang hw.2⟩ (h.2 w.2)
  have hcont : ContinuousOn (M.col ∘ F) R := by
    intro w hw
    have hc : ContinuousAt M.col (F w) := continuousAt_const.congr_of_eventuallyEq (good w hw).2
    exact (hc.comp hF.continuousAt).continuousWithinAt
  have hconn : IsPreconnected R := isPreconnected_Ioo.prod isPreconnected_Ioo
  obtain ⟨r, hr⟩ := Set.nonempty_Ioo.mpr hab
  have hrt : (r, t) ∈ R := ⟨hr, ht⟩
  let k := M.col (F (r, t))
  have hmaps : MapsTo F R (supp M k) := by
    intro w hw
    have he : M.col (F w) = k := hconn.constant hcont hw hrt
    exact he ▸ M.in_support (F w)
  have hedge := hmaps.closure_left hF isClosed_closure
  refine ⟨k, (good _ hrt).1, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  apply hedge (x := (1, s))
  change (1, s) ∈ closure (Ioo a b ×ˢ Ioo u v)
  rw [closure_prod_eq, closure_Ioo hab.ne]
  exact ⟨h₁, subset_closure hs⟩

/-- Adjacent binary half-collars exclude a common closure point of the two
    regular bit cells. The two collars need not choose the same side. -/
theorem noJump_of_adjacent_collars {M : OpenModel} {o : ℂ} {l m : Digit}
    (T : TriangleTrace M o l m) (act : BinaryActivity M)
    (dist60 : ∀ t : ℝ, dist (circleMap o 1 t) (circleMap o 1 (t + π / 3)) = 1)
    (t : ℝ) (ht : BinaryCollar M o l m t) (hs : BinaryCollar M o l m (t + π / 3)) :
    NoJump M T t := by
  obtain ⟨d, hactive⟩ := eventually_active_side act t (dist60 t) ht hs
  obtain ⟨k, hk, hnear⟩ := eventually_common_spare hactive
  rintro ⟨hl, hm⟩
  rcases (show k = l ∨ k = m from hk) with rfl | rfl
  · obtain ⟨s, hsB, hc⟩ := ((mem_closure_iff_frequently.mp hm).and_eventually hnear).exists
    exact Set.disjoint_left.mp T.disjoint_B ⟨hsB.1, hc⟩ hsB
  · obtain ⟨s, hsB, hc⟩ := ((mem_closure_iff_frequently.mp hl).and_eventually hnear).exists
    exact Set.disjoint_left.mp T.disjoint_B hsB ⟨hsB.1, hc⟩

end HNCat
