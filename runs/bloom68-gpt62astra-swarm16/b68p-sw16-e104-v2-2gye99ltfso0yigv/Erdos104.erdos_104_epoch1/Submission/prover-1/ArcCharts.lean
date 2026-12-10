import FormalConjecturesUtil

/-!
# Extended unit-circle arcs

Splice `sqrt u` to its tangent at `u = 1 - d²`, then put `u = 1 - t²`.
This gives a quadratic on each tail, with the derivative matched at both seams.
All translated graphs use this same function, irrespective of the vertical translation.
-/

namespace Erdos104.ArcCharts

noncomputable section

open Set Filter
open scoped Topology

/-- Square root above the cut `a`, its tangent line below the cut. -/
private def tangentSqrt (a u : ℝ) : ℝ :=
  if u ≤ a then Real.sqrt a + (u - a) / (2 * Real.sqrt a) else Real.sqrt u

private lemma tangentSqrt_of_ge {a u : ℝ} (h : a ≤ u) : tangentSqrt a u = Real.sqrt u := by
  rcases h.eq_or_lt with rfl | h
  · simp [tangentSqrt]
  · simp [tangentSqrt, h.not_ge]

private lemma hasDerivAt_tangentSqrt {a : ℝ} (ha : 0 < a) (u : ℝ) :
    HasDerivAt (tangentSqrt a) (1 / (2 * Real.sqrt (max a u))) u := by
  have hlin (x : ℝ) : HasDerivAt (fun y : ℝ => Real.sqrt a + (y - a) / (2 * Real.sqrt a))
      (1 / (2 * Real.sqrt a)) x :=
    (((hasDerivAt_id x).sub_const a).div_const _).const_add _
  rcases lt_trichotomy u a with hu | hu | hu
  · rw [max_eq_left hu.le]
    apply (hlin u).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hu] with y hy
    exact if_pos hy.le
  · subst u
    rw [max_self]
    have hl : HasDerivWithinAt (tangentSqrt a) (1 / (2 * Real.sqrt a)) (Iic a) a :=
      (hlin a).hasDerivWithinAt.congr_of_mem (fun _ hy => if_pos hy) (mem_Iic.mpr le_rfl)
    have hr : HasDerivWithinAt (tangentSqrt a) (1 / (2 * Real.sqrt a)) (Ici a) a :=
      (Real.hasDerivAt_sqrt ha.ne').hasDerivWithinAt.congr_of_mem
        (fun _ hy => tangentSqrt_of_ge hy) (mem_Ici.mpr le_rfl)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [max_eq_right hu.le]
    apply (Real.hasDerivAt_sqrt (ha.trans hu).ne').congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hu] with y hy
    exact tangentSqrt_of_ge hy.le

/-- The extended upper-circle profile with cutoff `d`. -/
def phi (d t : ℝ) : ℝ := tangentSqrt (1 - d ^ 2) (1 - t ^ 2)

/-- On the full closed chart interval the profile is the honest semicircle. -/
theorem phi_eq_sqrt {d t : ℝ} (ht : |t| ≤ d) : phi d t = Real.sqrt (1 - t ^ 2) :=
  tangentSqrt_of_ge (sub_le_sub_left (sq_le_sq.mpr (ht.trans (le_abs_self d))) 1)

/-- Both outer tails are given by the same quadratic, including the seam values. -/
theorem phi_eq_quadratic {d t : ℝ} (hd : 0 ≤ d) (ht : d ≤ |t|) :
    phi d t = Real.sqrt (1 - d ^ 2) + (d ^ 2 - t ^ 2) / (2 * Real.sqrt (1 - d ^ 2)) := by
  have hsq : d ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hd] using ht)
  rw [phi, tangentSqrt, if_pos (sub_le_sub_left hsq 1)]
  ring

/-- One derivative formula, also valid at `t = ±d` when `0 < d < 1`. -/
def phiSlope (d t : ℝ) : ℝ := -(t / Real.sqrt (max (1 - d ^ 2) (1 - t ^ 2)))

private lemma cut_pos {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) : 0 < 1 - d ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff₀ hd₀.le).mpr hd₁)

private lemma denominator_pos {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (t : ℝ) :
    0 < Real.sqrt (max (1 - d ^ 2) (1 - t ^ 2)) :=
  Real.sqrt_pos.mpr ((cut_pos hd₀ hd₁).trans_le (le_max_left _ _))

theorem hasDerivAt_phi {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (t : ℝ) :
    HasDerivAt (phi d) (phiSlope d t) t := by
  have h : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub 1
  apply ((hasDerivAt_tangentSqrt (cut_pos hd₀ hd₁) _).comp t h).congr_deriv
  dsimp [phiSlope]
  field_simp [(denominator_pos hd₀ hd₁ t).ne']

theorem deriv_phi {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) : deriv (phi d) = phiSlope d :=
  funext fun t => (hasDerivAt_phi hd₀ hd₁ t).deriv

theorem differentiable_phi {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) : Differentiable ℝ (phi d) :=
  fun t => (hasDerivAt_phi hd₀ hd₁ t).differentiableAt

theorem continuous_phi {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) : Continuous (phi d) :=
  (differentiable_phi hd₀ hd₁).continuous

theorem continuous_phiSlope {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) : Continuous (phiSlope d) :=
  (continuous_id.div (Real.continuous_sqrt.comp
    (continuous_const.max (continuous_const.sub (continuous_id.pow 2))))
    (fun t => (denominator_pos hd₀ hd₁ t).ne')).neg

theorem contDiff_one_phi {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) : ContDiff ℝ 1 (phi d) := by
  rw [contDiff_one_iff_deriv, deriv_phi hd₀ hd₁]
  exact ⟨differentiable_phi hd₀ hd₁, continuous_phiSlope hd₀ hd₁⟩

theorem strictAnti_phiSlope {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) : StrictAnti (phiSlope d) := by
  apply strictAnti_of_odd_strictAntiOn_nonneg
  · intro x
    simp [phiSlope, neg_div]
  · intro x hx y hy hxy
    apply neg_lt_neg
    have hden : Real.sqrt (max (1 - d ^ 2) (1 - y ^ 2)) ≤
        Real.sqrt (max (1 - d ^ 2) (1 - x ^ 2)) :=
      Real.sqrt_le_sqrt (max_le_max_left _ (sub_le_sub_left ((sq_le_sq₀ hx hy).mpr hxy.le) _))
    exact (div_lt_div_of_pos_right hxy (denominator_pos hd₀ hd₁ x)).trans_le
      (div_le_div_of_nonneg_left hy (denominator_pos hd₀ hd₁ y) hden)

theorem strictAnti_deriv_phi {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) : StrictAnti (deriv (phi d)) :=
  deriv_phi hd₀ hd₁ ▸ strictAnti_phiSlope hd₀ hd₁

theorem strictConcaveOn_phi {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) :
    StrictConcaveOn ℝ Set.univ (phi d) :=
  (strictAnti_deriv_phi hd₀ hd₁).strictConcaveOn_univ_of_deriv (continuous_phi hd₀ hd₁)

/-- `true` is the upper sheet and `false` is the lower sheet. -/
def sheetSign (s : Bool) : ℝ := if s then 1 else -1

@[simp] theorem sheetSign_true : sheetSign true = 1 := rfl
@[simp] theorem sheetSign_false : sheetSign false = -1 := rfl

/-- Signed graph attached to the translated center `p`. The profile depends only on `d`. -/
def g (d : ℝ) (p : ℝ × ℝ) (s : Bool) (x : ℝ) : ℝ :=
  p.2 + sheetSign s * phi d (x - p.1)

@[simp] theorem g_true (d : ℝ) (p : ℝ × ℝ) (x : ℝ) :
    g d p true x = p.2 + phi d (x - p.1) := by simp [g]

@[simp] theorem g_false (d : ℝ) (p : ℝ × ℝ) (x : ℝ) :
    g d p false x = p.2 - phi d (x - p.1) := by simp [g, sub_eq_add_neg]

theorem g_eq_circle {d x : ℝ} (p : ℝ × ℝ) (s : Bool) (hx : |x - p.1| ≤ d) :
    g d p s x = p.2 + sheetSign s * Real.sqrt (1 - (x - p.1) ^ 2) := by
  rw [g, phi_eq_sqrt hx]

/-- An actual unit incidence in the chart window belongs to one of the signed graphs. -/
theorem exists_sheet_of_unit {d : ℝ} (p q : ℝ × ℝ) (hx : |q.1 - p.1| ≤ d)
    (hunit : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 = 1) : ∃ s : Bool, g d p s q.1 = q.2 := by
  have hrad : 1 - (q.1 - p.1) ^ 2 = (q.2 - p.2) ^ 2 := by linarith
  by_cases h : p.2 ≤ q.2
  · refine ⟨true, ?_⟩
    rw [g_eq_circle p true hx, hrad, Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr h),
      sheetSign_true, one_mul]
    ring
  · refine ⟨false, ?_⟩
    rw [g_eq_circle p false hx, hrad, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)),
      sheetSign_false, neg_one_mul]
    ring

theorem g_shift_height (d : ℝ) (p : ℝ × ℝ) (s : Bool) (h x : ℝ) :
    g d (p.1, p.2 + h) s x = g d p s x + h := by
  dsimp [g]
  ring

theorem hasDerivAt_g {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (p : ℝ × ℝ) (s : Bool) (x : ℝ) :
    HasDerivAt (g d p s) (sheetSign s * phiSlope d (x - p.1)) x :=
  (((hasDerivAt_phi hd₀ hd₁ (x - p.1)).comp_sub_const x p.1).const_mul (sheetSign s)).const_add p.2

theorem continuous_g {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (p : ℝ × ℝ) (s : Bool) :
    Continuous (g d p s) := continuous_iff_continuousAt.mpr
  (fun x => (hasDerivAt_g hd₀ hd₁ p s x).continuousAt)

theorem deriv_g {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (p : ℝ × ℝ) (s : Bool) (x : ℝ) :
    deriv (g d p s) x = sheetSign s * phiSlope d (x - p.1) :=
  (hasDerivAt_g hd₀ hd₁ p s x).deriv

/-- For two upper sheets, the left center's graph minus the right center's graph decreases. -/
theorem strictAnti_upper_sub {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) {p q : ℝ × ℝ}
    (hpq : p.1 < q.1) : StrictAnti (fun x => g d p true x - g d q true x) := by
  apply strictAnti_of_hasDerivAt_neg (fun x =>
    (hasDerivAt_g hd₀ hd₁ p true x).sub (hasDerivAt_g hd₀ hd₁ q true x))
  intro x
  simpa only [sheetSign_true, one_mul, sub_neg] using
    strictAnti_phiSlope hd₀ hd₁ (sub_lt_sub_left hpq x)

/-- The same left-minus-right difference on the lower sheets increases. -/
theorem strictMono_lower_sub {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) {p q : ℝ × ℝ}
    (hpq : p.1 < q.1) : StrictMono (fun x => g d p false x - g d q false x) := by
  apply strictMono_of_hasDerivAt_pos (fun x =>
    (hasDerivAt_g hd₀ hd₁ p false x).sub (hasDerivAt_g hd₀ hd₁ q false x))
  intro x
  simpa only [sheetSign_false, neg_one_mul, neg_sub_neg, sub_pos] using
    strictAnti_phiSlope hd₀ hd₁ (sub_lt_sub_left hpq x)

/-- For upper minus lower, the derivative strictly decreases, regardless of center order. -/
theorem strictAnti_deriv_upper_sub_lower {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (p q : ℝ × ℝ) :
    StrictAnti (deriv (fun x => g d p true x - g d q false x)) := by
  have hderiv (v : ℝ) : deriv (fun x => g d p true x - g d q false x) v =
      phiSlope d (v - p.1) + phiSlope d (v - q.1) := by
    change deriv (g d p true - g d q false) v = _
    simpa only [sheetSign_true, sheetSign_false, one_mul, neg_one_mul, sub_neg_eq_add] using
      ((hasDerivAt_g hd₀ hd₁ p true v).sub (hasDerivAt_g hd₀ hd₁ q false v)).deriv
  intro x y hxy
  rw [hderiv, hderiv]
  exact add_lt_add (strictAnti_phiSlope hd₀ hd₁ (sub_lt_sub_right hxy p.1))
    (strictAnti_phiSlope hd₀ hd₁ (sub_lt_sub_right hxy q.1))

private lemma injective_same_sub_of_lt {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) {p q : ℝ × ℝ}
    (hpq : p.1 < q.1) (s : Bool) : Function.Injective (fun x => g d p s x - g d q s x) := by
  cases s
  · exact (strictMono_lower_sub hd₀ hd₁ hpq).injective
  · exact (strictAnti_upper_sub hd₀ hd₁ hpq).injective

/-- Same-sign graphs over distinct abscissae meet at most once. -/
theorem sameSign_crossing_unique {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) {p q : ℝ × ℝ}
    (hpq : p.1 ≠ q.1) (s : Bool) {x y : ℝ}
    (hx : g d p s x = g d q s x) (hy : g d p s y = g d q s y) : x = y := by
  rcases hpq.lt_or_gt with h | h
  · apply injective_same_sub_of_lt hd₀ hd₁ h s
    exact (sub_eq_zero.mpr hx).trans (sub_eq_zero.mpr hy).symm
  · apply injective_same_sub_of_lt hd₀ hd₁ h s
    exact (sub_eq_zero.mpr hx.symm).trans (sub_eq_zero.mpr hy.symm).symm

/-- Three ordered zeros would, by Rolle on the two adjacent intervals, repeat a derivative value. -/
private lemma no_three_zeros {f : ℝ → ℝ} (hf : Continuous f) (hder : Function.Injective (deriv f))
    {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hx : f x = 0) (hy : f y = 0) (hz : f z = 0) :
    False := by
  obtain ⟨u, hu, hdu⟩ := exists_deriv_eq_zero hxy hf.continuousOn (hx.trans hy.symm)
  obtain ⟨v, hv, hdv⟩ := exists_deriv_eq_zero hyz hf.continuousOn (hy.trans hz.symm)
  exact (hu.2.trans hv.1).ne (hder (hdu.trans hdv.symm))

private lemma no_three_upper_lower {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (p q : ℝ × ℝ)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hx : g d p true x = g d q false x)
    (hy : g d p true y = g d q false y) (hz : g d p true z = g d q false z) : False :=
  no_three_zeros ((continuous_g hd₀ hd₁ p true).sub (continuous_g hd₀ hd₁ q false))
    (strictAnti_deriv_upper_sub_lower hd₀ hd₁ p q).injective hxy hyz
    (sub_eq_zero.mpr hx) (sub_eq_zero.mpr hy) (sub_eq_zero.mpr hz)

/-- Package “no three in increasing order” as an exact finset, without assuming finiteness. -/
private lemma finset_of_no_three (P : ℝ → Prop)
    (h : ∀ ⦃x y z : ℝ⦄, x < y → y < z → P x → P y → P z → False) :
    ∃ T : Finset ℝ, T.card ≤ 2 ∧ ∀ x, x ∈ T ↔ P x := by
  classical
  by_cases hab : ∃ a b, a < b ∧ P a ∧ P b
  · obtain ⟨a, b, hab, ha, hb⟩ := hab
    refine ⟨{a, b}, Finset.card_le_two, ?_⟩
    intro x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ha
      · exact hb
    · intro hx
      rcases lt_trichotomy x a with hxa | hxa | hax
      · exact (h hxa hab hx ha hb).elim
      · exact Or.inl hxa
      · rcases lt_trichotomy x b with hxb | hxb | hbx
        · exact (h hax hxb ha hx hb).elim
        · exact Or.inr hxb
        · exact (h hab hbx ha hb hx).elim
  · by_cases ha : ∃ a, P a
    · obtain ⟨a, ha⟩ := ha
      refine ⟨{a}, by simp, ?_⟩
      intro x
      simp only [Finset.mem_singleton]
      refine ⟨fun he => he ▸ ha, fun hx => ?_⟩
      rcases lt_trichotomy x a with hxa | hxa | hax
      · exact (hab ⟨x, a, hxa, hx, ha⟩).elim
      · exact hxa
      · exact (hab ⟨a, x, hax, ha, hx⟩).elim
    · exact ⟨∅, by simp, fun x => by simp [show ¬ P x from fun hx => ha ⟨x, hx⟩]⟩

/-- For any two signs, all crossing times are captured *exactly* by at most two reals. -/
theorem exists_crossingTimes {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (p q : ℝ × ℝ)
    (hpq : p.1 ≠ q.1) (s t : Bool) :
    ∃ T : Finset ℝ, T.card ≤ 2 ∧ ∀ x, x ∈ T ↔ g d p s x = g d q t x := by
  apply finset_of_no_three
  intro x y z hxy hyz hx hy hz
  cases s <;> cases t
  · exact hxy.ne (sameSign_crossing_unique hd₀ hd₁ hpq false hx hy)
  · exact no_three_upper_lower hd₀ hd₁ q p hxy hyz hx.symm hy.symm hz.symm
  · exact no_three_upper_lower hd₀ hd₁ p q hxy hyz hx hy hz
  · exact hxy.ne (sameSign_crossing_unique hd₀ hd₁ hpq true hx hy)

/-- A finset of crossing times for the specified graph pair. -/
def crossingTimes {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (p q : ℝ × ℝ)
    (hpq : p.1 ≠ q.1) (s t : Bool) : Finset ℝ :=
  (exists_crossingTimes hd₀ hd₁ p q hpq s t).choose

theorem card_crossingTimes_le {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (p q : ℝ × ℝ)
    (hpq : p.1 ≠ q.1) (s t : Bool) : (crossingTimes hd₀ hd₁ p q hpq s t).card ≤ 2 :=
  (exists_crossingTimes hd₀ hd₁ p q hpq s t).choose_spec.1

@[simp] theorem mem_crossingTimes_iff {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (p q : ℝ × ℝ)
    (hpq : p.1 ≠ q.1) (s t : Bool) (x : ℝ) :
    x ∈ crossingTimes hd₀ hd₁ p q hpq s t ↔ g d p s x = g d q t x :=
  (exists_crossingTimes hd₀ hd₁ p q hpq s t).choose_spec.2 x

/-- The exact crossing finset has at most one point when the signs agree. -/
theorem card_crossingTimes_sameSign_le_one {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (p q : ℝ × ℝ)
    (hpq : p.1 ≠ q.1) (s : Bool) : (crossingTimes hd₀ hd₁ p q hpq s s).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun x hx y hy => ?_)
  exact sameSign_crossing_unique hd₀ hd₁ hpq s
    ((mem_crossingTimes_iff hd₀ hd₁ p q hpq s s x).mp hx)
    ((mem_crossingTimes_iff hd₀ hd₁ p q hpq s s y).mp hy)

/-- The same uniform crossing cap applies to any fixed height difference. -/
theorem exists_levelTimes {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) (p q : ℝ × ℝ)
    (hpq : p.1 ≠ q.1) (s t : Bool) (h : ℝ) :
    ∃ T : Finset ℝ, T.card ≤ 2 ∧ ∀ x, x ∈ T ↔ g d p s x - g d q t x = h := by
  obtain ⟨T, hcard, hT⟩ := exists_crossingTimes hd₀ hd₁ p (q.1, q.2 + h) hpq s t
  refine ⟨T, hcard, fun x => ?_⟩
  rw [hT x, g_shift_height]
  constructor <;> intro he <;> linarith

end

end Erdos104.ArcCharts
