import Submission.Pointed.Transport

/-! # The positive-halfplane projective chart

The chart `(X,Y) ↦ (Y/X,1/X)` preserves orientation on `X > 0`.  Normalized
positive coefficients show that convex-hull containment is preserved there.
The inverse is `(u,v) ↦ (1/v,u/v)`.
-/
open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower ErdosSzekeresExistence

namespace ErdosSzekeresPointed
noncomputable section

/-- The orientation-preserving pointed chart. -/
def chart (p : ℝ²) : ℝ² := WithLp.toLp 2 ![p 1 / p 0, 1 / p 0]
/-- Its inverse on the positive vertical half-plane. -/
def unchart (p : ℝ²) : ℝ² := WithLp.toLp 2 ![1 / p 1, p 0 / p 1]

@[simp] lemma chart_x (p : ℝ²) : chart p 0 = p 1 / p 0 := rfl
@[simp] lemma chart_y (p : ℝ²) : chart p 1 = 1 / p 0 := rfl
@[simp] lemma unchart_x (p : ℝ²) : unchart p 0 = 1 / p 1 := rfl
@[simp] lemma unchart_y (p : ℝ²) : unchart p 1 = p 0 / p 1 := rfl

lemma unchart_chart (p : ℝ²) (hp : p 0 ≠ 0) : unchart (chart p) = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [hp]

lemma chart_unchart (p : ℝ²) (hp : p 1 ≠ 0) : chart (unchart p) = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [hp]

lemma chart_injOn : Set.InjOn chart {p : ℝ² | 0 < p 0} := by
  intro p hp q hq h
  have := congrArg unchart h
  simpa only [unchart_chart p (ne_of_gt hp), unchart_chart q (ne_of_gt hq)] using this

lemma ne_zero_of_x_pos {p : ℝ²} (hp : 0 < p 0) : p ≠ 0 := by
  intro h
  simp [h] at hp

/-- The determinant denominator is strictly positive throughout the chart domain. -/
lemma turn_chart (a b c : ℝ²) (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) (hc : c 0 ≠ 0) :
    turn (chart a) (chart b) (chart c) = turn a b c / (a 0 * b 0 * c 0) := by
  simp only [turn, chart_x, chart_y]
  field_simp
  ring

lemma turn_chart_pos_iff {a b c : ℝ²} (ha : 0 < a 0) (hb : 0 < b 0) (hc : 0 < c 0) :
    0 < turn (chart a) (chart b) (chart c) ↔ 0 < turn a b c := by
  rw [turn_chart a b c ha.ne' hb.ne' hc.ne']
  exact div_pos_iff_of_pos_right (mul_pos (mul_pos ha hb) hc)

/-- Angular order in the chart is exactly positive orientation about the root. -/
lemma turn_root (a b : ℝ²) (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) :
    turn 0 a b = a 0 * b 0 * (chart b 0 - chart a 0) := by
  simp only [turn, PiLp.zero_apply, sub_zero, chart_x]
  field_simp

lemma turn_root_pos {a b : ℝ²} (ha : 0 < a 0) (hb : 0 < b 0)
    (hab : chart a 0 < chart b 0) : 0 < turn 0 a b := by
  rw [turn_root a b ha.ne' hb.ne']
  exact mul_pos (mul_pos ha hb) (sub_pos.mpr hab)

/-- Pulling a convex set back through the chart and restricting to `X > 0` is convex.
The new coefficients are `u*X/(u*X+v*Y)` and `v*Y/(u*X+v*Y)`. -/
lemma convex_chart_preimage {C : Set ℝ²} (hC : Convex ℝ C) :
    Convex ℝ {p : ℝ² | 0 < p 0 ∧ chart p ∈ C} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy u v hu hv huv
  have hD : 0 < u * x 0 + v * y 0 := add_pos (mul_pos hu hx.1) (mul_pos hv hy.1)
  have hsum : u * x 0 / (u * x 0 + v * y 0) +
      v * y 0 / (u * x 0 + v * y 0) = 1 := by
    rw [← add_div, div_self hD.ne']
  have heq : chart (u • x + v • y) =
      (u * x 0 / (u * x 0 + v * y 0)) • chart x +
      (v * y 0 / (u * x 0 + v * y 0)) • chart y := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change (u * x 1 + v * y 1) / (u * x 0 + v * y 0) =
        (u * x 0 / (u * x 0 + v * y 0)) * (x 1 / x 0) +
        (v * y 0 / (u * x 0 + v * y 0)) * (y 1 / y 0)
      field_simp [hx.1.ne', hy.1.ne', hD.ne']
    · change 1 / (u * x 0 + v * y 0) =
        (u * x 0 / (u * x 0 + v * y 0)) * (1 / x 0) +
        (v * y 0 / (u * x 0 + v * y 0)) * (1 / y 0)
      field_simp [hx.1.ne', hy.1.ne', hD.ne']
      nlinarith [congrArg (fun r : ℝ => r * (x 0 * y 0)) huv]
  refine ⟨?_, ?_⟩
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hD
  · change chart (u • x + v • y) ∈ C
    rw [heq]
    exact hC hx.2 hy.2 (div_nonneg (mul_nonneg hu.le hx.1.le) hD.le)
      (div_nonneg (mul_nonneg hv.le hy.1.le) hD.le) hsum

/-- Positive half-plane hulls stay in that half-plane and map into the image hull. -/
lemma chart_mem_convexHull {S : Set ℝ²} (hS : ∀ p ∈ S, 0 < p 0)
    {p : ℝ²} (hp : p ∈ convexHull ℝ S) :
    0 < p 0 ∧ chart p ∈ convexHull ℝ (chart '' S) := by
  apply convexHull_min (t := {p : ℝ² | 0 < p 0 ∧ chart p ∈ convexHull ℝ (chart '' S)})
    _ (convex_chart_preimage (convex_convexHull ℝ (chart '' S))) hp
  intro q hq
  exact ⟨hS q hq, subset_convexHull ℝ _ ⟨q, hq, rfl⟩⟩

lemma chart_image_convexHull_subset {S : Set ℝ²} (hS : ∀ p ∈ S, 0 < p 0) :
    chart '' convexHull ℝ S ⊆ convexHull ℝ (chart '' S) := by
  rintro q ⟨p, hp, rfl⟩
  exact (chart_mem_convexHull hS hp).2

/-- The image of every convex set in `X > 0` is convex.  For an image combination
with weights `u,v`, use original weights proportional to `u*y 0,v*x 0`. -/
lemma convex_chart_image {C : Set ℝ²} (hC : Convex ℝ C)
    (hpos : ∀ p ∈ C, 0 < p 0) : Convex ℝ (chart '' C) := by
  rw [convex_iff_forall_pos]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
  have hx0 := hpos x hx
  have hy0 := hpos y hy
  let D := u * y 0 + v * x 0
  have hD : 0 < D := add_pos (mul_pos hu hy0) (mul_pos hv hx0)
  let a := u * y 0 / D
  let b := v * x 0 / D
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hu.le hy0.le) hD.le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hv.le hx0.le) hD.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_self hD.ne']
  have hp0 : (a • x + b • y) 0 = x 0 * y 0 / D := by
    change a * x 0 + b * y 0 = _
    dsimp [a, b]
    field_simp
    nlinarith [congrArg (fun r : ℝ => r * (x 0 * y 0)) huv]
  refine ⟨a • x + b • y, hC hx hy ha hb hab, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i
  · change (a • x + b • y) 1 / (a • x + b • y) 0 =
      u * (x 1 / x 0) + v * (y 1 / y 0)
    rw [hp0]
    change (a * x 1 + b * y 1) / (x 0 * y 0 / D) = _
    dsimp [a, b]
    field_simp
  · change 1 / (a • x + b • y) 0 = u * (1 / x 0) + v * (1 / y 0)
    rw [hp0]
    dsimp [D]
    field_simp

/-- Equality, not merely one inclusion: convex hulls commute with this projectivity
on the strictly positive half-plane. -/
lemma chart_image_convexHull {S : Set ℝ²} (hS : ∀ p ∈ S, 0 < p 0) :
    chart '' convexHull ℝ S = convexHull ℝ (chart '' S) := by
  apply Set.Subset.antisymm (chart_image_convexHull_subset hS)
  apply convexHull_min (Set.image_mono (subset_convexHull ℝ S))
  exact convex_chart_image (convex_convexHull ℝ S)
    (fun p hp => (chart_mem_convexHull hS hp).1)

/-- On this half-plane the chart preserves and reflects actual convex independence. -/
lemma convexIndep_chart_iff {S : Set ℝ²} (hS : ∀ p ∈ S, 0 < p 0) :
    ConvexIndep (chart '' S) ↔ ConvexIndep S := by
  constructor
  · apply convexIndep_pullback (chart_injOn.mono hS)
    intro C hC
    exact chart_image_convexHull_subset (fun p hp => hS p (hC hp))
  · intro hc q hq hmem
    obtain ⟨p, hp, rfl⟩ := hq
    have he : chart '' (S \ {p}) = chart '' S \ {chart p} := by
      rw [Set.image_sdiff_of_injOn (chart_injOn.mono hS) (Set.singleton_subset_iff.mpr hp),
        Set.image_singleton]
    have hrest : ∀ r ∈ S \ {p}, 0 < r 0 := fun r hr => hS r hr.1
    rw [← he, ← chart_image_convexHull hrest] at hmem
    obtain ⟨r, hr, hrp⟩ := hmem
    have hr0 := (chart_mem_convexHull hrest hr).1
    have hrp' : r = p := chart_injOn hr0 (hS p hp) hrp
    subst r
    exact hc p hp hr

/-- A projectivity cannot create a convex polygon inside this affine half-plane. -/
lemma noConvexNGon_chart {S : Finset ℝ²} {n : ℕ}
    (hS : ∀ p ∈ S, 0 < p 0) (hno : ¬ HasConvexNGon n S) :
    ¬ HasConvexNGon n (S.image chart : Set ℝ²) := by
  apply noConvexNGon_image (chart_injOn.mono hS) _ hno
  intro C hC
  exact chart_image_convexHull_subset (fun p hp => hS p (hC hp))

lemma nonTrilinear_chart {S : Finset ℝ²} (hS : ∀ p ∈ S, 0 < p 0)
    (hg : NonTrilinear (S : Set ℝ²)) : NonTrilinear (S.image chart : Set ℝ²) := by
  apply nonTrilinear_image _ hg
  intro a ha b hb c hc h
  rw [turn_chart a b c (hS a ha).ne' (hS b hb).ne' (hS c hc).ne'] at h
  exact (div_eq_zero_iff).mp h |>.resolve_right
    (mul_ne_zero (mul_ne_zero (hS a ha).ne' (hS b hb).ne') (hS c hc).ne')

/-- General position with the root forces distinct angular, hence chart-horizontal,
coordinates. -/
lemma distinctX_chart {S : Finset ℝ²} (hS : ∀ p ∈ S, 0 < p 0)
    (hg : NonTrilinear (insert 0 S : Set ℝ²)) : DistinctX (S.image chart) := by
  classical
  intro a ha b hb hab
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  by_cases hpq : p = q
  · rw [hpq]
  · have hp0 := (ne_zero_of_x_pos (hS p hp)).symm
    have hq0 := (ne_zero_of_x_pos (hS q hq)).symm
    exfalso
    apply hg (by simp) (by simp [hp]) (by simp [hq]) hp0 hpq hq0
    apply collinear_of_turn_eq_zero hp0
    rw [turn_root p q (hS p hp).ne' (hS q hq).ne', hab, sub_self, mul_zero]

end
end ErdosSzekeresPointed
