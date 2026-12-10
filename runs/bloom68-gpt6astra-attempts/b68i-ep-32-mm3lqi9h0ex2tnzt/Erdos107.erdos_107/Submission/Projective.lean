import Submission.UpperGeometry
/-! Positive-chart projective maps. These lemmas do not assume a polygon bound. -/
open EuclideanGeometry
namespace Erdos107.Projective

noncomputable def chart (c : ℝ) (p : ℝ²) : ℝ² :=
  point (-1 / (p 0 + c)) (p 1 / (p 0 + c))

lemma chart_injOn (c : ℝ) : Set.InjOn (chart c) {p : ℝ² | p 0 + c ≠ 0} := by
  intro a ha b hb hab
  have hx := congrArg (fun p : ℝ² => p 0) hab
  have hy := congrArg (fun p : ℝ² => p 1) hab
  change -1 / (a 0 + c) = -1 / (b 0 + c) at hx
  change a 1 / (a 0 + c) = b 1 / (b 0 + c) at hy
  have he : a 0 + c = b 0 + c := by
    have hh := (div_eq_div_iff ha hb).mp hx
    linarith
  have h₀ : a 0 = b 0 := by linarith
  have h₁ : a 1 = b 1 := by
    rw [he] at hy
    exact (div_left_inj' hb).mp hy
  ext i
  fin_cases i <;> assumption

lemma orient_chart (c : ℝ) (a b d : ℝ²)
    (ha : a 0 + c ≠ 0) (hb : b 0 + c ≠ 0) (hd : d 0 + c ≠ 0) :
    orient (chart c a) (chart c b) (chart c d) =
      orient a b d / ((a 0 + c) * (b 0 + c) * (d 0 + c)) := by
  change (-1 / (b 0 + c) - -1 / (a 0 + c)) *
      (d 1 / (d 0 + c) - a 1 / (a 0 + c)) -
    (-1 / (d 0 + c) - -1 / (a 0 + c)) *
      (b 1 / (b 0 + c) - a 1 / (a 0 + c)) = _
  unfold orient
  field_simp
  ring

lemma chart_combo (c : ℝ) (x y : ℝ²) (a b : ℝ)
    (hx : x 0 + c ≠ 0) (hy : y 0 + c ≠ 0)
    (hab : a + b = 1) (hz : a * (x 0 + c) + b * (y 0 + c) ≠ 0) :
    chart c (a • x + b • y) =
      (a * (x 0 + c) / (a * (x 0 + c) + b * (y 0 + c))) • chart c x +
      (b * (y 0 + c) / (a * (x 0 + c) + b * (y 0 + c))) • chart c y := by
  have he : (a • x + b • y) 0 + c = a * (x 0 + c) + b * (y 0 + c) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -c * hab
  ext i
  fin_cases i
  · change -1 / ((a • x + b • y) 0 + c) =
      a * (x 0 + c) / (a * (x 0 + c) + b * (y 0 + c)) * (-1 / (x 0 + c)) +
      b * (y 0 + c) / (a * (x 0 + c) + b * (y 0 + c)) * (-1 / (y 0 + c))
    rw [he]
    field_simp
    nlinarith [hab]
  · change (a * x 1 + b * y 1) / ((a • x + b • y) 0 + c) =
      a * (x 0 + c) / (a * (x 0 + c) + b * (y 0 + c)) * (x 1 / (x 0 + c)) +
      b * (y 0 + c) / (a * (x 0 + c) + b * (y 0 + c)) * (y 1 / (y 0 + c))
    rw [he]
    field_simp

lemma convex_chart_preimage (c : ℝ) {t : Set ℝ²} (ht : Convex ℝ t) :
    Convex ℝ {x : ℝ² | 0 < x 0 + c ∧ chart c x ∈ t} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  have hd : 0 < a * (x 0 + c) + b * (y 0 + c) :=
    add_pos (mul_pos ha hx.1) (mul_pos hb hy.1)
  have he : (a • x + b • y) 0 + c = a * (x 0 + c) + b * (y 0 + c) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -c * hab
  refine ⟨by rw [he]; exact hd, ?_⟩
  rw [chart_combo c x y a b (ne_of_gt hx.1) (ne_of_gt hy.1) hab (ne_of_gt hd)]
  apply ht hx.2 hy.2
  · exact div_nonneg (mul_nonneg ha.le hx.1.le) hd.le
  · exact div_nonneg (mul_nonneg hb.le hy.1.le) hd.le
  · rw [← add_div, div_self (ne_of_gt hd)]

lemma chart_mem_hull (c : ℝ) {s : Set ℝ²} (hs : ∀ x ∈ s, 0 < x 0 + c)
    {p : ℝ²} (hp : p ∈ convexHull ℝ s) :
    chart c p ∈ convexHull ℝ (chart c '' s) := by
  have hh : convexHull ℝ s ⊆
      {x : ℝ² | 0 < x 0 + c ∧ chart c x ∈ convexHull ℝ (chart c '' s)} := by
    apply convexHull_min
    · intro x hx
      exact ⟨hs x hx, subset_convexHull ℝ _ ⟨x, hx, rfl⟩⟩
    · exact convex_chart_preimage c (convex_convexHull ℝ _)
  exact (hh hp).2

lemma convexIndep_of_chart (c : ℝ) {s : Set ℝ²}
    (hs : ∀ x ∈ s, 0 < x 0 + c)
    (hi : ConvexIndep (chart c '' s)) : ConvexIndep s := by
  intro p hp hmem
  apply hi (chart c p) ⟨p, hp, rfl⟩
  apply convexHull_mono ?_ (chart_mem_hull c (fun x hx => hs x hx.1) hmem)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
  intro he
  apply hx.2
  exact chart_injOn c (ne_of_gt (hs x hx.1)) (ne_of_gt (hs p hp)) he

lemma chart_nonTrilinear (c : ℝ) {s : Set ℝ²}
    (hs : ∀ x ∈ s, 0 < x 0 + c) (hg : NonTrilinear s) :
    NonTrilinear (chart c '' s) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ hab hbd had hline
  have hh := orient_eq_zero_of_collinear hline
  rw [orient_chart c a b d (ne_of_gt (hs a ha)) (ne_of_gt (hs b hb))
    (ne_of_gt (hs d hd)), div_eq_zero_iff] at hh
  rcases hh with hh | hh
  · apply hg ha hb hd
      (fun he => hab (congrArg (chart c) he))
      (fun he => hbd (congrArg (chart c) he))
      (fun he => had (congrArg (chart c) he))
    exact Upper.collinear_of_orient_eq_zero hh
  · exact (mul_ne_zero (mul_ne_zero (ne_of_gt (hs a ha))
      (ne_of_gt (hs b hb))) (ne_of_gt (hs d hd))) hh

end Erdos107.Projective
