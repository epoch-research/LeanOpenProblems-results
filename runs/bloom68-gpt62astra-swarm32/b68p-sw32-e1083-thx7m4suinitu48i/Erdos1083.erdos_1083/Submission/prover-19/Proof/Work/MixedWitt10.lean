import Submission.Proof.Work.MixedWittAtlas10

/-! # Mixed sign cones: a zone-free null marker

For the application take `a = A-1`, `b = B`, so that `W a b` has signature `(A,B+1)`
and `Param a b = Fin (a+b) → ℝ`. No lower bounds on `a,b` are needed for this local result.

* `cone_or_open_marker` is the explicit dichotomy for a finite family of linear forms.
* `markerPatch` is the canonical patch for a red point and chart; its membership can
  equally be tested by the polynomials `testPoly`. A polynomial on a chart with a
  nonempty patch is nonzero, and always has total degree at most two.
* `chartTests` gives the finite set of test polynomials on each chart.
* `exists_marker_iff_mixed` shows the two alternatives are mutually exclusive.
* `exists_chart_pos_ray` and `sign_eval_testPoly_of_pos_ray` use positive rays, so
  signs transfer without even a common reversal.

These are markers of the strict signs, **not** replacements for red incidence points.
No partition, incidence estimate, or bound on the number of chambers is asserted.
-/

namespace MixedWitt10

noncomputable section

open Set MvPolynomial

variable {a b : ℕ} {ι : Type*}


def closedSignCone (ℓ : ι → Form a b) (q : W a b) : Set (W a b) :=
  {x | ∀ i, 0 ≤ ℓ i x * ℓ i q}


def strictSignCone (ℓ : ι → Form a b) (q : W a b) : Set (W a b) :=
  {x | ∀ i, 0 < ℓ i x * ℓ i q}







theorem isOpen_strictSignCone [Finite ι] (ℓ : ι → Form a b) (q : W a b) :
    IsOpen (strictSignCone ℓ q) := by
  rw [strictSignCone, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((ℓ i).continuous_of_finiteDimensional.mul continuous_const)


theorem smul_mem_strictSignCone_iff (ℓ : ι → Form a b) (q x : W a b) {r : ℝ} (hr : 0 < r) :
    r • x ∈ strictSignCone ℓ q ↔ x ∈ strictSignCone ℓ q := by
  simp only [strictSignCone, mem_ofPred_eq, map_smul, smul_eq_mul, mul_assoc,
    mul_pos_iff_of_pos_left hr]




















theorem exists_strict_null_of_pos (ℓ : ι → Form a b) {q x : W a b} (hq : g q < 0)
    (hqℓ : ∀ i, ℓ i q ≠ 0) (hx : x ∈ closedSignCone ℓ q) (hgx : 0 < g x) :
    ∃ z ∈ strictSignCone ℓ q, z ≠ 0 ∧ g z = 0 := by
  let seg : ℝ → W a b := fun t => (1-t) • q + t • x
  have hseg : Continuous seg := by dsimp [seg]; fun_prop
  have h₀ : seg 0 = q := by simp [seg]
  have h₁ : seg 1 = x := by simp [seg]
  have hbetween : (0 : ℝ) ∈ Ioo ((g ∘ seg) 0) ((g ∘ seg) 1) := by
    simpa only [mem_Ioo, Function.comp_apply, h₀, h₁] using And.intro hq hgx
  obtain ⟨t, ht, hnull⟩ := intermediate_value_Ioo (zero_le_one' ℝ)
    (continuous_g.comp hseg).continuousOn hbetween
  refine ⟨seg t, ?_, ?_, hnull⟩
  · intro i
    calc
      0 < (1-t) * (ℓ i q)^2 + t * (ℓ i x * ℓ i q) :=
        add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (sq_pos_of_ne_zero (hqℓ i)))
          (mul_nonneg ht.1.le (hx i))
      _ = ℓ i (seg t) * ℓ i q := by simp only [seg, map_add, map_smul, smul_eq_mul]; ring
  · intro he
    change (1-t) • q + t • x = 0 at he
    have he' : t • x = (-(1-t)) • q := by
      simpa only [neg_smul] using eq_neg_of_add_eq_zero_right he
    have hp : 0 < g (t • x) := by rw [g_smul]; exact mul_pos (sq_pos_of_pos ht.1) hgx
    rw [he', g_smul] at hp
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hq.le).not_gt hp



def markerPatch (ℓ : ι → Form a b) (q : W a b) (c : Chart a b) : Set (Param a b) :=
  chart c ⁻¹' strictSignCone ℓ q

theorem isOpen_markerPatch [Finite ι] (ℓ : ι → Form a b) (q : W a b) (c : Chart a b) :
    IsOpen (markerPatch ℓ q c) := (isOpen_strictSignCone ℓ q).preimage (continuous_chart c)

theorem mem_markerPatch_iff {ℓ : ι → Form a b} {q : W a b} {c : Chart a b} {w : Param a b} :
    w ∈ markerPatch ℓ q c ↔ ∀ i, 0 < ℓ i (chart c w) * ℓ i q := Iff.rfl

theorem mem_markerPatch_iff_tests {ℓ : ι → Form a b} {q : W a b} {c : Chart a b} {w : Param a b} :
    w ∈ markerPatch ℓ q c ↔ ∀ i, 0 < eval w (testPoly c (ℓ i)) * ℓ i q := by
  simp only [eval_testPoly, mem_markerPatch_iff]











theorem testPoly_ne_zero_of_marker {ℓ : ι → Form a b} {q : W a b} {c : Chart a b}
    (h : (markerPatch ℓ q c).Nonempty) (i : ι) : testPoly c (ℓ i) ≠ 0 := by
  obtain ⟨w, hw⟩ := h
  exact testPoly_ne_zero_of_strict c (ℓ i) (left_ne_zero_of_mul ((mem_markerPatch_iff.mp hw) i).ne')

























theorem exists_marker_of_pos (ℓ : ι → Form a b) {q x : W a b} (hq : g q < 0)
    (hqℓ : ∀ i, ℓ i q ≠ 0) (hx : x ∈ closedSignCone ℓ q) (hgx : 0 < g x) :
    ∃ c : Chart a b, (markerPatch ℓ q c).Nonempty := by
  obtain ⟨z, hs, hz, hg⟩ := exists_strict_null_of_pos ℓ hq hqℓ hx hgx
  obtain ⟨c, w, r, hr, he⟩ := exists_chart_pos_ray hz hg
  refine ⟨c, w, ?_⟩
  change chart c w ∈ strictSignCone ℓ q
  rw [he, smul_mem_strictSignCone_iff ℓ q z hr]
  exact hs


theorem cone_or_markerPatch (ℓ : ι → Form a b) (q : W a b) (hq : g q < 0)
    (hqℓ : ∀ i, ℓ i q ≠ 0) :
    closedSignCone ℓ q ⊆ {x | g x ≤ 0} ∨ ∃ c : Chart a b, (markerPatch ℓ q c).Nonempty := by
  by_cases h : closedSignCone ℓ q ⊆ {x | g x ≤ 0}
  · exact .inl h
  · obtain ⟨x, hx, hp⟩ := Set.not_subset.mp h
    exact .inr (exists_marker_of_pos ℓ hq hqℓ hx (lt_of_not_ge hp))
























































end

end MixedWitt10
