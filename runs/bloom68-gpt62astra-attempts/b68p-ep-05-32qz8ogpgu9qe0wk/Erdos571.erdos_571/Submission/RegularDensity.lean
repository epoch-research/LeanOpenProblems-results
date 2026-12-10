import Submission.RegularCount

/-! Density maximization and exclusion of concentration on the high-degree vertices. -/
namespace Ex571.Regular
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} (G : SimpleGraph V)

/-- The optimizing set gives both the density needed for a lower degree bound and
an upper bound for the number of ordered edges in *every* vertex set. -/
theorem maximize_density [Fintype V] {v C : ℝ} (hC : 0 < C)
    (hdense : C * (Fintype.card V : ℝ) ^ (1 + v) < mass G univ univ) :
    ∃ (s : Finset V) (c : ℝ), s.Nonempty ∧ C < c ∧
      mass G s s = c * (s.card : ℝ) ^ (1 + v) ∧
      ∀ u : Finset V, mass G u u ≤ c * (u.card : ℝ) ^ (1 + v) := by
  let score (u : Finset V) := mass G u u / (u.card : ℝ) ^ (1 + v)
  have identity (u : Finset V) : score u * (u.card : ℝ) ^ (1 + v) = mass G u u := by
    rcases u.eq_empty_or_nonempty with rfl | h
    · simp [score]
    · have hu : 0 < (u.card : ℝ) := by exact_mod_cast h.card_pos
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu _).ne'
  obtain ⟨s, _, hmax⟩ := (univ : Finset (Finset V)).exists_max_image score univ_nonempty
  have hC' : C < score univ := by
    apply lt_of_mul_lt_mul_right (a := (Fintype.card V : ℝ) ^ (1 + v)) _ (by positivity)
    have := identity (univ : Finset V)
    rw [card_univ] at this
    rwa [this]
  have hCs := hC'.trans_le (hmax univ (mem_univ _))
  have hne : s.Nonempty := by
    by_contra! h
    simp [h, score] at hCs
    linarith
  refine ⟨s, score s, hne, hCs, (identity s).symm, ?_⟩
  intro u
  rw [← identity u]
  exact mul_le_mul_of_nonneg_right (hmax u (mem_univ _)) (by positivity)

/-- If `2|h| ≤ t|s|`, the incidence from `h` is at most a `2t^v` fraction
of the allowed total mass on `s`. To see this, slice `s` down to `|h|` vertices
while preserving the average degree into `h`, then apply the density bound to
the union of the slice and `h`. -/
theorem small_incidence {v c t : ℝ} (hv : 0 < v) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (cap : ∀ u : Finset V, mass G u u ≤ c * (u.card : ℝ) ^ (1 + v))
    {h s : Finset V} (hsub : h ⊆ s) (hsmall : 2 * (h.card : ℝ) ≤ t * s.card) :
    mass G h s ≤ 2 * t ^ v * (c * (s.card : ℝ) ^ (1 + v)) := by
  rcases h.eq_empty_or_nonempty with rfl | hne
  · rw [mass_empty_left]
    positivity
  have hp : 0 < (h.card : ℝ) := by exact_mod_cast hne.card_pos
  have sp : 0 < (s.card : ℝ) := by exact_mod_cast (hne.mono hsub).card_pos
  let b := mass G s h / s.card
  have hb : (s.card : ℝ) * b = mass G s h := mul_div_cancel₀ _ sp.ne'
  obtain ⟨u, _, hcard, havg⟩ := average_slice (s := s) (fun x => (row G h x : ℝ)) b
    (card_le_card hsub) hb.le
  have hsize : ((u ∪ h).card : ℝ) ≤ 2 * h.card := by
    have h' := card_union_le u h
    rw [hcard, ← two_mul] at h'
    exact_mod_cast h'
  have hcount : mass G u h ≤ c * (2 * (h.card : ℝ)) ^ (1 + v) := calc
    _ ≤ mass G (u ∪ h) (u ∪ h) := mass_mono G subset_union_left subset_union_right
    _ ≤ _ := cap _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsize (by linarith)) hc
  have hb' : b ≤ 2 * c * (2 * (h.card : ℝ)) ^ v := by
    apply le_of_mul_le_mul_left (a := (h.card : ℝ)) _ hp
    calc
      _ ≤ mass G u h := havg
      _ ≤ _ := hcount
      _ = _ := by rw [Real.rpow_one_add' (by positivity) (by linarith : 1 + v ≠ 0)]; ring
  have hpow : (2 * (h.card : ℝ)) ^ v ≤ t ^ v * (s.card : ℝ) ^ v := by
    rw [← Real.mul_rpow ht sp.le]
    exact Real.rpow_le_rpow (by positivity) hsmall hv.le
  calc
    mass G h s = (s.card : ℝ) * b := (mass_comm G h s).trans hb.symm
    _ ≤ (s.card : ℝ) * (2 * c * (t ^ v * (s.card : ℝ) ^ v)) :=
      mul_le_mul_of_nonneg_left (hb'.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) sp.le
    _ = _ := by rw [Real.rpow_one_add' sp.le (by linarith : 1 + v ≠ 0)]; ring

/-- Discard vertices above the upper cutoff. At least half the ordered edges remain. -/
theorem discard_high {v c t : ℝ} (hv : 0 < v) (hc : 0 < c) (ht : 0 < t) (hpow : t ^ v = 1 / 8)
    {s : Finset V} (hne : s.Nonempty) (opt : mass G s s = c * (s.card : ℝ) ^ (1 + v))
    (cap : ∀ u : Finset V, mass G u u ≤ c * (u.card : ℝ) ^ (1 + v)) :
    ∃ l ⊆ s, mass G s s / 2 ≤ mass G l l ∧
      ∀ x ∈ l, t * row G s x ≤ 2 * (c * (s.card : ℝ) ^ v) := by
  let a := c * (s.card : ℝ) ^ v
  have sp : 0 < (s.card : ℝ) := by exact_mod_cast hne.card_pos
  have ap : 0 < a := mul_pos hc (Real.rpow_pos_of_pos sp _)
  have htot : mass G s s = (s.card : ℝ) * a := by
    rw [opt, Real.rpow_one_add' sp.le (by linarith : 1 + v ≠ 0)]; dsimp [a]; ring
  let h := s.filter fun x => 2 * a < t * row G s x
  have hsub : h ⊆ s := filter_subset ..
  have hsum : (h.card : ℝ) * (2 * a) ≤ t * mass G h s := calc
    _ = ∑ _x ∈ h, 2 * a := by simp
    _ ≤ ∑ x ∈ h, t * (row G s x : ℝ) := sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ = _ := (mul_sum ..).symm
  have hsmall : 2 * (h.card : ℝ) ≤ t * s.card := by
    apply le_of_mul_le_mul_right (a := a) _ ap
    have hle := mul_le_mul_of_nonneg_left (mass_mono G hsub (Subset.rfl : s ⊆ s)) ht.le
    rw [htot] at hle
    linarith only [hsum.trans hle]
  have hinc := small_incidence G hv hc.le ht.le cap hsub hsmall
  rw [hpow, ← opt] at hinc
  refine ⟨s \ h, sdiff_subset, by linarith [mass_le_delete G hsub], ?_⟩
  intro x hx
  obtain ⟨hxs, hxh⟩ := mem_sdiff.mp hx
  exact le_of_not_gt fun hh => hxh (mem_filter.mpr ⟨hxs, hh⟩)

end
end Ex571.Regular
