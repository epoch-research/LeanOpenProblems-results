import Submission.RegularizeCount

/-! A density-maximizing induced subgraph has few edges incident to exceptional vertices. -/

namespace T571.Regularize

open SimpleGraph Finset
open scoped Classical

variable {X : Type} (G : SimpleGraph X)

/-- Maximize twice the edge count divided by `m^(1+δ)` on the vertex subsets. -/
lemma density_max [Fintype X] (δ : ℝ) :
    ∃ (q : ℝ) (s : Finset X), 0 ≤ q ∧ (0 < q → s.Nonempty) ∧
      arcs G s s = q * (s.card : ℝ) ^ δ * s.card ∧
      ∀ t : Finset X, arcs G t t ≤ q * (t.card : ℝ) ^ δ * t.card := by
  let score (t : Finset X) := arcs G t t / ((t.card : ℝ) ^ δ * t.card)
  have hscore (t : Finset X) : score t * (t.card : ℝ) ^ δ * t.card = arcs G t t := by
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp [score]
    have hp : 0 < (t.card : ℝ) := by exact_mod_cast ht.card_pos
    dsimp only [score]
    rw [mul_assoc, div_mul_cancel₀ _ (mul_pos (Real.rpow_pos_of_pos hp _) hp).ne']
  obtain ⟨s, -, hs⟩ := univ.exists_max_image score univ_nonempty
  refine ⟨score s, s, div_nonneg (arcs_nonneg ..) (by positivity), ?_, (hscore s).symm, ?_⟩
  · intro hp
    rcases s.eq_empty_or_nonempty with he | hne
    · simp [score, he] at hp
    · exact hne
  · intro t
    rw [← hscore t]
    gcongr
    exact hs t (mem_univ _)

/-- Sample `#h` vertices of `s` with at least the average weight towards `h`.
Together with `h` this gives an induced subgraph on at most `2 * #h` vertices. -/
lemma small_hits {δ q : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hq : 0 ≤ q)
    (hmax : ∀ t : Finset X, arcs G t t ≤ q * (t.card : ℝ) ^ δ * t.card)
    {h s : Finset X} (hhs : h ⊆ s) :
    arcs G h s ≤ 4 * q * (h.card : ℝ) ^ δ * s.card := by
  rcases h.eq_empty_or_nonempty with rfl | hh
  · rw [arcs_empty]; positivity
  have hhpos : (0 : ℝ) < h.card := by exact_mod_cast hh.card_pos
  have hspos : (0 : ℝ) < s.card := by exact_mod_cast (hh.mono hhs).card_pos
  obtain ⟨t, -, htc, hsample⟩ := sample (s := s) (fun x ↦ (into G h x : ℝ)) h.card
    (arcs G s h / s.card) (card_le_card hhs) (by
      change (s.card : ℝ) * (arcs G s h / s.card) ≤ arcs G s h
      rw [mul_comm, div_mul_cancel₀ _ hspos.ne'])
  change (h.card : ℝ) * (arcs G s h / s.card) ≤ arcs G t h at hsample
  rw [← mul_div_assoc, div_le_iff₀ hspos, arcs_swap G s h] at hsample
  have hc : ((h ∪ t).card : ℝ) ≤ 2 * h.card := by
    exact_mod_cast (show (h ∪ t).card ≤ 2 * h.card by have := card_union_le h t; omega)
  have hp : ((h ∪ t).card : ℝ) ^ δ ≤ 2 * (h.card : ℝ) ^ δ := calc
    _ ≤ (2 * (h.card : ℝ)) ^ δ := Real.rpow_le_rpow (by positivity) hc h0
    _ = (2 : ℝ) ^ δ * (h.card : ℝ) ^ δ := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      gcongr
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) h1
  have hbound : arcs G t h ≤ 4 * q * (h.card : ℝ) ^ δ * h.card := calc
    _ ≤ arcs G (h ∪ t) (h ∪ t) := arcs_mono G subset_union_right subset_union_left
    _ ≤ _ := hmax _
    _ ≤ q * (2 * (h.card : ℝ) ^ δ) * (2 * h.card) := by gcongr
    _ = _ := by ring
  apply le_of_mul_le_mul_left _ hhpos
  calc
    (h.card : ℝ) * arcs G h s ≤ _ := hsample
    _ ≤ (4 * q * (h.card : ℝ) ^ δ * h.card) * s.card :=
      mul_le_mul_of_nonneg_right hbound hspos.le
    _ = _ := by ring

/-- Removing all vertices of degree greater than `L` times the average costs at
most half of the oriented edges. -/
lemma trim_high {δ q : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hq : 0 < q)
    (L : ℕ) (hL : 16 ≤ (L : ℝ) ^ δ) {s : Finset X} (hs : s.Nonempty)
    (he : arcs G s s = q * (s.card : ℝ) ^ δ * s.card)
    (hmax : ∀ t : Finset X, arcs G t t ≤ q * (t.card : ℝ) ^ δ * t.card) :
    ∃ l ⊆ s, (q * (s.card : ℝ) ^ δ * s.card) / 2 ≤ arcs G l l ∧
      ∀ x ∈ l, (into G s x : ℝ) ≤ L * (q * (s.card : ℝ) ^ δ) := by
  let a := q * (s.card : ℝ) ^ δ
  let h := s.filter (fun x ↦ (L : ℝ) * a < into G s x)
  have hh : h ⊆ s := filter_subset ..
  have hspos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have ha : 0 < a := mul_pos hq (Real.rpow_pos_of_pos hspos _)
  have hcut : (h.card : ℝ) * ((L : ℝ) * a) ≤ arcs G h s := by
    simpa [arcs, nsmul_eq_mul] using h.card_nsmul_le_sum (fun x ↦ (into G s x : ℝ))
      ((L : ℝ) * a) (fun x hx ↦ (mem_filter.mp hx).2.le)
  have hsmall : (L : ℝ) * h.card ≤ s.card := by
    apply le_of_mul_le_mul_right _ ha
    calc
      (L : ℝ) * h.card * a = (h.card : ℝ) * (L * a) := by ring
      _ ≤ _ := hcut
      _ ≤ arcs G s s := arcs_mono G hh (Subset.rfl)
      _ = (s.card : ℝ) * a := by rw [he, mul_comm]
  have hpow : 16 * (h.card : ℝ) ^ δ ≤ (s.card : ℝ) ^ δ := calc
    _ ≤ (L : ℝ) ^ δ * (h.card : ℝ) ^ δ := by gcongr
    _ = ((L : ℝ) * h.card) ^ δ := (Real.mul_rpow (by positivity) (by positivity)).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hsmall h0
  have hhits : 4 * arcs G h s ≤ q * (s.card : ℝ) ^ δ * s.card := calc
    _ ≤ 4 * (4 * q * (h.card : ℝ) ^ δ * s.card) := by
      gcongr; exact small_hits G h0 h1 hq.le hmax hh
    _ = q * (16 * (h.card : ℝ) ^ δ) * s.card := by ring
    _ ≤ _ := by gcongr
  refine ⟨s \ h, sdiff_subset, ?_, ?_⟩
  · linarith [delete_bound G hh]
  · intro x hx
    have hx' := mem_sdiff.mp hx
    exact le_of_not_gt fun hxhi ↦ hx'.2 (mem_filter.mpr ⟨hx'.1, hxhi⟩)

end T571.Regularize
