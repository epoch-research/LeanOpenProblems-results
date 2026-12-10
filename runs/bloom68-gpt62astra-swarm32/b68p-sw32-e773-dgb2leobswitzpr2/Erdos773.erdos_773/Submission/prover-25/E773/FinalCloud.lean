import Submission.E773.Packing

/-! # Return from a full-scale layer cloud to the points of the original piece -/

namespace E773.Piece

variable {N K m n B P Q : ℕ} {α b : T} (X : Piece N K)

/-- A layer cloud at scale `N` gives one line arc on actual points of `X`,
counting distinct times even if several points of `X` have the same time. -/
theorem line_subset_of_layer_cloud (hN : 0 < N) (hc : cloud P N B Q α b (X.layer m n)) :
    ∃ b' : T, ∃ S ⊆ X.pts, N ≤ K ^ (m + n + 5) * B * (2 * B + 3) * timeCard S ∧
      ∀ z ∈ S, ‖(Q : ℤ) • z.2 - z.1 • α - b'‖ ≤ 2 * (B : ℝ) / P := by
  classical
  obtain ⟨C, -, hcard, hcover⟩ := X.listCover_cloud hN hN hc X.pts_subset_layer
      (D := 2) (a := -(N : ℤ)) (by
        intro z hz
        have ht := Finset.mem_Icc.mp (X.time_mem z hz)
        omega)
  let S (c : Plane) := X.pts.filter fun z =>
    ‖residual (Q : ℤ) α z - residual (Q : ℤ) α c‖ ≤ 2 * ((B : ℝ) / P)
  let times (c : Plane) := (S c).image Prod.fst
  have hproj : X.pts.image Prod.fst ⊆ C.biUnion times := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨c, hcC, hzc⟩ := hcover z hz
    exact Finset.mem_biUnion.mpr ⟨c, hcC,
      Finset.mem_image_of_mem Prod.fst (Finset.mem_filter.mpr ⟨hz, hzc⟩)⟩
  obtain ⟨z, hz⟩ := X.pts_nonempty hN
  obtain ⟨c, hcC, -⟩ := hcover z hz
  obtain ⟨w, -, hmax⟩ := C.exists_max_image (fun u => (times u).card) ⟨c, hcC⟩
  have ht : timeCard X.pts ≤ C.card * timeCard (S w) :=
    (Finset.card_le_card hproj).trans (Finset.card_biUnion_le_card_mul C times _ hmax)
  have hcard' : C.card ≤ K ^ (m + n + 4) * B * (2 * B + 3) := by
    simpa only [show m + 1 + (n + 0) + 3 = m + n + 4 by omega] using hcard
  refine ⟨residual (Q : ℤ) α w, S w, Finset.filter_subset _ _, ?_, ?_⟩
  · calc
      N ≤ K * (C.card * timeCard (S w)) := X.times.trans (Nat.mul_le_mul_left _ ht)
      _ ≤ K * ((K ^ (m + n + 4) * B * (2 * B + 3)) * timeCard (S w)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard')
      _ = _ := by rw [show m + n + 5 = m + n + 4 + 1 by omega, pow_succ]; ring
  · intro z hz
    simpa only [residual_apply, mul_div_assoc] using (Finset.mem_filter.mp hz).2

/-- Repackage the subset as a `cloud` on `X.pts` with one budget for the
density, time window and residual radius. No positivity assumption on `P` is needed. -/
theorem cloud_pts_of_layer_cloud (hN : 0 < N) (hK : 2 ≤ K) (hB : 1 ≤ B)
    (hc : cloud P N B Q α b (X.layer m n)) :
    ∃ b' : T, cloud P N (K ^ (m + n + 5) * B * (2 * B + 3)) Q α b' X.pts := by
  obtain ⟨b', S, hS, hd, hr⟩ := X.line_subset_of_layer_cloud hN hc
  have hp : 1 ≤ K ^ (m + n + 5) := Nat.one_le_pow _ _ (by omega)
  have hbound : 2 * B ≤ K ^ (m + n + 5) * B * (2 * B + 3) := calc
    2 * B = 1 * B * 2 := by ring
    _ ≤ K ^ (m + n + 5) * B * (2 * B + 3) := by gcongr; omega
  have hpos : 0 < K ^ (m + n + 5) * B * (2 * B + 3) := by omega
  refine ⟨b', S, hS, hd, ?_⟩
  intro z hz
  constructor
  · have ht : |z.1| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (X.time_mem z (hS hz)))
    exact ht.trans (by exact_mod_cast Nat.le_mul_of_pos_left N hpos)
  · exact (hr z hz).trans (div_le_div_of_nonneg_right (by exact_mod_cast hbound) (Nat.cast_nonneg P))

end E773.Piece
