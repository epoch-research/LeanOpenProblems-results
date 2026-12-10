import Submission.RowReadBase773

/-! # Counting dense slices in a dyadic square -/

namespace Erdos773.RowRead

open Finset

/-- Transpose the two coordinates of a finite pair set. -/
def swapPairs (E : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := E.image Prod.swap

@[simp] theorem mem_swapPairs {E : Finset (ℕ × ℕ)} {m n : ℕ} :
    (m, n) ∈ swapPairs E ↔ (n, m) ∈ E :=
  Prod.swap_injective.mem_finset_image (a := (n, m)) (s := E)

@[simp] theorem card_swapPairs (E : Finset (ℕ × ℕ)) : (swapPairs E).card = E.card :=
  card_image_of_injective E Prod.swap_injective

@[simp] theorem swapPairs_swapPairs (E : Finset (ℕ × ℕ)) : swapPairs (swapPairs E) = E := by
  ext ⟨m, n⟩
  simp only [mem_swapPairs]

/-- In particular, transposition preserves support in the dyadic square. -/
theorem swapPairs_subset {E : Finset (ℕ × ℕ)} {S T : Finset ℕ} (hsub : E ⊆ S ×ˢ T) :
    swapPairs E ⊆ T ×ˢ S := by
  simpa only [swapPairs, image_swap_product] using (image_subset_image (f := Prod.swap) hsub)

theorem card_dyad_le_two_mul {M : ℕ} (hM : 0 < M) : (dyad M).card ≤ 2 * M := by
  rw [dyad, Nat.card_Icc]
  omega

/-- Count each supported pair once, in the column at its first coordinate. -/
theorem card_eq_sum_card_col {M : ℕ} {E : Finset (ℕ × ℕ)} (hsub : E ⊆ dyad M ×ˢ dyad M) :
    E.card = ∑ m ∈ dyad M, (col M E m).card := by
  have hf (p : ℕ × ℕ) : p ∈ E ↔ p.1 ∈ dyad M ∧ p.2 ∈ col M E p.1 := by
    rw [mem_col]
    exact ⟨fun hp => ⟨(mem_product.mp (hsub hp)).1, (mem_product.mp (hsub hp)).2, hp⟩,
      fun hp => hp.2.2⟩
  simpa using sum_finset_product E (dyad M) (col M E) hf (f := fun _ => (1 : ℕ))

/-- A dense pair set has many first coordinates whose individual columns are dense. -/
theorem largeSlices {M K : ℕ} {E : Finset (ℕ × ℕ)} (hM : 0 < M) (hK : 0 < K)
    (hsub : E ⊆ dyad M ×ˢ dyad M) (hcard : (M : ℝ)^2 ≤ (K : ℝ) * E.card) :
    ∃ A ⊆ dyad M, (M : ℝ) ≤ 4 * (K : ℝ) * A.card ∧
      ∀ m ∈ A, (M : ℝ) ≤ 4 * (K : ℝ) * (col M E m).card := by
  let w (m : ℕ) := 4 * K * (col M E m).card
  let A := (dyad M).filter fun m => M ≤ w m
  have hA : A ⊆ dyad M := filter_subset _ _
  refine ⟨A, hA, ?_, fun m hm => ?_⟩
  · have hD := card_dyad_le_two_mul hM
    -- A sparse column has weight at most M; there are at most 2M such columns.
    have hsmall : ∑ m ∈ dyad M \ A, w m ≤ (2 * M) * M := calc
      _ ≤ (dyad M \ A).card * M := sum_le_card_nsmul _ _ _ fun m hm => by
        obtain ⟨hmD, hmA⟩ := mem_sdiff.mp hm
        exact le_of_lt <| lt_of_not_ge fun hw => hmA (mem_filter.mpr ⟨hmD, hw⟩)
      _ ≤ _ := Nat.mul_le_mul_right M ((card_le_card sdiff_subset).trans hD)
    -- A rich column has at most 2M points.
    have hrich : ∑ m ∈ A, w m ≤ A.card * (4 * K * (2 * M)) :=
      sum_le_card_nsmul _ _ _ fun m _ =>
        (Nat.mul_le_mul_left_iff (by omega : 0 < 4 * K)).2
          ((card_filter_le (dyad M) (fun n => (m, n) ∈ E)).trans hD)
    have htotal : 4 * K * E.card ≤ (2 * M) * M + A.card * (4 * K * (2 * M)) := by
      rw [card_eq_sum_card_col hsub, mul_sum, ← sum_sdiff hA]
      exact add_le_add hsmall hrich
    have hd : M^2 ≤ K * E.card := by exact_mod_cast hcard
    have hc : (2 * M) * M ≤ (2 * M) * (4 * K * A.card) := by nlinarith only [hd, htotal]
    exact_mod_cast Nat.le_of_mul_le_mul_left hc (by omega)
  · have h : M ≤ 4 * K * (col M E m).card := (mem_filter.mp hm).2
    exact_mod_cast h

/-- Choose one rich first coordinate, exhibiting its supported second coordinates. -/
theorem oneLargeSlice {M K : ℕ} {E : Finset (ℕ × ℕ)} (hM : 0 < M) (hK : 0 < K)
    (hsub : E ⊆ dyad M ×ˢ dyad M) (hcard : (M : ℝ)^2 ≤ (K : ℝ) * E.card) :
    ∃ m ∈ dyad M, ∃ F ⊆ dyad M,
      (M : ℝ) ≤ 4 * (K : ℝ) * F.card ∧ ∀ n ∈ F, (m, n) ∈ E := by
  obtain ⟨A, hA, hsize, hcol⟩ := largeSlices hM hK hsub hcard
  obtain ⟨m, hm⟩ : A.Nonempty := by
    apply card_ne_zero.mp
    intro hzero
    exact (Nat.cast_pos.mpr hM : (0 : ℝ) < M).not_ge (by simpa [hzero] using hsize)
  exact ⟨m, hA hm, col M E m, filter_subset _ _, hcol m hm, fun _ hn => (mem_col.mp hn).2⟩

end Erdos773.RowRead
