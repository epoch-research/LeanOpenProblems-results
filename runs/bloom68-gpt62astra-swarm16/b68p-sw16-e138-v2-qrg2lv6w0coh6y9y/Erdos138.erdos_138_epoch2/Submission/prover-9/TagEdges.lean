import Submission.TagFineDefs

/-! # Indexing ordinary arithmetic progressions on the zero-based interval -/

namespace Erdos138.TagFine
open Finset

/-- A candidate is a pair `(start,step)` with positive step and final point below `N`. -/
def edges (N k : ℕ) : Finset (ℕ × ℕ) :=
  ((range N) ×ˢ (range N)).filter (fun e => 0 < e.2 ∧ e.1 + (k-1)*e.2 < N)

@[simp] lemma mem_edges {N k a d : ℕ} (hk : 2 ≤ k) :
    (a,d) ∈ edges N k ↔ 0 < d ∧ a + (k-1)*d < N := by
  simp only [edges, mem_filter, mem_product, mem_range, and_iff_right_iff_imp]
  rintro ⟨_,h⟩
  have hle : d ≤ (k-1)*d := by simpa using (Nat.mul_le_mul_right d (by omega : 1 ≤ k-1))
  omega

lemma card_edges_le (N k : ℕ) : (edges N k).card ≤ N^2 := by
  simpa [edges, pow_two] using
    (card_filter_le ((range N) ×ˢ (range N)) (fun e : ℕ × ℕ => 0 < e.2 ∧ e.1 + (k-1)*e.2 < N))

lemma mem_edges_fit {N k : ℕ} {e : ℕ × ℕ} (h : e ∈ edges N k) :
    0 < e.2 ∧ ∀ i < k, e.1 + i*e.2 < N := by
  obtain ⟨_,hd,hfit⟩ := mem_filter.mp h
  exact ⟨hd, fun i hi => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hfit⟩

/-- To obtain the numerical interval certificate it suffices that all selected edges
have a nonzero count of both colours. -/
theorem no_run_of_edge_bitcount {N k : ℕ} (hk : 2 ≤ k) (c : ℕ → Bool)
    (h : ∀ e ∈ edges N k, ∀ b : Bool, 0 < bitcount k (fun i => c (e.1+i*e.2)) b) :
    ∀ a d : ℕ, 0 < d → a+(k-1)*d < N → ¬∀ j < k, c (a+j*d) = c a := by
  intro a d hd hfit hmono
  have hp := h (a,d) ((mem_edges hk).2 ⟨hd,hfit⟩) (!(c a))
  obtain ⟨j,hj⟩ := card_pos.mp hp
  obtain ⟨hj',hc⟩ := mem_filter.mp hj
  change c (a+j*d) = !c a at hc
  have he := hmono j (mem_range.mp hj')
  rw [he] at hc
  cases hca : c a <;> simp [hca] at hc

/-- Variant if the eventual colouring theorem returns two distinct slots directly. -/
theorem no_run_of_edge_pair {N k : ℕ} (hk : 2 ≤ k) (c : ℕ → Bool)
    (h : ∀ e ∈ edges N k, ∃ i < k, ∃ j < k, c (e.1+i*e.2) ≠ c (e.1+j*e.2)) :
    ∀ a d : ℕ, 0 < d → a+(k-1)*d < N → ¬∀ j < k, c (a+j*d) = c a := by
  intro a d hd hfit hmono
  obtain ⟨i,hi,j,hj,hdiff⟩ := h (a,d) ((mem_edges hk).2 ⟨hd,hfit⟩)
  exact hdiff ((hmono i hi).trans (hmono j hj).symm)

end Erdos138.TagFine
