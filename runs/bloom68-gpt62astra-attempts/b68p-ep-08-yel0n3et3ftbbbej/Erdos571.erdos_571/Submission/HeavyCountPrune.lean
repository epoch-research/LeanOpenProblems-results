import Mathlib

/-! Peeling the support of a matrix of path multiplicities. Budgets are
charged separately on its two sides (even when both sides have the same type). -/

noncomputable section
open scoped Classical
open Finset
namespace Erdos571.HeavyCount

private theorem small_cost {V : Type} (s : Finset V) (f : V → ℕ) (cap M : ℕ)
    (hcap : ∀ v, f v ≤ cap) (hsmall : (s.filter (fun v => 0 < f v)).card < M) :
    ∑ v ∈ s, f v ≤ M * cap := calc
  _ = ∑ v ∈ s with 0 < f v, f v := (sum_filter_of_ne fun _ _ h => Nat.pos_of_ne_zero h).symm
  _ ≤ (s.filter (fun v => 0 < f v)).card * cap := by
    simpa only [Nat.nsmul_eq_mul] using sum_le_card_nsmul _ f cap (fun v _ => hcap v)
  _ ≤ _ := Nat.mul_le_mul_right _ hsmall.le

private theorem surplus_erase {V : Type} (s : Finset V) (mass cost : V → ℕ) (other : ℕ)
    {v : V} (hv : v ∈ s) (hs : (∑ u ∈ s, cost u) + other < ∑ u ∈ s, mass u)
    (hlow : mass v ≤ cost v) :
    (∑ u ∈ s.erase v, cost u) + other < ∑ u ∈ s.erase v, mass u := by
  have := s.sum_erase_add cost hv
  have := s.sum_erase_add mass hv
  omega

/-- If the total multiplicity exceeds the budgets for deleting every vertex,
there is a nonempty surviving submatrix of minimum support degree at least `M`. -/
theorem prune {V U : Type} (m : V → U → ℕ) (row : V → ℕ) (col : U → ℕ) (M : ℕ)
    (hr : ∀ z y, m z y ≤ row z) (hc : ∀ z y, m z y ≤ col y)
    (Z₀ : Finset V) (Y₀ : Finset U)
    (hs : (∑ z ∈ Z₀, M * row z) + (∑ y ∈ Y₀, M * col y) < ∑ z ∈ Z₀, ∑ y ∈ Y₀, m z y) :
    ∃ Z ⊆ Z₀, ∃ Y ⊆ Y₀, Y.Nonempty ∧
      (∀ z ∈ Z, M ≤ (Y.filter (fun y => 0 < m z y)).card) ∧
      (∀ y ∈ Y, M ≤ (Z.filter (fun z => 0 < m z y)).card) := by
  by_cases hz : ∀ z ∈ Z₀, M ≤ (Y₀.filter (fun y => 0 < m z y)).card
  · by_cases hy : ∀ y ∈ Y₀, M ≤ (Z₀.filter (fun z => 0 < m z y)).card
    · refine ⟨Z₀, Subset.rfl, Y₀, Subset.rfl, ?_, hz, hy⟩
      by_contra hn
      simp [not_nonempty_iff_eq_empty.mp hn] at hs
    · push Not at hy
      obtain ⟨y, hy, hlow⟩ := hy
      have hcost := small_cost Z₀ (fun z => m z y) (col y) M (fun z => hc z y) hlow
      have hnext := surplus_erase Y₀ (fun y => ∑ z ∈ Z₀, m z y) (fun y => M * col y)
        (∑ z ∈ Z₀, M * row z) hy (by rw [add_comm, sum_comm]; exact hs) hcost
      obtain ⟨Z, hZ, Y, hY, h⟩ := prune m row col M hr hc Z₀ (Y₀.erase y)
        (by rw [add_comm, sum_comm]; exact hnext)
      exact ⟨Z, hZ, Y, hY.trans (erase_subset ..), h⟩
  · push Not at hz
    obtain ⟨z, hz, hlow⟩ := hz
    have hcost := small_cost Y₀ (m z) (row z) M (hr z) hlow
    have hnext := surplus_erase Z₀ (fun z => ∑ y ∈ Y₀, m z y) (fun z => M * row z)
      (∑ y ∈ Y₀, M * col y) hz hs hcost
    obtain ⟨Z, hZ, Y, hY, h⟩ := prune m row col M hr hc (Z₀.erase z) Y₀ hnext
    exact ⟨Z, hZ.trans (erase_subset ..), Y, hY, h⟩
termination_by Z₀.card + Y₀.card
decreasing_by
  · exact Nat.add_lt_add_left (card_erase_lt_of_mem hy) _
  · exact Nat.add_lt_add_right (card_erase_lt_of_mem hz) _

end Erdos571.HeavyCount
