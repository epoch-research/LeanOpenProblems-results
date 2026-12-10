import Mathlib

open Finset

namespace Erdos571.UpperExtraction

variable {Y : Type*}

/-- Thin a finite set in a graph of conflict-degree at most `k`. -/
lemma thin_conflicts {R : Y → Y → Prop} (hsym : ∀ ⦃x y⦄, R x y → R y x) [DecidableRel R] (k t : ℕ) (s : Finset Y)
    (hdeg : ∀ x ∈ s, (s.filter (R x)).card ≤ k)
    (hcard : t * (k+1) ≤ s.card) :
    ∃ u ⊆ s, t ≤ u.card ∧ (u : Set Y).Pairwise (fun x y => ¬R x y) := by
  classical
  induction t generalizing s with
  | zero => exact ⟨∅, empty_subset _, Nat.zero_le _, by simp⟩
  | succ t ih =>
    have hpos : 0 < s.card := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hcard
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    let N := insert a (s.filter (R a))
    let s' := s \ N
    have hN : N ⊆ s := insert_subset ha (filter_subset _ _)
    have hN' : N.card ≤ k + 1 := (card_insert_le _ _).trans (by gcongr; exact hdeg a ha)
    have hc' : t*(k+1) ≤ s'.card := by
      dsimp [s']; rw [card_sdiff_of_subset hN]; rw [Nat.succ_mul] at hcard; omega
    obtain ⟨u, hu, hc, hp⟩ := ih s' (fun x hx => (card_le_card (filter_subset_filter _ sdiff_subset)).trans
      (hdeg x (sdiff_subset hx))) hc'
    have hau : a ∉ u := fun h => (mem_sdiff.mp (hu h)).2 (mem_insert_self _ _)
    refine ⟨insert a u, insert_subset ha (hu.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem hau]; omega
    · intro x hx y hy hxy
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact False.elim (hxy rfl)
      · exact fun hn => (mem_sdiff.mp (hu hy)).2 (mem_insert_of_mem (mem_filter.mpr ⟨sdiff_subset (hu hy),hn⟩))
      · exact fun hn => (mem_sdiff.mp (hu hx)).2 (mem_insert_of_mem (mem_filter.mpr ⟨sdiff_subset (hu hx),hsym hn⟩))
      · exact hp hx hy hxy

end Erdos571.UpperExtraction
