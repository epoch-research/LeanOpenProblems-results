import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # A finite two-colour Ramsey theorem, with an explicit (loose) bound -/
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset Fintype
namespace Subdivision

/-- This non-optimal Ramsey bound is uniform in the finite ambient type. -/
def ramseyBound (a b : ℕ) : ℕ := 2 ^ (a + b)

lemma ramseyBound_pos (a b : ℕ) : 0 < ramseyBound a b := by
  unfold ramseyBound; positivity

lemma two_le_ramseyBound {t : ℕ} (ht : 1 ≤ t) : 2 ≤ ramseyBound t t := by
  unfold ramseyBound
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (t + t) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Every sufficiently large finite set has an `a`-clique or a `b`-clique in
the complement. No Ramsey hypothesis is exported to the main theorem. -/
theorem finite_ramsey {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    (a b : ℕ) (s : Finset α) (hs : ramseyBound a b ≤ s.card) :
    (∃ C ⊆ s, H.IsNClique a C) ∨ (∃ C ⊆ s, Hᶜ.IsNClique b C) := by
  classical
  induction a generalizing b s with
  | zero => exact Or.inl ⟨∅, empty_subset _, by simp⟩
  | succ a iha =>
    induction b generalizing s with
    | zero => exact Or.inr ⟨∅, empty_subset _, by simp⟩
    | succ b ihb =>
      obtain ⟨v, hv⟩ := card_pos.1 ((ramseyBound_pos (a+1) (b+1)).trans_le hs)
      let A := s.filter (H.Adj v)
      let B := (s.erase v).filter (fun w => ¬ H.Adj v w)
      have hcard : A.card + B.card = s.card - 1 := by
        have he : A = (s.erase v).filter (H.Adj v) := by
          ext w; simp only [A, mem_filter, mem_erase]
          aesop (add safe H.ne_of_adj)
        rw [he]
        simpa [B, card_erase_of_mem hv] using
          card_filter_add_card_filter_not (s := s.erase v) (p := H.Adj v)
      by_cases hA : ramseyBound a (b+1) ≤ A.card
      · rcases iha (b+1) A hA with ⟨C, hCA, hC⟩ | ⟨C, hCA, hC⟩
        · refine Or.inl ⟨insert v C, insert_subset hv (hCA.trans (filter_subset _ _)),
            hC.insert (fun w hw => (mem_filter.1 (hCA hw)).2)⟩
        · exact Or.inr ⟨C, hCA.trans (filter_subset _ _), hC⟩
      · have hB : ramseyBound (a+1) b ≤ B.card := by
          have hp : ramseyBound (a+1) (b+1) =
              ramseyBound a (b+1) + ramseyBound (a+1) b := by
            simp only [ramseyBound, ← Nat.add_assoc]
            ring
          have he : ramseyBound a (b+1) = ramseyBound (a+1) b := by
            simp [ramseyBound, Nat.add_comm, Nat.add_left_comm]
          omega
        rcases ihb B hB with ⟨C, hCB, hC⟩ | ⟨C, hCB, hC⟩
        · exact Or.inl ⟨C, hCB.trans ((filter_subset _ _).trans (erase_subset _ _)), hC⟩
        · refine Or.inr ⟨insert v C,
            insert_subset hv (hCB.trans ((filter_subset _ _).trans (erase_subset _ _))), ?_⟩
          apply hC.insert
          intro w hw
          have hh := mem_filter.1 (hCB hw)
          exact ⟨(mem_erase.1 hh.1).1.symm, hh.2⟩

end Subdivision
