import Submission.Interfaces
import Submission.DCCut
import Submission.DCCount
import Submission.DCEstimates
import Submission.DCGreedy

/-! Extract terminal clusters by a maximum cut and deterministic ordered-pair counting. -/
namespace EG184
open Finset

theorem clusterGoal : ClusterGoal := by
  refine ⟨10000, ?_⟩
  intro V H E t ht hlo hhi hE hHV hmass hd
  obtain ⟨X₀, hX₀, Y, hY, hsep, hhalf, hcut⟩ := DC.cutSide hE hHV
  have step (U : Finset ℕ) (hU : U ⊆ X₀) (hlarge : V.card ≤ 24 * U.card) :
      ∃ G ⊆ U, t^92 ≤ G.card ∧ ∀ a ∈ G, ∀ b ∈ G, a ≠ b →
        t^40 ≤ (nbr Y E a ∩ nbr Y E b).card := by
    have hw := DC.choiceRoom (F := nbr Y E) ht (hlo.trans hlarge)
      ((card_le_card (hU.trans (hX₀.trans hHV))).trans hhi) ((card_le_card hY).trans hhi)
      (fun x hx => (hd x (hX₀ (hU hx))).trans (hcut x (hU hx)))
    exact DC.groupOfCount (fun _ _ => filter_subset ..) hw
  have hpos : 0 < t^92 := pow_pos (by omega) _
  obtain ⟨X, hX, hrem, n, g, hbudget, hlabel, hcommon⟩ := DC.greedy hpos step X₀ Subset.rfl
  have hpart := card_sdiff_add_card_eq_card hX
  have hfew : n ≤ t^9 := Nat.le_of_mul_le_mul_right (calc
    n * t^92 ≤ X.card := hbudget
    _ ≤ V.card := card_le_card (hX.trans (hX₀.trans hHV))
    _ ≤ t^9 * t^92 := hhi.trans_eq (Nat.pow_add t 9 92)) hpos
  exact ⟨{
    X := X, Y := Y, I := range n, g := g
    Xsub := hX.trans hX₀, Ysub := hY, sep := hsep.mono_left hX
    mass := by omega
    few := by simpa only [card_range] using hfew
    label := fun x hx => mem_range.mpr (hlabel x hx)
    common := hcommon }⟩

end EG184
