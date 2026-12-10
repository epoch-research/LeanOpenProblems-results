import Submission.NonFano.ThickUIBase
import Submission.NonFano.ThickUICount

/-! # Finding an unused large star

For every rich partner of `a` at least `L - F.card` witnesses are still available.
All such witnesses belong to the single neighbourhood of `a`, of size at most `K*s`.
Counting the incidences gives a center with enough leaves even after deleting `F`.
-/

namespace NonFano.ThickUI
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem codeg_comm (u v : V) : codeg G u v = codeg G v u := by
  simp only [codeg, inter_comm]

namespace Aux

/-- The only use of the maximum degree bound in the construction. -/
theorem fresh_star (A F : Finset V) (a : V) {s c K L m : ℕ} (hs : 0 < s)
    (hA : s ≤ c*A.card) (hdeg : G.maxDegree ≤ K*s)
    (hrich : ∀ u ∈ A, L ≤ codeg G a u)
    (hL : F.card + c*K*(m+F.card) < L) :
    ∃ (w : V) (S : Finset V), w ∉ F ∧ G.Adj w a ∧ S.card = m ∧ S ⊆ A ∧
      ∀ u ∈ S, u ∉ F ∧ G.Adj w u := by
  classical
  let N := G.neighborFinset a \ F
  let q := m+F.card
  have hpos : A.Nonempty := by
    apply card_pos.mp; by_contra! hh; rw [Nat.eq_zero_of_le_zero hh, mul_zero] at hA; omega
  have hrow (u) (hu : u ∈ A) : c*K*q < (N.filter (G.Adj u)).card := by
    have he : N.filter (G.Adj u) = (G.neighborFinset a ∩ G.neighborFinset u) \ F := by
      ext; simp only [N, mem_filter, mem_sdiff, mem_inter, SimpleGraph.mem_neighborFinset]; tauto
    have hh := card_le_card_sdiff_add_card (s := G.neighborFinset a ∩ G.neighborFinset u) (t := F)
    have hu' := hrich u hu
    unfold codeg at hu'; rw [he]; dsimp [q]; omega
  have hN : N.card ≤ K*s := calc
    N.card ≤ (G.neighborFinset a).card := card_le_card sdiff_subset
    _ = G.degree a := G.card_neighborFinset_eq_degree _
    _ ≤ G.maxDegree := G.degree_le_maxDegree a
    _ ≤ _ := hdeg
  have hex : ∃ w ∈ N, q ≤ (A.filter (G.Adj · w)).card := by
    by_contra! fail
    have hh := card_nsmul_lt_card_nsmul_of_lt_of_le (R := ℕ) G.Adj hpos hrow
      (fun w hw => (fail w hw).le)
    simp only [smul_eq_mul] at hh
    exact (not_lt_of_ge (calc N.card*q ≤ (K*s)*q := Nat.mul_le_mul_right _ hN
      _ ≤ (K*(c*A.card))*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA)
      _ = A.card*(c*K*q) := by ring)) hh
  obtain ⟨w, hw, hwq⟩ := hex
  let pool := A.filter (G.Adj · w) \ F
  have hpool : m ≤ pool.card := by
    have := card_le_card_sdiff_add_card (s := A.filter (G.Adj · w)) (t := F)
    dsimp [q] at hwq; dsimp [pool]; omega
  obtain ⟨S,hS,hSm⟩ := exists_subset_card_eq hpool
  have hw' := mem_sdiff.mp hw
  refine ⟨w,S,hw'.2,(G.mem_neighborFinset _ _ |>.mp hw'.1).symm,hSm,?_,?_⟩
  · exact hS.trans (sdiff_subset.trans (filter_subset ..))
  · intro u hu; have hh := mem_sdiff.mp (hS hu)
    exact ⟨hh.2, ((mem_filter.mp hh.1).2 : G.Adj u w).symm⟩

end Aux
end NonFano.ThickUI
