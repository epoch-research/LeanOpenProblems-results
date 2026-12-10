import Submission.CFSProofCore
import Submission.CFSRoutings
import Submission.ReservoirCost
import Submission.LogBipCost

/-! # Linear cycle-and-edge decompositions for strongly expanding cores -/

open SimpleGraph
namespace Erdos184.CFSFinal
open CFSNum CFSPrep Erdos184.Partition PathTools

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A uniform bound for the bipartite case gives a linear bound for all strongly expanding graphs.
Only the specified bipartite case is used, on the original vertex set and on a small reservoir. -/
theorem expander_cost {s A : ℕ} (h : Setup (Fintype.card V) A s)
    (hcut : ∀ S : Finset V, s * min S.card (Finset.univ\S).card ≤
      (G.interedges S (Finset.univ\S)).card)
    (K : ℕ) (hb : ∀ {W : Type u} [Fintype W] [DecidableEq W] (B : SimpleGraph W),
      B.IsBipartite → CostLE B (K * Fintype.card W)) :
    CostLE G ((3 + 2*K)*Fintype.card V) := by
  classical
  obtain ⟨S⟩ := of_cut G h hcut
  obtain ⟨O⟩ := exists_outside_paths G S.U
  obtain ⟨R⟩ := CFSRoutings.of_oracle G O (load_pos h)
    (clipped_oracle_bounds h).1 (fun y x hy hx hne Z F hz hf => by
      apply one_query G h S y x hy hx hne Z F hz
      intro v
      convert! hf v using 2 <;> ext e <;> simp)
  have gen (B : SimpleGraph S.U) : CostLE B (K * Fintype.card V) := by
    have hc := BitBags.cost_log2_of_bipartite B (fun Q hQ => hb Q hQ)
    refine hc.mono ?_
    have hu := S.size_le
    have hul : S.U.card ≤ Fintype.card V := Finset.card_le_univ _
    have hlog₀ := Nat.log_monotone (b:=2) hul
    rw [←Nat.log2_eq_log_two, ←Nat.log2_eq_log_two] at hlog₀
    have hlog : S.U.card.log2+1 ≤ A := (Nat.add_le_add_right hlog₀ 1).trans h.log_le
    have huA := (Nat.le_div_iff_mul_le (a_pos h)).1 hu
    simp only [Fintype.card_coe]
    calc (S.U.card.log2+1) * (K*S.U.card) ≤ A * (K*S.U.card) := Nat.mul_le_mul_right _ hlog
         _ = K*(S.U.card*A) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ huA
  refine (O.cost_of_routings R (fun B hB => hb B hB) gen).mono ?_
  calc O.N + K*(Fintype.card V) + K*(Fintype.card V)
      ≤ 3*(Fintype.card V) + K*(Fintype.card V) + K*(Fintype.card V) := by
        exact Nat.add_le_add_right (Nat.add_le_add_right O.size_le _) _
    _ = _ := by ring

end Erdos184.CFSFinal
