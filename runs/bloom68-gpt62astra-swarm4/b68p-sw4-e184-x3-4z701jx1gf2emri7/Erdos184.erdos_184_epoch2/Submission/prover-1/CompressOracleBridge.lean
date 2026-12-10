import Submission.EGOracles
import Submission.CompressIndexed
import Submission.EGBankTransfer
import Submission.EGPackingTransfer

/-!
# From local packing estimates to the EG oracles

`BankTransfer.indexed B` uses the positions `Fin B.length`, so even repeated
bank values contribute their full multiplicity to the mass. `PackingTransfer`
lets us lift a *minimum-size* packing of the contracted edge set and charge the
result to the original edge set. The constants do not depend on the vertex type.
-/

namespace Erdos184.EG

open BankTransfer

variable {V : Type*} {C T₀ : ℕ}

/-- A dense cost bound supplies a packing with the same budget and threshold. -/
theorem denseLocal_of_denseBound (h : DenseBound V C T₀) : Local.DenseLocal V C T₀ := by
  intro T ht S E hloop hs hsize hex
  exact PackingTransfer.exists_packing_of_admits ((cost_admits E).mono
    (cost_le_of_denseBound h ht hloop hs hsize hex))

/-- Apply the lift to an optimal packing of the pair-contracted residue. The
factor `4` and threshold `1024` are those of the pair-contraction oracle. -/
theorem compresses_of_lift [Fintype V] (hl : Local.LiftEstimate V C T₀) :
    Compresses V (max 4 C) (max 1024 T₀) := by
  classical
  intro T hT S B R dom supp exp sizes disj loop rSupp away mass weak peak
  have ht : 1024 ≤ T := (Nat.le_max_left 1024 T₀).trans hT
  have h₀ : T₀ ≤ T := (Nat.le_max_right 1024 T₀).trans hT
  let p : Local.PairCompression R S (indexed B) (T^8) (T^9900) (T^128) :=
    compressPairOfEG ht loop rSupp dom sizes mass weak peak
  obtain ⟨hu, hhalf, shrink, he, hn, hc⟩ := quotient_spec p rSupp
  obtain ⟨q, hq⟩ := PackingTransfer.exists_packing_size_eq_cost p.newEdges
  obtain ⟨z, hz⟩ := hl T h₀ B.length (indexed B) S R
    (indexed_supported_iff.mpr supp) (indexed_loopless loop) (loop.mono Finset.subset_union_right)
    (supported_iff.mpr rSupp) (indexed_expands_iff.mpr exp) (fun i ↦ (sizes _ (B.get_mem i)).2)
    (banksDisjoint_iff.mp disj) (disjoint_residue_iff.mp away)
    (by rwa [sum_card_verts, peakUnion_indexed]) weak p q
  have hcost : cost (bankEdges B ∪ R) ≤ cost p.newEdges + C * (bankUnion B).card + S.card / T := by
    simpa only [biUnion_edges, peakUnion_indexed, hq] using (PackingTransfer.cost_le_size z).trans hz
  refine ⟨p.newVerts, p.newEdges, hu, hhalf,
    shrink.trans (Nat.mul_le_mul_right _ (Nat.le_max_left 4 C)), he, hn, hc, hcost.trans ?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_max_right 4 C)) _) _

end Erdos184.EG
