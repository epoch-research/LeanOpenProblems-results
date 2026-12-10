import Submission.CFSNumeric
import Submission.SparseReservoir

/-! # From expansion levels to a small reservoir simultaneously linked to all roots -/

open SimpleGraph
namespace Erdos184.CFSPrep
open CFSNum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Singletons witness the minimum degree lower bound. -/
theorem degree_ge_of_cuts {s : ℕ} (hn : 1 < Fintype.card V)
    (hcut : ∀ S : Finset V, s * min S.card (Finset.univ \ S).card ≤
        (G.interedges S (Finset.univ\S)).card) (x : V) : s ≤ G.degree x := by
  classical
  have hh := hcut {x}
  rw [Finset.card_singleton, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_singleton, min_eq_left (by omega), Nat.mul_one] at hh
  refine hh.trans ?_
  rw [←G.card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro p hp
    exact (G.mem_neighborFinset _ _).mpr <| by
      obtain ⟨hx,_,h⟩ := G.mem_interedges_iff.mp hp
      simpa [Finset.mem_singleton.mp hx] using h
  · intro u hu v hv huv
    exact Prod.ext ((Finset.mem_singleton.mp (G.mem_interedges_iff.mp hu).1).trans
      (Finset.mem_singleton.mp (G.mem_interedges_iff.mp hv).1).symm) huv

theorem sample_levels {A s : ℕ} (h : Setup (Fintype.card V) A s)
    (lev : V → V → ℕ) (hdeg : ∀ x, s ≤ G.degree x)
    (hpred : ∀ x z, 2 ≤ lev x z → candidate (Fintype.card V) A ≤
      ((G.neighborFinset z).filter (fun u => lev x u < lev x z)).card) :
    ∃ U : Finset V, U.card ≤ Fintype.card V / A ∧
      (∀ z : V, sampleHits (Fintype.card V) A ≤ (G.neighborFinset z ∩ U).card) ∧
      ∀ x z, 2 ≤ lev x z → sampleHits (Fintype.card V) A ≤
        (((G.neighborFinset z).filter (fun u => lev x u < lev x z)) ∩ U).card := by
  classical
  let n := Fintype.card V
  let F (w : V × V) := if 2 ≤ lev w.1 w.2
    then (G.neighborFinset w.2).filter (fun u => lev w.1 u < lev w.1 w.2)
    else G.neighborFinset w.2
  have hf (w : V × V) : sampleBase n A + sampleHits n A ≤ (F w).card := by
    apply (sample_gap h).trans
    dsimp only [F]
    split <;> rename_i he
    · exact hpred _ _ he
    · exact (candidate_le_expand' h).trans ((hdeg _).trans_eq (G.card_neighborFinset_eq_degree _).symm)
  obtain ⟨U,hu,hit⟩ := Reservoir.exists_reservoir F _ _ (sampleBase_pos h) hf
  refine ⟨U, hu.trans (by simpa only [Fintype.card_prod] using reservoir_size h),?_,?_⟩
  · intro z
    have incl : F (z,z) ⊆ G.neighborFinset z := by
      dsimp only [F]; split <;> simp
    exact (hit (z,z)).trans (Finset.card_le_card (Finset.inter_subset_inter incl (Finset.Subset.refl U)))
  · intro x z hx
    simpa only [F, if_pos hx] using hit (x,z)

end Erdos184.CFSPrep
