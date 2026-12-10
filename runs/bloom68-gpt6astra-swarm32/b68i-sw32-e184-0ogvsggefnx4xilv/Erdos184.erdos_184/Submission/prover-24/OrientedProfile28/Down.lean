import Submission.OrientedProfile28.Basic

/-!
# Bipartite decomposition of DOWN bins

The right sets are the head-rank classes, paid exactly once over all bins.
The left sets are the actual tails. Their bin degree is bounded by the
original outgoing degree, regardless of their incoming degree. Each tail
occurs in fewer than its binary-length rank many head classes.
-/

namespace OrientedProfile28

open SimpleGraph
open scoped BigOperators Classical

variable {V : Type*} [Fintype V]

/-- Physical disjoint vertex roles, not a potentially noninjective bipartite projection. -/
theorem downGraph_bipartite (G : SimpleGraph V) (R : V → V → Prop) (j : ℕ) :
    (downGraph G R j).IsBipartiteWith (tails R j : Set V) (heads R j : Set V) where
  disjoint := by
    apply Set.disjoint_left.mpr
    intro v ht hh
    have h₁ := (mem_tails.mp ht).1
    have h₂ := mem_heads.mp hh
    omega
  mem_of_adj := by
    intro u v huv
    rcases huv.2 with ⟨hr, hh, ht⟩ | ⟨hr, hh, ht⟩
    · exact Or.inl ⟨mem_tails.mpr ⟨ht, v, hr, hh⟩, mem_heads.mpr hh⟩
    · exact Or.inr ⟨mem_heads.mpr hh, mem_tails.mpr ⟨ht, u, hr, hh⟩⟩

/-- At a physical tail, every neighbor in this bin is an original outgoing neighbor. -/
theorem downGraph_degree_le (G : SimpleGraph V) (R : V → V → Prop) (j : ℕ)
    (u : V) (hu : u ∈ tails R j) : (downGraph G R j).degree u ≤ outDegree R u := by
  have hsub : (downGraph G R j).neighborFinset u ⊆ outNeighbors R u := by
    intro v hv
    have huv := ((downGraph G R j).mem_neighborFinset u v).mp hv
    rcases huv.2 with ⟨hr, _, _⟩ | ⟨_, hh, _⟩
    · exact mem_outNeighbors.mpr hr
    · have ht := (mem_tails.mp hu).1
      omega
  exact Finset.card_le_card hsub

/-- Complete exact paid decomposition of one DOWN bin. -/
theorem paid_downGraph (G : SimpleGraph V) (R : V → V → Prop) (j : ℕ) :
    OnlinePairing.Paid (downGraph G R j)
      ((OnlinePairing.cycleBudget + 1) * (heads R j).card +
        64 * ∑ u ∈ tails R j, (BipartiteProfile.logRank (outDegree R u)) ^ 2) :=
  BipartiteProfile.paid_zero_of_finset_bipartition _ _ _ (downGraph_bipartite G R j)
    (outDegree R) (downGraph_degree_le G R j)

/-- The head-class payment is exactly once per original vertex. -/
theorem sum_heads_card (R : V → V → Prop) :
    (∑ j ∈ Finset.range (rankBound R), (heads R j).card) = Fintype.card V := by
  have hm : Set.MapsTo (rank R) (Finset.univ : Finset V)
      (Finset.range (rankBound R) : Finset ℕ) := by
    intro v _
    exact Finset.mem_range.mpr (rank_lt_bound R v)
  simpa only [heads, Finset.card_univ] using (Finset.card_eq_sum_card_fiberwise hm).symm

/-- Sum any nonnegative tail weight, using at most `rank v` head bins per tail. -/
theorem sum_tails_weight_le (R : V → V → Prop) (I : Finset ℕ) (w : V → ℕ) :
    (∑ j ∈ I, ∑ v ∈ tails R j, w v) ≤ ∑ v, rank R v * w v := by
  calc
    _ = ∑ j ∈ I, ∑ v, if v ∈ tails R j then w v else 0 := by
      simp only [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ v, ∑ j ∈ I, if v ∈ tails R j then w v else 0 := Finset.sum_comm
    _ = ∑ v, (I.filter (fun j => v ∈ tails R j)).card * w v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ v, rank R v * w v := by
      apply Finset.sum_le_sum
      intro v _
      apply Nat.mul_le_mul_right
      have hsub : I.filter (fun j => v ∈ tails R j) ⊆ Finset.range (rank R v) := by
        intro j hj
        exact Finset.mem_range.mpr (mem_tails.mp (Finset.mem_filter.mp hj).2).1
      simpa using Finset.card_le_card hsub

/-- The quadratic bipartite weights sum to a cubic binary-length profile. -/
theorem down_tail_cost_le (R : V → V → Prop) (I : Finset ℕ) :
    (∑ j ∈ I, ∑ v ∈ tails R j, (BipartiteProfile.logRank (outDegree R v)) ^ 2) ≤
      4 * ∑ v, rank R v ^ 3 := by
  calc
    _ ≤ ∑ v, rank R v * (BipartiteProfile.logRank (outDegree R v)) ^ 2 :=
      sum_tails_weight_le R I _
    _ ≤ ∑ v, 4 * rank R v ^ 3 := by
      apply Finset.sum_le_sum
      intro v _
      calc
        rank R v * (BipartiteProfile.logRank (outDegree R v)) ^ 2 ≤
            rank R v * (2 * rank R v) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (logRank_le_two_size _) _)
        _ = 4 * rank R v ^ 3 := by ring
    _ = 4 * ∑ v, rank R v ^ 3 := by rw [Finset.mul_sum]

/-- All DOWN bins: one ambient linear payment and a cubic outgoing-rank profile. -/
theorem paid_downPart {G : SimpleGraph V} {R : V → V → Prop}
    (h : IsOrientation G R) :
    OnlinePairing.Paid (downPart G R)
      ((OnlinePairing.cycleBudget + 1) * Fintype.card V + 256 * ∑ v, rank R v ^ 3) := by
  apply (OnlinePairing.Paid.finset_sup (Finset.range (rankBound R)) (downGraph G R)
    (fun j => (OnlinePairing.cycleBudget + 1) * (heads R j).card +
      64 * ∑ u ∈ tails R j, (BipartiteProfile.logRank (outDegree R u)) ^ 2)
    (fun j _ => paid_downGraph G R j)
    (fun _ _ _ _ hij => downGraph_disjoint h hij)).mono
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_heads_card, ← Finset.mul_sum]
  have hb := Nat.mul_le_mul_left 64 (down_tail_cost_le R (Finset.range (rankBound R)))
  nlinarith

end OrientedProfile28
