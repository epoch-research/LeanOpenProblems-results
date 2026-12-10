import Submission.OrientedProfile28.Basic

/-!
# Density-sensitive decomposition of UP bins

Every original edge is counted at an actual outgoing tail. Only the tail
has a small degree bound; no maximum-degree bound is asserted for the bin.
The dyadic potential is applied on the bin's actual support subtype and is
transported back injectively, preserving all original edges and all cycles.
-/

namespace OrientedProfile28

open SimpleGraph
open scoped BigOperators Classical

variable {V : Type*} [Fintype V]

/-- An outgoing-tail cover bounds the number of undirected edges. -/
theorem card_edges_le_sum_outDegree (H : SimpleGraph V) (R : V → V → Prop)
    (T : Finset V)
    (hT : ∀ u v, H.Adj u v → (u ∈ T ∧ R u v) ∨ (v ∈ T ∧ R v u)) :
    H.edgeFinset.card ≤ ∑ u ∈ T, outDegree R u := by
  let F : V → Finset (Sym2 V) := fun u => (outNeighbors R u).image (fun v => s(u, v))
  have hcover : H.edgeFinset ⊆ T.biUnion F := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := by simpa using he
      rcases hT u v huv with ⟨hu, hr⟩ | ⟨hv, hr⟩
      · exact Finset.mem_biUnion.mpr ⟨u, hu,
          Finset.mem_image.mpr ⟨v, mem_outNeighbors.mpr hr, rfl⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨v, hv,
          Finset.mem_image.mpr ⟨u, mem_outNeighbors.mpr hr, Sym2.eq_swap⟩⟩
  calc
    H.edgeFinset.card ≤ (T.biUnion F).card := Finset.card_le_card hcover
    _ ≤ ∑ u ∈ T, (F u).card := Finset.card_biUnion_le
    _ ≤ ∑ u ∈ T, outDegree R u := by
      apply Finset.sum_le_sum
      intro u _
      exact Finset.card_image_le

/-- A density bound on a finite support costs `(2*j+2)` per support vertex. -/
theorem paid_of_support_density (H : SimpleGraph V) (S : Finset V)
    (hS : ∀ u v, H.Adj u v → u ∈ S) (j : ℕ)
    (hedges : H.edgeFinset.card ≤ S.card * 2 ^ j) :
    OnlinePairing.Paid H ((2 * j + 2) * S.card) := by
  let f : ↥(S : Set V) → V := Subtype.val
  have hs : ∀ u v, H.Adj u v → u ∈ Set.range f := by
    intro u v huv
    exact ⟨⟨u, hS u v huv⟩, rfl⟩
  have hd := ColoredLift.hasDecomposition_potential_of_support H f
    Subtype.val_injective hs j
  rw [BipartiteProfile.card_finset_subtype] at hd
  apply ((BipartiteProfile.paid_iff_hasDecomposition _ _).mpr hd).mono
  have hdiv : H.edgeFinset.card / 2 ^ j ≤ S.card := by
    calc
      H.edgeFinset.card / 2 ^ j ≤ (S.card * 2 ^ j) / 2 ^ j :=
        Nat.div_le_div_right hedges
      _ = S.card := Nat.mul_div_cancel _ (pow_pos (by decide) _)
  nlinarith

/-- The UP bin's average density is controlled by its low-rank actual tails. -/
theorem upGraph_density (G : SimpleGraph V) (R : V → V → Prop) (i : ℕ) :
    (upGraph G R i).edgeFinset.card ≤ (upSupport G R i).card * 2 ^ (i + 1) := by
  let S := upSupport G R i
  let T := S.filter (fun v => rank R v = i + 1)
  have hc : (upGraph G R i).edgeFinset.card ≤ ∑ v ∈ T, outDegree R v := by
    apply card_edges_le_sum_outDegree
    intro u v huv
    rcases huv.2 with ⟨hr, hi, _⟩ | ⟨hr, hi, _⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨mem_upSupport.mpr ⟨v, huv⟩, hi⟩, hr⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨mem_upSupport.mpr ⟨u, huv.symm⟩, hi⟩, hr⟩
  calc
    (upGraph G R i).edgeFinset.card ≤ ∑ v ∈ T, outDegree R v := hc
    _ ≤ ∑ _v ∈ T, 2 ^ (i + 1) := by
      apply Finset.sum_le_sum
      intro v hv
      have hi := (Finset.mem_filter.mp hv).2
      simpa only [hi] using (outDegree_lt_pow_rank R v).le
    _ = T.card * 2 ^ (i + 1) := by simp
    _ ≤ S.card * 2 ^ (i + 1) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))

/-- Complete exact paid decomposition of one UP bin. -/
theorem paid_upGraph (G : SimpleGraph V) (R : V → V → Prop) (i : ℕ) :
    OnlinePairing.Paid (upGraph G R i)
      ((2 * (i + 1) + 2) * (upSupport G R i).card) :=
  paid_of_support_density _ _ (fun _u v huv => mem_upSupport.mpr ⟨v, huv⟩)
    (i + 1) (upGraph_density G R i)

/-- Sum the support costs without charging an ambient vertex at every rank. -/
theorem up_support_cost_le (G : SimpleGraph V) (R : V → V → Prop) (I : Finset ℕ) :
    (∑ i ∈ I, (2 * (i + 1) + 2) * (upSupport G R i).card) ≤
      4 * ∑ v, rank R v ^ 2 := by
  calc
    _ = ∑ v, ∑ i ∈ I with v ∈ upSupport G R i, (2 * (i + 1) + 2) := by
      simpa only [Nat.mul_comm] using
        ColoredLift.DegreeProfile.sum_card_weight_eq_sum_incidence I
          (upSupport G R) (fun i => 2 * (i + 1) + 2)
    _ ≤ ∑ v, 4 * rank R v ^ 2 := by
      apply Finset.sum_le_sum
      intro v _
      have hsub : I.filter (fun i => v ∈ upSupport G R i) ⊆ Finset.range (rank R v) := by
        intro i hi
        exact Finset.mem_range.mpr (upSupport_rank (Finset.mem_filter.mp hi).2)
      have hcard : (I.filter (fun i => v ∈ upSupport G R i)).card ≤ rank R v := by
        simpa using Finset.card_le_card hsub
      calc
        _ ≤ ∑ _i ∈ I.filter (fun i => v ∈ upSupport G R i), 4 * rank R v := by
          apply Finset.sum_le_sum
          intro i hi
          have hr := upSupport_rank (Finset.mem_filter.mp hi).2
          omega
        _ = (I.filter (fun i => v ∈ upSupport G R i)).card * (4 * rank R v) := by simp
        _ ≤ rank R v * (4 * rank R v) := Nat.mul_le_mul_right _ hcard
        _ = 4 * rank R v ^ 2 := by ring
    _ = 4 * ∑ v, rank R v ^ 2 := by rw [Finset.mul_sum]

/-- All UP bins have a quadratic outgoing-rank budget. -/
theorem paid_upPart {G : SimpleGraph V} {R : V → V → Prop}
    (h : IsOrientation G R) :
    OnlinePairing.Paid (upPart G R) (4 * ∑ v, rank R v ^ 2) := by
  apply (OnlinePairing.Paid.finset_sup (Finset.range (rankBound R)) (upGraph G R)
    (fun i => (2 * (i + 1) + 2) * (upSupport G R i).card)
    (fun i _ => paid_upGraph G R i)
    (fun _ _ _ _ hij => upGraph_disjoint h hij)).mono
  exact up_support_cost_le G R _

end OrientedProfile28
