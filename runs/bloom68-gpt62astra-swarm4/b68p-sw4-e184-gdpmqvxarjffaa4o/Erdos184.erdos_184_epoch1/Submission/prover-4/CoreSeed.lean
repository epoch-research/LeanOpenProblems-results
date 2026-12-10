import Submission.SelectDefs
import Submission.CoreCut

/-! # Selecting an initial cut-dense vertex set -/

namespace EG184

open Classical in
/-- A graph with sufficiently many edges has a large cut-dense vertex set. -/
theorem exists_dense_seed {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ)
    (hn : 0 < Fintype.card V) (hm : (Fintype.card V)^2 ≤ t * G.edgeFinset.card) :
    ∃ C : Finset V, C.Nonempty ∧ Fintype.card V ≤ t * C.card ∧ DenseOn G C t := by
  classical
  let n := Fintype.card V
  let P (C : Finset V) := C.Nonempty ∧ C.card^2 + n * C.card ≤ t * cross G C C
  have hu : P Finset.univ := by
    have count : cross G Finset.univ Finset.univ = 2 * G.edgeFinset.card := by
      rw [cross_eq_sum_inter_neighborFinset]
      simpa only [Finset.univ_inter, SimpleGraph.card_neighborFinset_eq_degree] using
        G.sum_degrees_eq_twice_card_edges
    refine ⟨Finset.card_pos.mp (by simpa only [Finset.card_univ] using hn), ?_⟩
    rw [Finset.card_univ, count]
    dsimp only [n]
    nlinarith only [hm]
  obtain ⟨C, hmin⟩ := exists_minimalFor_of_wellFoundedLT P Finset.card ⟨_, hu⟩
  obtain ⟨hne, hC⟩ := hmin.prop
  refine ⟨C, hne, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr hne)
    calc
      n * C.card ≤ C.card^2 + n * C.card := Nat.le_add_left _ _
      _ ≤ t * cross G C C := hC
      _ ≤ t * (C.card * C.card) := Nat.mul_le_mul_left _ (cross_le_card_mul G C C)
      _ = (t * C.card) * C.card := (Nat.mul_assoc _ _ _).symm
  · -- A failed cut has two nonempty sides, both strictly smaller than the minimizer.
    intro A hAC
    let B := C \ A
    change A.card * B.card ≤ t * cross G A B
    by_contra! hfail
    have hp := (Nat.zero_le _).trans_lt hfail
    have ha := Nat.pos_of_mul_pos_right hp
    have hb := Nat.pos_of_mul_pos_left hp
    have hsum : B.card + A.card = C.card := Finset.card_sdiff_add_card_eq_card hAC
    have small (S : Finset V) (hs : 0 < S.card) (hlt : S.card < C.card) :
        t * cross G S S < S.card^2 + n * S.card :=
      lt_of_not_ge fun h => hmin.not_prop_of_lt hlt ⟨Finset.card_pos.mp hs, h⟩
    have hA := small A ha (by omega)
    have hB := small B hb (by omega)
    have hdis : Disjoint A B := Finset.disjoint_sdiff
    have hcover : A ∪ B = C := Finset.union_sdiff_of_subset hAC
    have hsplit : cross G C C =
        (cross G A A + cross G A B) + (cross G A B + cross G B B) := calc
      _ = cross G (A ∪ B) (A ∪ B) := by rw [hcover]
      _ = _ := by rw [cross_union_left G hdis, cross_union_right G A hdis,
        cross_union_right G B hdis, cross_comm G B A]
    rw [hsplit, ← hsum] at hC
    nlinarith only [hA, hB, hfail, hC]

/-- A cut in the induced graph is exactly the ambient cut between its two vertex images. -/
theorem DenseOn.cutDense_induce {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Finset V} {t : ℕ} (h : DenseOn G C t) : CutDense (G.induce (C : Set V)) t := by
  classical
  intro S
  let e := Function.Embedding.subtype (· ∈ (C : Set V))
  have hall : Finset.univ.map e = C :=
    (Finset.univ_map_subtype (· ∈ (C : Set V))).trans (Finset.filter_univ_mem C)
  have hsub : S.map e ⊆ C :=
    (Finset.map_subset_map.mpr (Finset.subset_univ S)).trans_eq hall
  have hcompl : Sᶜ.map e = C \ S.map e := by
    rw [Finset.compl_eq_univ_sdiff, Finset.map_sdiff, hall]
  rw [cross_induce]
  simpa only [← hcompl, Finset.card_map] using h (S.map e) hsub

end EG184
