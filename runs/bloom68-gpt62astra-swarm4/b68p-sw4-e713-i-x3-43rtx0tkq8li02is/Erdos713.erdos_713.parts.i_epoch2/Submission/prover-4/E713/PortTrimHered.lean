import Submission.E713.PortUpperDefs

/-! # Small sets of vertices under an induced dart bound

Partition the destination labels into batches of size at most `S.card`. No random
sampling or assumption on the graph's maximum degree is needed. -/

open Finset SimpleGraph
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

theorem trim_darts_mono (h : H ≤ G) : Darts H ≤ Darts G :=
  sum_le_sum fun _ _ => degree_le_of_le h

omit [Fintype V] in
theorem HereditaryBound.mono {L : ℝ} (hh : HereditaryBound G L) (h : H ≤ G) :
    HereditaryBound H L := by
  intro S
  exact (Nat.cast_le.mpr (trim_darts_mono (show H.induce (S : Set V) ≤ G.induce (S : Set V)
    from fun _ _ e => h e))).trans (hh S)

theorem trim_C_mono (h : H ≤ G) (a b : V) : C H a b ≤ C G a b := by
  apply card_le_card
  intro z hz
  simp only [mem_inter, mem_neighborFinset] at hz ⊢
  exact ⟨h hz.1, h hz.2⟩

namespace TrimProof

def row (G : SimpleGraph V) (x : V) (T : Finset V) : ℕ := (T.filter (G.Adj x)).card

def rect (G : SimpleGraph V) (S T : Finset V) : ℕ := ∑ x ∈ S, row G x T

theorem row_univ (G : SimpleGraph V) (x : V) : row G x univ = G.degree x := by
  rw [row, ←neighborFinset_eq_filter, card_neighborFinset_eq_degree]

omit [Fintype V] in
theorem rect_swap (G : SimpleGraph V) (S T : Finset V) : rect G S T = rect G T S := by
  unfold rect row
  simp only [card_filter]
  rw [sum_comm]
  simp_rw [G.adj_comm]

omit [Fintype V] in
theorem rect_sdiff_left (G : SimpleGraph V) (S T U : Finset V) (h : S ⊆ T) :
    rect G (T \ S) U + rect G S U = rect G T U := sum_sdiff h

omit [Fintype V] in
theorem rect_sdiff_right (G : SimpleGraph V) (S T U : Finset V) (h : S ⊆ T) :
    rect G U (T \ S) + rect G U S = rect G U T := by
  simpa only [rect_swap G U] using rect_sdiff_left G S T U h

omit [Fintype V] in
theorem rect_mono (G : SimpleGraph V) {S T S' T' : Finset V} (hS : S ⊆ S') (hT : T ⊆ T') :
    rect G S T ≤ rect G S' T' := by
  exact (sum_le_sum (s := S) fun x _ => card_le_card (filter_subset_filter (G.Adj x) hT)).trans
    (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => Nat.zero_le _)

theorem rect_induce (G : SimpleGraph V) (S : Finset V) : rect G S S = Darts (G.induce (S : Set V)) := by
  classical
  unfold rect Darts
  rw [sum_subtype S (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro x _
  have h := congrArg card (map_neighborFinset_induce (G := G) (s := (S : Set V)) x)
  rw [card_map, card_neighborFinset_eq_degree] at h
  trans (G.neighborFinset x ∩ (S : Set V).toFinset).card
  swap
  · convert! h.symm
  apply congrArg card
  ext y
  simp [and_comm]

theorem rect_batch {L : ℝ} (hL : 0 ≤ L) (hh : HereditaryBound G L) (S B : Finset V)
    (hB : B.card ≤ S.card) : (rect G S B : ℝ) ≤ 4*L*S.card*Real.sqrt S.card := by
  let U := S ∪ B
  have hU : (U.card : ℝ) ≤ 2*S.card := by
    exact_mod_cast (card_union_le S B).trans (show S.card+B.card ≤ 2*S.card by omega)
  have hs : Real.sqrt (U.card : ℝ) ≤ 2*Real.sqrt S.card := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) S.card), (Nat.cast_nonneg (α := ℝ) S.card)]
  have hrect := rect_mono G (show S ⊆ U from subset_union_left) (show B ⊆ U from subset_union_right)
  calc
    (rect G S B : ℝ) ≤ (Darts (G.induce (U : Set V)) : ℝ) := by exact_mod_cast hrect.trans_eq (rect_induce G U)
    _ ≤ L*U.card*Real.sqrt U.card := hh U
    _ ≤ L*(2*S.card)*(2*Real.sqrt S.card) := by gcongr
    _ = _ := by ring

theorem rect_batches {L : ℝ} (hL : 0 ≤ L) (hh : HereditaryBound G L) (S T : Finset V) :
    (rect G S T : ℝ) ≤ 4*L*((T.card : ℝ)+S.card)*Real.sqrt S.card := by
  by_cases hs : S.Nonempty
  · induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases ht : T.card ≤ S.card
      · exact (rect_batch hL hh S T ht).trans (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) T.card])
      · obtain ⟨B,hBT,hB⟩ := exists_subset_card_eq (le_of_not_ge ht)
        have hB' : B.Nonempty := card_pos.mp (hB ▸ card_pos.mpr hs)
        have hr := ih _ (sdiff_ssubset hBT hB')
        have hb := rect_batch hL hh S B hB.le
        have e := congrArg (Nat.cast : ℕ → ℝ) (rect_sdiff_right G B T S hBT)
        have e' := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hBT)
        simp only [Nat.cast_add, hB] at e e'
        rw [← e, ← e']
        linarith only [add_le_add hr hb]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, rect]

end TrimProof
open TrimProof

/-- Total degrees (with multiplicities) of *any* `S`, including the empty set. -/
theorem trim_sum_degree_le {L : ℝ} (S : Finset V) (hL : 0 ≤ L) (hh : HereditaryBound G L) :
    (∑ x ∈ S, (G.degree x : ℝ)) ≤ 8*L*Fintype.card V*Real.sqrt S.card := by
  have h := rect_batches hL hh S univ
  simp only [rect, row_univ, Nat.cast_sum, card_univ] at h
  have hs : (S.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ S)
  calc
    _ ≤ 4*L*((Fintype.card V : ℝ)+S.card)*Real.sqrt S.card := h
    _ ≤ 4*L*((Fintype.card V : ℝ)+Fintype.card V)*Real.sqrt S.card := by gcongr
    _ = _ := by ring

/-- No sign hypothesis is needed: on a nonempty host the singleton test forces `L ≥ 0`. -/
theorem HereditaryBound.sum_degree_le {L : ℝ} (hh : HereditaryBound G L) (S : Finset V) :
    (∑ x ∈ S, (G.degree x : ℝ)) ≤ 8*L*Fintype.card V*Real.sqrt S.card := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,_⟩ := hs
    have hx := hh {x}
    simp only [card_singleton,Nat.cast_one,Real.sqrt_one,mul_one] at hx
    exact trim_sum_degree_le S ((Nat.cast_nonneg _).trans hx) hh
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem trim_darts_le {L : ℝ} (hh : HereditaryBound G L) :
    (Darts G : ℝ) ≤ L*Fintype.card V*Real.sqrt (Fintype.card V) := by
  have h := hh univ
  rw [← rect_induce] at h
  simpa only [rect,row_univ,card_univ,Darts] using h

end E713.Port
