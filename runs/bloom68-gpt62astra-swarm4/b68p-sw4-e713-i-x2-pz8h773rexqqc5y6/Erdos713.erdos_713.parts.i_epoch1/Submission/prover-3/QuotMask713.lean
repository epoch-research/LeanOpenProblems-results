import Submission.StabMask713
import Submission.QuotDefs713

/-! # Flags retained by the dense block quotient

Missing pairs and actual ordered edges partition each block rectangle. For disjoint
blocks the retained edge rectangles are themselves disjoint, so counting their union
identifies the flag count of `under` with the count used by `StabMask`.
-/

namespace Erdos713.Quotient
open Stab Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

private theorem card_interedges_eq_ed (G : SimpleGraph V) (U W : Finset V) :
    ((Rel.interedges G.Adj U W).card : ℝ) = StabMask.ed G U W := by
  classical
  have row (x : V) : N G x ∩ W = W.filter (G.Adj x) := by
    ext y
    simp [N, and_comm]
  simp only [StabMask.ed, row, Rel.interedges, card_filter, sum_product, Nat.cast_sum]

private theorem dense_adj_iff_kept (G : SimpleGraph V) {B : Finset (Finset V)} (θ : ℝ)
    (U W : B) : (dense G B θ).Adj U W ↔ U.val ≠ W.val ∧
      (1 - θ) * U.val.card * W.val.card ≤ StabMask.ed G U.val W.val := by
  have total : ((Rel.interedges G.Adj U.val W.val).card : ℝ) + miss G U.val W.val =
      (U.val.card : ℝ) * W.val.card := by
    exact_mod_cast Rel.card_interedges_add_card_interedges_compl G.Adj U.val W.val
  rw [card_interedges_eq_ed] at total
  apply and_congr (not_congr Subtype.ext_iff)
  constructor <;> intro h <;> linarith only [total, h]

/-- Each retained fine flag belongs to exactly one ordered pair of kept blocks. -/
theorem flags_under_dense_eq_keptFlags (G : SimpleGraph V) (B : Finset (Finset V)) (θ : ℝ)
    (hdis : (B : Set (Finset V)).PairwiseDisjoint id) :
    flags (under G (dense G B θ)) = StabMask.keptFlags G B θ := by
  classical
  let P (U W : Finset V) := U ≠ W ∧ (1 - θ) * U.card * W.card ≤ StabMask.ed G U W
  let T := (B ×ˢ B).filter fun p => P p.1 p.2
  let cell (p : Finset V × Finset V) := Rel.interedges G.Adj p.1 p.2
  have unique {U W : Finset V} (hU : U ∈ B) (hW : W ∈ B) {x : V}
      (hx : x ∈ U) (hy : x ∈ W) : U = W := by
    by_contra ne
    exact Finset.disjoint_left.mp (hdis hU hW ne) hx hy
  have dis : (T : Set _).PairwiseDisjoint cell := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hp' := mem_product.mp (mem_filter.mp hp).1
    have hq' := mem_product.mp (mem_filter.mp hq).1
    have ha' := Rel.mem_interedges_iff.mp ha
    have hb' := Rel.mem_interedges_iff.mp hb
    exact hpq (Prod.ext (unique hp'.1 hq'.1 ha'.1 hb'.1)
      (unique hp'.2 hq'.2 ha'.2.1 hb'.2.1))
  have cover : Rel.interedges (under G (dense G B θ)).Adj univ univ = T.biUnion cell := by
    ext a
    simp only [Rel.mem_interedges_iff, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨ha, U, W, hx, hy, hUW⟩
      exact ⟨(U.val, W.val), mem_filter.mpr ⟨mem_product.mpr ⟨U.property, W.property⟩,
        (dense_adj_iff_kept G θ U W).mp hUW⟩, Rel.mem_interedges_iff.mpr ⟨hx, hy, ha⟩⟩
    · rintro ⟨⟨U, W⟩, hp, ha⟩
      obtain ⟨hm, hUW⟩ := mem_filter.mp hp
      obtain ⟨hU, hW⟩ := mem_product.mp hm
      obtain ⟨hx, hy, hxy⟩ := Rel.mem_interedges_iff.mp ha
      exact ⟨hxy, ⟨U, hU⟩, ⟨W, hW⟩, hx, hy, (dense_adj_iff_kept G θ ⟨U, hU⟩ ⟨W, hW⟩).mpr hUW⟩
  calc
    flags (under G (dense G B θ)) = ((Rel.interedges (under G (dense G B θ)).Adj univ univ).card : ℝ) := by
      rw [card_interedges_eq_ed]; simp [StabMask.ed, flags, d]
    _ = ((T.biUnion cell).card : ℝ) := by rw [cover]
    _ = ∑ p ∈ T, ((cell p).card : ℝ) := by rw [card_biUnion dis, Nat.cast_sum]
    _ = StabMask.keptFlags G B θ := by
      simp only [T, cell, P, sum_filter, sum_product, card_interedges_eq_ed, StabMask.keptFlags]

/-- Flag loss from restricting the original graph to distinct dense block pairs. -/
theorem flags_dense_loss (G : SimpleGraph V) (B : Finset (Finset V)) {R D ε θ ρ : ℝ}
    (h : Stab.Blocks G B R D ε) (ht : 0 < θ) (hρ : 0 ≤ ρ) (hR : R ≤ ρ * D) :
    flags G - flags (under G (dense G B θ)) ≤
      (2 * ε * (1 + ε) + ε / θ + (1 + ε) * ρ) * nr V * D := by
  rw [flags_under_dense_eq_keptFlags G B θ h.disjoint]
  exact StabMask.discardedFlags_le_of_scale h ht hρ hR

/-- Compare the number of blocks with the host order by summing their size bounds. -/
theorem blocks_card_bounds {G : SimpleGraph V} {B : Finset (Finset V)} {R D ε : ℝ}
    (h : Stab.Blocks G B R D ε) :
    (B.card : ℝ) * (1 - ε) * R ≤ nr V ∧ (1 - ε) * nr V ≤ (B.card : ℝ) * (1 + ε) * R := by
  classical
  have count : ((B.biUnion id).card : ℝ) = ∑ U ∈ B, (U.card : ℝ) := by
    simp only [card_biUnion h.disjoint, Nat.cast_sum, id_eq]
  constructor
  · calc
      (B.card : ℝ) * (1 - ε) * R = ∑ _ ∈ B, (1 - ε) * R := by simp [mul_assoc]
      _ ≤ ∑ U ∈ B, (U.card : ℝ) := sum_le_sum h.size_lo
      _ = ((B.biUnion id).card : ℝ) := count.symm
      _ ≤ nr V := Nat.cast_le.mpr (card_le_univ _)
  · calc
      (1 - ε) * nr V ≤ ((B.biUnion id).card : ℝ) := h.coverage
      _ = ∑ U ∈ B, (U.card : ℝ) := count
      _ ≤ ∑ _ ∈ B, (1 + ε) * R := sum_le_sum h.size_hi
      _ = (B.card : ℝ) * (1 + ε) * R := by simp [mul_assoc]

end Erdos713.Quotient
