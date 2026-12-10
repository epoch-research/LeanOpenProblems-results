import Submission.Local3Edges
import Submission.Local3Poly
import Submission.Packed

/-! # From a packed objective row to its coefficient bound

The edge labels enumerate the pair and triple layers exactly once. Thus evaluating
an objective on `val L R` sums its coefficients over just the members of `L ∪ R`.
-/

namespace Erdos1020.Local3
open Finset

private abbrev layers : Finset Edge := (univ : Edge).powersetCard 2 ∪ triplesU

/-- Check exhaustiveness and injectivity together: `Multiset.map`, unlike
`Finset.image`, preserves multiplicity, and the target has no duplicates. -/
private theorem label_multiset : univ.val.map edge = layers.val := by decide +kernel

private lemma sum_labels (f : Edge → ℕ) : (∑ i, f (edge i)) = ∑ e ∈ layers, f e := by
  change (univ.val.map (f ∘ edge)).sum = _
  rw [← Multiset.map_map, label_multiset]
  rfl

private lemma sum_val {L R : Finset Edge} (h : Admissible L R) (w : Edge → ℕ) :
    (∑ i, w (edge i) * val L R i) = ∑ e ∈ L ∪ R, w e := by
  have hs : L ∪ R ⊆ layers := union_subset_union
    (fun e he ↦ mem_powersetCard.mpr ⟨subset_univ _, h.pairs e he⟩)
    (fun e he ↦ mem_powersetCard.mpr ⟨subset_univ _, h.triples e he⟩)
  calc
    _ = ∑ i, (if edge i ∈ L ∪ R then w (edge i) else 0) := by
      simp only [val, mul_ite, mul_one, mul_zero]
    _ = ∑ e ∈ layers, (if e ∈ L ∪ R then w e else 0) :=
      sum_labels (fun e ↦ if e ∈ L ∪ R then w e else 0)
    _ = _ := by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]

/-- A valid packed row with the stated coefficients and bound gives the
corresponding natural-number inequality on an admissible pair of families. -/
theorem coefficient_bound {L R : Finset Edge} (h : Admissible L R) (j : Fin 6)
    (obj : Packed.Row 220) (hv : obj.Holds (val L R))
    (hp : ∀ i : Fin 220, Packed.coeff obj.pos i = weightedCoeff j (edge i))
    (hn : obj.neg = []) (hb : obj.bound = (boundCoeff j : ℤ)) :
    (∑ e ∈ L ∪ R, weightedCoeff j e) ≤ boundCoeff j := by
  have hbound : Packed.eval obj.pos (val L R) ≤ boundCoeff j := by
    simpa [Packed.Row.Holds, Packed.Row.value, hn, hb] using hv
  simpa only [Packed.eval_eq, hp, sum_val h (weightedCoeff j)] using hbound

end Erdos1020.Local3
