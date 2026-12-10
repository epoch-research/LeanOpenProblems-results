import Submission.EG.SparsePeel
import Submission.EG.SparsePartition

/-! # Sparse order reduction (§4)

`sparse_order_reduction` pays for long cycles and returns a fixed list of
bounded-order subproblems. The exact edge ledger does not depend on any covers
subsequently chosen on those subproblems. The `List.Forall₂` formulation of the
lifting clause allows a separate real budget for each occurrence in the list.
-/

namespace EG
namespace Sparse

private theorem atoms_add {D F : Multiset Edges} (hd : ∀ P ∈ D, Atom P) (hf : ∀ P ∈ F, Atom P) :
    ∀ P ∈ D + F, Atom P := fun P h => (Multiset.mem_add.mp h).elim (hd P) (hf P)

private theorem gather {L : List Part} {costs : List ℝ}
    (h : List.Forall₂ (fun (p : Part) t => Cover p.2 t) L costs) :
    ∃ D : Multiset Edges, (∀ P ∈ D, Atom P) ∧ D.bind Finset.val = edgeSum L ∧
      (D.card : ℝ) ≤ costs.sum := by
  induction h with
  | nil => exact ⟨0, by simp, rfl, by simp⟩
  | cons h _ ih =>
    obtain ⟨D, hd, he, hc⟩ := h
    obtain ⟨F, hf, he', hc'⟩ := ih
    refine ⟨D + F, atoms_add hd hf, ?_, ?_⟩
    · rw [Multiset.add_bind, he, he']; rfl
    · simpa using add_le_add hc hc'

/-- Given an exact multiset edge ledger, concatenate arbitrary partitions of
the removed edges and of the parts, with no extra cost. -/
theorem combine {E R : Edges} {L : List Part} {r : ℝ} {costs : List ℝ}
    (ledger : R.val + edgeSum L = E.val) (removed : Cover R r)
    (children : List.Forall₂ (fun (p : Part) t => Cover p.2 t) L costs) :
    Cover E (r + costs.sum) := by
  obtain ⟨D, hd, he, hc⟩ := removed
  obtain ⟨F, hf, he', hc'⟩ := gather children
  exact ⟨D + F, atoms_add hd hf, by rw [Multiset.add_bind, he, he', ledger], by simpa using add_le_add hc hc'⟩

end Sparse

/-- Sparse order reduction with explicit constants and exact edge accounting.
For integer cycle cutoff `q` and target order `b ≥ 8*q`, the removed cycles
cost at most `m/(q+1)` pieces, and all subproblems together have order at most
`|S| + ⌊8*s*q/b⌋`. No assumption that `b ≤ s` or `b < |S|` is needed. -/
theorem sparse_order_reduction {S : VSet} {E : Edges} {s q b : ℕ} {m : ℝ}
    (hg : On S E) (hs : S.card ≤ s) (hm : (E.card : ℝ) ≤ m)
    (hq : 2 ≤ q) (hqb : 8*q ≤ b) :
    ∃ (R : Edges) (L : List Sparse.Part), Cover R (m / (q+1)) ∧
      Sparse.SmallParts S b L ∧ Sparse.orderSum L ≤ S.card + 8*s*q/b ∧
      R.val + Sparse.edgeSum L = E.val ∧
      ∀ costs : List ℝ, List.Forall₂ (fun (p : Sparse.Part) t => Cover p.2 t) L costs →
        Cover E (m / (q+1) + costs.sum) := by
  obtain ⟨F, hf, hshort, hpeel⟩ := Sparse.peel_cycles E q
  have hg' : On S F := fun _ _ he => hg (hf he)
  obtain ⟨L, hparts, he, hord⟩ := Sparse.partition_short hg' hshort hq hqb
  have ledger : (E \ F).val + Sparse.edgeSum L = E.val := by
    rw [he]; exact tsub_add_cancel_of_le (Finset.val_le_iff.mpr hf)
  have fee : Cover (E \ F) (m / (q+1)) := by
    obtain ⟨D, ha, hd, hc⟩ := hpeel
    refine ⟨D, ha, hd, hc.trans ((le_div_iff₀ (by positivity)).mpr ?_)⟩
    calc
      _ ≤ ((E \ F).card : ℝ) := by exact_mod_cast Nat.div_mul_le_self (E \ F).card (q+1)
      _ ≤ (E.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : E \ F ⊆ E)
      _ ≤ m := hm
  refine ⟨E \ F, L, fee, hparts, hord.trans ?_, ledger, fun _ => Sparse.combine ledger fee⟩
  gcongr

end EG
