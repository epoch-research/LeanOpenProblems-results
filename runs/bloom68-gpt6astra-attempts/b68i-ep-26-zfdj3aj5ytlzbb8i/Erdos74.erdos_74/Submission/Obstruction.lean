import Submission.Repair
import Submission.RadiusFaults
import Submission.ProfileBridge

/-!
# A divergent budget incompatible with infinite chromatic number

Buffered repairs produce a bounded-radius obstruction to three-colorability.
Radius compression turns it into a bounded-order actual subgraph. Taking a
slow inverse of this order bound gives the counter-budget.
-/

namespace Erdos74Obstruction

open SimpleGraph Filter

universe u

/-- An order bound for the finite edge-robust witness of rank `t`. -/
def orderBound (t : ℕ) : ℕ :=
  2 * (t * (2 * Erdos74Repair.obstructionRadius t + 1)) ^ t

/-- Every finite graph which is not three-colorable contains an actual finite
edge-robust graph whose order is bounded in terms of its positive robustness. -/
theorem finite_obstruction {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hG : ¬ G.Colorable 3) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (φ : H →g G) (t : ℕ),
      Function.Injective φ ∧ Erdos74Radius.EdgeRobust H t ∧
        0 < t ∧ Fintype.card W ≤ orderBound t := by
  classical
  obtain ⟨U, instU, K, ψ, hψ, hconn, t, ht, hrob, hrad⟩ :=
    Erdos74Repair.exists_radius_obstruction G hG
  let : Fintype U := instU
  obtain ⟨S, hS, H, hH, hExact⟩ :=
    hrob.exact_witness_of_radius_le ht hconn (Erdos74Repair.obstructionRadius t) hrad
  let ι : H →g K := (SimpleGraph.Embedding.induce (S : Set U)).toHom.comp
    (SimpleGraph.Hom.ofLE hH)
  refine ⟨↥(S : Set U), inferInstance, H, ψ.comp ι, t, ?_, hExact.1, ht, ?_⟩
  · exact hψ.comp Subtype.val_injective
  · change Fintype.card S ≤ orderBound t
    rw [Fintype.card_coe]
    exact hS.le

/-- A strictly growing majorant of all the preceding obstruction bounds. -/
def threshold (k : ℕ) : ℕ := k + 1 + ∑ i ∈ Finset.range (k + 2), orderBound i

lemma le_threshold (k : ℕ) : k ≤ threshold k := by
  unfold threshold
  omega

lemma threshold_mono : Monotone threshold := by
  intro a b hab
  unfold threshold
  apply Nat.add_le_add
  · omega
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- The least threshold index covering an order. -/
noncomputable def slowBudget (n : ℕ) : ℕ :=
  Nat.find (show ∃ k, n ≤ threshold k from ⟨n, le_threshold n⟩)

lemma slowBudget_spec (n : ℕ) : n ≤ threshold (slowBudget n) :=
  Nat.find_spec (show ∃ k, n ≤ threshold k from ⟨n, le_threshold n⟩)

lemma slowBudget_le {n k : ℕ} (h : n ≤ threshold k) : slowBudget n ≤ k :=
  Nat.find_min' (show ∃ k, n ≤ threshold k from ⟨n, le_threshold n⟩) h

lemma slowBudget_tendsto : Tendsto slowBudget atTop atTop := by
  refine tendsto_atTop_atTop.mpr ?_
  intro k
  refine ⟨threshold k + 1, ?_⟩
  intro n hn
  by_contra h
  have hle : slowBudget n ≤ k := by omega
  have := (slowBudget_spec n).trans (threshold_mono hle)
  omega

lemma slowBudget_lt_rank (n t : ℕ) (ht : 0 < t) (hn : n ≤ orderBound t) :
    slowBudget n < t := by
  have hterm : orderBound t ≤ ∑ i ∈ Finset.range (t + 1), orderBound i := by
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hth : n ≤ threshold (t - 1) := by
    unfold threshold
    have heq : t - 1 + 2 = t + 1 := by omega
    rw [heq]
    omega
  have := slowBudget_le hth
  omega

/-- This particular divergent budget forces three-colorability, even for an
infinite graph. All quantified subgraphs here are actual finite subgraphs. -/
theorem colorable_of_slow_budget {V : Type u} (G : SimpleGraph V)
    (hbudget : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
        (A.deleteEdges E).coe.Colorable 2 ∧ E.ncard ≤ slowBudget A.verts.ncard) :
    G.Colorable 3 := by
  exact Erdos74ProfileBridge.colorable_of_subgraph_budget
    slowBudget orderBound hbudget finite_obstruction slowBudget_lt_rank

end Erdos74Obstruction
