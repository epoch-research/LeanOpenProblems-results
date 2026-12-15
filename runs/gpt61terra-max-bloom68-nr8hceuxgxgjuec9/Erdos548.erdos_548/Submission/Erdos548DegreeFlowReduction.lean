import Submission.Erdos548CriticalCore
import Submission.Erdos548Analysis

/-!
Conditional degree-transport route to Erdős--Sós.

The hypothesis `TreeFreeDegreeFlowPrinciple` is an explicitly unproved
proposition, not an axiom and not a theorem. The actual theorems below only
establish its implication to the independently restated source type. A
separate finite search tests but does not prove the hypothesis. No source
specification is imported.
-/

open SimpleGraph Erdos548CriticalCore Erdos548Analysis
open scoped Classical

namespace Erdos548DegreeFlowReduction

/-- An induced degree is the size of the original neighbor filter. -/
theorem induced_degree_eq_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : ↥(S : Set V)) :
    (G.induce (S : Set V)).degree v = (S.filter (G.Adj v.val)).card := by
  classical
  let H := G.induce (S : Set V)
  let e : H.neighborSet v ≃ ↥(S.filter (G.Adj v.val)) := {
    toFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩
    invFun := fun x => ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩,
      (Finset.mem_filter.mp x.property).2⟩
    left_inv := by intro x; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl
  }
  change H.degree v = _
  calc
    H.degree v = Nat.card (H.neighborSet v) := by
      rw [Nat.card_eq_fintype_card, H.card_neighborSet_eq_degree]
    _ = Nat.card ↥(S.filter (G.Adj v.val)) := Nat.card_congr e
    _ = (S.filter (G.Adj v.val)).card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

variable {W : Type} [Fintype W] [DecidableEq W]
  (G : SimpleGraph W) [DecidableRel G.Adj]

noncomputable def highSet (r : ℕ) : Finset W := by
  classical
  exact Finset.univ.filter fun v => r < G.degree v

noncomputable def lowNbr (r : ℕ) (X : Finset W) : Finset W := by
  classical
  exact Finset.univ.filter fun w => G.degree w < r ∧ ∃ v ∈ X, G.Adj v w

/-- Every high set can transport its excess to the deficits of its low
neighbors. This is only a definition; it is not established for tree-free
hosts. -/
noncomputable def DegreeFlow (r : ℕ) : Prop := by
  classical
  exact ∀ X : Finset W, X ⊆ highSet G r →
    (∑ v ∈ X, (G.degree v - r)) ≤
      ∑ w ∈ lowNbr G r X, (r - G.degree w)

/-- The global excess/deficit inequality follows by choosing all high
vertices; no graph or tree theorem is used. -/
theorem flow_global_excess_le_deficit (r : ℕ) (hflow : DegreeFlow G r) :
    (∑ v : W, (G.degree v - r)) ≤ ∑ v : W, (r - G.degree v) := by
  classical
  let H := highSet G r
  have hX := hflow H (Finset.Subset.rfl)
  have hhigh : (∑ v ∈ H, (G.degree v - r)) = ∑ v : W, (G.degree v - r) := by
    dsimp [H, highSet]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : r < G.degree v
    · simp [h]
    · have hz : G.degree v - r = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)
      simp [h, hz]
  have hlow : (∑ w ∈ lowNbr G r H, (r - G.degree w)) ≤
      ∑ w : W, (r - G.degree w) := by
    unfold lowNbr
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro w hw
    split <;> simp_all
  omega

/-- The transport condition forces the ordinary edge-density upper bound. -/
theorem flow_edge_bound (r : ℕ) (hflow : DegreeFlow G r) :
    2 * G.edgeFinset.card ≤ r * Fintype.card W := by
  classical
  have htot := flow_global_excess_le_deficit G r hflow
  have heach (v : W) : G.degree v + (r - G.degree v) = r + (G.degree v - r) := by
    omega
  have hsum : (∑ v : W, (G.degree v + (r - G.degree v))) =
      ∑ v : W, (r + (G.degree v - r)) := by
    apply Finset.sum_congr rfl
    intro v hv
    exact heach v
  simp only [Finset.sum_add_distrib] at hsum
  have hconst : (∑ _v : W, r) = r * Fintype.card W := by simp [Nat.mul_comm]
  rw [hconst, G.sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- Speculative full strength: every tree-free host of half minimum degree
has the degree-flow property. This proposition is NOT asserted here. -/
noncomputable def TreeFreeDegreeFlowPrinciple : Prop := by
  classical
  exact ∀ (k : ℕ) (V W : Type) [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel T.Adj] [DecidableRel G.Adj],
    1 ≤ k → Fintype.card V = k + 1 → T.IsTree →
    (∀ w, k ≤ 2 * G.degree w) → ¬ T.IsContained G → DegreeFlow G (k-1)

/-- Conditional reduction only: proving the above hypothesis would prove
    the independently restated universal source statement. -/
theorem tree_free_flow_implies_original (hp : TreeFreeDegreeFlowPrinciple) :
    FormalStatement := by
  apply (formal_iff_strict).mpr
  intro n k hkn G hG T hT
  classical
  by_cases hk0 : k = 0
  · subst k
    exact singleton_always_contained n (by omega) G T
  have hk : 1 ≤ k := by omega
  have hcoef : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  have hdenseQ : (((k - 1) * n : ℕ) : ℚ) < 2 * G.edgeFinset.card := by
    simp only [Nat.cast_mul, hcoef]
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
    linarith
  have hdense : (k - 1) * n < 2 * G.edgeFinset.card := by exact_mod_cast hdenseQ
  by_contra hfree
  obtain ⟨S, hSne, hpos, hinc⟩ := graph_has_critical_core G (k-1) (by simpa using hdense)
  let H : SimpleGraph ↥(S : Set (Fin n)) := G.induce (S : Set (Fin n))
  have hHpos : (k-1) * Fintype.card ↥(S : Set (Fin n)) < 2 * H.edgeFinset.card := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset]
    change (k-1) * S.card < 2 * (G.induce (S : Set (Fin n))).edgeFinset.card
    rw [← card_filter_edgeFinset_toFinset_subset S]
    exact hpos
  have hHmin : ∀ w : ↥(S : Set (Fin n)), k ≤ 2 * H.degree w := by
    intro w
    have hlo := critical_implies_min_degree G S k hk hinc w.val w.property
    have heq := induced_degree_eq_filter G S w
    change H.degree w = _ at heq
    rw [← heq] at hlo
    omega
  have hfreeH : ¬ T.IsContained H := by
    intro hh
    exact hfree (hh.trans ⟨SimpleGraph.Copy.induce G (S : Set (Fin n))⟩)
  have hflow := hp k (Fin (k+1)) ↥(S : Set (Fin n)) T H hk (by simp) hT hHmin hfreeH
  have hbound := flow_edge_bound H (k-1) hflow
  omega

#print axioms flow_global_excess_le_deficit
#print axioms flow_edge_bound
#print axioms tree_free_flow_implies_original

end Erdos548DegreeFlowReduction
