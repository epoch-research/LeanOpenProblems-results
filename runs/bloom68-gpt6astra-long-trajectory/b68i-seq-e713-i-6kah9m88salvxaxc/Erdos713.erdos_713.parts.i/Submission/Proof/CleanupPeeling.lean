import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.NormNum

/-! # Actual spanning low-current-degree peeling
All graphs in the algorithm have exactly the original vertex type. A step
isolates a vertex by deleting its actual CURRENT incidence set. No vertex,
including an original isolate, is removed from the carrier.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype
namespace Cleanup
universe u

noncomputable section
open scoped Classical
variable {α : Type u} [Fintype α]

/-- An eligible vertex has positive current degree strictly below the threshold.
Zero-degree vertices already satisfy the spanning-core invariant. -/
abbrev Low (G : SimpleGraph α) (k : ℕ) : Prop :=
  ∃ v, 0 < G.degree v ∧ G.degree v < k

/-- Delete the actual current incidence set of one eligible vertex, if present. -/
def peelStep (G : SimpleGraph α) (k : ℕ) : SimpleGraph α :=
  if h : Low G k then G.deleteIncidenceSet (Classical.choose h) else G

/-- A finite, fuelled sequence of actual spanning edge deletions. -/
def peelSteps (k : ℕ) (r : ℕ) : SimpleGraph α → SimpleGraph α :=
  Nat.rec (fun G => G) (fun _ f G => f (peelStep G k)) r

/-- Original order is enough fuel, regardless of the number of original isolates. -/
def peeled (G : SimpleGraph α) (k : ℕ) : SimpleGraph α :=
  peelSteps k (Fintype.card α) G

lemma peelStep_le (G : SimpleGraph α) (k : ℕ) : peelStep G k ≤ G := by
  unfold peelStep
  split
  · exact G.deleteIncidenceSet_le _
  · exact le_rfl

lemma peelStep_loss (G : SimpleGraph α) (k : ℕ) :
    G.edgeFinset.card ≤ (peelStep G k).edgeFinset.card + (k - 1) := by
  by_cases h : Low G k
  · have hv := Classical.choose_spec h
    have he : (G.deleteIncidenceSet (Classical.choose h)).edgeFinset.card =
        G.edgeFinset.card - G.degree (Classical.choose h) :=
      G.card_edgeFinset_deleteIncidenceSet (Classical.choose h)
    have hd := G.degree_le_card_edgeFinset (v := Classical.choose h)
    have hstep : peelStep G k = G.deleteIncidenceSet (Classical.choose h) := dif_pos h
    have hc := congrArg (fun H : SimpleGraph α => H.edgeFinset.card) hstep
    simp only [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] at he hd hc ⊢
    omega
  · have hstep : peelStep G k = G := dif_neg h
    have hc := congrArg (fun H : SimpleGraph α => H.edgeFinset.card) hstep
    omega

lemma peelStep_support_lt (G : SimpleGraph α) (k : ℕ) (h : Low G k) :
    (peelStep G k).support.toFinset.card < G.support.toFinset.card := by
  have hv := Classical.choose_spec h
  have hs : Classical.choose h ∈ G.support := by
    rw [← SimpleGraph.degree_pos_iff_mem_support]
    exact hv.1
  have hpos : 0 < G.support.toFinset.card := card_pos.mpr ⟨_, by simpa using hs⟩
  have hdec := G.card_support_deleteIncidenceSet hs
  simp only [← Set.toFinset_card] at hdec
  simpa only [peelStep, dif_pos h] using
    (lt_of_le_of_lt hdec (Nat.sub_lt hpos (by decide : 0 < 1)))

lemma peelSteps_le (G : SimpleGraph α) (k r : ℕ) : peelSteps k r G ≤ G := by
  induction r generalizing G with
  | zero => exact le_rfl
  | succ r ih => exact (ih (peelStep G k)).trans (peelStep_le G k)

lemma peelSteps_loss (G : SimpleGraph α) (k r : ℕ) :
    G.edgeFinset.card ≤ (peelSteps k r G).edgeFinset.card + (k - 1) * r := by
  induction r generalizing G with
  | zero =>
    change G.edgeFinset.card ≤ G.edgeFinset.card + (k - 1) * 0
    omega
  | succ r ih =>
    calc
      G.edgeFinset.card ≤ (peelStep G k).edgeFinset.card + (k - 1) := peelStep_loss G k
      _ ≤ ((peelSteps k r (peelStep G k)).edgeFinset.card + (k - 1) * r) + (k - 1) :=
        Nat.add_le_add_right (ih (peelStep G k)) _
      _ = (peelSteps k (r+1) G).edgeFinset.card + (k - 1) * (r+1) := by
        rw [Nat.mul_succ, Nat.add_assoc]
        rfl

lemma peelSteps_of_not_low (G : SimpleGraph α) (k r : ℕ) (h : ¬ Low G k) :
    peelSteps k r G = G := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [peelSteps, peelStep, h] using ih

lemma peelSteps_not_low (G : SimpleGraph α) (k r : ℕ)
    (hr : G.support.toFinset.card ≤ r) : ¬ Low (peelSteps k r G) k := by
  induction r generalizing G with
  | zero =>
    intro h
    change Low G k at h
    obtain ⟨v, hv, _⟩ := h
    have hs : v ∈ G.support.toFinset := by
      simpa only [Set.mem_toFinset, ← SimpleGraph.degree_pos_iff_mem_support] using hv
    have := card_pos.mpr ⟨v, hs⟩
    omega
  | succ r ih =>
    by_cases h : Low G k
    · exact ih (peelStep G k) (by have := peelStep_support_lt G k h; omega)
    · simpa [peelSteps_of_not_low G k (r + 1) h] using h

lemma peeled_le (G : SimpleGraph α) (k : ℕ) : peeled G k ≤ G :=
  peelSteps_le G k _

lemma peeled_degree (G : SimpleGraph α) (k : ℕ) (v : α) :
    (peeled G k).degree v = 0 ∨ k ≤ (peeled G k).degree v := by
  have h := peelSteps_not_low G k (Fintype.card α) (card_le_univ _)
  change ¬ Low (peeled G k) k at h
  by_contra! hn
  exact h ⟨v, Nat.pos_of_ne_zero hn.1, hn.2⟩

lemma peeled_degree_le (G : SimpleGraph α) (k : ℕ) (v : α) :
    (peeled G k).degree v ≤ G.degree v :=
  SimpleGraph.degree_le_of_le (peeled_le G k)

lemma peeled_maxDegree_le (G : SimpleGraph α) (k : ℕ) :
    (peeled G k).maxDegree ≤ G.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  exact (peeled_degree_le G k v).trans (G.degree_le_maxDegree v)

lemma peeled_loss (G : SimpleGraph α) (k : ℕ) :
    G.edgeFinset.card ≤ (peeled G k).edgeFinset.card + (k - 1) * Fintype.card α :=
  peelSteps_loss G k _

/-- The actual physical deletion set, not a vertex count or a retained-label ledger. -/
def peelCut (G : SimpleGraph α) (k : ℕ) : Finset (Sym2 α) :=
  G.edgeFinset \ (peeled G k).edgeFinset

lemma peelCut_subset (G : SimpleGraph α) (k : ℕ) : peelCut G k ⊆ G.edgeFinset :=
  sdiff_subset

lemma peelCut_card (G : SimpleGraph α) (k : ℕ) :
    (peelCut G k).card ≤ (k - 1) * Fintype.card α := by
  rw [peelCut, card_sdiff_of_subset (SimpleGraph.edgeFinset_mono (peeled_le G k))]
  have := peeled_loss G k
  omega

lemma delete_peelCut (G : SimpleGraph α) (k : ℕ) :
    G.deleteEdges (peelCut G k) = peeled G k := by
  simpa only [peelCut, coe_sdiff, SimpleGraph.coe_edgeFinset] using
    SimpleGraph.deleteEdges_sdiff_eq_of_le (peeled_le G k)

/-- Finite constructor API, with all isolates and the original maximum degree
preserved, an actual edge cut, and a minimum degree on the nonisolated core. -/
theorem spanning_low_degree_peeling (G : SimpleGraph α) (k : ℕ) :
    ∃ (H : SimpleGraph α) (C : Finset (Sym2 α)),
      C ⊆ G.edgeFinset ∧ H = G.deleteEdges C ∧ H ≤ G ∧
      C.card ≤ (k - 1) * Fintype.card α ∧
      H.maxDegree ≤ G.maxDegree ∧
      (∀ v, G.degree v = 0 → H.degree v = 0) ∧
      (∀ v, H.degree v = 0 ∨ k ≤ H.degree v) := by
  refine ⟨peeled G k, peelCut G k, peelCut_subset G k, (delete_peelCut G k).symm,
    peeled_le G k, peelCut_card G k, peeled_maxDegree_le G k, ?_, peeled_degree G k⟩
  intro v hv
  have := peeled_degree_le G k v
  omega

end
end Cleanup
