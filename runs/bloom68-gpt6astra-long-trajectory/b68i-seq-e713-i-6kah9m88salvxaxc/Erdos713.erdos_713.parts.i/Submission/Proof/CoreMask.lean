import Submission.Proof.CoreIncidence

/-! Whole-square masks and exact first-deletion accounting. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

variable {G : SimpleGraph V} (w : SquareWeight G)

def maskMass (A : Finset (SquareKey V)) : ℝ := ∑ Q ∈ A, w.weight Q

def cut (A : Finset (SquareKey V)) (i : Node V) : Finset (SquareKey V) :=
  A.filter (fun Q => ¬ Node.touches G i Q)

def removed (A : Finset (SquareKey V)) (i : Node V) : Finset (SquareKey V) :=
  A.filter (Node.touches G i)

theorem cut_subset (A : Finset (SquareKey V)) (i : Node V) : cut (G := G) A i ⊆ A :=
  filter_subset _ _

theorem mask_weight_mono {A C : Finset (SquareKey V)} (h : A ⊆ C) (Q : SquareKey V) :
    (w.restrict A).weight Q ≤ (w.restrict C).weight Q := by
  by_cases ha : Q ∈ A
  · simp only [SquareWeight.restrict, if_pos ha, if_pos (h ha), le_refl]
  · simp only [SquareWeight.restrict, if_neg ha]
    split_ifs <;> first | exact w.nonneg Q | exact le_rfl

theorem masked_nodeMass (A : Finset (SquareKey V)) (hA : A ⊆ squares G) (i : Node V) :
    nodeMass (w.restrict A) i = maskMass w (removed (G := G) A i) := by
  unfold nodeMass maskMass removed
  rw [sum_filter]
  calc
    _ = ∑ Q ∈ squares G,
        if Q ∈ A then (if Node.touches G i Q then w.weight Q else 0) else 0 := by
      apply sum_congr rfl
      intro Q _
      by_cases h : Node.touches G i Q <;> by_cases h' : Q ∈ A <;>
        simp [SquareWeight.restrict,h,h']
    _ = _ := sum_mask_subset _ _ hA _

theorem mass_cut (A : Finset (SquareKey V)) (hA : A ⊆ squares G) (i : Node V) :
    maskMass w A = maskMass w (cut (G := G) A i) + nodeMass (w.restrict A) i := by
  rw [masked_nodeMass w A hA]
  unfold maskMass cut removed
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro Q _
  by_cases h : Node.touches G i Q <;> simp [h]

theorem node_zero_after_cut (A : Finset (SquareKey V)) (i : Node V) :
    nodeMass (w.restrict (cut (G := G) A i)) i = 0 := by
  apply sum_eq_zero
  intro Q _
  by_cases h : Node.touches G i Q
  · simp [nodeMass, SquareWeight.restrict, cut, h]
  · simp [h]

theorem node_zero_of_subset {A C : Finset (SquareKey V)} (h : A ⊆ C)
    {i : Node V} (hz : nodeMass (w.restrict C) i = 0) : nodeMass (w.restrict A) i = 0 := by
  apply le_antisymm _ (nodeMass_nonneg _ _)
  simpa only [hz] using nodeMass_mono (mask_weight_mono w h) i

theorem cut_strict (A : Finset (SquareKey V)) (hA : A ⊆ squares G) (i : Node V)
    (hpos : 0 < nodeMass (w.restrict A) i) : (cut (G := G) A i).card < A.card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨cut_subset A i, ?_⟩
  intro he
  have hzero := node_zero_after_cut w A i
  rw [he] at hzero
  linarith

/-- The trigger uses frozen ORIGINAL references. Its vertex clause is equivalent to L≤αL_old. -/
def NodeTrigger (α : ℝ) (A : Finset (SquareKey V)) (i : Node V) : Prop :=
  0 < nodeMass (w.restrict A) i ∧ nodeMass (w.restrict A) i ≤ α * nodeMass w i

/-- Terminal numerical tests only; robustness is deliberately NOT part of this predicate. -/
def NumericalTerminal (α : ℝ) (A : Finset (SquareKey V)) : Prop :=
  ∀ i, 0 < nodeMass (w.restrict A) i → α * nodeMass w i < nodeMass (w.restrict A) i

/-- A concrete chronological trace of whole-square node deletions. -/
inductive NodeRun (α : ℝ) : Finset (SquareKey V) → Finset (SquareKey V) → List (Node V) → Prop
  | nil (A) : NodeRun α A A []
  | cons {A C L} (i) (test : NodeTrigger w α A i)
      (tail : NodeRun α (cut (G := G) A i) C L) : NodeRun α A C (i :: L)

namespace NodeRun
variable {w} {α : ℝ} {A C : Finset (SquareKey V)} {L : List (Node V)}

theorem subset (h : NodeRun w α A C L) : C ⊆ A := by
  induction h with
  | nil => exact Subset.rfl
  | cons i _ _ ih => exact ih.trans (cut_subset _ i)

theorem zero (h : NodeRun w α A C L) {i : Node V} (hi : i ∈ L) :
    nodeMass (w.restrict C) i = 0 := by
  induction h with
  | nil => simp at hi
  | @cons A C L j test tail ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact node_zero_of_subset w tail.subset (node_zero_after_cut w A i)
    · exact ih hi

/-- A tested node cannot be tested again, even though its neighbours may disappear. -/
theorem nodup (h : NodeRun w α A C L) : L.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons A C L i test tail ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro hi
    -- Every intermediate state is a subset of the state immediately after the cut.
    have hz := node_zero_after_cut w A i
    have noRepeat : ∀ {X Y : Finset (SquareKey V)} {K : List (Node V)},
        NodeRun w α X Y K → nodeMass (w.restrict X) i = 0 → i ∉ K := by
      intro X Y K run
      induction run with
      | nil => simp
      | @cons X Y K j tj rest ih' =>
        intro hx hm
        rcases List.mem_cons.mp hm with rfl | hm
        · linarith [tj.1]
        · exact ih' (node_zero_of_subset w (cut_subset X j) hx) hm
    exact noRepeat tail hz hi

/-- Exact first-deletion ledger, including the essential L/2 vertex factor. -/
theorem bill (h : NodeRun w α A C L) (hA : A ⊆ squares G) (hα : 0 ≤ α) :
    maskMass w A - maskMass w C ≤ α * ∑ i ∈ L.toFinset, nodeMass w i := by
  induction h with
  | nil => simp
  | @cons A C L i test tail ih =>
    have ht := ih ((cut_subset A i).trans hA)
    have hi : i ∉ L.toFinset := by
      simpa using (List.nodup_cons.mp (NodeRun.nodup (NodeRun.cons i test tail))).1
    rw [List.toFinset_cons, sum_insert hi]
    have he := mass_cut w A hA i
    nlinarith [test.2]

theorem bill_fourteen (h : NodeRun w α A C L) (hA : A ⊆ squares G) (hα : 0 ≤ α) :
    maskMass w A - maskMass w C ≤ 14 * α * w.mass := by
  calc
    _ ≤ α * ∑ i ∈ L.toFinset, nodeMass w i := h.bill hA hα
    _ ≤ α * ∑ i : Node V, nodeMass w i := by
      apply mul_le_mul_of_nonneg_left _ hα
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nodeMass_nonneg w i)
    _ = _ := by rw [total_nodeMass]; ring
end NodeRun

/-- Unconditional termination for ANY initial whole-square mask and frozen reference pack. -/
theorem exists_numerical_run (α : ℝ) (A : Finset (SquareKey V)) (hA : A ⊆ squares G) :
    ∃ C L, NodeRun w α A C L ∧ NumericalTerminal w α C := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases ht : NumericalTerminal w α A
    · exact ⟨A,[],NodeRun.nil A,ht⟩
    · obtain ⟨i,hi,hle⟩ : ∃ i, NodeTrigger w α A i := by
        simpa only [NumericalTerminal, NodeTrigger, not_forall, _root_.not_imp, not_lt, exists_prop] using ht
      have hlt := cut_strict w A hA i hi
      obtain ⟨C,L,run,term⟩ := ih (cut (G := G) A i).card (hcard ▸ hlt)
        (cut (G := G) A i) ((cut_subset A i).trans hA) rfl
      exact ⟨C,i::L,NodeRun.cons i ⟨hi,hle⟩ run,term⟩

/-- The numerical-only pruning conclusion; NOT a robust core or a geometry-bill oracle. -/
theorem numerical_pruning (α : ℝ) (hα : 0 ≤ α)
    (A : Finset (SquareKey V)) (hA : A ⊆ squares G) :
    ∃ C ⊆ A, NumericalTerminal w α C ∧
      maskMass w A - 14 * α * w.mass ≤ (w.restrict C).mass := by
  obtain ⟨C,L,run,term⟩ := exists_numerical_run w α A hA
  refine ⟨C,run.subset,term,?_⟩
  rw [SquareWeight.restrict_mass _ _ (run.subset.trans hA)]
  have h := run.bill_fourteen hA hα
  change maskMass w A - 14 * α * w.mass ≤ maskMass w C
  linarith

end
end SquareCore
