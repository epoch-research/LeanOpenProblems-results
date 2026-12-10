import Submission.Rooted.Psi
import Submission.Rooted.PathCounting

/-!
# Balancedness of the rooted subdivision–apex operation

This is the direct integral proof.  For a selected set of new nonroots, split off
its old nonroots `A` and its internal blocks.  Each selected old nonroot supplies
one apex edge.  On each subdivided edge, the finite-path charge lemma supplies
`(a + m b) p ≥ (a + (m+1)b) k + a · 1_{edge incident A}`.  Summing these
inequalities and using old incident-edge balancedness proves the new balance.
-/

set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Rooted.Graph

open Finset

variable (F : Graph) (c : F.Bicoloring) (m : ℕ)

open Classical in
/-- The selected old nonroots in a set of Ψ-nonroots. -/
noncomputable def oldSelection (S : Finset (F.psi c m).Nonroot) : Finset F.Nonroot :=
  univ.filter (fun n => Sum.inl n ∈ S)

open Classical in
/-- The selected internal positions on one old edge. -/
noncomputable def blockSelection (S : Finset (F.psi c m).Nonroot) (e : F.Edge) : Finset (Fin m) :=
  univ.filter (fun i => Sum.inr (e, i) ∈ S)

open Classical in
/-- Selection viewed along the entire subdivided edge, including old endpoints. -/
def pathSelection (S : Finset (F.psi c m).Nonroot) (e : F.Edge) : Fin (m + 2) → Prop :=
  fun j => (F.psi c m).Selected S (F.subIntoPsi c m (F.ends.chainVertex m e j))

open Classical in
/-- The incident path-edge positions in one internal block. -/
noncomputable def pathIncidents (S : Finset (F.psi c m).Nonroot) (e : F.Edge) :
    Finset (Fin (m + 1)) := PathCounting.incidentSteps m (F.pathSelection c m S e)

open Classical in
@[simp] theorem mem_oldSelection (S : Finset (F.psi c m).Nonroot) (n : F.Nonroot) :
    n ∈ F.oldSelection c m S ↔ Sum.inl n ∈ S := by simp [oldSelection]

open Classical in
@[simp] theorem mem_blockSelection (S : Finset (F.psi c m).Nonroot) (e : F.Edge) (i : Fin m) :
    i ∈ F.blockSelection c m S e ↔ Sum.inr (e, i) ∈ S := by simp [blockSelection]

open Classical in
theorem selected_sub_old (S : Finset (F.psi c m).Nonroot) (v : F.Vertex) :
    (F.psi c m).Selected S (F.subIntoPsi c m (.inl v)) ↔
      F.Selected (F.oldSelection c m S) v := by
  cases v <;> simp [Selected]

open Classical in
@[simp] theorem pathSelection_zero (S : Finset (F.psi c m).Nonroot) (e : F.Edge) :
    F.pathSelection c m S e 0 ↔ F.Selected (F.oldSelection c m S) (F.ends.left e) := by
  simp only [pathSelection, Incidence.chainVertex_zero, selected_sub_old]

open Classical in
@[simp] theorem pathSelection_last (S : Finset (F.psi c m).Nonroot) (e : F.Edge) :
    F.pathSelection c m S e (Fin.last (m + 1)) ↔
      F.Selected (F.oldSelection c m S) (F.ends.right e) := by
  simp only [pathSelection, Incidence.chainVertex_last, selected_sub_old]

open Classical in
@[simp] theorem selectedInternals_pathSelection (S : Finset (F.psi c m).Nonroot) (e : F.Edge) :
    PathCounting.selectedInternals m (F.pathSelection c m S e) = F.blockSelection c m S e := by
  ext i
  simp [PathCounting.selectedInternals, PathCounting.internalPos, pathSelection, Selected,
    Incidence.chainVertex_internal]

open Classical in
@[simp] theorem apex_incident_iff (S : Finset (F.psi c m).Nonroot) (n : F.Nonroot) :
    Sum.inl n ∈ (F.psi c m).incidentEdges S ↔ Sum.inl n ∈ S := by
  rw [(F.psi c m).mem_incidentEdges S (.inl n)]
  change (False ∨ Sum.inl n ∈ S) ↔ Sum.inl n ∈ S
  simp only [false_or]

open Classical in
@[simp] theorem path_incident_iff (S : Finset (F.psi c m).Nonroot)
    (e : F.Edge) (i : Fin (m + 1)) :
    Sum.inr (e, i) ∈ (F.psi c m).incidentEdges S ↔ i ∈ F.pathIncidents c m S e := by
  rw [(F.psi c m).mem_incidentEdges S (.inr (e, i))]
  simp only [pathIncidents, PathCounting.incidentSteps, mem_filter,
    mem_univ, true_and, pathSelection, Incidence.chainVertex_castSucc, Incidence.chainVertex_succ]
  rfl

open Classical in
/-- Count all selected nonroots by their disjoint old and internal parts. -/
theorem card_selection (S : Finset (F.psi c m).Nonroot) :
    S.card = (F.oldSelection c m S).card + ∑ e, (F.blockSelection c m S e).card := by
  have hS : S.card = ∑ n : F.Nonroot ⊕ (F.Edge × Fin m), if n ∈ S then 1 else 0 := by
    simp
  rw [hS, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [oldSelection, blockSelection, card_filter]
  congr 1
  · apply sum_congr rfl
    intro n _
    by_cases h : (Sum.inl n : F.PsiNonroot m) ∈ S <;> simp [h]
  · apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro i _
    by_cases h : (Sum.inr (e, i) : F.PsiNonroot m) ∈ S <;> simp [h]

open Classical in
/-- Count incident edges: one apex edge per selected old vertex, plus the
incident edge positions on each subdivided old edge. -/
theorem card_psi_incident (S : Finset (F.psi c m).Nonroot) :
    ((F.psi c m).incidentEdges S).card =
      (F.oldSelection c m S).card + ∑ e, (F.pathIncidents c m S e).card := by
  have hS : ((F.psi c m).incidentEdges S).card =
      ∑ e : F.Nonroot ⊕ (F.Edge × Fin (m + 1)),
        if e ∈ (F.psi c m).incidentEdges S then 1 else 0 := by simp
  rw [hS, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [apex_incident_iff, path_incident_iff]
  congr 1
  · rw [oldSelection, card_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : (Sum.inl n : F.PsiNonroot m) ∈ S <;> simp [h]
  · apply sum_congr rfl
    intro e _
    simp

open Classical in
/-- Per-old-edge integral charge, with no unproved path-minimization hypothesis. -/
theorem psi_edge_charge (S : Finset (F.psi c m).Nonroot) (e : F.Edge) :
    (F.a + (m + 1) * F.b) * (F.blockSelection c m S e).card +
      F.a * (if e ∈ F.incidentEdges (F.oldSelection c m S) then 1 else 0) ≤
        (F.a + m * F.b) * (F.pathIncidents c m S e).card := by
  simpa only [selectedInternals_pathSelection, pathSelection_zero, pathSelection_last,
    mem_incidentEdges, pathIncidents] using
      PathCounting.fin_charge F.a F.b m (F.pathSelection c m S e)

open Classical in
/-- Sum the local charges without dividing by a density denominator. -/
theorem psi_total_charge (S : Finset (F.psi c m).Nonroot) :
    (F.a + (m + 1) * F.b) * (∑ e, (F.blockSelection c m S e).card) +
      F.a * (F.incidentEdges (F.oldSelection c m S)).card ≤
        (F.a + m * F.b) * (∑ e, (F.pathIncidents c m S e).card) := by
  have h := sum_le_sum (s := (univ : Finset F.Edge)) (fun e _ => F.psi_edge_charge c m S e)
  simpa only [sum_add_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter,
    Nat.cast_id] using h

open Classical in
/-- **Ψ preserves incident-edge balancedness.**  The theorem even allows empty
root/nonroot types; admissibility is needed for the graph class, not this inequality. -/
theorem psi_balanced (hF : F.Balanced) : (F.psi c m).Balanced := by
  intro S
  have hcharge := F.psi_total_charge c m S
  have hold := hF (F.oldSelection c m S)
  rw [psi_a, psi_b, F.card_selection c m S, F.card_psi_incident c m S]
  nlinarith

open Classical in
/-- The structural and balance invariants are simultaneously preserved. -/
theorem psi_balanced_admissible (hF : F.Balanced) (hA : F.Admissible) :
    (F.psi c m).Balanced ∧ (F.psi c m).Admissible :=
  ⟨F.psi_balanced c m hF, F.psi_admissible c m hA⟩

end Erdos571.Rooted.Graph
