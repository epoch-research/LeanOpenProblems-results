import Submission.StarWindowPackingCompletion
import Submission.StarWindowIteration

/-!
# Unconditional fixed-cutoff physical LSMW consumer

The cutoff is fixed before the graph, its vertex universe, the real scale,
all preprocessing, and every host history. The exported proposition is the
UNCHANGED `StarWindowIteration.FixedStarPacking`. No original problem file,
axiom, admitted theorem, or supplied packing proposition is imported or used.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
universe u
namespace StarWindowConsumer
open SimpleGraph PhysicalGraph StarWindowPreprocess StarWindowCutoff

/-- The closed original star forces the lower order-window inequality.
This is derived from actual ambient neighbors, without an upper-degree or
connectedness hypothesis on the ambient graph. -/
lemma order_lower {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Ω P : Finset V} {h : ℝ}
    (hPne : P.Nonempty) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    (hdegree : ∀ v ∈ P, h ≤ (G.degree v : ℝ)) : h + 1 ≤ (Ω.card : ℝ) := by
  obtain ⟨v,hv⟩ := hPne
  have hs : insert v (G.neighborFinset v) ⊆ Ω := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hP hv
    · exact hclosed v hv w ((G.mem_neighborFinset v w).mp hw)
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp),SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hc' : (G.degree v : ℝ) + 1 ≤ Ω.card := by exact_mod_cast hc
  linarith [hdegree v hv]

/-- GENUINE unconditional packing at the once-fixed Cutoff owner's constant.
All preprocessing, parity, FREE, physical schedule, actual local kernels,
final cross-color disjointness and exact ambient completion are constructed. -/
theorem fixedStarPacking : StarWindowIteration.FixedStarPacking.{u} StarWindowCutoff.fixedCutoff := by
  classical
  intro V _ _ G Ω P h heven hPne hP hclosed hdensity hdegree hcut hwindow
  have hlo := order_lower G hPne hP hclosed hdegree
  let S := scaleData Ω.card h
  let gates : Gates S := gates_of_large Ω.card h hcut hlo hwindow
  obtain ⟨C⟩ := exists_candidate_from_experiment G Ω P S gates rfl hPne hP hclosed
    hdensity hdegree heven
  obtain ⟨F,hcycle,hdis,hcover,hbill⟩ := StarWindowPacking.candidate_packing C rfl heven
  refine ⟨F,C.S,C.selected_eligible,C.selected_nonempty,C.selected_proper,?_,hcycle,hdis,hcover,hbill⟩
  have hsize := C.selected_bounds.1
  change p * (Ω.card : ℝ) / 16 ≤ (C.S.card : ℝ) at hsize
  norm_num [p] at hsize ⊢
  linarith

/-- The required quantifier order, with NO packing assumption as an argument. -/
theorem exists_fixedStarPacking : ∃ CUTOFF : ℕ, StarWindowIteration.FixedStarPacking.{u} CUTOFF :=
  ⟨StarWindowCutoff.fixedCutoff,fixedStarPacking⟩

/-- Existing exact-proposition iteration now has its formerly missing input.
This uses no original target-file import and does not alter either Spec hole. -/
theorem target : PhysicalGraph.TargetProperty.{u} :=
  StarWindowIteration.target_of_exists_fixedStarPacking exists_fixedStarPacking
end StarWindowConsumer
