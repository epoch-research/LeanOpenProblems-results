import Submission.StarWindowClosureLaw
import Submission.StarWindowFreeLaw

/-!
# Stable host and matrix adapters of the constructed local laws

All matrix controls are pointwise, after replacing only zero-mass outcomes by
the zero graph. This changes no marginal and performs no success conditioning.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowRouting
open SimpleGraph PhysicalGraph StarWindowLocal StarWindowHost StarWindowBridgeSchedule
open StarWindow StarWindowMatrix StarWindowGraphMatrix
variable {V A I : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype I]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {G : SimpleGraph A} [DecidableRel G.Adj]
variable {T D : Finset V} {N d gamma g : ℝ} {k : ℕ}
variable {C : GraphCopy R G} {P : PathSystem G I}

namespace GraphCopy
/-- Canonical copy from an actual active ambient subgraph. -/
def ofSubgraph (S : G.Subgraph) : GraphCopy S.coe G := ⟨S.hom, Subgraph.hom_injective⟩
@[simp] lemma ofSubgraph_subgraph (S : G.Subgraph) : (ofSubgraph S).subgraph = S :=
  Subgraph.map_hom_top S

/-- Exact physical image of a reference-coordinate connector graph. -/
def edgeImage (C : GraphCopy R G) (K : SimpleGraph V) : Set (Sym2 A) :=
  {e | ∃ a b, K.Adj a b ∧ e = s(C.hom a, C.hom b)}
end GraphCopy

namespace ClosureValid
variable {o : ClosureOutcome G V} (ho : ClosureValid (J := J) C P D o)
include ho

lemma committed_avoidance {a b : V} (he : o.2.Adj a b) : ¬J.Adj a b := (ho.unused he).2
lemma reference_edges : C.edgeImage o.2 ⊆ C.subgraph.edgeSet := by
  rintro edge ⟨a,b,he,rfl⟩
  exact ⟨a,b,(ho.unused he).1,rfl,rfl⟩

/-- Actual host-replacement output, retaining exactly the new connector ledger. -/
def connectorCycle [Nonempty I] : ConnectorCycle P C.subgraph (D.image C.hom) where
  cycle := SelectiveScaffold.cycleWalk o.1 (ho.cycle inferInstance)
  edges := C.edgeImage o.2
  exact_edges := fun edge => (SelectiveScaffold.cycleWalk_edges o.1 (ho.cycle inferInstance) edge).trans
    (ho.exact_edges edge)
  new_vertices := by
    rintro edge ⟨a,b,he,rfl⟩ v hv
    rcases Sym2.mem_iff.mp hv with hv | hv
    · subst v
      exact ⟨C.mem_subgraph a, fun hd => (ho.avoids a b he).1 ((C.image_mem_iff D a).mp hd)⟩
    · subst v
      exact ⟨C.mem_subgraph b, fun hd => (ho.avoids a b he).2 ((C.image_mem_iff D b).mp hd)⟩

lemma connectorCycle_reference [Nonempty I] : ho.connectorCycle.edges ⊆ C.subgraph.edgeSet :=
  ho.reference_edges

/-- Mandatory outside material is never recharged as a new connector. -/
lemma connector_disjoint_outside [DecidableEq I]
    (O : StarWindowClosureLaw.Outside (T := T) (D := D) C P) (i : I) {edge : Sym2 A}
    (hold : edge ∈ (P.path i).walk.edges) : edge ∉ C.edgeImage o.2 := by
  intro hnew
  exact O.edges_avoid i edge hold (ho.reference_edges hnew)
end ClosureValid

namespace LocalLawAPI
variable (K : LocalLawAPI (J := J) C P T D N d g k)

/-- A proper pointwise connector observable for M6 at EVERY outcome. -/
def safeGraph (o : ClosureOutcome G V) : SimpleGraph V := sanitizeGraph K.law Prod.snd o

lemma safeGraph_supported {o : ClosureOutcome G V} (ho : 0 < K.law.weight o) : K.safeGraph o = o.2 :=
  if_pos ho

lemma safeGraph_le (o : ClosureOutcome G V) : K.safeGraph o ≤ R \ J := by
  by_cases ho : 0 < K.law.weight o
  · rw [K.safeGraph_supported ho]
    exact (K.supported o ho).unused
  · change (if 0 < K.law.weight o then o.2 else ⊥) ≤ _
    rw [if_neg ho]
    exact bot_le

lemma safeGraph_degree (o : ClosureOutcome G V) (v : V) : (K.safeGraph o).degree v ≤ 2 := by
  by_cases ho : 0 < K.law.weight o
  · rw [K.safeGraph_supported ho]
    exact (K.supported o ho).degree v
  · unfold safeGraph sanitizeGraph
    rw [if_neg ho]
    convert (show (⊥ : SimpleGraph V).degree v ≤ 2 from by simp) using 1 <;> congr!

lemma safeGraph_avoids (o : ClosureOutcome G V) {a b : V} (he : (K.safeGraph o).Adj a b) : a ∉ D ∧ b ∉ D := by
  by_cases ho : 0 < K.law.weight o
  · rw [K.safeGraph_supported ho] at he
    exact (K.supported o ho).avoids a b he
  · simp only [safeGraph, sanitizeGraph, if_neg ho, SimpleGraph.bot_adj] at he

lemma safeGraph_marginal (a b : V) (hab : R.Adj a b) :
    K.law.prob (fun o => (K.safeGraph o).Adj a b) ≤ edgeRate R T N d g k a b := by
  simp only [safeGraph]
  rw [sanitizeGraph_prob]
  exact K.marginal a b hab

/-- Whole-color 2/g PSD risk in the SAME unchanged original-reference gauge. -/
theorem safeGraph_risk (h : LocalData R J T D N d gamma g k) (o : ClosureOutcome G V) :
    (whitenedLaplacian R h.numbers.gamma_pos h.gap (K.safeGraph o)).PosSemidef ∧
      Loewner (whitenedLaplacian R h.numbers.gamma_pos h.gap (K.safeGraph o)) ((2 / g) • 1) :=
  ⟨StarWindowSweep.connector_psd _ R h.numbers.gamma_pos h.gap,
    StarWindowSweep.connector_window_risk _ R h.numbers.gamma_pos h.gap (K.safeGraph_degree o)
      h.numbers.g_pos (by linarith [h.numbers.gap])⟩

/-- The local edge envelope is a proved matrix mean bound, not an M6 input oracle. -/
theorem safeGraph_mean (h : LocalData R J T D N d gamma g k) :
    Loewner (StarWindowMatrix.matrixMean K.law (fun o =>
      whitenedLaplacian R h.numbers.gamma_pos h.gap (K.safeGraph o)))
      (StarWindowSweep.whitenedEnvelope R h.numbers.gamma_pos h.gap (edgeRate R T N d g k)) := by
  apply StarWindowSweep.matrixMean_whitened_le
  · exact fun a b _ => edgeRate_nonneg R T N d g k a b
  · exact fun o _ => (K.safeGraph_le o).trans (fun _ _ h => h.1)
  · exact K.safeGraph_marginal
end LocalLawAPI

/-- Physical edge union of a finite family of actual simple paths. -/
def freeGraph (o : FreeOutcome R) : SimpleGraph V where
  Adj a b := ∃ p ∈ o, s(a,b) ∈ p.2.2.val.edges
  symm := ⟨by intro a b h; simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨by rintro a ⟨p,_,hp⟩; exact (p.2.2.val.adj_of_mem_edges hp).ne rfl⟩

namespace FreeLawAPI
variable (K : FreeLawAPI (R := R) (J := J) T D N d g k)
def safeGraph (o : FreeOutcome R) : SimpleGraph V := sanitizeGraph K.law freeGraph o

lemma graph_eq_paths {o : FreeOutcome R} (ho : 0 < K.law.weight o) :
    freeGraph o = (K.supported o ho).pathSystem.graph := by
  ext a b
  exact ((K.supported o ho).pathSystem_edges a b).symm

lemma safeGraph_le (o : FreeOutcome R) : K.safeGraph o ≤ R \ J := by
  by_cases ho : 0 < K.law.weight o
  · intro a b he
    change (if 0 < K.law.weight o then freeGraph o else ⊥).Adj a b at he
    rw [if_pos ho] at he
    obtain ⟨p,hp,he⟩ := he
    exact ⟨p.2.2.val.adj_of_mem_edges he, (K.supported o ho).unused p hp a b he⟩
  · change (if 0 < K.law.weight o then freeGraph o else ⊥) ≤ _
    rw [if_neg ho]
    exact bot_le

lemma safeGraph_degree (o : FreeOutcome R) (v : V) : (K.safeGraph o).degree v ≤ 2 := by
  by_cases ho : 0 < K.law.weight o
  · unfold safeGraph sanitizeGraph
    rw [if_pos ho, K.graph_eq_paths ho]
    exact (K.supported o ho).pathSystem.degree_le_two v
  · unfold safeGraph sanitizeGraph
    rw [if_neg ho]
    convert (show (⊥ : SimpleGraph V).degree v ≤ 2 from by simp) using 1 <;> congr!

lemma safeGraph_marginal (a b : V) (hab : R.Adj a b) :
    K.law.prob (fun o => (K.safeGraph o).Adj a b) ≤ edgeRate R T N d g k a b := by
  simp only [safeGraph]
  rw [sanitizeGraph_prob]
  exact K.marginal a b hab

theorem safeGraph_risk (h : LocalData R J T D N d gamma g k) (o : FreeOutcome R) :
    (whitenedLaplacian R h.numbers.gamma_pos h.gap (K.safeGraph o)).PosSemidef ∧
      Loewner (whitenedLaplacian R h.numbers.gamma_pos h.gap (K.safeGraph o)) ((2 / g) • 1) :=
  ⟨StarWindowSweep.connector_psd _ R h.numbers.gamma_pos h.gap,
    StarWindowSweep.connector_window_risk _ R h.numbers.gamma_pos h.gap (K.safeGraph_degree o)
      h.numbers.g_pos (by linarith [h.numbers.gap])⟩
end FreeLawAPI
end StarWindowRouting
