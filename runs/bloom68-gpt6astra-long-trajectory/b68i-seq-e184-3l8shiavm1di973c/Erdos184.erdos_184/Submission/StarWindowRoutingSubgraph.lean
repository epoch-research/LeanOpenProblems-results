import Submission.StarWindowRoutingAdapters
import Submission.StarWindowRoutingNumbers
import Submission.StarWindowBridgeScheduleInvariants

/-! # Canonical ambient-subgraph entry point and empty-terminal regressions -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowClosureLaw
open SimpleGraph StarWindowRouting StarWindowLocal
variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
variable {G : SimpleGraph A} [DecidableRel G.Adj]

/-- Canonical local kernel on an ACTUAL active ambient reference subgraph. -/
def subgraphLaw (S : G.Subgraph) (J : SimpleGraph S.verts)
    (T D : Finset S.verts) {N d gamma g : ℝ} {k : ℕ} (P : PathSystem G I)
    (h : LocalData S.coe J T D N d gamma g k)
    (O : P.Outside S (T.image Subtype.val) (D.image Subtype.val)) :
    LocalLawAPI (J := J) (GraphCopy.ofSubgraph S) P T D N d g k := by
  apply localLaw (GraphCopy.ofSubgraph S) P h
  change P.Outside (GraphCopy.ofSubgraph S).subgraph _ _
  rw [GraphCopy.ofSubgraph_subgraph]
  exact O

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {T D : Finset V} {N d gamma g : ℝ} {k : ℕ}

/-- Empty reference terminals force empty mandatory material, by the exact
physical endpoint contract (not by an assumed path count). -/
theorem isEmpty_of_terminals (C : GraphCopy R G) (P : PathSystem G I)
    (O : Outside (T := T) (D := D) C P) (hT : T = ∅) : IsEmpty I := by
  refine ⟨fun i => ?_⟩
  have hm := endpoint_mem C P O (i,false)
  simpa only [hT, Finset.image_empty, Finset.notMem_empty] using hm

theorem empty_terminals_use_nothing (C : GraphCopy R G) (P : PathSystem G I)
    (h : LocalData R J T D N d gamma g k) (O : Outside (T := T) (D := D) C P)
    (hT : T = ∅) (o : ClosureOutcome G V) (ho : 0 < (localLaw C P h O).law.weight o) :
    o = (⊥,⊥) :=
  ((localLaw C P h O).supported o ho).empty (isEmpty_of_terminals C P O hT)

/-- Every mandatory path is retained in full, including other hosts' connectors. -/
theorem retains_mandatory (C : GraphCopy R G) (P : PathSystem G I)
    (h : LocalData R J T D N d gamma g k) (O : Outside (T := T) (D := D) C P)
    (o : ClosureOutcome G V) (ho : 0 < (localLaw C P h O).law.weight o)
    (i : I) {edge : Sym2 A} (he : edge ∈ (P.path i).walk.edges) : edge ∈ o.1.edgeSet :=
  ((localLaw C P h O).supported o ho).exact_edges edge |>.mpr (Or.inl ⟨i,he⟩)
end StarWindowClosureLaw

namespace StarWindowRouting.FreeValid
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {T D : Finset V} {o : FreeOutcome R}
lemma empty_of_terminals (ho : FreeValid (J := J) T D o) (hT : T = ∅) : o = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have ht := (ho.endpoints p.1).mp ⟨p,hp,Or.inl rfl⟩
  simpa only [hT, Finset.notMem_empty] using ht
end StarWindowRouting.FreeValid

namespace StarWindowRouting.FreeLawAPI
open SimpleGraph StarWindowBridgeSchedule StarWindow StarWindowMatrix StarWindowGraphMatrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {T D : Finset V} {N d gamma g : ℝ} {k : ℕ}
variable (K : FreeLawAPI (R := R) (J := J) T D N d g k)
lemma safeGraph_avoids (o : FreeOutcome R) {a b : V} (he : (K.safeGraph o).Adj a b) : a ∉ D ∧ b ∉ D := by
  by_cases ho : 0 < K.law.weight o
  · change (if 0 < K.law.weight o then freeGraph o else ⊥).Adj a b at he
    rw [if_pos ho] at he
    obtain ⟨p,hp,he⟩ := he
    exact ⟨(K.supported o ho).avoids p hp a (p.2.2.val.fst_mem_support_of_mem_edges he),
      (K.supported o ho).avoids p hp b (p.2.2.val.snd_mem_support_of_mem_edges he)⟩
  · simp only [safeGraph, sanitizeGraph, if_neg ho, SimpleGraph.bot_adj] at he

theorem safeGraph_mean (h : LocalData R J T D N d gamma g k) :
    Loewner (matrixMean K.law (fun o => whitenedLaplacian R h.numbers.gamma_pos h.gap (K.safeGraph o)))
      (StarWindowSweep.whitenedEnvelope R h.numbers.gamma_pos h.gap (edgeRate R T N d g k)) := by
  apply StarWindowSweep.matrixMean_whitened_le
  · exact fun a b _ => edgeRate_nonneg R T N d g k a b
  · exact fun o _ => (K.safeGraph_le o).trans (fun _ _ h => h.1)
  · exact K.safeGraph_marginal
end StarWindowRouting.FreeLawAPI
