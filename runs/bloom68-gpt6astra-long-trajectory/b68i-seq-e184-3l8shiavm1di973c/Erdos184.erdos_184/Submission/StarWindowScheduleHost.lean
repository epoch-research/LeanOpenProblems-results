import Submission.StarWindowScheduleRelease

/-!
# Complete host histories for an ACTUAL current configuration

The outside paths are frozen from the actual current cycles after releasing
all active-reference connectors. Every global color is enumerated once;
inactive private colors have empty outside systems and literal empty outputs.
The complete frozen source is charged once, without a palette reset.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowExecution.Prepared
open SimpleGraph StarWindow StarWindowPreprocess StarWindowLocal StarWindowHost
open StarWindowRouting StarWindowSweep StarWindowCutoff StarWindowParityColor StarWindowColor
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {Ω P : Finset V} {D : ScaleData} {gates : Gates D}
variable (C : Candidate G Ω P D gates)

def slotCount : ℕ := Fintype.card (Colors C)
def slot (j : ℕ) : Colors C :=
  if hj : j < slotCount C then (Fintype.equivFin (Colors C)).symm ⟨j,hj⟩
  else .inr ⟨0,gates.q_pos⟩

lemma slot_at (c : Colors C) : slot C (Fintype.equivFin (Colors C) c).val = c := by
  have hj : (Fintype.equivFin (Colors C) c).val < slotCount C := (Fintype.equivFin (Colors C) c).isLt
  rw [slot,dif_pos hj]
  exact (Fintype.equivFin (Colors C)).symm_apply_apply c

lemma slot_number (j : ℕ) (hj : j < slotCount C) :
    (Fintype.equivFin (Colors C) (slot C j)).val = j := by
  simp only [slot,dif_pos hj,Equiv.apply_symm_apply]

lemma slots_le (hN : Ω.card = D.N) : slotCount C ≤ D.Q := by
  have hsum := (host_sum G C.preparation).trans_eq hN
  change (∑ i : C.Hosts, m C i) ≤ D.N at hsum
  have he : slotCount C = 16 * (∑ i : C.Hosts, m C i) + D.q := label_card _ _
  rw [he]
  unfold ScaleData.Q
  omega

/-- Inactive colors require no local exclusion set because their outside
system is empty. Active colors keep the ENTIRE frozen retained shadow mask. -/
def visitShadows (i : C.Hosts) (c : Colors C) : Finset (C.Ref i) :=
  if c ∈ active (m C) D.q i then shadows C i c else ∅

lemma visit_diet (i : C.Hosts) (c : Colors C) :
    StarWindowDiet.Control (C.R i) (terminals C i c) (visitShadows C i c) := by
  by_cases hc : c ∈ active (m C) D.q i
  · simpa only [visitShadows,if_pos hc] using diet C i c hc
  · rw [visitShadows,if_neg hc,inactive_no_endpoints C i c hc]
    refine ⟨by simp,?_,?_,?_⟩
    · intro u; simp [StarWindowDiet.endpointColumn]
    · intro u
      simp only [Finset.empty_union,maskDegree,Finset.sum_empty]
      positivity
    · intro f
      simp only [Finset.empty_union,smoothedMask,starMask,Finset.sum_empty]
      exact mul_nonneg (by norm_num) (energy_nonneg _ f)

namespace Configuration
variable {C} (A : Configuration C)

lemma visit_outside (i : C.Hosts) (c : Colors C) :
    StarWindowClosureLaw.Outside (T := terminals C i c) (D := visitShadows C i c)
      (copy C i) (A.outsidePaths i c) := by
  by_cases hc : c ∈ active (m C) D.q i
  · simpa only [visitShadows,if_pos hc] using A.release_outside i c hc
  · letI := A.outside_empty_of_inactive i c hc
    refine ⟨A.release_terminal_set i c,?_,?_,?_,?_⟩
    · intro v hv
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
      exact (copy C i).mem_subgraph w
    · simp [inactive_no_endpoints C i c hc]
    · intro j; exact isEmptyElim j
    · intro j; exact isEmptyElim j

/-- The source certificate is inherited from every original endpoint of the
complete pre-parity candidate, not recomputed after a successful visit. -/
lemma complete_frozen_source (i : C.Hosts) (v : C.Ref i) :
    (frozenEndpointCount (Finset.range (slotCount C))
      (fun j => terminals C i (slot C j)) v : ℝ) / (C.R i).degree v ≤ 5 * p := by
  apply frozen_source_tariff (C.R i) (Finset.range (slotCount C))
    (fun j => terminals C i (slot C j)) Finset.univ
    (StarWindowDiet.atomTerminals C.returned.family (refEmbedding G C.preparation C.sample i))
    (fun j => (Fintype.equivFin (Colors C) (C.color j)).val)
  · intro j hj v hv
    obtain ⟨k,b,hk⟩ := (terminal_mem C i (slot C j) v).mp hv
    refine ⟨k.val,Finset.mem_univ _,?_,?_⟩
    · apply (StarWindowDiet.mem_atomTerminals _ _ _ _).mpr
      cases b
      · exact Finset.mem_insert.mpr (Or.inl hk.symm)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hk.symm))
    · rw [k.property.2,slot_number C j (Finset.mem_range.mp hj)]
  · intro w
    simpa only [StarWindowDiet.mem_atomTerminals,refEmbedding_apply,StarWindowReturn.Frozen.endpointCount] using C.source_tariff i w

/-- The actual kernel input is constructed from current owned cycles, not
supplied as a frozen-source or legal-history existence premise. -/
def frozenHost (hN : Ω.card = D.N) (i : C.Hosts) :
    FrozenHost (copy C i) D (slotCount C) (fun j => A.OutsideIndex i (slot C j)) where
  paths j := A.outsidePaths i (slot C j)
  terminals j := terminals C i (slot C j)
  shadows j := visitShadows C i (slot C j)
  gates := gates
  connected := C.reference_connected i
  order := reference_order G C.preparation hN C.sample i
  minimum := C.reference_minimum i
  gap := C.reference_gap i
  slots := slots_le C hN
  diet j _ := visit_diet C i (slot C j)
  outside j _ := A.visit_outside i (slot C j)
  source := complete_frozen_source i

/-- One successful COMPLETE actual host history is selected only AFTER M6.
Every returned graph avoids the union of earlier committed graphs; therefore
all output connector graphs are pairwise edge-disjoint in this reference. -/
theorem exists_host_outcomes (hN : Ω.card = D.N) (i : C.Hosts) :
    ∃ o : Colors C → ClosureOutcome G (C.Ref i),
      (∀ c, ClosureValid (J := (⊥ : SimpleGraph (C.Ref i))) (copy C i)
        (A.outsidePaths i c) (visitShadows C i c) (o c)) ∧
      (Pairwise fun c d => Disjoint (o c).2.edgeSet (o d).2.edgeSet) ∧
      (∀ c, c ∉ active (m C) D.q i → o c = (⊥,⊥)) := by
  let F := A.frozenHost hN i
  obtain ⟨h,_hp,_complete,_prefix,hvalid,hdis,_bound⟩ := F.exists_complete_physical
  let o : Colors C → ClosureOutcome G (C.Ref i) := fun c => h (Fintype.equivFin (Colors C) c)
  have hv (c : Colors C) : ClosureValid (J := (⊥ : SimpleGraph (C.Ref i))) (copy C i)
      (A.outsidePaths i c) (visitShadows C i c) (o c) := by
    have hc := hvalid (Fintype.equivFin (Colors C) c)
    dsimp only [F,frozenHost] at hc
    convert hc using 1 <;> congr! <;> exact (slot_at C c).symm
  refine ⟨o,hv,?_,?_⟩
  · intro c d hcd
    exact hdis (fun he => hcd ((Fintype.equivFin (Colors C)).injective he))
  · intro c hc
    exact (hv c).empty (A.outside_empty_of_inactive i c hc)
end Configuration
end StarWindowExecution.Prepared
