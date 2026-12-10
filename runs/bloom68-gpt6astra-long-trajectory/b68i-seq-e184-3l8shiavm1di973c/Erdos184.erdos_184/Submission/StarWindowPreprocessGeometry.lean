import Submission.StarWindowPreprocessExistence

/-! # Direct consumer adapters for the complete preprocessing output

These statements require only the output candidate and its original Gates.
In particular, helper source bounds use actual core degrees; h/4 is asserted
only for actual good anchors. No ambient helper-degree upper bound is added.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowPreprocess.Candidate
open StarWindowAtom StarWindowAtom.Prepared StarWindowSource StarWindowColor StarWindowReturn
open StarWindowSample StarWindowCutoff
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {Ω P : Finset V} {D : ScaleData}
variable {T : Gates D} (C : Candidate G Ω P D T)

/-- The full frozen endpoint source, before any parity omissions. -/
lemma complete_source (v : V) :
    (C.returned.family.endpointCount Finset.univ v : ℝ) ≤
      2*p*oldDegree G C.preparation v + D.s +
        if v ∈ anchors G C.preparation then 2*D.Bret else 0 :=
  C.returned.family.complete_endpoint_source C.returned.geometry (Bret_nonneg T)
    (oldDegree G C.preparation) C.passing.scalar.internal C.returned.normal_load C.returned.exceptional_load v

lemma original_omission_rows : StarWindowSample.debt G D C.preparation C.sample ≤ 1600*p*D.N :=
  C.passing.omission_rows

/-- Original ambient external exposure of each anchor, from preparation. -/
lemma anchor_exposure {v : V} (hv : v ∈ anchors G C.preparation) :
    ((externalRow G (home G C.preparation) v).card : ℝ) ≤ D.t := by
  obtain ⟨U,hU,hv⟩ := Finset.mem_biUnion.mp hv
  have hvU := StarWindow.goodEligible_subset G P D.t U hv
  have he := externalRow_coreHome G (cores_disjoint G C.preparation) (U := ⟨U,hU⟩) hvU
  have hb := (C.preparation.anchor_bounds U hU v hv).1
  change ((externalRow G (coreHome (cores G C.preparation)) v).card : ℝ) ≤ D.t
  rw [he]
  convert hb using 1 <;> dsimp only [StarWindow.externalDegree,ScaleData.t] <;> congr!

lemma selected_exposure (v : V) (hv : v ∈ C.S) :
    ((externalRow G (home G C.preparation) v).card : ℝ) ≤ D.t := C.anchor_exposure (C.selected_anchors hv)

/-- h/4 uses the original good-anchor h-t bound AND actual survivor half-degree. -/
lemma anchor_reference_degree (i : C.Hosts) (v : C.Ref i) (hv : v.val.val ∈ anchors G C.preparation) :
    D.h/4 ≤ ((C.R i).degree v : ℝ) := by
  obtain ⟨U,hU,hvG⟩ := Finset.mem_biUnion.mp hv
  have hvU := StarWindow.goodEligible_subset G P D.t U hvG
  have hhU := (host_iff G C.preparation ⟨U,hU⟩ v.val.val).mpr hvU
  have heU : U = i.val := congrArg Subtype.val
    (Option.some.inj (hhU.symm.trans (core_host G C.preparation i v.val)))
  subst U
  have ha := (C.preparation.anchor_bounds i.val i.property v.val.val hvG).2.1
  have he := StarWindow.degree_induce_eq_degreeWithin
    (StarWindow.fullStarGraph G Ω P) i.val v.val
  change (core G C.preparation i).degree v.val = _ at he
  rw [←he] at ha
  change D.h - D.t ≤ ((core G C.preparation i).degree v.val : ℝ) at ha
  have hh := C.half_original_degree i v
  have ht := t_le_half T
  linarith

lemma returned_reference_degree (j : Fin C.returned.size) (i : C.Hosts) (v : C.Ref i)
    (hv : v.val.val ∈ C.returned.family.returned j) : D.h/4 ≤ ((C.R i).degree v : ℝ) :=
  C.anchor_reference_degree i v (C.returned.family.returned_anchors C.returned.geometry j hv)

lemma shared_endpoint_reference_degree (j : Fin C.returned.size) (hj : j ∈ C.returned.family.sharedList)
    (i : C.Hosts) (v : C.Ref i) (hv : v.val.val ∈ (C.paths j).endpoints) :
    D.h/4 ≤ ((C.R i).degree v : ℝ) := by
  have hk := (Finset.mem_filter.mp hj).2
  rw [C.returned.family.endpoints_eq_returned C.returned.geometry (by simp [hk])] at hv
  exact C.returned_reference_degree j i v hv

/-- Old normal ports are literal interiors, not endpoints charged a return tariff. -/
lemma normal_old_ports (j : Fin C.returned.size) (hj : j ∈ C.returned.family.sharedList) :
    C.returned.family.oldInteriors j = (C.returned.family.atom j).val.ports ∧
      Disjoint (C.returned.family.atom j).val.ports (C.paths j).endpoints := by
  have hk := (Finset.mem_filter.mp hj).2
  have hr := (C.returned.geometry.returned_iff j).mpr (by simp [hk])
  have he : C.returned.family.oldInteriors j = (C.returned.family.atom j).val.ports := by
    simp only [Frozen.oldInteriors,hr,if_true]
  exact ⟨he,he ▸ C.returned.family.oldInteriors_disjoint_endpoints j⟩

/-- A hosted unselected original label is represented in the actual subtype. -/
def refOfLabel (i : C.Hosts) (v : V) (hh : home G C.preparation v = some i) (hs : v ∉ C.S) : C.Ref i :=
  ⟨⟨v,(host_iff G C.preparation i v).mp hh⟩,by
    simpa only [S,coreSelected,StarWindowPuncture.selected,selectedSet,Finset.mem_filter,
      Finset.mem_univ,true_and] using hs⟩

lemma refOfLabel_ambient (i : C.Hosts) (v : V) (hh : home G C.preparation v = some i) (hs : v ∉ C.S) :
    C.referenceHom i (C.refOfLabel i v hh hs) = v := rfl

lemma reference_copies_disjoint {i j : C.Hosts} (hij : i ≠ j) (v : C.Ref i) (w : C.Ref j) :
    C.referenceHom i v ≠ C.referenceHom j w := by
  intro he
  change v.val.val = w.val.val at he
  have hv := core_host G C.preparation i v.val
  have hw := core_host G C.preparation j w.val
  exact hij (Option.some.inj (hv.symm.trans ((congrArg (home G C.preparation) he).trans hw)))

lemma endpoints_hosted (j : Fin C.returned.size) {v : V} (hv : v ∈ (C.paths j).endpoints) :
    ∃ i : C.Hosts, home G C.preparation v = some i := by
  cases hb : C.returned.family.block j with
  | none =>
    have hk := (C.returned.family.block_none_iff
      (fun _ hv => anchor_hosted G C.preparation (C.selected_anchors hv)) j).mp hb
    rw [C.returned.family.endpoints_eq_returned C.returned.geometry (by simp [hk])] at hv
    exact anchor_hosted G C.preparation (C.returned.family.returned_anchors C.returned.geometry j hv)
  | some i =>
    exact ⟨i,C.returned.family.private_endpoints C.returned.geometry
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩) hv⟩

/-- Every endpoint belongs to exactly one fixed reference copy. -/
lemma endpoints_in_reference (j : Fin C.returned.size) {v : V} (hv : v ∈ (C.paths j).endpoints) :
    ∃ i : C.Hosts, ∃ w : C.Ref i, C.referenceHom i w = v := by
  obtain ⟨i,hi⟩ := C.endpoints_hosted j hv
  have hs : v ∉ C.S := fun hs => Finset.disjoint_left.mp (C.returned.family.endpoints_unselected j) hv hs
  exact ⟨i,C.refOfLabel i v hi hs,rfl⟩

/-- Endpoint occurrence source bills also decrease under arbitrary whole-atom restrictions. -/
lemma endpoint_occurrences_after_omission (J : Finset (Fin C.returned.size)) (v : V) :
    C.returned.family.endpointCount J v ≤ C.returned.family.endpointCount Finset.univ v :=
  StarWindowDiet.endpoint_occurrence_mono C.returned.family (Finset.subset_univ J) v
end StarWindowPreprocess.Candidate
