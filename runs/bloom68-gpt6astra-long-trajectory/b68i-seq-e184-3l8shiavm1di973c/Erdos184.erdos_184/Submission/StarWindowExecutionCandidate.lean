import Submission.StarWindowExecutionParity
import Submission.StarWindowExecutionPaths
import Submission.StarWindowPreprocess
import Submission.StarWindowHostColor

/-!
# Actual preprocessed candidate, parity repair, frozen physical geometry

All constructions use the one returned family and its fixed proper coloring.
Whole-color shadows are frozen after whole-atom omissions and never reduced
to only the cycles touched at a later visit.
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
open SimpleGraph StarWindowAtom StarWindowReturn StarWindowColor StarWindowPreprocess
open StarWindowLocal StarWindowHost StarWindowRouting StarWindowCutoff StarWindowParityColor
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {Ω P : Finset V} {D : ScaleData} {gates : Gates D}
variable (C : Candidate G Ω P D gates)

lemma hosts_nonempty : Nonempty C.Hosts := by
  obtain ⟨v,hv⟩ := C.selected_nonempty
  obtain ⟨i,_⟩ := StarWindowAtom.Prepared.anchor_hosted G C.preparation (C.selected_anchors hv)
  exact ⟨i⟩

def defaultHost : C.Hosts := Classical.choice (hosts_nonempty C)
def home (v : V) : C.Hosts := (StarWindowAtom.Prepared.home G C.preparation v).getD (defaultHost C)

lemma home_of_hosted {v : V} {i : C.Hosts}
    (hh : StarWindowAtom.Prepared.home G C.preparation v = some i) : home C v = i := by
  simp only [home,hh,Option.getD_some]

lemma home_reference (i : C.Hosts) (v : C.Ref i) : home C v.val.val = i :=
  home_of_hosted C (core_host G C.preparation i v.val)

def copy (i : C.Hosts) : GraphCopy (C.R i) G := ⟨C.referenceHom i,C.referenceHom_injective i⟩

lemma copy_verts (i : C.Hosts) (v : V) : v ∈ (copy C i).subgraph.verts ↔ ∃ w : C.Ref i, w.val.val = v := by
  constructor
  · rintro ⟨w,_,h⟩; exact ⟨w,h⟩
  · rintro ⟨w,rfl⟩; exact (copy C i).mem_subgraph w

lemma copies_disjoint : Pairwise fun i j : C.Hosts => Disjoint (copy C i).subgraph.verts (copy C j).subgraph.verts := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro v hi hj
  obtain ⟨a,ha⟩ := (copy_verts C i v).mp hi
  obtain ⟨b,hb⟩ := (copy_verts C j v).mp hj
  exact C.reference_copies_disjoint hij a b (ha.trans hb.symm)

lemma reference_unselected (i : C.Hosts) {v : V} (hv : v ∈ (copy C i).subgraph.verts) : v ∉ C.S := by
  obtain ⟨w,rfl⟩ := (copy_verts C i v).mp hv
  exact ref_not_selected G C.preparation C.sample i w

abbrev m := hostOrder (StarWindowAtom.Prepared.home G C.preparation)
abbrev Colors := C.returned.Colors
abbrev AtomIndex := Fin C.returned.size

def left (j : AtomIndex C) : C.Hosts := home C (C.paths j).first
def right (j : AtomIndex C) : C.Hosts := home C (C.paths j).last
def tau (j : AtomIndex C) : ℕ := (C.returned.family.atom j).val.tau

lemma tau_le (j : AtomIndex C) : tau C j ≤ 2 := by
  unfold tau
  cases (C.returned.family.atom j).val <;> simp [Shape.tau]

lemma private_end_hosts (j : AtomIndex C) (i : C.Hosts) (c : Fin (16 * m C i))
    (hc : C.color j = .inl ⟨i,c⟩) : left C j = i ∧ right C j = i := by
  have hb : C.returned.family.block j = some i := by
    have h := (mem_palette _ _ _ _).mp (C.palette j)
    simpa only [hc,labelBlock] using h.symm
  have hi : j ∈ C.returned.family.privateList i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  constructor
  · exact home_of_hosted C (C.returned.family.private_endpoints C.returned.geometry hi (by simp [PhysicalPath.endpoints]))
  · exact home_of_hosted C (C.returned.family.private_endpoints C.returned.geometry hi (by simp [PhysicalPath.endpoints]))

/-- A fixed finite parity table constructed from the ACTUAL proper path colors. -/
def parity : ParityRepair (m C) D.q C.color (left C) (right C) (tau C) :=
  Classical.choice (exists_parityRepair (m C) D.q C.color (left C) (right C) (tau C) (tau_le C))

abbrev kept := (parity C).kept
abbrev ColorIndex (c : Colors C) := {j : AtomIndex C // j ∈ kept C ∧ C.color j = c}

def paths (c : Colors C) : PathSystem G (ColorIndex C c) :=
  retainedColorSystem C.returned.family.paths C.color C.proper
    (frozen_positive C.returned.family) (kept C) c

def terminals (i : C.Hosts) (c : Colors C) : Finset (C.Ref i) :=
  StarWindowDiet.terminals C.returned.family (refEmbedding G C.preparation C.sample i) (kept C) C.color c

def shadows (i : C.Hosts) (c : Colors C) : Finset (C.Ref i) :=
  StarWindowDiet.shadows C.returned.family (refEmbedding G C.preparation C.sample i) (kept C) C.color c

lemma terminal_mem (i : C.Hosts) (c : Colors C) (v : C.Ref i) :
    v ∈ terminals C i c ↔ ∃ j : ColorIndex C c, ∃ b, (paths C c).endpoint j b = v.val.val := by
  constructor
  · intro hv
    obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hv
    have hj' := Finset.mem_filter.mp hj
    have hv' := (StarWindowDiet.mem_atomTerminals _ _ _ _).mp hv
    rcases Finset.mem_insert.mp hv' with hv' | hv'
    · exact ⟨⟨j,hj'⟩,false,hv'.symm⟩
    · exact ⟨⟨j,hj'⟩,true,(Finset.mem_singleton.mp hv').symm⟩
  · rintro ⟨j,b,hj⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨j.val,Finset.mem_filter.mpr j.property,?_⟩
    apply (StarWindowDiet.mem_atomTerminals _ _ _ _).mpr
    cases b
    · exact Finset.mem_insert.mpr (Or.inl hj.symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hj.symm))

lemma endpoint_hosted (c : Colors C) (j : ColorIndex C c) (b : Bool) :
    ∃ i : C.Hosts, StarWindowAtom.Prepared.home G C.preparation ((paths C c).endpoint j b) = some i := by
  apply C.endpoints_hosted j.val
  cases b <;> simp [paths,retainedColorSystem,properColorSystem,PathSystem.reindex,
    positiveOfPhysical,PathSystem.endpoint,PhysicalPath.endpoints]

lemma endpoint_unselected (c : Colors C) (j : ColorIndex C c) (b : Bool) :
    (paths C c).endpoint j b ∉ C.S := by
  apply fun hs => Finset.disjoint_left.mp (C.returned.family.endpoints_unselected j.val) _ hs
  cases b <;> simp [paths,retainedColorSystem,properColorSystem,PathSystem.reindex,
    positiveOfPhysical,PathSystem.endpoint,PhysicalPath.endpoints]

/-- The actual reference terminal image is EXACTLY the retained host endpoint
set. Neither old ports nor shadow-only cycle vertices become terminals. -/
lemma terminal_image (i : C.Hosts) (c : Colors C) :
    (terminals C i c).image (copy C i).hom = hostTerminals (paths C c) (home C) Finset.univ i := by
  ext v
  rw [hostTerminals_mem]
  constructor
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,b,hj⟩ := (terminal_mem C i c w).mp hw
    exact ⟨j,Finset.mem_univ _,b,by rw [hj]; exact home_reference C i w,hj⟩
  · rintro ⟨j,_,b,hhost,hj⟩
    obtain ⟨k,hk⟩ := endpoint_hosted C c j b
    have hki : k = i := (home_of_hosted C hk).symm.trans hhost
    subst k
    let w := C.refOfLabel i ((paths C c).endpoint j b) hk (endpoint_unselected C c j b)
    exact Finset.mem_image.mpr ⟨w,(terminal_mem C i c w).mpr ⟨j,b,rfl⟩,hj⟩

lemma retained_degree (c : Colors C) (i : C.Hosts) :
    degree (fun j => home C ((paths C c).path j).first)
      (fun j => home C ((paths C c).path j).last) Finset.univ i =
      degree (left C) (right C) ((parity C).retained c) i := by
  symm
  apply Finset.sum_subtype ((parity C).retained c)
  intro j
  exact Finset.mem_filter

/-- Every host/color FREE call now has a PROVED even actual terminal set. -/
theorem terminals_even (i : C.Hosts) (c : Colors C) : Even (terminals C i c).card := by
  have he := (parity C).retained_even (private_end_hosts C) c i
  have hc : (terminals C i c).card =
      (hostTerminals (paths C c) (home C) Finset.univ i).card := by
    rw [← terminal_image C i c, Finset.card_image_of_injective _ (copy C i).injective]
  rw [hc,hostTerminals_card,retained_degree C c i]
  exact he

lemma diet (i : C.Hosts) (c : Colors C) (hc : c ∈ active (m C) D.q i) :
    StarWindowDiet.Control (C.R i) (terminals C i c) (shadows C i c) :=
  C.after_whole_atom_omission (kept C) i c hc

/-- Full retained whole-color mask, including later untouched cycles. -/
lemma mandatory_mask (i : C.Hosts) (c : Colors C) (j : ColorIndex C c) (v : C.Ref i)
    (hv : v.val.val ∈ ((paths C c).path j).walk.support) :
    v ∈ terminals C i c ∪ shadows C i c := by
  have hs : v.val.val ∈ (C.paths j.val).support := List.mem_toFinset.mpr hv
  rw [C.returned.family.support_roles] at hs
  rcases Finset.mem_union.mp hs with hs | hs
  · rcases Finset.mem_union.mp hs with hs | hs
    · exact (ref_not_selected G C.preparation C.sample i v
        ((C.returned.family.atom j.val).val.centers_selected
          (C.originalAtoms.partition.valid _ (C.returned.family.atom j.val).property) hs)).elim
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨j.val,Finset.mem_filter.mpr j.property,
        (StarWindowDiet.mem_atomShadows _ _ _ _).mpr hs⟩
  · apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨j.val,Finset.mem_filter.mpr j.property,
      (StarWindowDiet.mem_atomTerminals _ _ _ _).mpr hs⟩

lemma mandatory_avoids (i : C.Hosts) (c : Colors C) (j : ColorIndex C c) (e : Sym2 V)
    (he : e ∈ ((paths C c).path j).walk.edges) : e ∉ (copy C i).subgraph.edgeSet := by
  intro hr
  induction e using Sym2.ind with | _ a b =>
    obtain ⟨x,y,hxy,hx,hy⟩ := hr
    simp only [Prod.fst,Prod.snd] at hx hy
    rw [← hx, ← hy] at he
    exact C.paths_avoid_reference j.val i x y he

lemma inactive_no_endpoints (i : C.Hosts) (c : Colors C) (hc : c ∉ active (m C) D.q i) :
    terminals C i c = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨j,b,hj⟩ := (terminal_mem C i c v).mp hv
  cases c with
  | inr c => exact hc (shared_active _ _ _ _)
  | inl c =>
    rcases c with ⟨k,c⟩
    have hk := private_end_hosts C j.val k c j.property.2
    have hh : home C ((paths C (.inl ⟨k,c⟩)).endpoint j b) = k := by
      cases b
      · exact hk.1
      · exact hk.2
    rw [hj, home_reference C i v] at hh
    exact hc ((private_active_iff _ _ _ _ _).mpr hh.symm)

lemma localData (hN : Ω.card = D.N) (i : C.Hosts) (c : Colors C)
    (hc : c ∈ active (m C) D.q i) (J : SimpleGraph (C.Ref i))
    (hJ : ∀ f, StarWindow.energy J f ≤ (1/8 : ℝ) * StarWindow.energy (C.R i) f) :
    LocalData (C.R i) J (terminals C i c) (shadows C i c)
      D.N D.dStar D.lambdaStar D.g D.kStar := by
  apply localData_of_cutoff (C.R i) J gates _ _ (C.reference_connected i)
    (by exact_mod_cast reference_order G C.preparation hN C.sample i)
    (C.reference_minimum i) (C.reference_gap i)
    (diet C i c hc).disjoint (diet C i c hc).row (diet C i c hc).spectral
    (diet C i c hc).column hJ
end StarWindowExecution.Prepared
