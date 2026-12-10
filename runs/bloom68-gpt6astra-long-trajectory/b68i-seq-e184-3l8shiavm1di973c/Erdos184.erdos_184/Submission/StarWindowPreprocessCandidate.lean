import Submission.StarWindowDietSuccess
import Submission.StarWindowPreprocessOmission

/-! # Complete preprocessing candidate from raw full-star graph data

The output includes one actual original atom partition, one bounded returned
physical family frozen before its actual greedy-color draw, and one coloring
passing ALL diets. No routing, packing, reservoir, or ambient-deletion premise
occurs in the raw-input existence theorem.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowPreprocess
open StarWindowAtom StarWindowAtom.Prepared StarWindowSource StarWindowColor StarWindowReturn
open StarWindowSample StarWindowCutoff
variable {V:Type*} [Fintype V] [DecidableEq V]
variable (G:SimpleGraph V) [DecidableRel G.Adj] (Ω P:Finset V) (D:ScaleData)

/-- All proof fields below are OUTPUTS of `exists_candidate`. Neither these
fields nor any desired routing/packing certificate is an input of that theorem. -/
structure Candidate (T:Gates D) where
  preparation : StarWindow.ScaledFullStarPreparation G Ω P D.h StarWindow.plannedRetuning
  sample : V→Bool
  sample_positive : 0<(law (anchors G preparation)).weight sample
  passing : Passing G D preparation sample
  selected_eligible : selectedSet sample⊆P
  selected_nonempty : (selectedSet sample).Nonempty
  selected_proper : selectedSet sample≠Finset.univ
  selected_small : ((selectedSet sample).card:ℝ)<D.N
  returned : Returned G D preparation sample
  color : returned.ColorHistory
  color_positive : 0<(returned.colorLaw T.q_pos).weight color
  proper : Proper returned.family.paths color
  palette : ∀j,color j∈StarWindowColor.palette (hostOrder (home G preparation)) D.q (returned.family.block j)
  diets : returned.ColorPass color
  source_tariff : ∀i (v:RefVertex G preparation sample i),
    (returned.family.endpointCount Finset.univ v.val.val:ℝ)/(reference G preparation sample i).degree v≤5*p
  omission_bill : (returned.omissionBill:ℝ)≤1602*p*D.N
  incidence_identity :
    (∑v∈selectedSet sample,StarWindow.incidence (returned.atoms.partition.omittedEdges returned.omitted) v)=
      2*returned.omissionBill
  reference_minimum : ∀i (v:RefVertex G preparation sample i),
    D.dStar≤((reference G preparation sample i).degree v:ℝ)
  reference_gap : ∀i,StarWindow.HasGap (reference G preparation sample i) D.lambdaStar
  reference_connected : ∀i,(reference G preparation sample i).Connected

namespace Candidate
variable {G Ω P D} {T:Gates D} (C:Candidate G Ω P D T)
abbrev S : Finset V:=selectedSet C.sample
abbrev Hosts:=Host G C.preparation
abbrev Ref (i:C.Hosts):=RefVertex G C.preparation C.sample i
abbrev R (i:C.Hosts):SimpleGraph (C.Ref i):=reference G C.preparation C.sample i
abbrev originalAtoms := C.returned.atoms
abbrev paths := C.returned.family.paths
abbrev terminals (i:C.Hosts) (c:C.returned.Colors):=C.returned.terminals i C.color c
abbrev shadows (i:C.Hosts) (c:C.returned.Colors):=C.returned.shadows i C.color c

lemma selected_bounds : p*D.N/16≤(C.S.card:ℝ) ∧ (C.S.card:ℝ)≤2*p*D.N :=
  ⟨C.passing.size_lower,C.passing.size_upper⟩
lemma selected_anchors : C.S⊆anchors G C.preparation:=selected_subset _ C.sample C.sample_positive
lemma half_original_degree (i:C.Hosts) (v:C.Ref i) :
    (1/2:ℝ)*((core G C.preparation i).degree v.val:ℝ)≤((C.R i).degree v:ℝ) :=
  (C.passing.cores i).2.degree v

/-- The reference copy is injective but need not be ambient induced. -/
def referenceHom (i:C.Hosts) : C.R i →g G where
  toFun v:=v.val.val
  map_rel' h:=h.1
lemma referenceHom_injective (i:C.Hosts) : Function.Injective (C.referenceHom i) :=
  fun _ _ h=>Subtype.ext (Subtype.ext h)

lemma original_edge_owner {e:Sym2 V} (he:e∈originalEdges G C.S) :
    ∃!a:C.originalAtoms.partition.atoms,e∈a.val.edges := C.originalAtoms.partition.edge_owner he
lemma original_coverage (e:Sym2 V) (he:e∈originalEdges G C.S) :
    (∃j,e∈(C.paths j).walk.edges)↔e∉C.originalAtoms.partition.omittedEdges C.returned.omitted :=
  C.returned.original_coverage e he
lemma paths_edge_disjoint : Pairwise fun i j=>Disjoint (C.paths i).walk.edges.toFinset (C.paths j).walk.edges.toFinset :=
  C.returned.family.edge_disjoint C.returned.fresh
lemma paths_simple (j:Fin C.returned.size) : (C.paths j).walk.IsPath := (C.paths j).simple
lemma path_length (j:Fin C.returned.size) : (C.paths j).walk.support.length≤6 :=
  (C.returned.family.extension j).vertices_bound
lemma fresh_avoids_selected (j:Fin C.returned.size) (e:Sym2 V) (he:e∈C.returned.family.fresh j) :
    ∀v∈C.S,v∉e := (C.returned.family.extension j).fresh_avoids_selected e he
lemma fresh_avoids_references (j:Fin C.returned.size) (e:Sym2 V) (he:e∈C.returned.family.fresh j) :
    ¬InternalReferenceEdge (home G C.preparation) e :=
  (C.returned.family.extension j).fresh_outside_references e he

/-- Mandatory original atoms AND their fresh returns avoid every reference
supply. Later host concatenations need only active-reference avoidance. -/
lemma paths_avoid_reference (j:Fin C.returned.size) (i:C.Hosts) (v w:C.Ref i) :
    s(v.val.val,w.val.val)∉(C.paths j).walk.edges := by
  intro he
  have he':s(v.val.val,w.val.val)∈(C.returned.family.extension j).path.walk.edges.toFinset:=List.mem_toFinset.mpr he
  rw [(C.returned.family.extension j).edges_exact] at he'
  rcases Finset.mem_union.mp he' with ho|hf
  · obtain ⟨x,hx,hex⟩:=(C.returned.family.atom j).val.edge_meets_selected
      (C.originalAtoms.partition.valid _ (C.returned.family.atom j).property) ho
    rcases Sym2.mem_iff.mp hex with hv|hw
    · exact ref_not_selected G C.preparation C.sample i v (hv ▸ hx)
    · exact ref_not_selected G C.preparation C.sample i w (hw ▸ hx)
  · exact C.fresh_avoids_references j _ hf ⟨i,v.val.val,w.val.val,
      core_host G C.preparation i v.val,core_host G C.preparation i w.val,rfl⟩

/-- Every later whole-atom parity omission decreases the frozen whole-color
sets and hence all three diets, including shadows of untouched cycles. -/
lemma after_whole_atom_omission (J:Finset (Fin C.returned.size)) (i:C.Hosts) (c:C.returned.Colors)
    (hc:c∈active (hostOrder (home G C.preparation)) D.q i) :
    StarWindowDiet.Control (C.R i)
      (StarWindowDiet.terminals C.returned.family (refEmbedding G C.preparation C.sample i) J C.color c)
      (StarWindowDiet.shadows C.returned.family (refEmbedding G C.preparation C.sample i) J C.color c) :=
  StarWindowDiet.whole_atom_omission C.returned.family _ (Finset.subset_univ J) C.color c (C.diets i c hc)
end Candidate

/-- Raw finite even ambient graph → complete physical preprocessing candidate.
Ambient connectedness and helper upper-degree bounds are deliberately absent. -/
theorem exists_candidate (T:Gates D) (hN:Ω.card=D.N) (hPne:P.Nonempty) (hP:P⊆Ω)
    (hclosed:∀v∈P,∀w,G.Adj v w→w∈Ω) (hdensity:(Ω.card:ℝ)/4≤P.card)
    (hdegree:∀v∈P,D.h≤(G.degree v:ℝ)) (heven:PhysicalGraph.EvenGraph G) :
    Nonempty (Candidate G Ω P D T) := by
  letI:Nonempty V:=⟨hPne.choose⟩
  obtain ⟨Q⟩:=StarWindow.exists_retuned_fullStar_preparation G hPne hP hclosed
    (by linarith [T.h_two]) T.mass hdegree hdensity
  obtain ⟨z,hz,hpass⟩:=exists_passing_sample G D Q T hN hP hclosed
  obtain ⟨C⟩:=exists_returned G D Q T hN hP hclosed heven z hz hpass
  obtain ⟨color,hcolor,hproper,hpalette,hdiets⟩:=C.exists_diet_coloring T hN hP hclosed hz hpass
  have hsmall:((selectedSet z).card:ℝ)<D.N := by
    have hn:=N_pos T
    have hu:=hpass.size_upper
    norm_num [p] at hu
    linarith
  have hnonempty:(selectedSet z).Nonempty := by
    apply Finset.card_pos.mp
    have hpos:0<((selectedSet z).card:ℝ):=lt_of_lt_of_le (by positivity [p_pos,N_pos T]) hpass.size_lower
    exact_mod_cast hpos
  have hproperS:selectedSet z≠Finset.univ := by
    intro he
    have hs:((selectedSet z).card:ℝ)<Ω.card:=by simpa only [hN] using hsmall
    have hΩ:Ω.card≤(Finset.univ:Finset V).card:=Finset.card_le_card (Finset.subset_univ _)
    rw [he] at hs
    exact (not_lt_of_ge (by exact_mod_cast hΩ)) hs
  refine ⟨{
    preparation:=Q
    sample:=z
    sample_positive:=hz
    passing:=hpass
    selected_eligible:=(selected_subset _ z hz).trans (anchors_subset G Q)
    selected_nonempty:=hnonempty
    selected_proper:=hproperS
    selected_small:=hsmall
    returned:=C
    color:=color
    color_positive:=hcolor
    proper:=hproper
    palette:=hpalette
    diets:=hdiets
    source_tariff:=C.source_tariff T hN hP hclosed hz hpass
    omission_bill:=C.omission_bill hP hclosed hz hpass
    incidence_identity:=C.omission_incidence
    reference_minimum:=reference_minimum G Q hpass
    reference_gap:=reference_gap G Q hpass
    reference_connected:=?_ }⟩
  intro i
  letI:Nonempty (RefVertex G Q z i):=(hpass.cores i).2.nonempty
  exact (reference_gap G Q hpass i).connected (reference G Q z i) T.lambdaStar_pos
end StarWindowPreprocess
