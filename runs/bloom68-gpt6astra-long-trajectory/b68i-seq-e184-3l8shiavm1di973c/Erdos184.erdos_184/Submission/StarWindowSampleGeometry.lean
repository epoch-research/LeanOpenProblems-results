import Submission.StarWindowColorPhysical
import Submission.StarWindowSourceOmissionInterface
import Submission.StarWindowPreprocessNumbers

/-! # Actual full-star core survivors on the original labels

The reference graph is the survivor of the PLANNING full-star core. It is not
the ambient induced graph, which could contain arbitrary helper/helper edges.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
open scoped BigOperators Classical
noncomputable section
namespace StarWindowPreprocess
open StarWindowAtom StarWindowAtom.Prepared StarWindowSource StarWindowColor
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {Ω P : Finset V} {h d t q a L : ℝ}
variable (Q : StarWindow.FullStarPreparation G Ω P h d t q a L)

abbrev Host := cores G Q
abbrev CoreVertex (i : Host G Q) := (↑i.val : Set V)
abbrev core (i : Host G Q) : SimpleGraph (CoreVertex G Q i) :=
  (StarWindow.fullStarGraph G Ω P).induce (↑i.val : Set V)
def coreSelected (z : V → Bool) (i : Host G Q) : Finset (CoreVertex G Q i) :=
  StarWindowPuncture.selected (fun v => z v.val)
abbrev RefVertex (z : V → Bool) (i : Host G Q) :=
  StarWindowPuncture.Survivor (coreSelected G Q z i)
abbrev reference (z : V → Bool) (i : Host G Q) : SimpleGraph (RefVertex G Q z i) :=
  StarWindowPuncture.survivorGraph (core G Q i) (coreSelected G Q z i)

/-- Old and surviving degrees at ambient labels; only hosted surviving labels
are passed to a routing/endpoint interface. -/
def oldDegree (v : V) : ℝ :=
  (internalRow (StarWindow.fullStarGraph G Ω P) (home G Q) v).card
def refDegree (z : V → Bool) (v : V) : ℝ :=
  ((internalRow (StarWindow.fullStarGraph G Ω P) (home G Q) v) \ selectedSet z).card

lemma core_host (i : Host G Q) (v : CoreVertex G Q i) : home G Q v.val = some i :=
  (coreHome_eq_some (cores_disjoint G Q) v.val i).mpr v.property
lemma host_iff (i : Host G Q) (v : V) : home G Q v = some i ↔ v ∈ i.val :=
  coreHome_eq_some (cores_disjoint G Q) v i
lemma host_order (i : Host G Q) : hostOrder (home G Q) i = i.val.card := by
  unfold hostOrder
  rw [hostVertices_coreHome (cores_disjoint G Q)]
lemma host_subset (i : Host G Q) : i.val ⊆ Ω :=
  Q.execution.cores_subset i.val (StarWindow.retainedCores_subset G P t _ i.property)
lemma anchors_subset : anchors G Q ⊆ P := StarWindow.anchors_subset_eligible G P t _
lemma anchors_support (hP : P ⊆ Ω) : anchors G Q ⊆ Ω := (anchors_subset G Q).trans hP
lemma anchors_closed (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) :
    ∀ v ∈ anchors G Q, ∀ w, G.Adj v w → w ∈ Ω :=
  fun v hv => hclosed v (anchors_subset G Q hv)
lemma host_sum : (∑ i : Host G Q, hostOrder (home G Q) i) ≤ Ω.card := by
  simp_rw [host_order G Q]
  have he : (∑ i : Host G Q, i.val.card) = ∑ U ∈ cores G Q, U.card :=
    Finset.sum_coe_sort (cores G Q) (fun U : Finset V => U.card)
  rw [he]
  exact Q.sum_order
lemma host_order_le (i : Host G Q) : hostOrder (home G Q) i ≤ Ω.card := by
  rw [host_order]
  exact Finset.card_le_card (host_subset G Q i)

lemma oldDegree_eq (i : Host G Q) (v : CoreVertex G Q i) :
    oldDegree G Q v.val = ((core G Q i).degree v : ℝ) := by
  unfold oldDegree
  rw [internalRow_coreHome (StarWindow.fullStarGraph G Ω P) (cores_disjoint G Q) v.property,
    StarWindow.degree_induce_eq_degreeWithin]
  congr 1
  unfold StarWindow.degreeWithin
  congr 1
  ext w
  simp [and_comm]

lemma ref_not_selected (z : V → Bool) (i : Host G Q) (v : RefVertex G Q z i) :
    v.val.val ∉ selectedSet z := by
  simpa only [selectedSet, coreSelected, StarWindowPuncture.selected, Finset.mem_filter,
    Finset.mem_univ, true_and] using v.property

lemma refDegree_eq (z : V → Bool) (i : Host G Q) (v : RefVertex G Q z i) :
    refDegree G Q z v.val.val = ((reference G Q z i).degree v : ℝ) := by
  unfold refDegree
  rw [internalRow_coreHome (StarWindow.fullStarGraph G Ω P) (cores_disjoint G Q) v.val.property]
  congr 1
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  apply Finset.card_bij (fun w _ => w.val.val)
  · intro w hw
    have ha : (StarWindow.fullStarGraph G Ω P).Adj v.val.val w.val.val :=
      ((reference G Q z i).mem_neighborFinset _ _).mp hw
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
      ⟨by simpa only [SimpleGraph.mem_neighborFinset] using ha, w.val.property⟩, ref_not_selected G Q z i w⟩
  · intro w _ u _ he
    exact Subtype.ext (Subtype.ext he)
  · intro w hw
    obtain ⟨hwrow, hwS⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hwa, hwU⟩ := Finset.mem_inter.mp hwrow
    let w' : CoreVertex G Q i := ⟨w, hwU⟩
    have hw' : w' ∉ coreSelected G Q z i := by
      simpa only [coreSelected, StarWindowPuncture.selected, selectedSet,
        Finset.mem_filter, Finset.mem_univ, true_and] using hwS
    refine ⟨⟨w', hw'⟩, ?_, rfl⟩
    have ha : (StarWindow.fullStarGraph G Ω P).Adj v.val.val w := by
      simpa only [SimpleGraph.mem_neighborFinset] using hwa
    exact ((reference G Q z i).mem_neighborFinset _ _).mpr ha

lemma internal_count_planning (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    (S : Finset V) (hS : S ⊆ anchors G Q) (v : V) :
    selectedCount S (internalRow G (home G Q) v) =
      selectedCount S (internalRow (StarWindow.fullStarGraph G Ω P) (home G Q) v) := by
  unfold selectedCount
  congr 1
  ext w
  simp only [Finset.mem_inter, mem_internalRow]
  constructor
  · rintro ⟨⟨ha, hh⟩, hw⟩
    exact ⟨⟨(StarWindow.fullStarGraph_adj_eligible G Ω P hP hclosed
      (anchors_subset G Q (hS hw))).mpr ha.symm |>.symm, hh⟩, hw⟩
  · rintro ⟨⟨ha, hh⟩, hw⟩
    exact ⟨⟨ha.1, hh⟩, hw⟩

lemma internal_row_empty_off_support {v : V} (hv : v ∉ Ω) :
    internalRow (StarWindow.fullStarGraph G Ω P) (home G Q) v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  exact hv ((mem_internalRow _ _ _ _).mp hw).1.2.1

/-- The old two definitions of external anchor rank coincide exactly. -/
lemma externalAnchors_eq (x : V) :
    StarWindowReturn.externalAnchors G (anchors G Q) (home G Q) x =
      StarWindow.externalAnchors G P t (cores G Q) x := by
  ext v
  rw [StarWindowReturn.mem_externalAnchors]
  constructor
  · rintro ⟨ha, hvA, hne⟩
    obtain ⟨U, hU, hv⟩ := Finset.mem_biUnion.mp hvA
    have hvU := StarWindow.goodEligible_subset G P t U hv
    have hvhome := (host_iff G Q ⟨U,hU⟩ v).mpr hvU
    refine Finset.mem_biUnion.mpr ⟨U, hU, Finset.mem_filter.mpr ⟨hv, ha, ?_⟩⟩
    intro hxU
    exact hne (hvhome.trans ((host_iff G Q ⟨U,hU⟩ x).mpr hxU).symm)
  · rintro hv
    obtain ⟨U,hU,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hvg,ha,hxU⟩ := Finset.mem_filter.mp hv
    have hvU := StarWindow.goodEligible_subset G P t U hvg
    refine ⟨ha, Finset.mem_biUnion.mpr ⟨U,hU,hvg⟩, ?_⟩
    intro he
    exact hxU ((host_iff G Q ⟨U,hU⟩ x).mp
      (he.symm.trans ((host_iff G Q ⟨U,hU⟩ v).mpr hvU)))

lemma external_order (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) (hq : 0 ≤ q)
    {x : V} (hx : x ∉ exceptions G Q) :
    ((StarWindowReturn.externalAnchors G (anchors G Q) (home G Q) x).card : ℝ) ≤ q := by
  by_cases hxΩ : x ∈ Ω
  · rw [externalAnchors_eq]
    exact le_of_not_gt (fun hh => hx (Finset.mem_filter.mpr ⟨hxΩ, hh⟩))
  · rw [StarWindowSource.externalAnchors_empty_outside G (anchors G Q) (home G Q) Ω
      (anchors_closed G Q hclosed) hxΩ, Finset.card_empty, Nat.cast_zero]
    exact hq

/-- Every endpoint interface uses the true core/survivor degrees. -/
theorem reference_degrees (z : V → Bool) (ht : t ≤ h / 2) (hd : 0 < d)
    (hhalf : ∀ i, StarWindowPuncture.Good (core G Q i) (coreSelected G Q z i) (a^2/(2*Ω.card)/2) (1/2))
    (i : Host G Q) (v : V) (hv : home G Q v = some i) (hs : v ∉ selectedSet z) :
    0 < refDegree G Q z v ∧ oldDegree G Q v ≤ 2 * refDegree G Q z v ∧
      d / 2 ≤ refDegree G Q z v ∧
      (v ∈ anchors G Q → h / 4 ≤ refDegree G Q z v) ∧
      refDegree G Q z v ≤ hostOrder (home G Q) i := by
  let v₀ : CoreVertex G Q i := ⟨v, (host_iff G Q i v).mp hv⟩
  have hs₀ : v₀ ∉ coreSelected G Q z i := by
    simpa only [selectedSet, coreSelected, StarWindowPuncture.selected,
      Finset.mem_filter, Finset.mem_univ, true_and] using hs
  let v₁ : RefVertex G Q z i := ⟨v₀, hs₀⟩
  have hh := (hhalf i).degree v₁
  have hm := Q.helper_minimum i.val i.property v₀
  have heH := oldDegree_eq G Q i v₀
  have heR := refDegree_eq G Q z i v₁
  change oldDegree G Q v = _ at heH
  change refDegree G Q z v = _ at heR
  have hmin : d / 2 ≤ refDegree G Q z v := by rw [heR]; linarith
  refine ⟨lt_of_lt_of_le (by linarith) hmin, ?_, hmin, ?_, ?_⟩
  · rw [heH,heR]
    linarith
  · intro hvA
    obtain ⟨U,hU,hvG⟩ := Finset.mem_biUnion.mp hvA
    have hvU := StarWindow.goodEligible_subset G P t U hvG
    have hhU := (host_iff G Q ⟨U,hU⟩ v).mpr hvU
    have hei : U = i.val := congrArg Subtype.val (Option.some.inj (hhU.symm.trans hv))
    subst U
    have ha := (Q.anchor_bounds i.val i.property v hvG).2.1
    have he := StarWindow.degree_induce_eq_degreeWithin (StarWindow.fullStarGraph G Ω P) i.val v₀
    rw [heR]
    change (core G Q i).degree v₀ = _ at he
    rw [← he] at ha
    linarith
  · unfold refDegree
    have hsub : internalRow (StarWindow.fullStarGraph G Ω P) (home G Q) v \ selectedSet z ⊆
        hostVertices (home G Q) i := by
      intro w hw
      have hh := ((mem_internalRow _ _ _ _).mp (Finset.mem_sdiff.mp hw).1).2
      simp only [hostVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hh.trans hv
    exact_mod_cast Finset.card_le_card hsub
end StarWindowPreprocess
