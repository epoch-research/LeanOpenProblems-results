import Submission.HN.RimGeometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Topology.LocallyClosed

/-! # Finite, Borel root menus

For a fixed pair type, membership in the menu is an intersection of a closed
support condition at the root and an open ceiling condition on some unit
neighbor. In particular the existential over the rim requires no measurable
selection.
-/

open Set Filter
open scoped Topology

namespace HN.Rim

/-- The simultaneous closed supports of the labels of a menu item. -/
def supportMeet (P : Paint) (E : Finset Label) : Set ℂ := ⋂ i : E, P.F i

@[simp] theorem mem_supportMeet (P : Paint) (E : Finset Label) {x : ℂ} :
    x ∈ supportMeet P E ↔ E ⊆ P.labels x := by
  simp only [supportMeet, mem_iInter]
  exact ⟨fun h i hi ↦ (P.mem_labels _ i).2 (h ⟨i, hi⟩), fun h i ↦ (P.mem_labels _ i).1 (h i.2)⟩

theorem isClosed_supportMeet (P : Paint) (E : Finset Label) : IsClosed (supportMeet P E) :=
  isClosed_iInter fun i ↦ P.isClosed_F i

@[simp] theorem supportMeet_pair (P : Paint) (i j : Label) :
    supportMeet P {i,j} = P.F i ∩ P.F j := by
  ext x
  exact (mem_supportMeet P _).trans (by simp [Finset.insert_subset_iff])

theorem isOpen_ceilingLocus (P : Paint) (E : Finset Label) :
    IsOpen {x : ℂ | P.labels x ⊆ E} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact (P.ceiling_nhds x).mono fun _ hy ↦ hy.trans hx

theorem rootMenu_finite (P : Paint) (p : ℂ) : (rootMenu P p).Finite := Set.toFinite _

/-- The finite list of all exact root pair types, without repetition. -/
noncomputable def rootMenuFinset (P : Paint) (p : ℂ) : Finset (Finset Label) :=
  (rootMenu_finite P p).toFinset

@[simp] theorem mem_rootMenuFinset (P : Paint) (p : ℂ) (E : Finset Label) :
    E ∈ rootMenuFinset P p ↔ E ∈ rootMenu P p := Set.Finite.mem_toFinset _

@[simp] theorem coe_rootMenuFinset (P : Paint) (p : ℂ) :
    (rootMenuFinset P p : Set (Finset Label)) = rootMenu P p := (rootMenu_finite P p).coe_toFinset

/-- For a pair of root labels, finding an exact pair on the rim is equivalent
 to finding a rim site with that two-label ceiling. -/
theorem rootMenu_locus_pair (P : Paint) {E : Finset Label} (hE : E.card = 2) :
    {x : ℂ | E ∈ rootMenu P x} =
      supportMeet P E ∩ ⋃ a : Circle, (fun x ↦ site x a) ⁻¹' {y | P.labels y ⊆ E} := by
  ext x
  constructor
  · rintro ⟨_, hsub, ⟨a,ha⟩⟩
    refine ⟨(mem_supportMeet P _).mpr hsub, mem_iUnion.mpr ⟨a, ?_⟩⟩
    change P.labels (site x a) = E at ha
    show P.labels (site x a) ⊆ E
    rw [ha]
  · rintro ⟨hx, ha⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp ha
    have hsub := (mem_supportMeet P _).mp hx
    exact ⟨hE, hsub, a, exact_of_root_pair_ceiling P hE hsub ha⟩

theorem isLocallyClosed_rootMenu_mem (P : Paint) (E : Finset Label) :
    IsLocallyClosed {x : ℂ | E ∈ rootMenu P x} := by
  by_cases hE : E.card = 2
  · rw [rootMenu_locus_pair P hE, inter_comm]
    exact ⟨_, _, isOpen_iUnion (fun a ↦ (isOpen_ceilingLocus P E).preimage
      (continuous_id.add continuous_const : Continuous (fun x ↦ site x a))),
      isClosed_supportMeet P E, rfl⟩
  · have he : {x : ℂ | E ∈ rootMenu P x} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hE hx.1
    rw [he]
    exact isOpen_empty.isLocallyClosed

theorem measurableSet_rootMenu_mem (P : Paint) (E : Finset Label) :
    MeasurableSet {x : ℂ | E ∈ rootMenu P x} := by
  obtain ⟨U, C, hU, hC, he⟩ := isLocallyClosed_rootMenu_mem P E
  rw [he]
  exact hU.measurableSet.inter hC.measurableSet

/-- Every exact menu stratum is Borel, including the empty menu. -/
theorem measurableSet_rootMenu_eq (P : Paint) (M : Set (Finset Label)) :
    MeasurableSet {x : ℂ | rootMenu P x = M} := by
  have he : {x : ℂ | rootMenu P x = M} =
      ⋂ E : Finset Label, {x | E ∈ rootMenu P x ↔ E ∈ M} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, Set.ext_iff]
  rw [he]
  refine MeasurableSet.iInter fun E ↦ ?_
  by_cases h : E ∈ M
  · simpa only [h, iff_true] using measurableSet_rootMenu_mem P E
  · have he' : {x : ℂ | E ∈ rootMenu P x ↔ E ∈ M} = {x | E ∈ rootMenu P x}ᶜ := by
      ext x
      simp [h]
    rw [he']
    exact (measurableSet_rootMenu_mem P E).compl

/-- The whole root menu is a measurable map to the finite discrete menu space. -/
theorem measurable_rootMenu (P : Paint) :
    @Measurable ℂ (Set (Finset Label)) inferInstance ⊤ (rootMenu P) := by
  intro S _
  have he : rootMenu P ⁻¹' S = ⋃ M : S, {x : ℂ | rootMenu P x = M.val} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨M, hM⟩ ↦ hM.symm ▸ M.property⟩
  rw [he]
  exact MeasurableSet.iUnion fun M ↦ measurableSet_rootMenu_eq P M.val

end HN.Rim
