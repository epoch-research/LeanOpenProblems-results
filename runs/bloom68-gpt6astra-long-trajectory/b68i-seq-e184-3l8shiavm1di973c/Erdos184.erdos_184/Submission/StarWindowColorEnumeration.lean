import Submission.StarWindowColorMasks
import Submission.StarWindowReturnLoadChoice

/-!
# Literal enumeration bridge from finite ownership tables to the color law

Reindexing changes ONLY the finite list index. Original labels, walk syntax,
return edges, original owners, and endpoint/occurrence counts are preserved.
This supplies the concrete `Fin n` input to the constructed history color law.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn.Frozen
open StarWindowAtom StarWindowColor
variable {V I J H : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [Fintype J] [DecidableEq J] [DecidableEq H]
variable {G : SimpleGraph V} {S : Finset V} {home : V → Option H} {P : Partition G S}
variable (F : Frozen P home I)

def reindex (e : J → I) (he : Function.Injective e) : Frozen P home J where
  atom := F.atom ∘ e
  injective := F.injective.comp he
  returns := fun j => F.returns (e j)

@[simp] lemma reindex_paths (e : J → I) (he : Function.Injective e) (j : J) :
    (F.reindex e he).paths j = F.paths (e j) := by
  cases hr : F.returns (e j) <;> simp [paths, extension, reindex, Function.comp_def, hr]

@[simp] lemma reindex_returned (e : J → I) (he : Function.Injective e) (j : J) :
    (F.reindex e he).returned j = F.returned (e j) := by
  cases hr : F.returns (e j) <;> simp [returned, reindex, Function.comp_def, hr]

lemma reindex_fresh (e : J → I) (he : Function.Injective e) (hF : F.Fresh) : (F.reindex e he).Fresh := by
  intro i j hij
  have hf (j : J) : (F.reindex e he).fresh j = F.fresh (e j) := by
    cases hr : F.returns (e j) <;> simp [fresh, extension, reindex, Function.comp_def, hr]
  rw [hf i, hf j]
  exact hF (fun h => hij (he h))

/-- A fixed finite enumeration, no relabeling of any original graph vertex. -/
def enumerate : Frozen P home (Fin (Fintype.card I)) :=
  F.reindex (Fintype.equivFin I).symm (Fintype.equivFin I).symm.injective

lemma enumerate_fresh (hF : F.Fresh) : F.enumerate.Fresh := F.reindex_fresh _ _ hF

lemma filter_card_equiv (e : J ≃ I) (p : I → Prop) :
    (Finset.univ.filter fun j => p (e j)).card = (Finset.univ.filter p).card := by
  apply Finset.card_bij (fun j _ => e j)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro i _ j _ hij
    exact e.injective hij
  · intro i hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
    exact (Finset.mem_filter.mp hi).2

lemma reindex_endpointCount (e : J ≃ I) (v : V) :
    (F.reindex e e.injective).endpointCount Finset.univ v = F.endpointCount Finset.univ v := by
  unfold endpointCount
  simp only [reindex_paths]
  convert filter_card_equiv e (fun i => v ∈ (F.paths i).endpoints) using 1 <;> congr!

lemma reindex_edge_coverage (e : J ≃ I) (edge : Sym2 V) :
    (∃ j, edge ∈ ((F.reindex e e.injective).paths j).walk.edges) ↔ ∃ i, edge ∈ (F.paths i).walk.edges := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨e j, ?_⟩
    rw [F.reindex_paths e e.injective j] at hj
    exact hj
  · rintro ⟨i, hi⟩
    refine ⟨e.symm i, ?_⟩
    rw [F.reindex_paths e e.injective (e.symm i), e.apply_symm_apply]
    exact hi
end StarWindowReturn.Frozen

namespace StarWindowReturn.Frozen
open StarWindowAtom StarWindowColor
variable {V I J H : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [Fintype J] [DecidableEq J] [DecidableEq H]
variable {G : SimpleGraph V} {A S X : Finset V} {home : V → Option H}
variable {B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home)}
variable (F : Frozen B.partition home I)

lemma reindex_geometry (Q : Geometry G A S X home B F) (e : J → I) (he : Function.Injective e) :
    Geometry G A S X home B (F.reindex e he) where
  retained := fun j => Q.retained (e j)
  returned_iff := fun j => Q.returned_iff (e j)
  normal_rows := fun j R hr hk => Q.normal_rows (e j) R hr hk
  exceptional_rows := fun j R hr hk => Q.exceptional_rows (e j) R hr hk

lemma enumerate_geometry (Q : Geometry G A S X home B F) : Geometry G A S X home B F.enumerate :=
  F.reindex_geometry Q _ _

lemma reindex_normalCount (e : J ≃ I) (v : V) :
    (F.reindex e e.injective).returnedCount (F.reindex e e.injective).sharedList v =
      F.returnedCount F.sharedList v := by
  unfold returnedCount sharedList
  simp only [Finset.filter_filter, reindex_returned]
  convert filter_card_equiv e (fun i => kind G S X home (F.atom i).val = .normal ∧ v ∈ F.returned i) using 1 <;> congr!

lemma reindex_exceptionalCount (e : J ≃ I) (v : V) :
    (F.reindex e e.injective).returnedCount (F.reindex e e.injective).exceptionalList v =
      F.returnedCount F.exceptionalList v := by
  unfold returnedCount exceptionalList
  simp only [Finset.filter_filter, reindex_returned]
  convert filter_card_equiv e (fun i => kind G S X home (F.atom i).val = .exceptional ∧ v ∈ F.returned i) using 1 <;> congr!

lemma enumerate_normalCount (v : V) : F.enumerate.returnedCount F.enumerate.sharedList v = F.returnedCount F.sharedList v :=
  F.reindex_normalCount (Fintype.equivFin I).symm v

lemma enumerate_exceptionalCount (v : V) : F.enumerate.returnedCount F.enumerate.exceptionalList v = F.returnedCount F.exceptionalList v :=
  F.reindex_exceptionalCount (Fintype.equivFin I).symm v
end StarWindowReturn.Frozen
