import Submission.StarWindowLocalComposite
import Submission.StarWindowReturnFamily
import Submission.StarWindowParityColor

/-!
# Whole-path colors and original-atom positivity for host assembly

This is a literal adapter from the Atoms/Color owner: whole support
properness produces the required vertex-disjoint systems. Positive length
is proved from the retained ORIGINAL atom edge, not added as an unproved
property of the returned path. Retained sublists keep original atom IDs.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowHost
open StarWindowLocal StarWindowColor StarWindowAtom StarWindowReturn
variable {V I C H : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [DecidableEq C] [DecidableEq H] {G : SimpleGraph V}

/-- A simple physical path is positive exactly when its endpoints differ. -/
def positiveOfPhysical (P : PhysicalPath G) (hp : ¬P.walk.Nil) : PositivePath G where
  first := P.first
  last := P.last
  walk := P.walk
  simple := P.simple
  distinct := fun h => hp (P.simple.nil_iff_eq.mpr h)

/-- Whole support properness, NOT endpoint-only properness, is the relevant
input. Each index remains the same original atom of this fixed color. -/
def properColorSystem (paths : I → PhysicalPath G) (color : I → C)
    (hproper : Proper paths color) (hpositive : ∀ i, ¬(paths i).walk.Nil) (c : C) :
    PathSystem G {i : I // color i = c} where
  path i := positiveOfPhysical (paths i.val) (hpositive i.val)
  disjoint := by
    intro i j hij v hv hw
    exact Finset.disjoint_left.mp (hproper i.val j.val
      (fun h => hij (Subtype.ext h)) (i.property.trans j.property.symm))
      (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hw)

/-- Parity repair selects whole atoms; it never deletes an internal edge of
one path or recolors an atom after the frozen palette was chosen. -/
def retainedColorSystem (paths : I → PhysicalPath G) (color : I → C)
    (hproper : Proper paths color) (hpositive : ∀ i, ¬(paths i).walk.Nil)
    (kept : Finset I) (c : C) : PathSystem G {i : I // i ∈ kept ∧ color i = c} :=
  (properColorSystem paths color hproper hpositive c).reindex
    (fun i => ⟨i.val, i.property.2⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun z : {i : I // color i = c} => z.val) h))

/-- Every literal atom has an original edge, independently of returns. -/
lemma atom_edges_nonempty (a : Shape V) : a.edges.Nonempty := by
  cases a <;> simp [Shape.edges, Shape.edgeList]

variable {S : Finset V} {home : V → Option H} {P : Partition G S}

/-- The Atoms owner's exact physical edge identity rules out a singleton
returned path. This discharges the extra positivity required by assembly. -/
lemma extended_not_nil {a : Shape V} (E : ExtendedAtom (G := G) (S := S) home a) :
    ¬E.path.walk.Nil := by
  obtain ⟨e, he⟩ := atom_edges_nonempty a
  have hp := E.original_edges_retained he
  intro hn
  have hz : E.path.walk.edges = [] := List.length_eq_zero_iff.mp
    ((Walk.length_edges _).trans hn.length_eq_zero)
  rw [hz] at hp
  exact List.not_mem_nil hp

lemma frozen_positive (F : Frozen P home I) (i : I) : ¬(F.paths i).walk.Nil :=
  extended_not_nil (F.extension i)

/-- No new positivity assumption is needed for the actual complete frozen
returned family. The existing proper-color output is the only color input. -/
def frozenColorSystem (F : Frozen P home I) (color : I → C)
    (hproper : Proper F.paths color) (c : C) : PathSystem G {i : I // color i = c} :=
  properColorSystem F.paths color hproper (frozen_positive F) c

/-- Exact original edge ownership is inherited by each colored path; no
returned or connector edge enters the original selected-star ledger. -/
lemma frozenColor_original_ownership (F : Frozen P home I) (color : I → C)
    (hproper : Proper F.paths color) (c : C) (i : {i : I // color i = c})
    (e : Sym2 V) (he : e ∈ originalEdges G S) :
    e ∈ ((frozenColorSystem F color hproper c).path i).walk.edges ↔ e ∈ (F.atom i.val).val.edges :=
  F.original_ownership e he i.val
end StarWindowHost
