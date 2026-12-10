import Submission.StarWindowAtomInterface
import Submission.StarWindowFiniteKernelUniform

/-!
# Stable whole-physical-path coloring interface

A conflict uses EVERY vertex of the literal walk, including old ports in
active or inactive cores. A mask contains the two original ports and the two
returned endpoints, not just the latter. The greedy uniform construction is
in `StarWindowColorGreedy`; this module exports only definitions and elementary
finite geometry, with no assumed probabilistic/routing law.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowColor
variable {V I C : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq C]

/-- A physical path on the ORIGINAL ambient labels. -/
structure PhysicalPath (G : SimpleGraph V) where
  first : V
  last : V
  walk : G.Walk first last
  simple : walk.IsPath

namespace PhysicalPath
variable {G : SimpleGraph V}
def support (P : PhysicalPath G) : Finset V := P.walk.support.toFinset
def endpoints (P : PhysicalPath G) : Finset V := {P.first, P.last}
lemma endpoints_subset (P : PhysicalPath G) : P.endpoints ⊆ P.support := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact List.mem_toFinset.mpr P.walk.start_mem_support
  · have he := Finset.mem_singleton.mp hv
    subst v
    exact List.mem_toFinset.mpr P.walk.end_mem_support
end PhysicalPath

/-- Properness of the WHOLE path, not endpoint-only properness. -/
def Proper {G : SimpleGraph V} (paths : I → PhysicalPath G) (color : I → C) : Prop :=
  ∀ i j, i ≠ j → color i = color j → Disjoint (paths i).support (paths j).support

/-- At most four original mask labels. Selected interiors are handled by the
initial puncture and do not get inserted into this mask. -/
def atomMask (U : Finset V) (oldLeft oldRight newLeft newRight : V) : Finset V :=
  U ∩ {oldLeft, oldRight, newLeft, newRight}

lemma atomMask_card_le_four (U : Finset V) (x y a b : V) : (atomMask U x y a b).card ≤ 4 := by
  calc
    _ ≤ ({x, y, a, b} : Finset V).card := Finset.card_le_card Finset.inter_subset_right
    _ ≤ 4 := by
      have h1 := Finset.card_insert_le x ({y, a, b} : Finset V)
      have h2 := Finset.card_insert_le y ({a, b} : Finset V)
      have h3 := Finset.card_insert_le a ({b} : Finset V)
      simp only [Finset.card_singleton] at h3
      omega

/-- A normal old port is a forbidden INTERIOR, not a returned endpoint. -/
def shadow (U : Finset V) (oldPorts returnedEndpoints : Finset V) : Finset V :=
  U ∩ (oldPorts \ returnedEndpoints)

lemma shadow_disjoint_endpoints (U oldPorts returnedEndpoints : Finset V) :
    Disjoint (shadow U oldPorts returnedEndpoints) returnedEndpoints := by
  apply Finset.disjoint_left.mpr
  intro v hv he
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 he

/-- Literal complete-list vertex occurrence, the input to mask concentration. -/
def occurrence [Fintype I] {G : SimpleGraph V} (paths : I → PhysicalPath G) (v : V) : ℕ :=
  (Finset.univ.filter fun i => v ∈ (paths i).support).card

end StarWindowColor
