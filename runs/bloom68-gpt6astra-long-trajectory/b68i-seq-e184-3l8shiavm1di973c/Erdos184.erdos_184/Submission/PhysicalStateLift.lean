import Submission.PhysicalWeightedFiltering

/-!
# Incidence extension without changing a physical forest

A state in a sub-incidence relation lifts to the original relation by keeping
its entire attachment table. The graph, components, chosen endpoints/walks,
used-helper weight, and original-data profile are unchanged. In particular
any selected-spoke price certificate is unchanged.

Input-neighbor `usedMass` depends on the incidence relation, NOT just the
table. No preservation of this quantity, or original-incidence endpoint
balance, is asserted here.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace PhysicalPathCover.State

variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]
variable {M : Matching T} {B B' : T → U → Prop}

/-- Extend available incidence, without adding or deleting any attachment. -/
def liftIncidence (s : State M B') (hsub : ∀ t u, B' t u → B t u) : State M B :=
  ⟨s.val, {
    pair := s.property.pair
    disjoint := s.property.disjoint
    incidence := fun u t ht => hsub t u (s.property.incidence u t ht)
    acyclic := s.property.acyclic
  }⟩

@[simp] lemma liftIncidence_val (s : State M B') (hsub : ∀ t u, B' t u → B t u) :
    (s.liftIncidence hsub).val = s.val := rfl

lemma liftIncidence_injective (hsub : ∀ t u, B' t u → B t u) :
    Function.Injective (fun s : State M B' => s.liftIncidence hsub) := by
  intro s s' h
  apply Subtype.ext
  exact congrArg (fun q : State M B => q.val) h

@[simp] lemma liftIncidence_graph (s : State M B') (hsub : ∀ t u, B' t u → B t u) :
    (s.liftIncidence hsub).graph = s.graph := rfl

@[simp] lemma liftIncidence_used (s : State M B') (hsub : ∀ t u, B' t u → B t u) :
    (s.liftIncidence hsub).used = s.used := rfl

@[simp] lemma liftIncidence_endpoints (s : State M B') (hsub : ∀ t u, B' t u → B t u) :
    (s.liftIncidence hsub).endpoints = s.endpoints := rfl

@[simp] lemma liftIncidence_endsOf (s : State M B') (hsub : ∀ t u, B' t u → B t u)
    (t : T) : (s.liftIncidence hsub).endsOf t = s.endsOf t := rfl

@[simp] lemma liftIncidence_path (s : State M B') (hsub : ∀ t u, B' t u → B t u)
    (t : T) : (s.liftIncidence hsub).path t = s.path t := rfl

@[simp] lemma liftIncidence_representatives (s : State M B')
    (hsub : ∀ t u, B' t u → B t u) :
    (s.liftIncidence hsub).representatives = s.representatives := rfl

@[simp] lemma liftIncidence_pathCount (s : State M B') (hsub : ∀ t u, B' t u → B t u) :
    (s.liftIncidence hsub).pathCount = s.pathCount := rfl

@[simp] lemma liftIncidence_terminalComponents (s : State M B')
    (hsub : ∀ t u, B' t u → B t u) :
    (s.liftIncidence hsub).terminalComponents = s.terminalComponents := rfl

@[simp] lemma liftIncidence_componentLeft (s : State M B')
    (hsub : ∀ t u, B' t u → B t u) (t : T) :
    (s.liftIncidence hsub).componentLeft t = s.componentLeft t := rfl

@[simp] lemma liftIncidence_componentRight (s : State M B')
    (hsub : ∀ t u, B' t u → B t u) (t : T) :
    (s.liftIncidence hsub).componentRight t = s.componentRight t := rfl

@[simp] lemma liftIncidence_componentWalk (s : State M B')
    (hsub : ∀ t u, B' t u → B t u) (t : T) :
    (s.liftIncidence hsub).componentWalk t = s.componentWalk t := rfl

@[simp] lemma liftIncidence_usedWeight (s : State M B')
    (hsub : ∀ t u, B' t u → B t u) (w : U → ℝ) :
    (s.liftIncidence hsub).usedWeight w = s.usedWeight w := rfl

@[simp] lemma liftIncidence_endpointProfile (s : State M B')
    (hsub : ∀ t u, B' t u → B t u) (L : T → ℝ) :
    (s.liftIncidence hsub).endpointProfile L = s.endpointProfile L := rfl

@[simp] lemma liftIncidence_scaledEndpointProfile (s : State M B')
    (hsub : ∀ t u, B' t u → B t u) (L : T → ℝ) (β : ℝ) :
    (s.liftIncidence hsub).scaledEndpointProfile L β = s.scaledEndpointProfile L β := rfl

/-- Any certificate about selected attachments, including a spoke-price
threshold, transfers literally; it need not hold on unselected incidences. -/
lemma liftIncidence_selected (s : State M B') (hsub : ∀ t u, B' t u → B t u)
    (P : T → U → Prop) (hP : ∀ u t, t ∈ s.val u → P t u) :
    ∀ u t, t ∈ (s.liftIncidence hsub).val u → P t u := hP

end PhysicalPathCover.State
