import Submission.StarWindowHostInitialization

/-!
# Endpoint-only component preservation in physical initialization

A connector joins endpoints in its own host. Consistent labels on the actual
path supports prove that an initial physical cycle cannot join two retained
endpoint-host components. A shadow's host is never used as a quotient edge.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph StarWindowLocal StarWindowSweep StarWindowHost
open scoped BigOperators Classical
noncomputable section
namespace StarWindowHost
variable {V I J H L : Type*} [Fintype V] {G : SimpleGraph V}

/-- Label shared physical vertices consistently; unused ambient labels get
`none`, so the empty-mandatory case requires no invented component. -/
def physicalLabel (paths : I → PositivePath G) (label : I → L) (v : V) : Option L :=
  if h : ∃ i, v ∈ (paths i).walk.support then some (label (Classical.choose h)) else none

lemma physicalLabel_on (paths : I → PositivePath G) (label : I → L)
    (hconsistent : ∀ i j v, v ∈ (paths i).walk.support → v ∈ (paths j).walk.support → label i = label j)
    (i : I) {v : V} (hv : v ∈ (paths i).walk.support) : physicalLabel paths label v = some (label i) := by
  rw [physicalLabel, dif_pos ⟨i, hv⟩]
  exact congrArg some (hconsistent _ i v (Classical.choose_spec (show ∃ j, v ∈ (paths j).walk.support from ⟨i, hv⟩)) hv)

lemma reachable_label {W : Type*} {K : SimpleGraph W} (label : W → L)
    (he : ∀ x y, K.Adj x y → label x = label y) {x y : W} (h : K.Reachable x y) : label x = label y := by
  have hr := (reachable_iff_reflTransGen x y).mp h
  clear h
  induction hr with
  | refl => rfl
  | @tail z y _ hzy ih => exact ih.trans (he z y hzy)

variable [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
variable (P : PathSystem G I) (C : PathSystem G J) (home : V → H)

/-- This is the original fixed endpoint-host label, not a shadow label. -/
def endpointHosts (i : I) (b : Bool) : H := home (P.endpoint i b)

/-- Prove the initial no-cross-component invariant from physical connectors,
not from a supplied quotient decomposition or Euler tour. -/
theorem initialized_no_cross (A : OwnedColor P)
    (hused : ∀ e, A.family.Used e ↔ e ∈ P.graph.edgeSet ∨ e ∈ C.graph.edgeSet)
    (hend : SameEndpoints P C) (hinter : OnlyEndpointIntersections P C)
    (hhost : ∀ j, home (C.path j).first = home (C.path j).last) :
    A.relation ≤ endpointSetoid (endpointHosts P home) := by
  have hex (j : J) : ∃ i b, P.endpoint i b = (C.path j).first :=
    (hend (C.path j).first).mpr ⟨j, false, rfl⟩
  let owner : J → I := fun j => Classical.choose (hex j)
  let port : J → Bool := fun j => Classical.choose (Classical.choose_spec (hex j))
  have howner (j : J) : P.endpoint (owner j) (port j) = (C.path j).first :=
    Classical.choose_spec (Classical.choose_spec (hex j))
  let paths : I ⊕ J → PositivePath G := Sum.elim P.path C.path
  let labels : I ⊕ J → Quotient (endpointSetoid (endpointHosts P home)) :=
    Sum.elim (Quotient.mk _) (fun j => Quotient.mk _ (owner j))
  have cross (i : I) (j : J) (v : V) (hvP : v ∈ (P.path i).walk.support)
      (hvC : v ∈ (C.path j).walk.support) : labels (.inl i) = labels (.inr j) := by
    obtain ⟨b, hb⟩ := hinter i j v hvP hvC
    obtain ⟨k, c, hk⟩ := (hend v).mp ⟨i, b, hb⟩
    have hkj : k = j := C.endpoint_path_index (hk.symm ▸ hvC)
    subst k
    have hhome : home (C.endpoint j c) = home (C.path j).first := by
      cases c
      · rfl
      · exact (hhost j).symm
    apply Quotient.sound
    apply shares_related _ b (port j)
    change home (P.endpoint i b) = home (P.endpoint (owner j) (port j))
    rw [hb, howner j, ← hk]
    exact hhome
  have hconsistent : ∀ i j v, v ∈ (paths i).walk.support → v ∈ (paths j).walk.support → labels i = labels j := by
    intro i j v hi hj
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have he : i = j := by
          by_contra h
          exact P.disjoint h hi hj
        subst j; rfl
      | inr j => exact cross i j v hi hj
    | inr i =>
      cases j with
      | inl j => exact (cross j i v hj hi).symm
      | inr j =>
        have he : i = j := by
          by_contra h
          exact C.disjoint h hi hj
        subst j; rfl
  let lab : V → Option (Quotient (endpointSetoid (endpointHosts P home))) := physicalLabel paths labels
  have hlabel (k : I ⊕ J) (v : V) (hv : v ∈ (paths k).walk.support) : lab v = some (labels k) :=
    physicalLabel_on paths labels hconsistent k hv
  have hedge {v w : V} (he : A.family.Used s(v, w)) : lab v = lab w := by
    rcases (hused _).mp he with he | he
    · obtain ⟨i, hi⟩ := (P.graph_edges _).mp he
      exact (hlabel (.inl i) v ((P.path i).walk.fst_mem_support_of_mem_edges hi)).trans
        (hlabel (.inl i) w ((P.path i).walk.snd_mem_support_of_mem_edges hi)).symm
    · obtain ⟨j, hj⟩ := (C.graph_edges _).mp he
      exact (hlabel (.inr j) v ((C.path j).walk.fst_mem_support_of_mem_edges hj)).trans
        (hlabel (.inr j) w ((C.path j).walk.snd_mem_support_of_mem_edges hj)).symm
  intro i j hij
  change A.owner i = A.owner j at hij
  have hi : (P.path i).first ∈ (A.owner i).verts := A.support_owner i (P.path i).walk.start_mem_support
  have hj : (P.path j).first ∈ (A.owner i).verts := hij.symm ▸ A.support_owner j (P.path j).walk.start_mem_support
  have heq : lab (P.path i).first = lab (P.path j).first :=
    reachable_label (fun v : (A.owner i).verts => lab v.val)
      (fun v w h => hedge ⟨A.owner i, A.owner_mem i, h⟩)
      ((A.family.cycles _ (A.owner_mem i)).1 ⟨_, hi⟩ ⟨_, hj⟩)
  rw [hlabel (.inl i) _ (P.path i).walk.start_mem_support,
    hlabel (.inl j) _ (P.path j).walk.start_mem_support] at heq
  exact Quotient.exact (Option.some.inj heq)
end StarWindowHost
