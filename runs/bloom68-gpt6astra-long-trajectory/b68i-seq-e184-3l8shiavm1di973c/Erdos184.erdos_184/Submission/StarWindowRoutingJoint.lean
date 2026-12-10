import Submission.StarWindowRoutingReservoir

/-!
# The HP state and its full adaptive closing history in one finite law

The HP certificate function is retained, as are all physical bridge paths.
Only zero-weight atoms are removed; no favorable count or success event is
conditioned on. Each supported HP state uses its own actual number of chains.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
open scoped BigOperators Classical
noncomputable section
namespace StarWindowRouting
open SimpleGraph StarWindow StarWindowInduced StarWindowReservoir StarWindowLocal
open PhysicalPathCover PhysicalPathCover.Mixed FiniteLaw StarWindowBridgeSchedule
open StarWindowBridge StarWindowFiniteKernel
variable {V E U : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {T D : Finset V} {N d gamma g : ℝ} {k : ℕ}

/-- Finite cyclic enumeration of the actual nonempty HP chain family. -/
structure ChainOrder [Fintype U] [DecidableEq U] {M : Matching E} {A : E → U → Prop}
    (s : State M A) where
  n : ℕ
  order : Fin (n + 1) ≃ s.representatives

namespace ChainOrder
variable [Fintype U] [DecidableEq U] {M : Matching E} {A : E → U → Prop}
variable {s : State M A} (O : ChainOrder s)
lemma count : O.n + 1 = s.pathCount := by
  have hh := Fintype.card_congr O.order
  simpa only [Fintype.card_fin, Fintype.card_coe, State.pathCount] using hh
end ChainOrder

def enumerate [Fintype U] [DecidableEq U] [Nonempty E] {M : Matching E} {A : E → U → Prop}
    (s : State M A) : ChainOrder s :=
  ⟨Classical.choose (hp_exists_order s), Classical.choice (Classical.choose_spec (hp_exists_order s))⟩

variable (Q : Reservoirs R J T D d g) (e : E ≃ Vertex T) (M : Matching E)

/-- The one proved HP law, together with the two simultaneous conclusions. -/
structure HPLaw where
  law : Distribution (Outcome M (Q.incidence e))
  cap : ∀ q, 0 < law.weight q → q.1.pathCount ≤ k
  spoke : ∀ t u, law.prob (fun q => t ∈ q.1.val u) ≤ 16 / (R.degree (e t) : ℝ)

def hpLaw (h : LocalData R J T D N d gamma g k) : HPLaw (k := k) Q e M :=
  let hex := Q.exists_hp_law e h M
  ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2⟩

namespace Reservoirs
variable {M}
/-- Slot i joins the right end of chain i to the left end of the NEXT chain. -/
def closingSlots (s : State M (Q.incidence e)) (O : ChainOrder s) : Slots T (O.n + 1) where
  left i := e (rightLabel s O.order i)
  right i := e (leftLabel s O.order (finRotate _ i))
  left_mem i := (e (rightLabel s O.order i)).property
  right_mem i := (e (leftLabel s O.order (finRotate _ i))).property
  injective := by
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    cases b <;> cases c
    · have hh : (i, true) = (j, true) := exposedEndpoint_injective s (Q.branch e) O.order he
      have hij : i = j := congrArg (fun p : Fin (O.n + 1) × Bool => p.1) hh
      subst j
      rfl
    · have hh : (i, true) = (finRotate _ j, false) :=
        exposedEndpoint_injective s (Q.branch e) O.order he
      exact Bool.noConfusion (congrArg (fun p : Fin (O.n + 1) × Bool => p.2) hh)
    · have hh : (finRotate _ i, false) = (j, true) :=
        exposedEndpoint_injective s (Q.branch e) O.order he
      exact Bool.noConfusion (congrArg (fun p : Fin (O.n + 1) × Bool => p.2) hh)
    · have hh : (finRotate _ i, false) = (finRotate _ j, false) :=
        exposedEndpoint_injective s (Q.branch e) O.order he
      have hij : i = j := (finRotate _).injective
        (congrArg (fun p : Fin (O.n + 1) × Bool => p.1) hh)
      subst j
      rfl
end Reservoirs

variable [Nonempty E]
namespace HPLaw
variable {Q e M} (L : HPLaw (k := k) Q e M)

abbrev HPAtom := PositiveSupport L.law

def order (q : L.HPAtom) : ChainOrder q.val.1 := enumerate q.val.1
lemma count_le (q : L.HPAtom) : (L.order q).n + 1 ≤ k :=
  (L.order q).count.trans_le (L.cap q.val q.property)

/-- Fixed reference graph alphabet, independent of the changing survivor. -/
abbrev Hist (q : L.HPAtom) := History (PathAlphabet (R \ J)) ((L.order q).n + 1)

/-- The conditional law is CONSTRUCTED, not supplied by a local interface. -/
def history (h : LocalData R J T D N d gamma g k) (q : L.HPAtom) : Distribution (L.Hist q) :=
  historyLaw (kernel (Q.bulkData h) (Q.closingSlots e q.val.1 (L.order q)) (L.count_le q))
    ((L.order q).n + 1)

abbrev JointOutcome := Σ q : L.HPAtom, L.Hist q

def jointLaw (h : LocalData R J T D N d gamma g k) : Distribution L.JointOutcome :=
  sigmaJoint (supportLaw L.law) (L.history h)

/-- Finite physical witnesses; removing zero atoms preserves the ORIGINAL law. -/
abbrev Realization (h : LocalData R J T D N d gamma g k) := PositiveSupport (L.jointLaw h)

def physicalLaw (h : LocalData R J T D N d gamma g k) : Distribution (L.Realization h) :=
  supportLaw (L.jointLaw h)

lemma good (h : LocalData R J T D N d gamma g k) (z : L.Realization h) :
    Good (U := Q.right) (N := N) (d := d) (g := g)
      (Q.closingSlots e z.val.1.val.1 (L.order z.val.1)) z.val.2 := by
  have hh := (sigmaJoint_pos (supportLaw L.law) (L.history h) z.val).mp z.property
  exact supported (Q.bulkData h) _ (L.count_le z.val.1) _ le_rfl z.val.2 hh.2

/-- Selected HP spokes in reference coordinates (NO token edges). -/
def hpEdge (s : State M (Q.incidence e)) (a b : V) : Prop :=
  ∃ t u, t ∈ s.val u ∧ s(a,b) = s((e t).val, u.val)

/-- Exact new connector ledger of an HP state and a complete history. -/
def newEdge (z : L.JointOutcome) (a b : V) : Prop :=
  hpEdge (Q := Q) (e := e) z.1.val.1 a b ∨ ever (fun p => s(a,b) ∈ alphabetEdges (R \ J) p) z.2

lemma newEdge_symm (z : L.JointOutcome) (a b : V) : L.newEdge z a b ↔ L.newEdge z b a := by
  simp only [newEdge, hpEdge, Sym2.eq_swap]

lemma hpEdge_current {s : State M (Q.incidence e)} {a b : V}
    (he : hpEdge (Q := Q) (e := e) s a b) : (R \ J).Adj a b := by
  obtain ⟨t, u, ht, he⟩ := he
  have htu : (R \ J).Adj (e t) u := s.property.incidence u t ht
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact htu
  · exact htu.symm

lemma newEdge_current (z : L.JointOutcome) {a b : V} (he : L.newEdge z a b) : (R \ J).Adj a b := by
  rcases he with he | ⟨i, hi⟩
  · exact hpEdge_current he
  · exact (z.2 i).2.2.val.adj_of_mem_edges hi

/-- The graph contains only actual current-reference connectors on every atom. -/
def connectorGraph (z : L.JointOutcome) : SimpleGraph V where
  Adj := L.newEdge z
  symm := ⟨fun a b h => (L.newEdge_symm z a b).mp h⟩
  loopless := ⟨fun a ha => (L.newEdge_current z ha).ne rfl⟩

lemma connectorGraph_le (z : L.JointOutcome) : L.connectorGraph z ≤ R \ J :=
  fun _ _ h => L.newEdge_current z h

end HPLaw
end StarWindowRouting
