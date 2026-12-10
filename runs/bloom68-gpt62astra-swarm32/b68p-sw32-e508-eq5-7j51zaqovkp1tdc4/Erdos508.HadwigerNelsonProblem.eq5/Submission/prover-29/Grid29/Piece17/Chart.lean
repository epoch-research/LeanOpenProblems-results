import Submission.Grid29.Piece17.Lift

/-! Carrier transport between a finite hue graph and bounded compact pieces on a window. -/

namespace Piece17
open Set SimpleGraph Function

variable {I J X : Type*} [TopologicalSpace X]

/-- A pointwise edge of this graph is witnessed by an actual nondegenerate component in its
edge's position set, restricted to the specified window. -/
noncomputable def armGraph (Q : Set X) (G : X → SimpleGraph I) (p : X) : SimpleGraph I where
  Adj a b := ∃ q ∈ connectedComponentIn (Q ∩ {x | (G x).Adj a b}) p, q ≠ p
  symm.symm a b h := by
    obtain ⟨q,hq,h⟩ := h
    refine ⟨q, connectedComponentIn_mono p ?_ hq, h⟩
    exact fun _ h' ↦ ⟨h'.1,h'.2.symm⟩
  loopless.irrefl a h := by
    obtain ⟨q,hq,_⟩ := h
    exact (G q).irrefl (connectedComponentIn_subset _ _ hq).2

@[simp] theorem arm_adj (Q : Set X) (G : X → SimpleGraph I) (p : X) (a b : I) :
    (armGraph Q G p).Adj a b ↔ ∃ q ∈ connectedComponentIn (Q ∩ {x | (G x).Adj a b}) p, q ≠ p := Iff.rfl

theorem armGraph_le (Q : Set X) (G : X → SimpleGraph I) (p : X) : armGraph Q G p ≤ G p := by
  rintro a b ⟨q, hq, -⟩
  exact ((connectedComponentIn_nonempty_iff (F := Q ∩ {x | (G x).Adj a b})).mp ⟨q,hq⟩).2

theorem armGraph_le_of_le {Q Q' : Set X} (hQ : Q ⊆ Q') {G G' : X → SimpleGraph I}
    (h : ∀ x, G x ≤ G' x) (p : X) : armGraph Q G p ≤ armGraph Q' G' p := by
  rintro a b ⟨q,hq,hne⟩
  refine ⟨q,connectedComponentIn_mono p ?_ hq,hne⟩
  exact fun x hx ↦ ⟨hQ hx.1, h x hx.2⟩

theorem armGraph_lift_le {Q Q' : Set X} (hQ : Q ⊆ Q') (A : X → Set J)
    (col : J → I) (G : X → SimpleGraph I) (p : X) :
    armGraph Q (fun x ↦ maskedLift (A x) col (G x)) p ≤ maskedLift (A p) col (armGraph Q' G p) := by
  intro a b h
  obtain ⟨ha,hb,_⟩ := armGraph_le _ _ _ h
  obtain ⟨q,hq,hne⟩ := h
  refine ⟨ha,hb,q,connectedComponentIn_mono p ?_ hq,hne⟩
  exact fun x hx ↦ ⟨hQ hx.1, (maskedLift_adj.mp hx.2).2.2⟩

theorem armGraph_lift_isAcyclic {Q Q' : Set X} (hQ : Q ⊆ Q') (A : X → Set J)
    (col : J → I) (G : X → SimpleGraph I) (p : X) (hf : (armGraph Q' G p).IsAcyclic)
    (hi : Set.InjOn col (A p)) : (armGraph Q (fun x ↦ maskedLift (A x) col (G x)) p).IsAcyclic :=
  (maskedLift_isAcyclic hf hi).anti (armGraph_lift_le hQ A col G p)

/-- A partition of each original hue (restricted to `Q`) into finite, diameter-bounded compact
pieces. Diameter is phrased pointwise to avoid infimum arithmetic. Empty hues may use `n i = 0`. -/
structure WindowPieces {E : Type*} [PseudoMetricSpace E] (Q : Set E) (K : I → Set E) (d : ℝ) where
  n : I → ℕ
  part : (i : I) → Fin (n i) → Set E
  compact : ∀ i j, IsCompact (part i j)
  nonempty : ∀ i j, (part i j).Nonempty
  disjoint : ∀ i, Pairwise (Disjoint on part i)
  unions : ∀ i, (⋃ j, part i j) = Q ∩ K i
  small : ∀ i j, ∀ a ∈ part i j, ∀ b ∈ part i j, dist a b < d

namespace WindowPieces

variable {E : Type*} [PseudoMetricSpace E] {Q : Set E} {K : I → Set E} {d : ℝ}
variable (P : WindowPieces Q K d)

abbrev V := (i : I) × Fin (P.n i)

def col (v : P.V) : I := v.1

def F (v : P.V) : Set E := P.part v.1 v.2

def active (p : E) : Set P.V := {v | p ∈ P.F v}

def link (G : E → SimpleGraph I) (x : E) : SimpleGraph P.V := maskedLift (P.active x) P.col (G x)

@[simp] theorem link_adj {G : E → SimpleGraph I} {x : E} {v w : P.V} :
    (P.link G x).Adj v w ↔ x ∈ P.F v ∧ x ∈ P.F w ∧ (G x).Adj (P.col v) (P.col w) := Iff.rfl

lemma F_sub (v : P.V) : P.F v ⊆ Q ∩ K (P.col v) := by
  rw [← P.unions]
  exact subset_iUnion (P.part v.1) v.2

lemma covered (hK : ∀ x ∈ Q, ∃ i, x ∈ K i) (x : E) (hx : x ∈ Q) : ∃ v, x ∈ P.F v := by
  obtain ⟨i,hi⟩ := hK x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp ((P.unions i).symm ▸ (show x ∈ Q ∩ K i from ⟨hx,hi⟩))
  exact ⟨⟨i,j⟩,hj⟩

lemma F_injective (p : E) : InjOn P.col (P.active p) := by
  rintro ⟨i,j⟩ h ⟨k,l⟩ h' heq
  change i = k at heq
  subst k
  by_cases hj : j = l
  · cases hj; rfl
  · exact False.elim (Set.disjoint_left.mp (P.disjoint i hj) h h')

lemma bijOn (p : E) (hp : p ∈ Q) : BijOn P.col (P.active p) {i | p ∈ K i} := by
  refine ⟨fun v hv ↦ (P.F_sub v hv).2, P.F_injective p, ?_⟩
  intro i hi
  have hp' : p ∈ Q ∩ K i := ⟨hp,hi⟩
  rw [← P.unions] at hp'
  obtain ⟨j,hj⟩ := mem_iUnion.mp hp'
  exact ⟨⟨i,j⟩,hj,rfl⟩

lemma activeReach (G : E → SimpleGraph I) (p : E) (hp : p ∈ Q)
    (hconn : ((G p).induce {i | p ∈ K i}).Preconnected) {a b : P.V}
    (ha : p ∈ P.F a) (hb : p ∈ P.F b) : (P.link G p).Reachable a b :=
  maskedLift_reachable (P.bijOn p hp) ha hb (hconn _ _)

lemma edge_closed [T2Space E] {G : E → SimpleGraph I} (hc : ∀ i j, IsClosed {x | (G x).Adj i j})
    (v w : P.V) : IsClosed {x | (P.link G x).Adj v w} :=
  (P.compact v.1 v.2).isClosed.inter ((P.compact w.1 w.2).isClosed.inter (hc _ _))

lemma link_forest {G : E → SimpleGraph I} (p : E) (hp : (G p).IsAcyclic) :
    (P.link G p).IsAcyclic := maskedLift_isAcyclic hp (P.F_injective p)

lemma finite_cyclic [Finite I] {G : E → SimpleGraph I} (h : (Q ∩ {x | ¬(G x).IsAcyclic}).Finite) :
    (Q ∩ {x | ¬(P.link G x).IsAcyclic}).Finite :=
  h.subset fun x hx ↦ ⟨hx.1, fun hf ↦ hx.2 (P.link_forest x hf)⟩

lemma arms_forest {G : E → SimpleGraph I} (p : E) (hc : (armGraph Set.univ G p).IsAcyclic) :
    (armGraph Q (P.link G) p).IsAcyclic := armGraph_lift_isAcyclic (subset_univ Q) P.active P.col G p hc (P.F_injective p)

end WindowPieces
end Piece17
