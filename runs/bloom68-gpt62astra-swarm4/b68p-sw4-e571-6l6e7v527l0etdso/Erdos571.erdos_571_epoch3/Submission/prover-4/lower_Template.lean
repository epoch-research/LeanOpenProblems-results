import Submission.lower_Pairs

/-!
# Clean powers of a rooted edge template

The roots are shared by all copies. Every edge has an internal endpoint, whose
copy tag distinguishes edges of different copies even as *unordered* pairs.
This lets a symbolic list of edges specialize to distinct sample points in
`LowerPairs.graph E` under any injective graph homomorphism.
-/

namespace Erdos571.LowerTemplate

open scoped Sym2

/-- A simple, edge-indexed template with `r` roots and `a` internal vertices. -/
structure Template (r a b : ℕ) where
  left : Fin b → Fin r ⊕ Fin a
  right : Fin b → Fin r ⊕ Fin a
  nonLoop : ∀ t, left t ≠ right t
  uniqueEdge : Function.Injective (fun t ↦ s(left t, right t))
  touchesInternal : ∀ t, (∃ w, left t = Sum.inr w) ∨ (∃ w, right t = Sum.inr w)

/-- Vertices of `h` copies, with common roots and disjoint interiors. -/
abbrev Node (r a h : ℕ) := Fin r ⊕ (Fin h × Fin a)

/-- One block of `b` coordinate variables at each vertex of an `s`-power. -/
abbrev Vars (r a b s : ℕ) := Node r a s × Fin b

@[simp] theorem card_node (r a h : ℕ) : Fintype.card (Node r a h) = r + h * a := by
  simp [Node]

@[simp] theorem card_vars (r a b s : ℕ) : Fintype.card (Vars r a b s) = (r + s * a) * b := by
  simp [Vars]

variable {r a b s h : ℕ}

/-- Place a template vertex in copy `i`, leaving roots fixed. -/
def lift (i : Fin h) : Fin r ⊕ Fin a → Node r a h
  | .inl v => .inl v
  | .inr w => .inr (i, w)

@[simp] theorem lift_inl (i : Fin h) (v : Fin r) :
    lift (a := a) i (.inl v) = .inl v := rfl

@[simp] theorem lift_inr (i : Fin h) (w : Fin a) :
    lift (r := r) i (.inr w) = .inr (i, w) := rfl

/-- Forget the copy tag of an internal vertex. -/
def project : Node r a h → Fin r ⊕ Fin a
  | .inl v => .inl v
  | .inr (_, w) => .inr w

@[simp] theorem project_lift (i : Fin h) (x : Fin r ⊕ Fin a) : project (lift i x) = x := by
  cases x <;> rfl

theorem lift_injective (i : Fin h) : Function.Injective (lift (r := r) (a := a) i) :=
  Function.LeftInverse.injective (g := project) (project_lift i)

/-- An injection of copy tags induces an injection of all power vertices. -/
def reindex (e : Fin s ↪ Fin h) : Node r a s ↪ Node r a h :=
  (Function.Embedding.refl (Fin r)).sumMap (e.prodMap (Function.Embedding.refl (Fin a)))

@[simp] theorem reindex_inl (e : Fin s ↪ Fin h) (v : Fin r) :
    reindex (a := a) e (.inl v) = .inl v := rfl

@[simp] theorem reindex_inr (e : Fin s ↪ Fin h) (i : Fin s) (w : Fin a) :
    reindex (r := r) e (.inr (i, w)) = .inr (e i, w) := rfl

@[simp] theorem reindex_lift (e : Fin s ↪ Fin h) (i : Fin s) (x : Fin r ⊕ Fin a) :
    reindex e (lift i x) = lift (e i) x := by cases x <;> rfl

private theorem tag_eq_of_inr_eq_lift {i j : Fin h} {w : Fin a} {x : Fin r ⊕ Fin a}
    (he : Sum.inr (i, w) = lift j x) : i = j := by
  cases x with
  | inl v => cases he
  | inr u => exact congrArg Prod.fst (Sum.inr.inj he)

namespace Template

variable (T : Template r a b)

/-- Oriented first endpoint; the orientation is only for listing the edges. -/
def edgeLeft (s : ℕ) (idx : Fin (s * b)) : Node r a s :=
  lift (finProdFinEquiv.symm idx).1 (T.left (finProdFinEquiv.symm idx).2)

/-- Oriented second endpoint. -/
def edgeRight (s : ℕ) (idx : Fin (s * b)) : Node r a s :=
  lift (finProdFinEquiv.symm idx).1 (T.right (finProdFinEquiv.symm idx).2)

/-- The `s*b` unordered edges of an `s`-power. -/
def edgeList (s : ℕ) (idx : Fin (s * b)) : Sym2 (Node r a s) :=
  s(T.edgeLeft s idx, T.edgeRight s idx)

@[simp] theorem edgeList_finProdFinEquiv (i : Fin s) (t : Fin b) :
    T.edgeList s (finProdFinEquiv (i, t)) = s(lift i (T.left t), lift i (T.right t)) := by
  simp only [edgeList, edgeLeft, edgeRight, Equiv.symm_apply_apply]

theorem edgeLeft_ne_edgeRight (s : ℕ) (idx : Fin (s * b)) :
    T.edgeLeft s idx ≠ T.edgeRight s idx := (lift_injective _).ne (T.nonLoop _)

theorem edgeList_not_isDiag (s : ℕ) (idx : Fin (s * b)) : ¬(T.edgeList s idx).IsDiag :=
  fun hd ↦ T.edgeLeft_ne_edgeRight s idx (Sym2.mk_isDiag_iff.mp hd)

/-- Forget tags to recover the template edge; read a tag at an internal endpoint
of that unordered edge to recover the copy. -/
private theorem liftedEdges_injective (s : ℕ) : Function.Injective
    (fun p : Fin s × Fin b ↦ s(lift p.1 (T.left p.2), lift p.1 (T.right p.2))) := by
  rintro ⟨i, t⟩ ⟨j, u⟩ he
  change s(lift i (T.left t), lift i (T.right t)) = s(lift j (T.left u), lift j (T.right u)) at he
  apply Prod.ext _ (T.uniqueEdge ?_)
  · obtain ⟨w, hw⟩ : ∃ w : Fin a, Sum.inr (i, w) ∈ s(lift i (T.left t), lift i (T.right t)) := by
      rcases T.touchesInternal t with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact ⟨w, Sym2.mem_iff.mpr (Or.inl (by rw [hw, lift_inr]))⟩
      · exact ⟨w, Sym2.mem_iff.mpr (Or.inr (by rw [hw, lift_inr]))⟩
    rw [he, Sym2.mem_iff] at hw
    exact hw.elim tag_eq_of_inr_eq_lift tag_eq_of_inr_eq_lift
  · simpa only [Sym2.map_mk, project_lift] using congrArg (Sym2.map project) he

theorem edgeList_injective (s : ℕ) : Function.Injective (T.edgeList s) :=
  (T.liftedEdges_injective s).comp finProdFinEquiv.symm.injective

/-- The graph with shared roots, and just the lifted edges within each copy. -/
def power (h : ℕ) : SimpleGraph (Node r a h) :=
  SimpleGraph.fromEdgeSet (Set.range (T.edgeList h))

/-- No edge is discarded by `fromEdgeSet`: every listed pair is off the diagonal. -/
theorem edgeSet_power (h : ℕ) : (T.power h).edgeSet = Set.range (T.edgeList h) := by
  rw [power, SimpleGraph.edgeSet_fromEdgeSet]
  ext p
  constructor
  · exact And.left
  · rintro ⟨idx, rfl⟩
    exact ⟨⟨idx, rfl⟩, T.edgeList_not_isDiag h idx⟩

theorem power_adj (h : ℕ) {x y : Node r a h} :
    (T.power h).Adj x y ↔ ∃ idx, T.edgeList h idx = s(x, y) := by
  rw [← SimpleGraph.mem_edgeSet, T.edgeSet_power]
  rfl

instance (h : ℕ) : DecidableRel (T.power h).Adj := fun _ _ ↦
  decidable_of_iff _ (T.power_adj h).symm

/-- The list indexes the entire edge set, without multiplicity. -/
noncomputable def edgeEquiv (s : ℕ) : Fin (s * b) ≃ (T.power s).edgeSet :=
  (Equiv.ofInjective (T.edgeList s) (T.edgeList_injective s)).trans
    (Equiv.setCongr (T.edgeSet_power s).symm)

theorem card_edgeFinset (s : ℕ) [Fintype (T.power s).edgeSet] :
    (T.power s).edgeFinset.card = s * b := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (T.edgeEquiv s), Fintype.card_fin]

theorem edge_adj (s : ℕ) (idx : Fin (s * b)) :
    (T.power s).Adj (T.edgeLeft s idx) (T.edgeRight s idx) :=
  (T.power_adj s).mpr ⟨idx, rfl⟩

theorem lift_adj (i : Fin h) (t : Fin b) : (T.power h).Adj (lift i (T.left t)) (lift i (T.right t)) :=
  (T.power_adj h).mpr ⟨finProdFinEquiv (i, t), T.edgeList_finProdFinEquiv i t⟩

/-- To map out of a clean power, it suffices to map each listed template edge to an edge. -/
def powerHom {V : Type*} {G : SimpleGraph V} (h : ℕ) (v : Node r a h → V)
    (hv : ∀ i t, G.Adj (v (lift i (T.left t))) (v (lift i (T.right t)))) : T.power h →g G where
  toFun := v
  map_rel' := by
    intro x y hxy
    obtain ⟨idx, he⟩ := (T.power_adj h).mp hxy
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hv _ _
    · exact (hv _ _).symm

/-- Selecting distinct tags gives a copy of the smaller power in the larger one. -/
def reindexCopy (e : Fin s ↪ Fin h) : (T.power s).Copy (T.power h) :=
  (T.powerHom s (reindex e) (fun i t ↦ by simpa only [reindex_lift] using T.lift_adj (e i) t)).toCopy
    (reindex e).injective

@[simp] theorem reindexCopy_apply (e : Fin s ↪ Fin h) (x : Node r a s) :
    T.reindexCopy e x = reindex e x := rfl

/-- Use the same two-coloring on every copy. -/
theorem isBipartite_power (h : ℕ) (c : Fin r ⊕ Fin a → Fin 2)
    (hc : ∀ t, c (T.left t) ≠ c (T.right t)) : (T.power h).IsBipartite :=
  ⟨T.powerHom h (fun x ↦ c (project x)) (fun i t ↦ by
    change c (project (lift i (T.left t))) ≠ c (project (lift i (T.right t)))
    simpa only [project_lift] using hc t)⟩

/-- Rename the universal pair polynomials onto the two endpoint variable blocks. -/
noncomputable def edgeNodes (s : ℕ) (k : Type*) [Field k] (idx : Fin (s * b))
    (j : Fin (b + 2 * b)) : MvPolynomial (Vars r a b s) k :=
  MvPolynomial.rename (Sum.elim (fun p ↦ (T.edgeLeft s idx, p)) (fun p ↦ (T.edgeRight s idx, p)))
    (LowerPairs.pairPoly b k j)

/-- Evaluating a symbolic edge gives the unordered-pair coordinates of its two labels. -/
@[simp] theorem aeval_edgeNodes {k K : Type*} [Field k] [Field K] [Algebra k K]
    (v : Vars r a b s → K) (idx : Fin (s * b)) (j : Fin (b + 2 * b)) :
    MvPolynomial.aeval v (T.edgeNodes s k idx j) =
      LowerPairs.pair (fun p ↦ v (T.edgeLeft s idx, p)) (fun p ↦ v (T.edgeRight s idx, p)) j := by
  simp [edgeNodes, MvPolynomial.aeval_rename, LowerPairs.pairPoly]

/-- Any assignment distinguishing the vertices also distinguishes the encoded edges. -/
theorem aeval_edgeNodes_injective_of_injective (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    (v : Vars r a b s → K) (hv : Function.Injective (fun x p ↦ v (x, p))) :
    Function.Injective (fun idx j ↦ MvPolynomial.aeval v (T.edgeNodes s k idx j)) := by
  intro i j hij
  apply T.edgeList_injective s
  apply Sym2.map.injective hv
  apply LowerPairs.symPair_injective
  simpa only [T.aeval_edgeNodes, edgeList, Sym2.map_mk, LowerPairs.symPair_mk] using hij

end Template

export Template (power edgeLeft edgeRight edgeList edgeNodes)

section Label

variable {T : Template r a b} {K : Type*} [Field K] {E : (Fin (b + 2 * b) → K) → Prop}

/-- Read vertex coordinates from a copy in `LowerPairs.graph E`, using the tags selected by `e`. -/
def label (f : (T.power h).Copy (LowerPairs.graph E)) (e : Fin s ↪ Fin h) (x : Vars r a b s) : K :=
  f (reindex e x.1) x.2

@[simp] theorem label_inl (f : (T.power h).Copy (LowerPairs.graph E)) (e : Fin s ↪ Fin h)
    (v : Fin r) (j : Fin b) : label f e (.inl v, j) = f (.inl v) j := rfl

@[simp] theorem label_inr (f : (T.power h).Copy (LowerPairs.graph E)) (e : Fin s ↪ Fin h)
    (i : Fin s) (w : Fin a) (j : Fin b) : label f e (.inr (i, w), j) = f (.inr (e i, w)) j := rfl

/-- The images of a fixed internal vertex in different copies are distinct vertex labels.
This supplies the injectivity hypothesis for a coordinate-grid bound. -/
theorem internalLabels_injective (f : (T.power h).Copy (LowerPairs.graph E)) (w : Fin a) :
    Function.Injective (fun i : Fin h ↦ f (.inr (i, w))) :=
  fun _ _ hij ↦ congrArg Prod.fst (Sum.inr.inj (f.injective hij))

variable (k : Type*) [Field k] [Algebra k K]

/-- The selected, evaluated symbolic edges are distinct points in `K^(b + 2*b)`. -/
theorem aeval_edgeNodes_injective (f : (T.power h).Copy (LowerPairs.graph E)) (e : Fin s ↪ Fin h) :
    Function.Injective (fun idx j ↦ MvPolynomial.aeval (label f e) (T.edgeNodes s k idx j)) :=
  T.aeval_edgeNodes_injective_of_injective k (label f e) (f.injective.comp (reindex e).injective)

/-- Each selected edge satisfies the target graph predicate, by adjacency preservation. -/
theorem aeval_edgeNodes_mem (f : (T.power h).Copy (LowerPairs.graph E)) (e : Fin s ↪ Fin h)
    (idx : Fin (s * b)) : E (fun j ↦ MvPolynomial.aeval (label f e) (T.edgeNodes s k idx j)) := by
  have hxy := (f.comp (T.reindexCopy e)).toHom.map_adj (T.edge_adj s idx)
  simpa only [Template.aeval_edgeNodes, label, SimpleGraph.Copy.toHom_apply, SimpleGraph.Copy.comp_apply,
    Template.reindexCopy_apply] using hxy.2

end Label

end Erdos571.LowerTemplate
