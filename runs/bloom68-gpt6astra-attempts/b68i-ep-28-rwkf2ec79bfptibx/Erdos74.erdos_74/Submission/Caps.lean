import Submission.Basic
import Submission.Cost

/-!
# Clean-annulus capping

The data `AnnularCap` consist of a graph, a binary cut whose defects have label zero,
and a one-Lipschitz natural-number label.  The annulus has the five layers `a` through
`a + 4`.  Its connected components receive two adjacent cap vertices.  No hypothesis
on the number of components, degrees, or sizes of the layers is used.
-/

namespace BipartiteProfile

open SimpleGraph

universe u v

/-- Hypotheses for capping a clean, positive-radius annulus. -/
structure AnnularCap (V : Type u) where
  G : SimpleGraph V
  d : V → ℕ
  b : V → Bool
  R : ℕ
  a : ℕ
  a_pos : 0 < a
  radius : a + 4 ≤ R
  step : ∀ ⦃x y⦄, G.Adj x y → d x ≤ d y + 1 ∧ d y ≤ d x + 1
  bad_zero : ∀ ⦃x y⦄, G.Adj x y → b x = b y → d x = 0 ∧ d y = 0

namespace AnnularCap

variable {V : Type u} (C : AnnularCap V)

abbrev Old := {x : V // C.d x ≤ C.R}
abbrev Ann := {x : V // C.a ≤ C.d x ∧ C.d x ≤ C.a + 4}
abbrev oldGraph : SimpleGraph C.Old := C.G.induce {x | C.d x ≤ C.R}
abbrev annGraph : SimpleGraph C.Ann := C.G.induce {x | C.a ≤ C.d x ∧ C.d x ≤ C.a + 4}
abbrev Component := C.annGraph.ConnectedComponent
abbrev Vertex := C.Old ⊕ (C.Component × Bool)

/-- The construction preserves finite vertex types, including an empty annulus. -/
theorem finite_vertex [Finite V] : Finite C.Vertex := inferInstance

/-- Inclusion of the annulus in the retained ball. -/
def annToOld (x : C.Ann) : C.Old := ⟨x.val, x.property.2.trans C.radius⟩

def annEmbedding : C.annGraph ↪g C.oldGraph where
  toFun := C.annToOld
  inj' := fun _ _ h => Subtype.ext (congrArg (fun z : C.Old => z.val) h)
  map_rel_iff' := Iff.rfl

/-- An old vertex belongs to the indicated annular component. -/
def InComponent (x : C.Old) (Q : C.Component) : Prop :=
  ∃ h : C.a ≤ C.d x.val ∧ C.d x.val ≤ C.a + 4,
    C.annGraph.connectedComponentMk ⟨x.val, h⟩ = Q

def capAdj : C.Vertex → C.Vertex → Prop
  | .inl x, .inl y => C.oldGraph.Adj x y
  | .inl x, .inr (Q, t) => C.InComponent x Q ∧ C.b x.val ≠ t
  | .inr (Q, t), .inl x => C.InComponent x Q ∧ C.b x.val ≠ t
  | .inr (Q, s), .inr (P, t) => Q = P ∧ s ≠ t

/-- The capped graph.  The original graph is retained as an induced subgraph. -/
def graph : SimpleGraph C.Vertex where
  Adj := C.capAdj
  symm := ⟨by
    intro x y h
    cases x with
    | inl x => cases y with
      | inl y => exact h.symm
      | inr y => exact h
    | inr x => cases y with
      | inl y => exact h
      | inr y => exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl x => exact C.oldGraph.irrefl h
    | inr x => exact h.2 rfl⟩

@[simp] theorem old_adj (x y : C.Old) :
    C.graph.Adj (.inl x) (.inl y) ↔ C.oldGraph.Adj x y := Iff.rfl

@[simp] theorem old_cap_adj (x : C.Old) (Q : C.Component) (t : Bool) :
    C.graph.Adj (.inl x) (.inr (Q, t)) ↔ C.InComponent x Q ∧ C.b x.val ≠ t := Iff.rfl

@[simp] theorem cap_old_adj (x : C.Old) (Q : C.Component) (t : Bool) :
    C.graph.Adj (.inr (Q, t)) (.inl x) ↔ C.InComponent x Q ∧ C.b x.val ≠ t := Iff.rfl

@[simp] theorem cap_cap_adj (Q P : C.Component) (s t : Bool) :
    C.graph.Adj (.inr (Q, s)) (.inr (P, t)) ↔ Q = P ∧ s ≠ t := Iff.rfl

/-- The requested old-vertex embedding. -/
def oldEmbedding : C.oldGraph ↪g C.graph where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp] theorem oldEmbedding_apply (x : C.Old) : C.oldEmbedding x = .inl x := rfl

/-- The original binary cut, extended to the caps. -/
def baseCut : C.Vertex → Bool
  | .inl x => C.b x.val
  | .inr (_, t) => t

@[simp] theorem baseCut_old (x : C.Old) : C.baseCut (.inl x) = C.b x.val := rfl
@[simp] theorem baseCut_cap (Q : C.Component) (t : Bool) :
    C.baseCut (.inr (Q, t)) = t := rfl

/-- Cleanliness of the five-layer annulus for a cut on the old vertices. -/
def Clean (c : C.Old → Bool) : Prop :=
  ∀ ⦃x y : C.Ann⦄, C.annGraph.Adj x y → c (C.annToOld x) ≠ c (C.annToOld y)

theorem base_clean : C.Clean (fun x => C.b x.val) := by
  intro x y h heq
  change C.b x.val = C.b y.val at heq
  have hz : C.d x.val = 0 := (C.bad_zero h heq).1
  have := x.property.1
  have := C.a_pos
  omega

private theorem xor_eq_of_ne (b₁ b₂ c₁ c₂ : Bool) (hb : b₁ ≠ b₂) (hc : c₁ ≠ c₂) :
    (b₁ ^^ c₁) = (b₂ ^^ c₂) := by
  revert hb hc
  cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> decide

/-- Two proper binary colorings have constant xor along an annular walk. -/
theorem phase_walk (c : C.Old → Bool) (hc : C.Clean c) {x y : C.Ann}
    (p : C.annGraph.Walk x y) :
    (C.b x.val ^^ c (C.annToOld x)) = (C.b y.val ^^ c (C.annToOld y)) := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    exact (xor_eq_of_ne _ _ _ _ (C.base_clean h) (hc h)).trans ih

/-- Phase of the second cut relative to the base cut in each component. -/
noncomputable def phase (c : C.Old → Bool) (Q : C.Component) : Bool :=
  C.b Q.out.val ^^ c (C.annToOld Q.out)

theorem phase_eq (c : C.Old → Bool) (hc : C.Clean c) {x : C.Old} {Q : C.Component}
    (hx : C.InComponent x Q) : C.phase c Q = (C.b x.val ^^ c x) := by
  obtain ⟨hx, heq⟩ := hx
  have hr : C.annGraph.Reachable Q.out ⟨x.val, hx⟩ :=
    ConnectedComponent.exact (Q.out_eq.trans heq.symm)
  obtain ⟨p⟩ := hr
  exact C.phase_walk c hc p

/-- Extend a clean cut; every cap edge will be proper. -/
noncomputable def extendCut (c : C.Old → Bool) : C.Vertex → Bool
  | .inl x => c x
  | .inr (Q, t) => t ^^ C.phase c Q

@[simp] theorem extendCut_old (c : C.Old → Bool) (x : C.Old) :
    C.extendCut c (.inl x) = c x := rfl

@[simp] theorem extendCut_cap (c : C.Old → Bool) (Q : C.Component) (t : Bool) :
    C.extendCut c (.inr (Q, t)) = (t ^^ C.phase c Q) := rfl

private theorem xor_opposite (s t z : Bool) (h : s ≠ t) : z ≠ (t ^^ (s ^^ z)) := by
  revert h
  cases s <;> cases t <;> cases z <;> decide

private theorem xor_ne (s t z : Bool) (h : s ≠ t) : (s ^^ z) ≠ (t ^^ z) := by
  revert h
  cases s <;> cases t <;> cases z <;> decide

theorem extendCut_new_proper (c : C.Old → Bool) (hc : C.Clean c)
    {x : C.Vertex} {Q : C.Component} {t : Bool} (h : C.graph.Adj x (.inr (Q, t))) :
    C.extendCut c x ≠ C.extendCut c (.inr (Q, t)) := by
  cases x with
  | inl x =>
    change c x ≠ (t ^^ C.phase c Q)
    rw [C.phase_eq c hc h.1]
    exact xor_opposite _ _ _ h.2
  | inr z =>
    obtain ⟨P, s⟩ := z
    obtain ⟨rfl, h⟩ := h
    exact xor_ne _ _ _ h

/-- All monochromatic edges are precisely the embedded old monochromatic edges. -/
theorem badGraph_extendCut (c : C.Old → Bool) (hc : C.Clean c) :
    badGraph C.graph (C.extendCut c) =
      (badGraph C.oldGraph c).map (Sum.inl : C.Old → C.Vertex) := by
  let ι : C.Old ↪ C.Vertex := ⟨Sum.inl, Sum.inl_injective⟩
  change badGraph C.graph (C.extendCut c) = (badGraph C.oldGraph c).map ι
  ext x y
  rw [SimpleGraph.map_adj]
  change _ ↔ ∃ u v : C.Old, (badGraph C.oldGraph c).Adj u v ∧ Sum.inl u = x ∧ Sum.inl v = y
  cases x with
  | inl x => cases y with
    | inl y => simp [badGraph, graph, capAdj]
    | inr y =>
      simp only [badGraph_adj, Sum.inl_ne_inr, and_false, exists_false]
      exact iff_false_intro (fun h => C.extendCut_new_proper c hc h.1 h.2)
  | inr x => cases y with
    | inl y =>
      simp only [badGraph_adj, Sum.inl_ne_inr, false_and, and_false, exists_false]
      exact iff_false_intro (fun h => C.extendCut_new_proper c hc h.1.symm h.2.symm)
    | inr y =>
      simp only [badGraph_adj, Sum.inl_ne_inr, and_false, exists_false]
      exact iff_false_intro (fun h => C.extendCut_new_proper c hc h.1 h.2)

theorem defect_extendCut (c : C.Old → Bool) (hc : C.Clean c) :
    defect C.graph (C.extendCut c) = defect C.oldGraph c := by
  rw [defect, C.badGraph_extendCut c hc]
  let ι : C.Old ↪ C.Vertex := ⟨Sum.inl, Sum.inl_injective⟩
  change ((badGraph C.oldGraph c).map ι).edgeSet.ncard = _
  rw [SimpleGraph.edgeSet_map]
  exact sym2_ncard_image Sum.inl Sum.inl_injective _

theorem cost_le_defect_old (c : C.Old → Bool) (hc : C.Clean c) :
    cost C.graph ≤ defect C.oldGraph c :=
  (cost_le_defect C.graph (C.extendCut c)).trans_eq (C.defect_extendCut c hc)

theorem cost_le_old_of_optimal (c : C.Old → Bool) (hc : C.Clean c)
    (hopt : defect C.oldGraph c = cost C.oldGraph) : cost C.graph ≤ cost C.oldGraph :=
  (C.cost_le_defect_old c hc).trans_eq hopt

/-- In fact the total cost is unchanged, since the whole old graph is retained. -/
theorem cost_eq_old_of_optimal [Finite V] (c : C.Old → Bool) (hc : C.Clean c)
    (hopt : defect C.oldGraph c = cost C.oldGraph) : cost C.graph = cost C.oldGraph :=
  le_antisymm (C.cost_le_old_of_optimal c hc hopt)
    (cost_mono_injectiveHom C.oldEmbedding.toHom C.oldEmbedding.injective)

/-- Projection to a representative old vertex; it is not asserted to be a homomorphism. -/
noncomputable def project : C.Vertex → C.Old
  | .inl x => x
  | .inr (Q, _) => C.annToOld Q.out

@[simp] theorem project_old (x : C.Old) : C.project (.inl x) = x := rfl
@[simp] theorem project_cap (Q : C.Component) (t : Bool) :
    C.project (.inr (Q, t)) = C.annToOld Q.out := rfl

theorem inComponent_reachable {x : C.Old} {Q : C.Component} (hx : C.InComponent x Q) :
    C.oldGraph.Reachable x (C.annToOld Q.out) := by
  obtain ⟨hx, heq⟩ := hx
  have hr : C.annGraph.Reachable ⟨x.val, hx⟩ Q.out :=
    ConnectedComponent.exact (heq.trans Q.out_eq.symm)
  exact hr.map C.annEmbedding.toHom

/-- Every edge of the cap projects to a pair reachable in the old graph. -/
theorem project_adj_reachable {x y : C.Vertex} (h : C.graph.Adj x y) :
    C.oldGraph.Reachable (C.project x) (C.project y) := by
  cases x with
  | inl x => cases y with
    | inl y => exact (show C.oldGraph.Adj x y from h).reachable
    | inr y => exact C.inComponent_reachable h.1
  | inr x => cases y with
    | inl y => exact (C.inComponent_reachable h.1).symm
    | inr y =>
      obtain ⟨Q, s⟩ := x
      obtain ⟨P, t⟩ := y
      obtain ⟨rfl, _⟩ := h
      exact .rfl

theorem project_walk_reachable {x y : C.Vertex} (p : C.graph.Walk x y) :
    C.oldGraph.Reachable (C.project x) (C.project y) := by
  induction p with
  | nil => exact .rfl
  | cons h p ih => exact (C.project_adj_reachable h).trans ih

/-- In particular both caps, even in a singleton annular component, reach an old vertex. -/
theorem reachable_project (x : C.Vertex) :
    C.graph.Reachable x (.inl (C.project x)) := by
  cases x with
  | inl x => exact .rfl
  | inr z =>
    obtain ⟨Q, t⟩ := z
    have hQ : C.InComponent (C.annToOld Q.out) Q := ⟨Q.out.property, Q.out_eq⟩
    by_cases ht : C.b Q.out.val = t
    · have hnot : t ≠ !t := by cases t <;> decide
      have h₁ : C.graph.Adj (.inr (Q, t)) (.inr (Q, !t)) := ⟨rfl, hnot⟩
      have h₂ : C.graph.Adj (.inr (Q, !t)) (.inl (C.annToOld Q.out)) := by
        refine ⟨hQ, ?_⟩
        change C.b Q.out.val ≠ !t
        rwa [ht]
      exact h₁.reachable.trans h₂.reachable
    · exact (show C.graph.Adj (.inr (Q, t)) (.inl (C.annToOld Q.out)) from
        ⟨hQ, ht⟩).reachable

/-- Capping neither merges old components nor creates a component consisting only of caps. -/
theorem reachable_iff_project (x y : C.Vertex) :
    C.graph.Reachable x y ↔ C.oldGraph.Reachable (C.project x) (C.project y) := by
  constructor
  · rintro ⟨p⟩
    exact C.project_walk_reachable p
  · intro h
    exact (C.reachable_project x).trans
      ((h.map C.oldEmbedding.toHom).trans (C.reachable_project y).symm)

/-- The canonical correspondence from capped components to old components. -/
noncomputable def componentEquiv : C.graph.ConnectedComponent ≃ C.oldGraph.ConnectedComponent where
  toFun := ConnectedComponent.lift (fun x => C.oldGraph.connectedComponentMk (C.project x))
    (fun _ _ p _ => ConnectedComponent.sound (C.project_walk_reachable p))
  invFun := ConnectedComponent.map C.oldEmbedding.toHom
  left_inv := by
    intro E
    induction E using ConnectedComponent.ind with
    | _ x =>
      exact ConnectedComponent.sound (C.reachable_project x).symm
  right_inv := by
    intro D
    induction D using ConnectedComponent.ind with
    | _ x => rfl

@[simp] theorem componentEquiv_mk (x : C.Vertex) :
    C.componentEquiv (C.graph.connectedComponentMk x) =
      C.oldGraph.connectedComponentMk (C.project x) := rfl

theorem mem_component_iff (E : C.graph.ConnectedComponent) (x : C.Vertex) :
    x ∈ E.supp ↔ C.project x ∈ (C.componentEquiv E).supp := by
  change C.graph.connectedComponentMk x = E ↔
    C.componentEquiv (C.graph.connectedComponentMk x) = C.componentEquiv E
  exact C.componentEquiv.injective.eq_iff.symm

/-- The old part of any capped component is exactly the corresponding old component. -/
def componentOldEmbedding (E : C.graph.ConnectedComponent) :
    (C.componentEquiv E).toSimpleGraph ↪g E.toSimpleGraph where
  toFun x := ⟨.inl x.val, (C.mem_component_iff E (.inl x.val)).mpr x.property⟩
  inj' := by
    intro x y h
    exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
  map_rel_iff' := Iff.rfl

/-- A useful edge-counting principle: extra vertices incident with no bad edge do not
change the defect.  No finiteness assumption is needed for this equality. -/
theorem defect_eq_of_bad_edges_in_range {X : Type u} {Y : Type v}
    {J : SimpleGraph X} {K : SimpleGraph Y} (e : J ↪g K) (b : Y → Bool)
    (hbad : ∀ ⦃x y⦄, K.Adj x y → b x = b y → x ∈ Set.range e ∧ y ∈ Set.range e) :
    defect K b = defect J (b ∘ e) := by
  have heq : badGraph K b = (badGraph J (b ∘ e)).map e.toEmbedding := by
    ext x y
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨hxy, hb⟩
      obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := hbad hxy hb
      exact ⟨x', y', ⟨e.map_adj_iff.mp hxy, hb⟩, rfl, rfl⟩
    · rintro ⟨x', y', ⟨hxy, hb⟩, rfl, rfl⟩
      exact ⟨e.toHom.map_adj hxy, hb⟩
  rw [defect, heq, SimpleGraph.edgeSet_map]
  exact sym2_ncard_image e e.injective _

theorem extendCut_bad_old (c : C.Old → Bool) (hc : C.Clean c)
    {x y : C.Vertex} (h : C.graph.Adj x y) (heq : C.extendCut c x = C.extendCut c y) :
    ∃ z : C.Old, .inl z = x := by
  cases x with
  | inl x => exact ⟨x, rfl⟩
  | inr x => exact (C.extendCut_new_proper c hc h.symm heq.symm).elim

/-- Componentwise, too, the extension preserves the exact defect of the old restriction. -/
theorem defect_component_extendCut (c : C.Old → Bool) (hc : C.Clean c)
    (E : C.graph.ConnectedComponent) :
    defect E.toSimpleGraph (fun x => C.extendCut c x.val) =
      defect (C.componentEquiv E).toSimpleGraph (fun x => c x.val) := by
  apply defect_eq_of_bad_edges_in_range (C.componentOldEmbedding E)
  intro x y h heq
  have hrange (x : E) (hx : ∃ z : C.Old, .inl z = x.val) :
      x ∈ Set.range (C.componentOldEmbedding E) := by
    obtain ⟨z, hz⟩ := hx
    have hzmem : z ∈ (C.componentEquiv E).supp := by
      apply (C.mem_component_iff E (.inl z)).mp
      rw [hz]
      exact x.property
    exact ⟨⟨z, hzmem⟩, Subtype.ext hz⟩
  exact ⟨hrange x (C.extendCut_bad_old c hc h heq),
    hrange y (C.extendCut_bad_old c hc h.symm heq.symm)⟩

/-- The componentwise cost bound used in minimal-cost localization. -/
theorem component_cost_le [Finite V] (c : C.Old → Bool) (hc : C.Clean c)
    (hopt : defect C.oldGraph c = cost C.oldGraph) (E : C.graph.ConnectedComponent) :
    cost E.toSimpleGraph ≤ cost (C.componentEquiv E).toSimpleGraph :=
  (cost_le_defect E.toSimpleGraph (fun x => C.extendCut c x.val)).trans_eq
    ((C.defect_component_extendCut c hc E).trans
      (optimal_on_component hopt (C.componentEquiv E)))

@[simp] theorem extendCut_base : C.extendCut (fun x => C.b x.val) = C.baseCut := by
  funext x
  cases x with
  | inl x => rfl
  | inr x => simp [extendCut, phase, annToOld, baseCut]

/-- The base cut, as well as the clean cut, makes every new edge proper. -/
theorem baseCut_new_proper {x : C.Vertex} {Q : C.Component} {t : Bool}
    (h : C.graph.Adj x (.inr (Q, t))) : C.baseCut x ≠ C.baseCut (.inr (Q, t)) := by
  simpa only [C.extendCut_base] using C.extendCut_new_proper _ C.base_clean h

theorem defect_baseCut : defect C.graph C.baseCut = defect C.oldGraph (fun x => C.b x.val) := by
  rw [← C.extendCut_base]
  exact C.defect_extendCut _ C.base_clean

/-- Height is truncated before the caps, so its increment along every edge is at most one. -/
def height : C.Vertex → ℕ
  | .inl x => min (C.d x.val) (C.a + 1)
  | .inr _ => C.a + 1

theorem height_step {x y : C.Vertex} (h : C.graph.Adj x y) :
    C.height x ≤ C.height y + 1 ∧ C.height y ≤ C.height x + 1 := by
  cases x with
  | inl x => cases y with
    | inl y =>
      have hs := C.step (show C.G.Adj x.val y.val from h)
      dsimp [height]
      omega
    | inr y =>
      obtain ⟨hx, _⟩ := h.1
      dsimp [height]
      omega
  | inr x => cases y with
    | inl y =>
      obtain ⟨hy, _⟩ := h.1
      dsimp [height]
      omega
    | inr y => simp [height]

/-- Every monochromatic base-cut edge has both endpoints at height zero. -/
theorem baseCut_bad_height_zero {x y : C.Vertex} (h : C.graph.Adj x y)
    (heq : C.baseCut x = C.baseCut y) : C.height x = 0 ∧ C.height y = 0 := by
  cases x with
  | inl x => cases y with
    | inl y =>
      have hz := C.bad_zero (show C.G.Adj x.val y.val from h) heq
      simp [height, hz.1, hz.2]
    | inr y => exact (h.2 heq).elim
  | inr x => cases y with
    | inl y => exact (h.2 heq.symm).elim
    | inr y => exact (h.2 heq).elim

/-- The elementary walk estimate used to keep small nonbipartite subgraphs away from caps. -/
theorem label_le_add_length {W : Type v} {H : SimpleGraph W} (l : W → ℕ)
    (hl : ∀ ⦃x y⦄, H.Adj x y → l y ≤ l x + 1) {x y : W} (p : H.Walk x y) :
    l y ≤ l x + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hs := hl h
    simp only [Walk.length_cons]
    omega

/-- Any assignment on a nonbipartite graph has a monochromatic edge. -/
theorem exists_bad_edge {W : Type v} {H : SimpleGraph W} (hH : ¬H.IsBipartite)
    (b : W → Bool) : ∃ x y, H.Adj x y ∧ b x = b y := by
  by_contra hn
  apply hH
  apply (isBipartite_iff_exists_bool H).mpr
  refine ⟨b, ?_⟩
  intro x y h heq
  exact hn ⟨x, y, h, heq⟩

/-- Every vertex in the image of a finite connected nonbipartite graph has height
strictly smaller than its order.  The homomorphism need not be injective. -/
theorem hom_height_lt_card {W : Type v} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (hnb : ¬H.IsBipartite) (f : H →g C.graph) (v : W) :
    C.height (f v) < Nat.card W := by
  classical
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨x, y, hxy, hbad⟩ := exists_bad_edge hnb (C.baseCut ∘ f)
  have hz := (C.baseCut_bad_height_zero (f.map_adj hxy) hbad).1
  obtain ⟨p, hp⟩ := hconn.exists_isPath x v
  have hlen := hp.length_lt
  have hle := label_le_add_length (C.height ∘ f)
    (fun _ _ h => (C.height_step (f.map_adj h)).2) p
  dsimp only [Function.comp_apply] at hle
  rw [hz, zero_add] at hle
  rw [Nat.card_eq_fintype_card]
  exact hle.trans_lt hlen

/-- All vertices of a small connected nonbipartite subgraph are old vertices. -/
theorem small_hom_old {W : Type v} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (hnb : ¬H.IsBipartite) (f : H →g C.graph)
    {m : ℕ} (hcard : Nat.card W ≤ m) (hm : m < C.a) (v : W) :
    ∃ z : C.Old, .inl z = f v := by
  have hh := C.hom_height_lt_card hconn hnb f v
  cases hf : f v with
  | inl z => exact ⟨z, rfl⟩
  | inr z =>
    rw [hf] at hh
    change C.a + 1 < Nat.card W at hh
    omega

/-- A small connected nonbipartite homomorphism factors through the old embedding. -/
theorem lift_small_hom {W : Type v} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (hnb : ¬H.IsBipartite) (f : H →g C.graph)
    {m : ℕ} (hcard : Nat.card W ≤ m) (hm : m < C.a) :
    ∃ g : H →g C.oldGraph, ∀ v, .inl (g v) = f v := by
  classical
  choose g hg using C.small_hom_old hconn hnb f hcard hm
  refine ⟨⟨g, ?_⟩, hg⟩
  intro x y hxy
  have h := f.map_adj hxy
  rw [← hg x, ← hg y] at h
  exact h

/-- Injective homomorphisms lift injectively, not merely as homomorphic images. -/
theorem lift_small_injectiveHom {W : Type v} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (hnb : ¬H.IsBipartite) (f : H →g C.graph)
    (hf : Function.Injective f) {m : ℕ} (hcard : Nat.card W ≤ m) (hm : m < C.a) :
    ∃ g : H →g C.oldGraph, Function.Injective g ∧ ∀ v, .inl (g v) = f v := by
  obtain ⟨g, hg⟩ := C.lift_small_hom hconn hnb f hcard hm
  refine ⟨g, ?_, hg⟩
  intro x y h
  apply hf
  rw [← hg x, ← hg y, h]

/-- The forbidden-subgraph transfer, in the original ambient graph. -/
theorem small_injectiveHom_to_original {W : Type v} [Finite W] {H : SimpleGraph W}
    (hconn : H.Connected) (hnb : ¬H.IsBipartite) (f : H →g C.graph)
    (hf : Function.Injective f) {m : ℕ} (hcard : Nat.card W ≤ m) (hm : m < C.a) :
    ∃ g : H →g C.G, Function.Injective g := by
  obtain ⟨g, hg, _⟩ := C.lift_small_injectiveHom hconn hnb f hf hcard hm
  exact ⟨(SimpleGraph.Embedding.induce {x | C.d x ≤ C.R}).toHom.comp g,
    Subtype.val_injective.comp hg⟩

/- Three moves between ordered pairs of three colors. -/

/-- The first color is used on `false`, the second on `true`. -/
def orderedPair (x y : Fin 3) (s : Bool) : Fin 3 := if s then y else x

/-- An explicit, padded three-move interpolation from `(x,y)` to `(0,1)`. -/
def threeMove (x y : Fin 3) (i : Fin 4) : Bool → Fin 3 :=
  if i = 0 then orderedPair x y
  else if i = 1 then
    if y = 0 then orderedPair 2 0
    else if x = 1 then orderedPair 0 2 else orderedPair 0 1
  else if i = 2 then
    if y = 0 then orderedPair 2 1 else orderedPair 0 1
  else orderedPair 0 1

@[simp] theorem threeMove_zero (x y : Fin 3) : threeMove x y 0 = orderedPair x y := by
  simp [threeMove]

@[simp] theorem threeMove_three (x y : Fin 3) : threeMove x y 3 = orderedPair 0 1 := by
  simp [threeMove]

/-- Kernel-checked finite table.  This includes both cross inequalities, both directions
of an edge, and the within-layer inequalities; endpoints alone would not suffice. -/
theorem threeMove_compatible : ∀ x y : Fin 3, x ≠ y → ∀ i j : Fin 4,
    i.val ≤ j.val + 1 → j.val ≤ i.val + 1 → ∀ s t : Bool, s ≠ t →
      threeMove x y i s ≠ threeMove x y j t := by
  decide

/-- Each of the three transitions changes at most one coordinate. -/
theorem threeMove_one_coordinate : ∀ x y : Fin 3, x ≠ y → ∀ i : Fin 3,
    threeMove x y ⟨i.val, by omega⟩ false =
        threeMove x y ⟨i.val + 1, by omega⟩ false ∨
    threeMove x y ⟨i.val, by omega⟩ true =
        threeMove x y ⟨i.val + 1, by omega⟩ true := by
  decide

def capInterpolation (f : C.graph.Coloring (Fin 3)) (Q : C.Component) (i : Fin 4) :
    Bool → Fin 3 :=
  threeMove (f (.inr (Q, false))) (f (.inr (Q, true))) i

@[simp] theorem capInterpolation_zero (f : C.graph.Coloring (Fin 3)) (Q : C.Component)
    (s : Bool) : C.capInterpolation f Q 0 s = f (.inr (Q, s)) := by
  cases s <;> simp [capInterpolation, orderedPair]

@[simp] theorem capInterpolation_three (f : C.graph.Coloring (Fin 3)) (Q : C.Component)
    (s : Bool) : C.capInterpolation f Q 3 s = orderedPair 0 1 s := by
  simp [capInterpolation]

theorem capInterpolation_compatible (f : C.graph.Coloring (Fin 3)) (Q : C.Component)
    {i j : Fin 4} (hij : i.val ≤ j.val + 1) (hji : j.val ≤ i.val + 1)
    {s t : Bool} (hst : s ≠ t) :
    C.capInterpolation f Q i s ≠ C.capInterpolation f Q j t :=
  threeMove_compatible _ _ (f.valid (show C.graph.Adj (.inr (Q, false))
    (.inr (Q, true)) from ⟨rfl, by decide⟩)) i j hij hji s t hst

/-- The color on `d ≤ a` is retained.  The next three layers use the hub pair and
two intermediate pairs; `d ≥ a+4` uses the same global pair in every component. -/
noncomputable def extendColor (f : C.graph.Coloring (Fin 3)) (x : V) : Fin 3 :=
  if hx : C.d x ≤ C.a then
    f (.inl ⟨x, hx.trans (by have := C.radius; omega)⟩)
  else if hx' : C.d x < C.a + 4 then
    C.capInterpolation f
      (C.annGraph.connectedComponentMk ⟨x, by omega, by omega⟩)
      ⟨C.d x - (C.a + 1), by omega⟩ (C.b x)
  else orderedPair 0 1 (C.b x)

theorem extendColor_inner (f : C.graph.Coloring (Fin 3)) (x : V) (hx : C.d x ≤ C.a) :
    C.extendColor f x = f (.inl ⟨x, hx.trans (by have := C.radius; omega)⟩) := by
  simp [extendColor, hx]

theorem extendColor_outer (f : C.graph.Coloring (Fin 3)) (x : V) (hx : C.a + 4 ≤ C.d x) :
    C.extendColor f x = orderedPair 0 1 (C.b x) := by
  have h₁ : ¬C.d x ≤ C.a := by omega
  have h₂ : ¬C.d x < C.a + 4 := by omega
  simp [extendColor, h₁, h₂]

/-- A uniform expression including the global endpoint at layer `a+4`. -/
theorem extendColor_annulus (f : C.graph.Coloring (Fin 3)) (x : V)
    (hx : C.a + 1 ≤ C.d x ∧ C.d x ≤ C.a + 4) :
    C.extendColor f x = C.capInterpolation f
      (C.annGraph.connectedComponentMk ⟨x, by omega, hx.2⟩)
      ⟨C.d x - (C.a + 1), by omega⟩ (C.b x) := by
  have h₁ : ¬C.d x ≤ C.a := by omega
  by_cases h₂ : C.d x < C.a + 4
  · simp [extendColor, h₁, h₂]
  · have heq : C.d x = C.a + 4 := by omega
    have hi : (⟨C.d x - (C.a + 1), by omega⟩ : Fin 4) = 3 := by
      apply Fin.ext
      dsimp
      omega
    rw [C.extendColor_outer f x (by omega), hi, C.capInterpolation_three]

theorem base_ne_of_pos {x y : V} (h : C.G.Adj x y) (hx : 0 < C.d x) : C.b x ≠ C.b y := by
  intro heq
  have := (C.bad_zero h heq).1
  omega

/-- The initial interface uses precisely the opposite-side cap edge. -/
theorem extendColor_interface (f : C.graph.Coloring (Fin 3)) {x y : V}
    (h : C.G.Adj x y) (hx : C.d x = C.a) (hy : C.d y = C.a + 1) :
    C.extendColor f x ≠ C.extendColor f y := by
  let xA : C.Ann := ⟨x, by omega, by omega⟩
  let yA : C.Ann := ⟨y, by omega, by omega⟩
  have hQ : C.annGraph.connectedComponentMk xA = C.annGraph.connectedComponentMk yA :=
    ConnectedComponent.connectedComponentMk_eq_of_adj (show C.annGraph.Adj xA yA from h)
  have hb : C.b x ≠ C.b y := C.base_ne_of_pos h (by have := C.a_pos; omega)
  have hk : C.graph.Adj (.inl (C.annToOld xA))
      (.inr (C.annGraph.connectedComponentMk yA, C.b y)) := ⟨⟨xA.property, hQ⟩, hb⟩
  rw [C.extendColor_inner f x (by omega), C.extendColor_annulus f y (by omega)]
  have hi : (⟨C.d y - (C.a + 1), by omega⟩ : Fin 4) = 0 := by
    apply Fin.ext
    dsimp
    omega
  rw [hi, C.capInterpolation_zero]
  exact f.valid hk

/-- All edges oriented in nondecreasing label order are proper. -/
theorem extendColor_ne_of_le (f : C.graph.Coloring (Fin 3)) {x y : V}
    (h : C.G.Adj x y) (horder : C.d x ≤ C.d y) : C.extendColor f x ≠ C.extendColor f y := by
  have hs := C.step h
  by_cases hy : C.d y ≤ C.a
  · rw [C.extendColor_inner f x (by omega), C.extendColor_inner f y hy]
    exact f.valid (show C.graph.Adj _ _ from h)
  by_cases hx : C.d x ≤ C.a
  · exact C.extendColor_interface f h (by omega) (by omega)
  have hb : C.b x ≠ C.b y := C.base_ne_of_pos h (by omega)
  by_cases hy' : C.d y ≤ C.a + 4
  · let xA : C.Ann := ⟨x, by omega, by omega⟩
    let yA : C.Ann := ⟨y, by omega, hy'⟩
    have hQ : C.annGraph.connectedComponentMk xA = C.annGraph.connectedComponentMk yA :=
      ConnectedComponent.connectedComponentMk_eq_of_adj (show C.annGraph.Adj xA yA from h)
    rw [C.extendColor_annulus f x (by omega), C.extendColor_annulus f y (by omega)]
    change C.capInterpolation f (C.annGraph.connectedComponentMk xA) _ _ ≠
      C.capInterpolation f (C.annGraph.connectedComponentMk yA) _ _
    rw [hQ]
    apply C.capInterpolation_compatible f _ (by dsimp; omega) (by dsimp; omega) hb
  · rw [C.extendColor_outer f x (by omega), C.extendColor_outer f y (by omega)]
    cases hbx : C.b x <;> cases hby : C.b y <;> simp_all [orderedPair]

/-- An explicit proper three-coloring of the original graph obtained from any coloring
of the cap.  This implication uses no cardinality assumptions. -/
noncomputable def coloringExtension (f : C.graph.Coloring (Fin 3)) : C.G.Coloring (Fin 3) :=
  Coloring.mk (C.extendColor f) (by
    intro x y h
    by_cases horder : C.d x ≤ C.d y
    · exact C.extendColor_ne_of_le f h horder
    · exact (C.extendColor_ne_of_le f h.symm (by omega)).symm)

theorem colorable_of_cap_colorable (h : C.graph.Colorable 3) : C.G.Colorable 3 :=
  ⟨C.coloringExtension h.some⟩

theorem cap_not_colorable (h : ¬C.G.Colorable 3) : ¬C.graph.Colorable 3 :=
  fun hc => h (C.colorable_of_cap_colorable hc)

end AnnularCap
end BipartiteProfile
