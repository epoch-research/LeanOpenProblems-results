import Submission.Graph.UpperTransferPaths
import Submission.Graph.UpperTransferCopy

/-! The simple auxiliary graph and the injective restoration of all its routes. -/
namespace Erdos571Proof
namespace UpperTransfer

open Function Finset SimpleGraph
open scoped Classical

/-- A layered, localized family with private middle interiors and unique endpoint pairs. -/
structure PackedFamily {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  positive : 1 ≤ k
  label : V → Fin (k + 3)
  u : V
  v : V
  paths : Finset (Path G (k + 2))
  nonempty : paths.Nonempty
  hubs : ∀ p ∈ paths, p.start = u ∧ p.finish = v
  layers : ∀ p ∈ paths, ∀ i, label (p i) = i
  independent : (paths : Set (Path G (k + 2))).Pairwise (fun p q => ¬ Conflict p q)

namespace PackedFamily

variable {V : Type*} {G : SimpleGraph V} {k : ℕ} (Q : PackedFamily G k)

lemma label_u : Q.label Q.u = 0 := by
  obtain ⟨p, hp⟩ := Q.nonempty
  rw [← (Q.hubs p hp).1]
  exact Q.layers p hp 0

lemma label_v : Q.label Q.v = Fin.last (k + 2) := by
  obtain ⟨p, hp⟩ := Q.nonempty
  rw [← (Q.hubs p hp).2]
  exact Q.layers p hp (Fin.last (k + 2))

lemma hubs_ne : Q.u ≠ Q.v := by
  intro h
  have := congrArg Q.label h
  rw [Q.label_u, Q.label_v] at this
  have := congrArg Fin.val this
  simp only [Fin.val_zero, Fin.val_last] at this
  omega

noncomputable def vertices : Finset V :=
  (Q.paths.image (fun p => p (leftIndex k))) ∪
    (Q.paths.image (fun p => p (rightIndex k)))

abbrev Vertex := ↥Q.vertices
abbrev Edge := ↥Q.paths

noncomputable def left (p : Q.Edge) : Q.Vertex :=
  ⟨p.val (leftIndex k), mem_union_left _ (mem_image_of_mem _ p.property)⟩
noncomputable def right (p : Q.Edge) : Q.Vertex :=
  ⟨p.val (rightIndex k), mem_union_right _ (mem_image_of_mem _ p.property)⟩

lemma label_left (p : Q.Edge) : Q.label (Q.left p) = leftIndex k :=
  Q.layers p.val p.property _
lemma label_right (p : Q.Edge) : Q.label (Q.right p) = rightIndex k :=
  Q.layers p.val p.property _

include Q in
lemma indices_ne : leftIndex k ≠ rightIndex k := by
  intro h
  have h' : (1 : ℕ) = k + 1 := congrArg Fin.val h
  have hk : 1 ≤ k := Q.positive
  omega

lemma left_ne_right (p q : Q.Edge) : Q.left p ≠ Q.right q := by
  intro h
  have h' := congrArg (fun z : Q.Vertex => Q.label z) h
  rw [Q.label_left, Q.label_right] at h'
  exact Q.indices_ne h'

lemma ends_injective : Injective (fun p : Q.Edge => ends p.val) := by
  intro p q h
  apply Subtype.ext
  by_contra hne
  exact Q.independent p.property q.property hne (Or.inl h)

/-- Global privacy of internal vertices follows from positional privacy plus layering. -/
lemma inner_injective : Injective (fun p : Q.Edge × Fin (k - 1) =>
    p.1.val (innerIndex p.2)) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have hlabel := congrArg Q.label h
  rw [Q.layers p.val p.property, Q.layers q.val q.property] at hlabel
  have hij : i = j := by
    apply Fin.ext
    have hv := congrArg Fin.val hlabel
    dsimp [innerIndex] at hv
    omega
  subst j
  have hpq : p = q := by
    apply Subtype.ext
    by_contra hne
    exact Q.independent p.property q.property hne (Or.inr ⟨i, h⟩)
  exact Prod.ext hpq rfl

noncomputable def model : EdgeModel Q.Vertex Q.Edge where
  left := Q.left
  right := Q.right
  ne p := Q.left_ne_right p p
  injective := by
    intro p q h
    rcases Sym2.eq_iff.mp h with h | h
    · apply Q.ends_injective
      exact Prod.ext (congrArg Subtype.val h.1) (congrArg Subtype.val h.2)
    · exact (Q.left_ne_right p q h.1).elim

noncomputable def graph : SimpleGraph Q.Vertex := Q.model.graph

noncomputable def color (w : Q.Vertex) : Fin 2 :=
  if Q.label w = leftIndex k then 0 else 1

@[simp] lemma color_left (p : Q.Edge) : Q.color (Q.left p) = 0 := by
  simp only [color, Q.label_left, if_pos]

@[simp] lemma color_right (p : Q.Edge) : Q.color (Q.right p) = 1 := by
  simp only [color, Q.label_right, if_neg Q.indices_ne.symm]

noncomputable def coloring : Q.graph.Coloring (Fin 2) :=
  Q.model.coloring Q.color (by intro p; change Q.color (Q.left p) ≠ Q.color (Q.right p); simp)

@[simp] lemma coloring_apply (w : Q.Vertex) : Q.coloring w = Q.color w := rfl

lemma edge_count : Q.graph.edgeFinset.card = Q.paths.card := by
  classical
  rw [graph, EdgeModel.card_edges, Fintype.card_coe]

lemma vertex_info (w : Q.Vertex) :
    (Q.label w = leftIndex k ∧ G.Adj Q.u w) ∨
      (Q.label w = rightIndex k ∧ G.Adj Q.v w) := by
  have hw := w.property
  rcases mem_union.mp hw with hw | hw
  · obtain ⟨p, hp, he⟩ := mem_image.mp hw
    left
    have ha := p.adjacent (0 : Fin (k + 2))
    change G.Adj p.start (p (leftIndex k)) at ha
    rw [(Q.hubs p hp).1, he] at ha
    exact ⟨he ▸ Q.layers p hp (leftIndex k), ha⟩
  · obtain ⟨p, hp, he⟩ := mem_image.mp hw
    right
    have ha := (p.adjacent ⟨k + 1, by omega⟩).symm
    change G.Adj p.finish (p (rightIndex k)) at ha
    rw [(Q.hubs p hp).2, he] at ha
    exact ⟨he ▸ Q.layers p hp (rightIndex k), ha⟩

lemma vertex_count_pos : 0 < Fintype.card Q.Vertex := by
  obtain ⟨p, hp⟩ := Q.nonempty
  exact Fintype.card_pos_iff.mpr ⟨Q.left ⟨p, hp⟩⟩

lemma vertex_count [Fintype V] [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) : Fintype.card Q.Vertex ≤ 2 * Δ := by
  classical
  have hsub : Q.vertices ⊆ G.neighborFinset Q.u ∪ G.neighborFinset Q.v := by
    intro w hw
    rcases Q.vertex_info ⟨w, hw⟩ with h | h
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr h.2)
    · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr h.2)
  calc
    Fintype.card Q.Vertex = Q.vertices.card := Fintype.card_coe _
    _ ≤ (G.neighborFinset Q.u ∪ G.neighborFinset Q.v).card := card_le_card hsub
    _ ≤ (G.neighborFinset Q.u).card + (G.neighborFinset Q.v).card := card_union_le _ _
    _ = G.degree Q.u + G.degree Q.v := rfl
    _ ≤ Δ + Δ := Nat.add_le_add (hΔ Q.u) (hΔ Q.v)
    _ = _ := by omega

lemma exists_edgePath (e : ColoredEdge.Edge Q.graph Q.coloring) :
    ∃ p : Q.Edge, Q.left p = e.1.1 ∧ Q.right p = e.1.2 := by
  obtain ⟨p, h | h⟩ := (Q.model.adj_iff e.1.1 e.1.2).mp e.2.1
  · exact ⟨p, h⟩
  · change Q.left p = e.1.2 ∧ Q.right p = e.1.1 at h
    have hc := e.2.2.1
    rw [← h.2] at hc
    simp only [coloring_apply, color_right] at hc
    norm_num at hc

noncomputable def edgePath (e : ColoredEdge.Edge Q.graph Q.coloring) : Q.Edge :=
  Classical.choose (Q.exists_edgePath e)

lemma edgePath_left (e : ColoredEdge.Edge Q.graph Q.coloring) :
    Q.left (Q.edgePath e) = e.1.1 := (Classical.choose_spec (Q.exists_edgePath e)).1
lemma edgePath_right (e : ColoredEdge.Edge Q.graph Q.coloring) :
    Q.right (Q.edgePath e) = e.1.2 := (Classical.choose_spec (Q.exists_edgePath e)).2

lemma edgePath_injective : Injective Q.edgePath := by
  intro e f h
  apply Subtype.ext
  apply Prod.ext
  · rw [← Q.edgePath_left e, ← Q.edgePath_left f, h]
  · rw [← Q.edgePath_right e, ← Q.edgePath_right f, h]

noncomputable def hub (i : Fin 2) : V := if i = 0 then Q.u else Q.v

lemma hub_injective : Injective Q.hub := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [hub, Q.hubs_ne, Q.hubs_ne.symm] at h ⊢

lemma label_hub_val (i : Fin 2) :
    (Q.label (Q.hub i)).val = 0 ∨ (Q.label (Q.hub i)).val = k + 2 := by
  by_cases hi : i = 0
  · left; simp only [hub, if_pos hi, Q.label_u, Fin.val_zero]
  · right; simp only [hub, if_neg hi, Q.label_v, Fin.val_last]

lemma label_vertex_val (w : Q.Vertex) :
    (Q.label w).val = 1 ∨ (Q.label w).val = k + 1 := by
  rcases Q.vertex_info w with h | h
  · exact Or.inl (congrArg Fin.val h.1)
  · exact Or.inr (congrArg Fin.val h.1)

lemma hub_ne_vertex (i : Fin 2) (w : Q.Vertex) : Q.hub i ≠ w.val := by
  intro h
  have he := congrArg (fun z => (Q.label z).val) h
  rcases Q.label_hub_val i with hi | hi <;>
    rcases Q.label_vertex_val w with hw | hw <;> omega

noncomputable def base : (Fin 2 ⊕ Q.Vertex) ↪ V :=
  ⟨Sum.elim Q.hub Subtype.val, by
    rintro (i | u) (j | v) h
    · exact congrArg Sum.inl (Q.hub_injective h)
    · exact (Q.hub_ne_vertex i v h).elim
    · exact (Q.hub_ne_vertex j u h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)⟩

lemma inner_ne_base (p : Q.Edge) (i : Fin (k - 1)) (w : Fin 2 ⊕ Q.Vertex) :
    p.val (innerIndex i) ≠ Q.base w := by
  intro h
  have he := congrArg (fun z => (Q.label z).val) h
  have hl : (Q.label (p.val (innerIndex i))).val = i.val + 2 :=
    congrArg Fin.val (Q.layers p.val p.property (innerIndex i))
  have hi := i.isLt
  cases w with
  | inl j =>
    change _ = (Q.label (Q.hub j)).val at he
    rcases Q.label_hub_val j with hj | hj <;> omega
  | inr w =>
    change _ = (Q.label w).val at he
    rcases Q.label_vertex_val w with hw | hw <;> omega

lemma hub_adj (w : Q.Vertex) : G.Adj (Q.base (.inl (Q.coloring w))) (Q.base (.inr w)) := by
  change G.Adj (Q.hub (Q.color w)) w.val
  rcases Q.vertex_info w with h | h
  · simpa [color, h.1, hub] using h.2
  · have hn : Q.label w ≠ leftIndex k := h.1 ▸ Q.indices_ne.symm
    simpa [color, hn, hub] using h.2

/-- Restoring the private paths yields a copy of the actual `B`, not just an
unnamed subdivision isomorphic to it. -/
noncomputable def copy : (B Q.graph Q.coloring k).Copy G := by
  let route := fun e : ColoredEdge.Edge Q.graph Q.coloring => (middle (Q.edgePath e).val).vertex
  have hinside : ∀ e (i : Fin (k - 1)), route e ⟨i.val + 1, by omega⟩ =
      (Q.edgePath e).val (innerIndex i) := by
    intro e i
    change (Q.edgePath e).val ⟨1 + (i.val + 1), _⟩ = _
    congr 1
    apply Fin.ext
    dsimp [innerIndex]
    omega
  apply copyTwoHub Q.graph Q.coloring Q.positive G Q.base route
  · intro e
    exact congrArg Subtype.val (Q.edgePath_left e)
  · intro e
    have he := congrArg Subtype.val (Q.edgePath_right e)
    change (Q.edgePath e).val ⟨1 + k, _⟩ = e.1.2.val
    simpa only [right, rightIndex, Nat.add_comm] using he
  · rintro ⟨e,i⟩ ⟨f,j⟩ h
    simp only [hinside] at h
    have he := Q.inner_injective (a₁ := (Q.edgePath e, i)) (a₂ := (Q.edgePath f, j)) h
    have hij : i = j := congrArg (fun z : Q.Edge × Fin (k - 1) => z.2) he
    have hef : e = f := Q.edgePath_injective (congrArg Prod.fst he)
    exact Prod.ext hef hij
  · intro e i w
    rw [hinside]
    exact Q.inner_ne_base (Q.edgePath e) i w
  · intro e i
    exact (middle (Q.edgePath e).val).adjacent i
  · exact Q.hub_adj

/-- Any auxiliary copy of a connected specified bipartite graph lifts. -/
theorem contains_lift {U : Type*} {J : SimpleGraph U} (hJ : J.Connected)
    (c : J.Coloring (Fin 2)) (hcopy : J.IsContained Q.graph) : (B J c k).IsContained G := by
  obtain ⟨f⟩ := hcopy
  exact ⟨Q.copy.comp (connectedCopy hJ c Q.coloring f Q.positive)⟩

end PackedFamily
end UpperTransfer
end Erdos571Proof
