import FormalConjecturesUtil

/-!
# A depth-first pattern for a finite tree

`graft child rest` attaches `child` at the root of `rest`. Both arguments keep
all their vertices. Thus the label list is in depth-first **postorder**, and
there is exactly one new edge, between the two roots.

* `Pattern.ofTree` represents a finite tree with any prescribed root.
* `Pattern.exists_leaf_split_fin` reserves a leaf and leaves a pattern on the
  other `k` labels. Its root is the unique neighbor of the reserved leaf.
* `Pattern.IsLeafSplit.extend_scan` extends a label assignment, whereas
  `Pattern.isContained_of_leaf_scanner` takes scanner output on unlabelled
  shapes directly. Neither theorem assumes how the scanner finds its output.
-/

namespace TreeOrder

/-- Scanner input: only the branching and the order, with no vertex labels. -/
inductive Shape where
  | root
  | graft (child rest : Shape)
  deriving DecidableEq, Repr

/-- Number of vertices, counting the singleton constructors, not the grafts. -/
@[simp] def Shape.vertices : Shape → ℕ
  | .root => 1
  | .graft a b => a.vertices + b.vertices

/-- A labelled ordered rooted tree, in first-child/remaining-tree form. -/
inductive Pattern (V : Type*) where
  | root (label : V)
  | graft (child rest : Pattern V)

namespace Pattern

variable {V W : Type*}

/-- The label retained as root after all grafts. -/
@[simp] def rootLabel : Pattern V → V
  | .root x => x
  | .graft _ b => b.rootLabel

/-- Visit an entire child before visiting the remaining branches. -/
@[simp] def labels : Pattern V → List V
  | .root x => [x]
  | .graft a b => a.labels ++ b.labels

/-- Forget the labels, leaving precisely the recursive scanner input. -/
@[simp] def shape : Pattern V → Shape
  | .root _ => .root
  | .graft a b => .graft a.shape b.shape

@[simp] theorem vertices_shape (p : Pattern V) : p.shape.vertices = p.labels.length := by
  induction p <;> simp_all

theorem rootLabel_mem (p : Pattern V) : p.rootLabel ∈ p.labels := by
  induction p with
  | root => simp
  | graft _ _ _ ih => exact List.mem_append_right _ ih

/-- The undirected edge with endpoints `a` and `b`, tested at `x` and `y`. -/
def Link (a b x y : V) : Prop := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

/-- The union of the edges introduced by the grafts. -/
@[simp] def Edge : Pattern V → V → V → Prop
  | .root _, _, _ => False
  | .graft a b, x, y => a.Edge x y ∨ b.Edge x y ∨ Link a.rootLabel b.rootLabel x y

theorem mem_of_edge {p : Pattern V} {x y : V} (h : p.Edge x y) :
    x ∈ p.labels ∧ y ∈ p.labels := by
  induction p with
  | root => exact False.elim h
  | graft a b ia ib =>
    have ha := a.rootLabel_mem
    have hb := b.rootLabel_mem
    simp only [labels, List.mem_append]
    rcases h with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl (ia h).1, Or.inl (ia h).2⟩
    · exact ⟨Or.inr (ib h).1, Or.inr (ib h).2⟩
    · exact ⟨Or.inl ha, Or.inr hb⟩
    · exact ⟨Or.inr hb, Or.inl ha⟩

/-- Relabel without changing the order or shape. -/
@[simp] def map (f : V → W) : Pattern V → Pattern W
  | .root x => .root (f x)
  | .graft a b => .graft (a.map f) (b.map f)

@[simp] theorem rootLabel_map (f : V → W) (p : Pattern V) :
    (p.map f).rootLabel = f p.rootLabel := by induction p <;> simp_all

@[simp] theorem labels_map (f : V → W) (p : Pattern V) :
    (p.map f).labels = p.labels.map f := by induction p <;> simp_all

@[simp] theorem shape_map (f : V → W) (p : Pattern V) : (p.map f).shape = p.shape := by
  induction p <;> simp_all

theorem edge_map_iff {f : V → W} (hf : Function.Injective f) (p : Pattern V) (x y : V) :
    (p.map f).Edge (f x) (f y) ↔ p.Edge x y := by
  induction p <;> simp_all [Link, hf.eq_iff]

/-- Exact representation of the graph induced on `s`, with labels in the original type. -/
structure RepresentsOn (p : Pattern V) (T : SimpleGraph V) (s : Set V) : Prop where
  nodup : p.labels.Nodup
  mem_iff : ∀ x, x ∈ p.labels ↔ x ∈ s
  edge_iff : ∀ x y, p.Edge x y ↔ x ∈ s ∧ y ∈ s ∧ T.Adj x y

/-- Exact representation of the entire graph. -/
abbrev Represents (p : Pattern V) (T : SimpleGraph V) := p.RepresentsOn T Set.univ

variable {T : SimpleGraph V} {p : Pattern V}

theorem Represents.covers (h : p.Represents T) (x : V) : x ∈ p.labels :=
  (h.mem_iff x).mpr (Set.mem_univ _)

theorem Represents.edge_iff_adj (h : p.Represents T) (x y : V) : p.Edge x y ↔ T.Adj x y := by
  simpa using h.edge_iff x y

/-- Restore ambient vertex labels after recursing on an induced graph. -/
private theorem representsOn_map_val {s : Set V} {q : Pattern s} (h : q.Represents (T.induce s)) :
    (q.map Subtype.val).RepresentsOn T s := by
  have hm (x : V) : x ∈ (q.map Subtype.val).labels ↔ x ∈ s := by
    rw [labels_map, List.mem_map]
    exact ⟨fun ⟨a, _, e⟩ => e ▸ a.property, fun hx => ⟨⟨x, hx⟩, h.covers _, rfl⟩⟩
  refine ⟨by simpa only [labels_map] using h.nodup.map Subtype.val_injective, hm, ?_⟩
  intro x y
  constructor
  · intro he
    obtain ⟨hx, hy⟩ := mem_of_edge he
    obtain hx := (hm x).mp hx
    obtain hy := (hm y).mp hy
    exact ⟨hx, hy, (h.edge_iff_adj ⟨x, hx⟩ ⟨y, hy⟩).mp <|
      (edge_map_iff Subtype.val_injective q ⟨x, hx⟩ ⟨y, hy⟩).mp he⟩
  · rintro ⟨hx, hy, he⟩
    exact (edge_map_iff Subtype.val_injective q ⟨x, hx⟩ ⟨y, hy⟩).mpr <|
      (h.edge_iff_adj _ _).mpr he

/- Insert a leaf at its parent without changing the prescribed root. -/

/-- Replace the singleton bearing the parent's label by a one-child tree.
On a pattern with distinct labels this changes at most one singleton. -/
def insertLeaf [DecidableEq V] (parent leaf : V) : Pattern V → Pattern V
  | .root x => if x = parent then .graft (.root leaf) (.root x) else .root x
  | .graft a b => .graft (a.insertLeaf parent leaf) (b.insertLeaf parent leaf)

private theorem rootLabel_insertLeaf [DecidableEq V] (p : Pattern V) (a l : V) :
    (p.insertLeaf a l).rootLabel = p.rootLabel := by
  induction p with
  | root x => by_cases h : x = a <;> simp [insertLeaf, h]
  | graft _ _ _ ih => exact ih

private theorem mem_insertLeaf [DecidableEq V] (p : Pattern V) (a l x : V) :
    x ∈ (p.insertLeaf a l).labels ↔ x ∈ p.labels ∨ (a ∈ p.labels ∧ x = l) := by
  induction p with
  | root y => by_cases h : y = a <;> simp [insertLeaf, Ne.symm, or_comm, *]
  | graft c b ic ib => simp only [insertLeaf, labels, List.mem_append, ic, ib]; tauto

private theorem edge_insertLeaf [DecidableEq V] (p : Pattern V) (a l x y : V) :
    (p.insertLeaf a l).Edge x y ↔ p.Edge x y ∨ (a ∈ p.labels ∧ Link l a x y) := by
  induction p with
  | root z => by_cases h : z = a <;> simp [insertLeaf, Ne.symm, *]
  | graft c b ic ib =>
    simp only [insertLeaf, Edge, labels, List.mem_append, rootLabel_insertLeaf, ic, ib]
    tauto

private theorem nodup_insertLeaf [DecidableEq V] (p : Pattern V) (a l : V)
    (hd : p.labels.Nodup) (hl : l ∉ p.labels) : (p.insertLeaf a l).labels.Nodup := by
  induction p with
  | root x => by_cases h : x = a <;> simp_all [insertLeaf]
  | graft c b ic ib =>
    obtain ⟨hc, hb, hcb⟩ := List.nodup_append'.mp hd
    simp only [labels, List.mem_append, not_or] at hl
    refine (ic hc hl.1).append (ib hb hl.2) ?_
    intro x hxc hxb
    rw [mem_insertLeaf] at hxc hxb
    rcases hxc with hxc | ⟨hac, rfl⟩
    · rcases hxb with hxb | ⟨_, rfl⟩
      · exact hcb hxc hxb
      · exact hl.1 hxc
    · rcases hxb with hxb | ⟨hab, _⟩
      · exact hl.2 hxb
      · exact hcb hac hab

private theorem adj_split {l a : V} (ha : ∀ z, T.Adj l z ↔ z = a) (x y : V) :
    T.Adj x y ↔ (x ≠ l ∧ y ≠ l ∧ T.Adj x y) ∨ Link l a x y := by
  constructor
  · intro h
    by_cases hx : x = l
    · subst x; exact Or.inr (Or.inl ⟨rfl, (ha _).mp h⟩)
    by_cases hy : y = l
    · subst y; exact Or.inr (Or.inr ⟨(ha _).mp h.symm, rfl⟩)
    exact Or.inl ⟨hx, hy, h⟩
  · rintro (⟨_, _, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h
    · exact (ha _).mpr rfl
    · exact ((ha _).mpr rfl).symm

private theorem represents_insertLeaf [DecidableEq V] {l a : V}
    (hp : p.RepresentsOn T {l}ᶜ) (ha : ∀ z, T.Adj l z ↔ z = a) :
    (p.insertLeaf a l).Represents T := by
  have ham : a ∈ p.labels := (hp.mem_iff a).mpr ((ha a).mpr rfl).ne'
  refine ⟨nodup_insertLeaf p a l hp.nodup (by simp [hp.mem_iff]), ?_, ?_⟩
  · intro x; simp [mem_insertLeaf, ham, hp.mem_iff, em']
  · intro x y
    simpa [edge_insertLeaf, hp.edge_iff, ham] using (adj_split ha x y).symm

private theorem leaf_data [Fintype V] [DecidableRel T.Adj] {l : V} (hT : T.IsTree)
    (hd : T.degree l = 1) : (T.induce {l}ᶜ).IsTree ∧ ∃ a, ∀ x, T.Adj l x ↔ x = a := by
  obtain ⟨a, hla, ha⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hd
  refine ⟨⟨hT.connected.induce_compl_singleton_of_degree_eq_one hd, hT.isAcyclic.induce _⟩,
    a, fun x => ⟨ha x, ?_⟩⟩
  rintro rfl
  exact hla

private theorem rooted_aux (V : Type*) [Fintype V] :
    ∀ (T : SimpleGraph V), T.IsTree → ∀ r : V, ∃ p : Pattern V, p.rootLabel = r ∧ p.Represents T := by
  classical
  apply Fintype.induction_subsingleton_or_nontrivial (P := fun X _ =>
    ∀ (G : SimpleGraph X), G.IsTree → ∀ r : X, ∃ q : Pattern X, q.rootLabel = r ∧ q.Represents G) V
  · intro V _ _ T _ r
    refine ⟨.root r, rfl, ⟨by simp, fun x => by simp [Subsingleton.elim x r], ?_⟩⟩
    intro x y
    simp [Subsingleton.elim x y]
  · intro V _ _ ih T hT r
    obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨l, hr, hd⟩ : ∃ l, r ≠ l ∧ T.degree l = 1 := by
      by_cases he : r = u
      · exact ⟨v, he ▸ huv, hv⟩
      · exact ⟨u, he, hu⟩
    obtain ⟨hs, a, ha⟩ := leaf_data hT hd
    let s : Set V := {l}ᶜ
    have hlt : Fintype.card s < Fintype.card V :=
      Fintype.card_subtype_lt (x := l) (by simp [s])
    obtain ⟨q, hqr, hq⟩ := ih s hlt (T.induce s) hs ⟨r, hr⟩
    exact ⟨(q.map Subtype.val).insertLeaf a l, by simp [rootLabel_insertLeaf, hqr],
      represents_insertLeaf (representsOn_map_val hq) ha⟩

/-- Every finite tree has a depth-first pattern with any prescribed root. -/
theorem exists_rooted [Finite V] (hT : T.IsTree) (r : V) :
    ∃ p : Pattern V, p.rootLabel = r ∧ p.Represents T := by
  let := Fintype.ofFinite V
  exact rooted_aux V T hT r

/-- A chosen ordered representation together with its root and correctness certificate. -/
noncomputable def ofTree [Finite V] (hT : T.IsTree) (r : V) :
    {p : Pattern V // p.rootLabel = r ∧ p.Represents T} :=
  Classical.indefiniteDescription _ (exists_rooted hT r)

/-- A leaf and the entire remaining tree, rooted at the leaf's unique neighbor. -/
structure IsLeafSplit (T : SimpleGraph V) (leaf : V) (rest : Pattern V) : Prop where
  restRep : rest.RepresentsOn T {leaf}ᶜ
  adj_leaf : ∀ x, T.Adj leaf x ↔ x = rest.rootLabel

/-- The ordered pattern for the remainder of any nontrivial finite tree.
No vertex of the remainder is relabelled to a new ambient type. -/
theorem exists_leaf_split [Finite V] [Nontrivial V] (hT : T.IsTree) :
    ∃ (l : V) (p : Pattern V), IsLeafSplit T l p := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨l, hd⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨hs, a, ha⟩ := leaf_data hT hd
  obtain ⟨q, hroot, hq⟩ := exists_rooted hs ⟨a, ((ha a).mpr rfl).ne'⟩
  exact ⟨l, q.map Subtype.val, representsOn_map_val hq, by simpa [hroot] using ha⟩

variable {l : V}

/-- Take the leaf as the first child and retain its neighbor as root. -/
theorem IsLeafSplit.represents_neighborRoot (h : IsLeafSplit T l p) :
    (graft (.root l) p).Represents T := by
  refine ⟨by simp [h.restRep.mem_iff, h.restRep.nodup], ?_, ?_⟩
  · intro x; simp [h.restRep.mem_iff, em]
  · intro x y; simpa [h.restRep.edge_iff] using (adj_split h.adj_leaf x y).symm

/-- Alternatively take the leaf as root and the entire remainder as its only child. -/
theorem IsLeafSplit.represents_leafRoot (h : IsLeafSplit T l p) :
    (graft p (.root l)).Represents T := by
  have h' := h.represents_neighborRoot
  refine ⟨List.nodup_append_comm.mp h'.nodup, ?_, ?_⟩
  · intro x; simpa [or_comm] using h'.mem_iff x
  · intro x y; simpa [Link, or_comm] using h'.edge_iff x y

theorem RepresentsOn.length_labels {s : Set V} [Fintype s] (h : p.RepresentsOn T s) :
    p.labels.length = Fintype.card s := by
  classical
  rw [← List.toFinset_card_of_nodup h.nodup, ← Set.toFinset_card]
  congr 1
  ext x
  simpa using h.mem_iff x

/-- For the usual `k`-edge tree, the pattern to scan after reserving a leaf has `k` labels. -/
theorem exists_leaf_split_fin {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (hT : T.IsTree) (hk : 1 ≤ k) :
    ∃ (l : Fin (k + 1)) (p : Pattern (Fin (k + 1))), IsLeafSplit T l p ∧ p.labels.length = k := by
  classical
  let : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨l, p, h⟩ := exists_leaf_split hT
  refine ⟨l, p, h, ?_⟩
  rw [h.restRep.length_labels, Fintype.card_compl_set]
  simp

/- Transferring scanner output. No part of extraction or transfer assumes a
   particular scanning algorithm or any degree property of the host graph. -/

/-- Edge part of scanner success: each graft lands on a host edge. -/
@[simp] def Fits (G : SimpleGraph W) (f : V → W) : Pattern V → Prop
  | .root _ => True
  | .graft a b => a.Fits G f ∧ b.Fits G f ∧ G.Adj (f a.rootLabel) (f b.rootLabel)

variable {G : SimpleGraph W} {f : V → W}

theorem Fits.map_edge (hf : p.Fits G f) {x y : V} (he : p.Edge x y) : G.Adj (f x) (f y) := by
  induction p with
  | root => exact False.elim he
  | graft a b ia ib =>
    obtain ⟨ha, hb, hlink⟩ := hf
    rcases he with he | he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ia ha he
    · exact ib hb he
    · exact hlink
    · exact hlink.symm

theorem fits_iff_forall_edge : p.Fits G f ↔ ∀ x y, p.Edge x y → G.Adj (f x) (f y) := by
  refine ⟨fun hf _ _ => hf.map_edge, ?_⟩
  induction p with
  | root => exact fun _ => trivial
  | graft a b ia ib =>
    exact fun h => ⟨ia fun x y he => h x y (Or.inl he),
      ib fun x y he => h x y (Or.inr (Or.inl he)),
      h _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

/-- A successful assignment is already the vertex function of a Mathlib copy. -/
def Represents.copyOfScan (h : p.Represents T) (hd : (p.labels.map f).Nodup) (hf : p.Fits G f) :
    T.Copy G where
  toHom := ⟨f, fun {x y} hxy => hf.map_edge ((h.edge_iff_adj x y).mpr hxy)⟩
  injective' := fun {x y} => List.inj_on_of_nodup_map hd (h.covers x) (h.covers y)

theorem Represents.isContained_of_scan (h : p.Represents T)
    (hd : (p.labels.map f).Nodup) (hf : p.Fits G f) : T.IsContained G :=
  ⟨h.copyOfScan hd hf⟩

theorem map_congr {g : V → W} (h : ∀ x ∈ p.labels, f x = g x) : p.map f = p.map g := by
  induction p with
  | root x => simp [h x (by simp)]
  | graft a b ia ib =>
    exact congrArg₂ graft (ia fun x hx => h x (List.mem_append_left _ hx))
      (ib fun x hx => h x (List.mem_append_right _ hx))

@[simp] theorem fits_map {X : Type*} (q : Pattern X) (e : X → V) :
    (q.map e).Fits G f ↔ q.Fits G (f ∘ e) := by induction q <;> simp_all

/-- Extend at the reserved vertex. The copy sends the leaf to `v` and agrees
with the scanner *everywhere* on the remainder, including its root. The old
value `f l` is irrelevant. -/
theorem IsLeafSplit.extend_scan (h : IsLeafSplit T l p) {v : W}
    (hd : (p.labels.map f).Nodup) (hf : p.Fits G f) (hv : v ∉ p.labels.map f)
    (he : G.Adj (f p.rootLabel) v) :
    ∃ c : T.Copy G, c l = v ∧ ∀ x ∈ p.labels, c x = f x := by
  classical
  let g := Function.update f l v
  have gl : g l = v := Function.update_self ..
  have agree (x : V) (hx : x ∈ p.labels) : g x = f x :=
    Function.update_of_ne ((h.restRep.mem_iff x).mp hx) ..
  have hmap : p.map g = p.map f := map_congr agree
  have hg : p.Fits G g := by
    have : (p.map g).Fits G id := by rw [hmap]; simpa using hf
    simpa using this
  have hlist : p.labels.map g = p.labels.map f := by simpa using congrArg labels hmap
  refine ⟨h.represents_neighborRoot.copyOfScan (f := g) ?_ ?_, gl, agree⟩
  · simp [gl, hlist, hv, hd]
  · exact ⟨trivial, hg, by simpa [gl, agree _ p.rootLabel_mem] using he.symm⟩

/-- Directed-edge form: the scanner fixes the remaining root at `u` and
never uses `v`; the reserved leaf is sent to `v`. -/
theorem IsLeafSplit.isContained_of_scan (h : IsLeafSplit T l p) {u v : W}
    (hd : (p.labels.map f).Nodup) (hf : p.Fits G f) (hu : f p.rootLabel = u)
    (hv : v ∉ p.labels.map f) (huv : G.Adj u v) : T.IsContained G := by
  obtain ⟨c, _, _⟩ := h.extend_scan hd hf hv (hu ▸ huv)
  exact ⟨c⟩

/- A shape-only scanner need not produce a function on the original vertex
   type. Its host-labelled output determines such a function on the labels. -/

/-- Two labellings of the same ordered shape are related by a function if the
source labels are distinct. There is no condition on the function off those labels. -/
theorem exists_map_eq_of_shape {q : Pattern W} (hd : p.labels.Nodup) (hs : p.shape = q.shape) :
    ∃ f : V → W, p.map f = q := by
  classical
  induction p generalizing q with
  | root x =>
    cases q with
    | root w => exact ⟨fun _ => w, rfl⟩
    | graft c d => cases hs
  | graft a b ia ib =>
    cases q with
    | root w => cases hs
    | graft c d =>
      obtain ⟨ha, hb, hab⟩ := List.nodup_append'.mp hd
      obtain ⟨hac, hbd⟩ := Shape.graft.inj hs
      obtain ⟨f, hfc⟩ := ia ha hac
      obtain ⟨g, hgd⟩ := ib hb hbd
      let fg (x : V) := if x ∈ a.labels then f x else g x
      refine ⟨fg, congrArg₂ graft (Eq.trans (map_congr ?_) hfc) (Eq.trans (map_congr ?_) hgd)⟩
      · exact fun x hx => if_pos hx
      · exact fun x hx => if_neg (fun hax => hab hax hx)

/-- Shape-only interface: a host-labelled output of the correct shape with
no repeated labels and valid graft edges gives containment. -/
theorem Represents.isContained_of_shape (h : p.Represents T) {q : Pattern W}
    (hs : p.shape = q.shape) (hd : q.labels.Nodup) (hf : q.Fits G id) : T.IsContained G := by
  obtain ⟨f, rfl⟩ := exists_map_eq_of_shape h.nodup hs
  exact h.isContained_of_scan (f := f) (by simpa using hd) (by simpa using hf)

/-- Shape-only interface after reserving an adjacent host vertex for the leaf. -/
theorem IsLeafSplit.isContained_of_shape (h : IsLeafSplit T l p) {q : Pattern W} {v : W}
    (hs : p.shape = q.shape) (hd : q.labels.Nodup) (hf : q.Fits G id)
    (hv : v ∉ q.labels) (he : G.Adj q.rootLabel v) : T.IsContained G := by
  apply h.represents_neighborRoot.isContained_of_shape (q := graft (.root v) q)
  · simp [hs]
  · simp [hd, hv]
  · simpa [hf] using he.symm

/-- End-to-end transfer for a scanner on unlabelled `k`-vertex shapes. Both
its host pattern and its unused neighbor may depend on the requested shape. -/
theorem isContained_of_leaf_scanner {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (hT : T.IsTree) (hk : 1 ≤ k)
    (scan : ∀ s : Shape, s.vertices = k → ∃ (q : Pattern W) (v : W),
      q.shape = s ∧ q.labels.Nodup ∧ q.Fits G id ∧ v ∉ q.labels ∧ G.Adj q.rootLabel v) :
    T.IsContained G := by
  obtain ⟨l, p, h, hn⟩ := exists_leaf_split_fin hT hk
  obtain ⟨q, v, hs, hd, hf, hv, he⟩ := scan p.shape (by simpa using hn)
  exact h.isContained_of_shape hs.symm hd hf hv he

end Pattern
end TreeOrder
