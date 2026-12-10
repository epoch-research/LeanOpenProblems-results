import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic

/-!
# Expanding graph edges into disjoint physical paths

`EdgePathModel G H` is geometric input: an embedding of branch vertices and
an unoriented, vertex-simple `H.Walk` for each edge of `G`. Interiors avoid
all branch vertices and interiors of different edges are disjoint. No
path-expansion, ownership, or connectivity conclusion is an input field.

Expansion is literal concatenation of these walks, not path extraction.
In particular it does not discard edges. The API applies to arbitrary
walks, paths, trails and cycles, without finiteness assumptions.
-/

set_option linter.style.openClassical false

open SimpleGraph

namespace PhysicalEdgeExpansion

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The interior of a walk, excluding its two endpoints. -/
def interior {a b : W} (p : H.Walk a b) : Set W :=
  {z | z ∈ p.support ∧ z ≠ a ∧ z ≠ b}

/-- A genuine ambient edge has no new interior vertex. -/
@[simp] theorem interior_toWalk {a b : W} (h : H.Adj a b) : interior h.toWalk = ∅ := by
  ext z
  simp [interior, Adj.toWalk]
  tauto

/-- An actual internally disjoint family of edge paths, with embedded branch
vertices. Reversal identifies the two orientations of each undirected edge. -/
structure EdgePathModel (G : SimpleGraph V) (H : SimpleGraph W) where
  vertex : V ↪ W
  edgePath : ∀ {a b : V}, G.Adj a b → H.Walk (vertex a) (vertex b)
  simple : ∀ {a b : V} (h : G.Adj a b), (edgePath h).IsPath
  reverse : ∀ {a b : V} (h : G.Adj a b), edgePath h.symm = (edgePath h).reverse
  branch : ∀ {a b : V} (h : G.Adj a b) (x : V),
    vertex x ∈ (edgePath h).support → x = a ∨ x = b
  disjoint : ∀ {a b c d : V} (h : G.Adj a b) (k : G.Adj c d),
    s(a, b) ≠ s(c, d) → Disjoint (interior (edgePath h)) (interior (edgePath k))

namespace EdgePathModel

variable (D : EdgePathModel G H)

@[simp] theorem vertex_mem_edgePath {a b : V} (h : G.Adj a b) (x : V) :
    D.vertex x ∈ (D.edgePath h).support ↔ x = a ∨ x = b := by
  refine ⟨D.branch h x, ?_⟩
  rintro (rfl | rfl)
  · exact (D.edgePath h).start_mem_support
  · exact (D.edgePath h).end_mem_support

/-- Support is independent of the orientation used to name an edge. -/
theorem edgePath_support_congr {a b c d : V} (h : G.Adj a b) (k : G.Adj c d)
    (he : s(a, b) = s(c, d)) (z : W) :
    z ∈ (D.edgePath h).support ↔ z ∈ (D.edgePath k).support := by
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [D.reverse h.symm]
    simp

/-- Edge membership is independent of orientation, including length-one paths. -/
theorem edgePath_edges_congr {a b c d : V} (h : G.Adj a b) (k : G.Adj c d)
    (he : s(a, b) = s(c, d)) (e : Sym2 W) :
    e ∈ (D.edgePath h).edges ↔ e ∈ (D.edgePath k).edges := by
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [D.reverse h.symm]
    simp

/-- Paths of distinct source edges can meet only at branch endpoints. -/
theorem edgePath_inter {a b c d : V} (h : G.Adj a b) (k : G.Adj c d)
    (hne : s(a, b) ≠ s(c, d)) {z : W}
    (hz : z ∈ (D.edgePath h).support) (hz' : z ∈ (D.edgePath k).support) :
    z = D.vertex a ∨ z = D.vertex b := by
  classical
  by_contra hn
  have hza : z ≠ D.vertex a := fun he => hn (Or.inl he)
  have hzb : z ≠ D.vertex b := fun he => hn (Or.inr he)
  have hzc : z ≠ D.vertex c := by
    intro he
    subst z
    rcases D.branch h c hz with rfl | rfl <;> contradiction
  have hzd : z ≠ D.vertex d := by
    intro he
    subst z
    rcases D.branch h d hz with rfl | rfl <;> contradiction
  exact Set.disjoint_left.mp (D.disjoint h k hne)
    (show z ∈ interior (D.edgePath h) from ⟨hz, hza, hzb⟩)
    (show z ∈ interior (D.edgePath k) from ⟨hz', hzc, hzd⟩)

/-- Every physical edge has at most one undirected source-edge owner. This
is proved from vertex/interior disjointness, not assumed as input. -/
theorem edge_owner_unique {a b c d : V} (h : G.Adj a b) (k : G.Adj c d)
    {e : Sym2 W} (he : e ∈ (D.edgePath h).edges) (he' : e ∈ (D.edgePath k).edges) :
    s(a, b) = s(c, d) := by
  classical
  by_contra hne
  induction e using Sym2.ind with | _ x y =>
    have hx := D.edgePath_inter h k hne
      ((D.edgePath h).fst_mem_support_of_mem_edges he)
      ((D.edgePath k).fst_mem_support_of_mem_edges he')
    have hy := D.edgePath_inter h k hne
      ((D.edgePath h).snd_mem_support_of_mem_edges he)
      ((D.edgePath k).snd_mem_support_of_mem_edges he')
    have hxy := (D.edgePath h).adj_of_mem_edges he |>.ne
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · have ha := D.branch k a ((D.edgePath k).fst_mem_support_of_mem_edges he')
      have hb := D.branch k b ((D.edgePath k).snd_mem_support_of_mem_edges he')
      apply hne
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (h.ne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (h.ne rfl).elim
    · have hb := D.branch k b ((D.edgePath k).fst_mem_support_of_mem_edges he')
      have ha := D.branch k a ((D.edgePath k).snd_mem_support_of_mem_edges he')
      apply hne
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (h.ne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (h.ne rfl).elim
    · exact hxy rfl

/-- Literal edge-by-edge expansion into ambient walks. -/
def expand {a b : V} : G.Walk a b → H.Walk (D.vertex a) (D.vertex b)
  | .nil => .nil
  | .cons h p => (D.edgePath h).append (expand p)

@[simp] theorem expand_nil (a : V) : D.expand (.nil : G.Walk a a) = .nil := rfl

@[simp] theorem expand_cons {a b c : V} (h : G.Adj a b) (p : G.Walk b c) :
    D.expand (.cons h p) = (D.edgePath h).append (D.expand p) := rfl

@[simp] theorem expand_append {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    D.expand (p.append q) = (D.expand p).append (D.expand q) := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, Walk.append_assoc]

@[simp] theorem expand_reverse {a b : V} (p : G.Walk a b) :
    D.expand p.reverse = (D.expand p).reverse := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [Walk.reverse_cons, expand_append, expand_cons, expand_nil,
      Walk.append_nil, ih, Walk.reverse_append]
    exact congrArg (fun q => (D.expand p).reverse.append q) (D.reverse h)

/-- No edge is lost or added by expansion: exactly the paths of traversed
source edges are concatenated, in either orientation. -/
theorem mem_expand_edges {a b : V} (p : G.Walk a b) (e : Sym2 W) :
    e ∈ (D.expand p).edges ↔
      ∃ (x y : V) (h : G.Adj x y), s(x, y) ∈ p.edges ∧ e ∈ (D.edgePath h).edges := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [expand_cons, Walk.edges_append, List.mem_append, ih]
    constructor
    · rintro (he | ⟨x, y, k, hk, he⟩)
      · exact ⟨a, b, h, by simp, he⟩
      · exact ⟨x, y, k, by simp [hk], he⟩
    · rintro ⟨x, y, k, hk, he⟩
      rcases List.mem_cons.mp hk with heq | hk
      · exact Or.inl ((D.edgePath_edges_congr k h heq e).mp he)
      · exact Or.inr ⟨x, y, k, hk, he⟩

/-- The entire replacement of a traversed source edge is present, including
both endpoints, regardless of traversal orientation. -/
theorem edgePath_support_subset_expand {a b x y : V} (p : G.Walk a b)
    (h : G.Adj x y) (he : s(x, y) ∈ p.edges) :
    (D.edgePath h).support ⊆ (D.expand p).support := by
  induction p with
  | nil => simp at he
  | @cons a b c k p ih =>
    rcases List.mem_cons.mp he with heq | he
    · intro z hz
      apply Walk.support_subset_support_append_left
      exact (D.edgePath_support_congr h k heq z).mp hz
    · exact fun z hz => Walk.support_subset_support_append_right _ _ (ih he hz)

/-- Expansion preserves exactly which branch vertices are visited. -/
@[simp] theorem vertex_mem_expand_support {a b : V} (p : G.Walk a b) (x : V) :
    D.vertex x ∈ (D.expand p).support ↔ x ∈ p.support := by
  induction p with
  | nil => simp [D.vertex.injective.eq_iff]
  | @cons a b c h p ih =>
    rw [expand_cons, Walk.mem_support_append_iff, D.vertex_mem_edgePath, ih]
    simp only [Walk.support_cons, List.mem_cons]
    have hb := p.start_mem_support
    aesop

/-- Exact ambient vertex support, with a redundant branch-vertex clause to
cover the zero-edge walk as well. -/
theorem mem_expand_support {a b : V} (p : G.Walk a b) (z : W) :
    z ∈ (D.expand p).support ↔
      (∃ x ∈ p.support, D.vertex x = z) ∨
      ∃ (x y : V) (h : G.Adj x y), s(x, y) ∈ p.edges ∧ z ∈ (D.edgePath h).support := by
  constructor
  · induction p with
    | nil => simp [eq_comm]
    | @cons a b c h p ih =>
      rw [expand_cons, Walk.mem_support_append_iff]
      rintro (hz | hz)
      · exact Or.inr ⟨a, b, h, by simp, hz⟩
      · rcases ih hz with ⟨x, hx, he⟩ | ⟨x, y, k, hk, hz⟩
        · exact Or.inl ⟨x, by simp [hx], he⟩
        · exact Or.inr ⟨x, y, k, by simp [hk], hz⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, y, h, he, hz⟩)
    · exact (D.vertex_mem_expand_support p x).mpr hx
    · exact D.edgePath_support_subset_expand p h he hz

/-- A replacement for an edge not traversed by a walk can meet the expanded
walk only at its branch endpoints. -/
theorem edgePath_inter_expand {a b x y : V} (h : G.Adj x y) (p : G.Walk a b)
    (he : s(x, y) ∉ p.edges) {z : W} (hz : z ∈ (D.edgePath h).support)
    (hp : z ∈ (D.expand p).support) : z = D.vertex x ∨ z = D.vertex y := by
  rcases (D.mem_expand_support p z).mp hp with ⟨w, _, rfl⟩ | ⟨c, d, k, hk, hz'⟩
  · rcases D.branch h w hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact D.edgePath_inter h k (fun hh => he (hh ▸ hk)) hz hz'

/-- A useful Walk gluing lemma: two simple paths sharing only their joining
vertex concatenate to a simple path. -/
theorem isPath_append_of_inter {a b c : W} {p : H.Walk a b} {q : H.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath)
    (hi : ∀ z, z ∈ p.support → z ∈ q.support → z = b) : (p.append q).IsPath := by
  apply Walk.IsPath.mk'
  rw [Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro z hz hz'
  have he := hi z hz (List.mem_of_mem_tail hz')
  subst z
  have hn := hq.support_nodup
  rw [← q.cons_tail_support, List.nodup_cons] at hn
  exact hn.1 hz'

/-- The expansion of every vertex-simple source path is vertex-simple. -/
theorem expand_isPath {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    (D.expand p).IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons a b c h p ih =>
    obtain ⟨hp, ha⟩ := (Walk.cons_isPath_iff h p).mp hp
    apply isPath_append_of_inter (D.simple h) (ih hp)
    intro z hz hz'
    have he : s(a, b) ∉ p.edges := fun he => ha (p.fst_mem_support_of_mem_edges he)
    rcases D.edgePath_inter_expand h p he hz hz' with rfl | heq
    · exact (ha ((D.vertex_mem_expand_support p a).mp hz')).elim
    · exact heq

/-- Pairwise vertex-disjoint source supports remain disjoint, including every
new interior vertex. The converse is also valid. -/
theorem disjoint_expand_support_iff {a b c d : V} (p : G.Walk a b) (q : G.Walk c d) :
    List.Disjoint (D.expand p).support (D.expand q).support ↔
      List.Disjoint p.support q.support := by
  constructor
  · intro hd x hp hq
    exact hd ((D.vertex_mem_expand_support p x).mpr hp)
      ((D.vertex_mem_expand_support q x).mpr hq)
  · intro hd z hp hq
    rcases (D.mem_expand_support p z).mp hp with ⟨x, hx, rfl⟩ | ⟨x, y, h, he, hz⟩
    · exact hd hx ((D.vertex_mem_expand_support q x).mp hq)
    · have hn : s(x, y) ∉ q.edges := fun heq =>
        hd (p.fst_mem_support_of_mem_edges he) (q.fst_mem_support_of_mem_edges heq)
      rcases D.edgePath_inter_expand h q hn hz hq with rfl | rfl
      · exact hd (p.fst_mem_support_of_mem_edges he)
          ((D.vertex_mem_expand_support q x).mp hq)
      · exact hd (p.snd_mem_support_of_mem_edges he)
          ((D.vertex_mem_expand_support q y).mp hq)

/-- A physical edge is owned by the undirected source edge whose path uses it. -/
def Owns (source : Sym2 V) (physical : Sym2 W) : Prop :=
  ∃ (x y : V) (h : G.Adj x y), source = s(x, y) ∧ physical ∈ (D.edgePath h).edges

@[simp] theorem owns_edge_iff {x y : V} (h : G.Adj x y) (e : Sym2 W) :
    D.Owns s(x, y) e ↔ e ∈ (D.edgePath h).edges := by
  constructor
  · rintro ⟨a, b, k, he, hk⟩
    exact (D.edgePath_edges_congr k h he.symm e).mp hk
  · exact fun he => ⟨x, y, h, rfl, he⟩

theorem owns_unique {e : Sym2 W} {a b : Sym2 V} (ha : D.Owns a e) (hb : D.Owns b e) :
    a = b := by
  obtain ⟨x, y, h, rfl, he⟩ := ha
  obtain ⟨z, w, k, rfl, he'⟩ := hb
  exact D.edge_owner_unique h k he he'

/-- Exact, unique source-edge ownership in an expanded walk. -/
theorem mem_expand_edges_iff_unique_owner {a b : V} (p : G.Walk a b) (e : Sym2 W) :
    e ∈ (D.expand p).edges ↔ ∃! source : Sym2 V, source ∈ p.edges ∧ D.Owns source e := by
  constructor
  · intro he
    obtain ⟨x, y, h, hs, he⟩ := (D.mem_expand_edges p e).mp he
    refine ⟨s(x, y), ⟨hs, (D.owns_edge_iff h e).mpr he⟩, ?_⟩
    intro source hsource
    exact D.owns_unique hsource.2 ((D.owns_edge_iff h e).mpr he)
  · rintro ⟨source, ⟨hs, x, y, h, rfl, he⟩, _⟩
    exact (D.mem_expand_edges p e).mpr ⟨x, y, h, hs, he⟩

/-- Edges of an expanded simple path occur once, not just at least once. -/
theorem expanded_edge_count [DecidableEq W] {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) {e : Sym2 W} (he : e ∈ (D.expand p).edges) :
    (D.expand p).edges.count e = 1 :=
  (D.expand_isPath hp).isTrail.count_edges_eq_one he

/-- Replacing an edge by a nonempty path cannot shorten a walk. -/
theorem length_le_expand {a b : V} (p : G.Walk a b) : p.length ≤ (D.expand p).length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have hn : 0 < (D.edgePath h).length := Walk.not_nil_iff_lt_length.mp
      (Walk.not_nil_of_ne (D.vertex.injective.ne h.ne))
    simp only [expand_cons, Walk.length_append, Walk.length_cons]
    omega

/-- Literal expansion preserves trails as well as paths. -/
theorem expand_isTrail {a b : V} {p : G.Walk a b} (hp : p.IsTrail) :
    (D.expand p).IsTrail := by
  induction p with
  | nil => exact Walk.IsTrail.nil
  | @cons a b c h p ih =>
    obtain ⟨hp, he⟩ := (Walk.isTrail_cons h p).mp hp
    rw [expand_cons, Walk.isTrail_append]
    refine ⟨(D.simple h).isTrail, ih hp, ?_⟩
    intro e hh he'
    obtain ⟨x, y, k, hk, hh'⟩ := (D.mem_expand_edges p e).mp he'
    exact he ((D.edge_owner_unique h k hh hh') ▸ hk)

/-- A simple path never revisits its starting vertex. -/
theorem start_not_mem_tail_of_isPath {a b : W} {p : H.Walk a b} (hp : p.IsPath) :
    a ∉ p.support.tail := by
  have hn := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hn
  exact hn.1

/-- The same subdivision API preserves genuine simple cycles. This does not
assume a cycle/rotation conclusion in the geometric input. -/
theorem expand_isCycle {a : V} {p : G.Walk a a} (hc : p.IsCycle) :
    (D.expand p).IsCycle := by
  cases p with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | @cons a b _ h p =>
    obtain ⟨hp, he⟩ := (Walk.cons_isCycle_iff p h).mp hc
    apply (D.simple h).isCycle_append (D.expand_isPath hp)
    · intro z hz hz'
      have hi := D.edgePath_inter_expand h p he
        (List.mem_of_mem_tail hz) (List.mem_of_mem_tail hz')
      rcases hi with rfl | rfl
      · exact start_not_mem_tail_of_isPath (D.simple h) hz
      · exact start_not_mem_tail_of_isPath (D.expand_isPath hp) hz'
    · right
      have hl := hc.three_le_length
      have hl' := D.length_le_expand p
      simp only [Walk.length_cons] at hl
      omega

/-- Ordinary graph embeddings are the length-one special case. -/
def ofEmbedding (f : G ↪g H) : EdgePathModel G H where
  vertex := f.toEmbedding
  edgePath h := (f.toHom.map_adj h).toWalk
  simple h := (f.toHom.map_adj h).isPath_toWalk
  reverse h := rfl
  branch := by
    intro a b h x hx
    simpa [Adj.toWalk, f.injective.eq_iff] using hx
  disjoint := by
    intro a b c d h k _
    apply Set.disjoint_left.mpr
    intro z hz _
    obtain ⟨hz, hza, hzb⟩ := hz
    have hz' : z = f a ∨ z = f b := by simpa [Adj.toWalk] using hz
    exact hz'.elim hza hzb

/-- In the length-one case expansion is exactly Mathlib's walk map. -/
@[simp] theorem expand_ofEmbedding (f : G ↪g H) {a b : V} (p : G.Walk a b) :
    (ofEmbedding f).expand p = p.map f.toHom := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    change Walk.cons (f.toHom.map_adj h) ((ofEmbedding f).expand p) =
      Walk.cons (f.toHom.map_adj h) (p.map f.toHom)
    rw [ih]
    rfl

end EdgePathModel
end PhysicalEdgeExpansion
