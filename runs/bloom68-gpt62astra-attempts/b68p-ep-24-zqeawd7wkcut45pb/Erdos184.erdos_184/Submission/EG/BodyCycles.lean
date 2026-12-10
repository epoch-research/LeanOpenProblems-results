import Submission.EG.RouteDegree
import Submission.EG.SparseCycles
import Submission.EG.ClosePacketWords

/-! # Closing a body with two arms and a return word

Write the two words **whole**, in the order `p ++ q`. If `p` goes from `x`
to `y` and `q` from `a` to `b`, the two seams are `y–a` and `b–x`.
In particular `q = [a]` needs no special case and makes a valid return.
-/
namespace EG.Body
open Route

/-- Edges charged to the return, including its two arms. The internal line
contributes no edges if `q` is a singleton. -/
def returnEdges (x y a b : ℕ) (q : List ℕ) : Edges :=
  {s(y,a), s(b,x)} ∪ pathEdges q

/-- The ordered two-block identity (before forgetting edge multiplicities).
It uses only the endpoints, not simplicity or disjointness. -/
theorem ring_append {p q : List ℕ} {x y a b : ℕ} (pf : p.head? = some x)
    (pl : p.getLast? = some y) (qf : q.head? = some a) (ql : q.getLast? = some b) :
    ring (p ++ q) = line p ++ [s(y,a)] ++ line q ++ [s(b,x)] := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp pf
  have hq : q ≠ [] := by rintro rfl; simp at qf
  change line (((x :: t) ++ q) ++ [x]) = _
  rw [CyclicWord.line_append ((List.getLast?_append_of_ne_nil _ hq).trans ql)
    (show [x].head? = some x from rfl), CyclicWord.line_append pl qf]
  simp [line]

/-- Exact finset charged to the cycle, including the closing edge to `x`. -/
theorem ring_append_edges {p q : List ℕ} {x y a b : ℕ} (pf : p.head? = some x)
    (pl : p.getLast? = some y) (qf : q.head? = some a) (ql : q.getLast? = some b) :
    (ring (p ++ q)).toFinset = pathEdges p ∪ returnEdges x y a b q := by
  rw [ring_append pf pl qf ql]
  ext e
  simp only [returnEdges, pathEdges, List.mem_toFinset, List.mem_append, List.mem_singleton,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

variable {F R : Edges} {S T : VSet} {x y a b : ℕ} {p q : List ℕ}

/-- Only the two words being closed must be vertex-disjoint. There is no
restriction on the return meeting the vertices of *other* bodies. -/
theorem simple_append (hp : Path F S x y p) (hxy : x ≠ y) (hq : Path R T a b q)
    (dis : Disjoint p.toFinset q.toFinset) : (p ++ q).Nodup ∧ 3 ≤ (p ++ q).length := by
  refine ⟨List.nodup_append.mpr ⟨hp.simple, hq.simple, ?_⟩, ?_⟩
  · rintro v hv _ hw rfl
    exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hw)
  · obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hp.first
    have ht' : t ≠ [] := by rintro rfl; exact hxy (by simpa [ht] using hp.last)
    have := List.length_pos_iff.mpr ht'
    have := List.length_pos_iff.mpr hq.nonempty
    simp only [ht, List.length_append, List.length_cons]
    omega

/-- One simple cycle atom, with no assumptions about the ambient graphs
beyond validity of the two paths. Actual arm membership can be recorded in
`ReturnPath` when charging these edges to a supply. -/
theorem atom_of_paths (hp : Path F S x y p) (hxy : x ≠ y) (hq : Path R T a b q)
    (dis : Disjoint p.toFinset q.toFinset) : Atom (pathEdges p ∪ returnEdges x y a b q) := by
  obtain ⟨hn, hl⟩ := simple_append hp hxy hq dis
  exact .inr ⟨p ++ q, hn, hl, (ring_append_edges hp.first hp.last hq.first hq.last).symm⟩

/-- An actual return through `T`, charged to `R`. The disjointness is local
in the body `p`, not a condition on the support `S` of the entire family. -/
structure ReturnPath (R : Edges) (T : VSet) (x y a b : ℕ) (p q : List ℕ) : Prop where
  valid : Path R T a b q
  avoids : Disjoint p.toFinset T
  out_arm : s(y,a) ∈ R
  back_arm : s(b,x) ∈ R

theorem ReturnPath.edges_subset (r : ReturnPath R T x y a b p q) : returnEdges x y a b q ⊆ R :=
  Finset.union_subset (Finset.insert_subset r.out_arm (Finset.singleton_subset_iff.mpr r.back_arm)) r.valid.edges

/-- The two true arm edges are distinct even if the ports of the return coincide. -/
theorem ReturnPath.arms_ne (r : ReturnPath R T x y a b p q) (hp : Path F S x y p) (hxy : x ≠ y) :
    s(y,a) ≠ s(b,x) := by
  intro he
  rcases Sym2.eq_iff.mp he with ⟨hyb, _⟩ | ⟨hyx, _⟩
  · have hy := List.mem_toFinset.mpr (List.mem_of_getLast? hp.last)
    exact Finset.disjoint_left.mp r.avoids hy (hyb ▸ r.valid.vertices
      (List.mem_toFinset.mpr (List.mem_of_getLast? r.valid.last)))
  · exact hxy hyx.symm

theorem ReturnPath.atom (r : ReturnPath R T x y a b p q) (hp : Path F S x y p) (hxy : x ≠ y) :
    Atom (pathEdges p ∪ returnEdges x y a b q) :=
  atom_of_paths hp hxy r.valid (r.avoids.mono_right r.valid.vertices)

/-- Every edge slot in the two-block ring is a distinct charged edge. -/
theorem ReturnPath.card_cycle (r : ReturnPath R T x y a b p q) (hp : Path F S x y p) (hxy : x ≠ y) :
    (pathEdges p ∪ returnEdges x y a b q).card = p.length + q.length := by
  obtain ⟨hn, hl⟩ := simple_append hp hxy r.valid (r.avoids.mono_right r.valid.vertices)
  rw [← ring_append_edges hp.first hp.last r.valid.first r.valid.last, Sparse.card_ring hn hl,
    List.length_append]

end EG.Body
