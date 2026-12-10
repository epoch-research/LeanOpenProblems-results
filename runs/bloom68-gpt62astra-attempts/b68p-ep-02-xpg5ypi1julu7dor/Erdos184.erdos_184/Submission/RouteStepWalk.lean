import Submission.RouteStepChain

/-! The vertex list and unordered edges of an open chain. -/
namespace EG.Route
open Finset
open scoped Classical

/-- Usability of a single edge, before restricting the lists to the spokes
actually taken by a simple cycle. -/
def Legal (Q : Finset Rod) (opts : ℕ → Finset ℕ) (e : Sym2 ℕ) : Prop :=
  e ∈ rodEdges Q ∨ ∃ x y, (∃ p ∈ Q, x ∈ p.tips) ∧ y ∈ opts x ∧ s(x,y) = e

theorem rodEdges_mono {Q R : Finset Rod} (h : Q ⊆ R) : rodEdges Q ⊆ rodEdges R := by
  intro e he
  obtain ⟨p, hp, he⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨p, h hp, he⟩

@[simp] theorem rodEdges_insert (p : Rod) (Q : Finset Rod) :
    rodEdges (insert p Q) = p.edges ∪ rodEdges Q := by simp [rodEdges]

theorem Legal.mono {Q R : Finset Rod} {opts : ℕ → Finset ℕ} {e} (h : Q ⊆ R)
    (he : Legal Q opts e) : Legal R opts e := by
  rcases he with hr | ⟨x, y, ⟨p, hp, hx⟩, hy, he⟩
  · exact Or.inl (rodEdges_mono h hr)
  · exact Or.inr ⟨x, y, ⟨p, h hp, hx⟩, hy, he⟩

theorem legal_spoke {Q : Finset Rod} {opts : ℕ → Finset ℕ} {p : Rod} {x y : ℕ}
    (hp : p ∈ Q) (hx : x ∈ p.tips) (hy : y ∈ opts x) : Legal Q opts s(x,y) :=
  Or.inr ⟨x, y, ⟨p, hp, hx⟩, hy, rfl⟩

namespace Chain

def body : Chain → List ℕ
  | one r => [r.rod.b, r.exit]
  | more r b t => r.rod.b :: r.exit :: b :: t.first.entry :: t.body

def nodes (c : Chain) := c.first.entry :: c.body

@[simp] theorem nodes_one (r : Piece) : (one r).nodes = [r.entry,r.rod.b,r.exit] := rfl
@[simp] theorem nodes_more (r : Piece) (b : ℕ) (t : Chain) :
    (more r b t).nodes = r.entry :: r.rod.b :: r.exit :: b :: t.nodes := rfl

theorem nodes_length (c : Chain) : 3 ≤ c.nodes.length := by cases c <;> simp

theorem mem_nodes {v : ℕ} {c : Chain} : v ∈ c.nodes ↔ (∃ p ∈ c.rods, v ∈ p.verts) ∨ v ∈ c.blues := by
  induction c with
  | one r => simp [rods, blues, Piece.verts_eq]
  | more r b t ih => simp [rods, blues, ih, Piece.verts_eq, or_assoc, or_left_comm, or_comm]

variable {P : Finset Rod} {opts : ℕ → Finset ℕ} {c : Chain}

private theorem blue_list (h : c.Valid P opts) {b : ℕ} (hb : b ∈ c.blues) :
    ∃ p ∈ P, ∃ x ∈ p.tips, b ∈ opts x := by
  induction c with
  | one r => simp [blues] at hb
  | more r a t ih =>
    rcases mem_insert.mp hb with rfl | h'
    · exact ⟨r.rod, h.2.1, r.exit, r.exit_tip, h.2.2.2.1⟩
    · exact ih h.1 h'

/-- Unused listed blues are fresh vertices of the walk, not merely fresh connectors. -/
theorem fresh_node (g : Geometry P opts) (h : c.Valid P opts) {p : Rod} (hp : p ∈ P)
    {x b : ℕ} (hx : x ∈ p.tips) (hb : b ∈ opts x) (hf : b ∉ c.blues) : b ∉ c.nodes := by
  intro hm
  rcases mem_nodes.mp hm with ⟨q, hq, hqv⟩ | bad
  · exact disjoint_left.mp (g.blue p hp x hx q (sub h hq)) hb hqv
  · exact hf bad

private theorem rod_outside (g : Geometry P opts) (h : c.Valid P opts) {p : Rod} (hp : p ∈ P)
    (hn : p ∉ c.rods) {v : ℕ} (hv : v ∈ p.verts) : v ∉ c.nodes := by
  intro hm
  rcases mem_nodes.mp hm with ⟨q, hq, hqv⟩ | hb
  · have eq := g.sep.elim_finset hp (sub h hq) v hv hqv
    exact hn (eq ▸ hq)
  · obtain ⟨q, hq, x, hx, hlist⟩ := blue_list h hb
    exact disjoint_left.mp (g.blue q hq x hx p hp) hlist hv

theorem simple (g : Geometry P opts) (h : c.Valid P opts) : c.nodes.Nodup := by
  induction c with
  | one r =>
    obtain ⟨ha,hb,hc⟩ := r.distinct (g.shape r.rod h)
    simp [ha, hb, hc]
  | more r b t ih =>
    obtain ⟨ht, hr, hn, hbr, hbt, hf⟩ := h
    obtain ⟨ha,hb,hc⟩ := r.distinct (g.shape r.rod hr)
    have fresh := fresh_node g ht hr r.exit_tip hbr hf
    have n₁ := rod_outside g ht hr hn (v := r.entry) (by simp [Piece.verts_eq])
    have n₂ := rod_outside g ht hr hn (v := r.rod.b) (by simp [Piece.verts_eq])
    have n₃ := rod_outside g ht hr hn (v := r.exit) (by simp [Piece.verts_eq])
    have bv := disjoint_left.mp (g.blue r.rod hr r.exit r.exit_tip r.rod hr) hbr
    simp only [Piece.verts_eq, mem_insert, mem_singleton, not_or] at bv
    simp [ha, hb, hc, Ne.symm bv.1, Ne.symm bv.2.1, Ne.symm bv.2.2, fresh, n₁, n₂, n₃, ih ht]

def pathEdges (c : Chain) : Edges := (links c.nodes).toFinset

@[simp] theorem pathEdges_one (r : Piece) : (one r).pathEdges = r.rod.edges := by
  simp [pathEdges, links, Piece.edges_eq]

/-- Two rod edges, two listed spokes, then the tail. -/
theorem pathEdges_more (r : Piece) (b : ℕ) (t : Chain) :
    (more r b t).pathEdges = r.rod.edges ∪ insert s(r.exit,b) (insert s(t.first.entry,b) t.pathEdges) := by
  ext e
  simp [pathEdges, nodes, body, first, links, Piece.edges_eq, Sym2.eq_swap]; tauto

theorem covers_path (c : Chain) : rodEdges c.rods ⊆ c.pathEdges := by
  induction c with
  | one r => simp [rods, rodEdges]
  | more r b t ih =>
    rw [rods, rodEdges_insert, pathEdges_more]
    exact union_subset_union_right (ih.trans ((subset_insert ..).trans (subset_insert ..)))

theorem uses_path (h : c.Valid P opts) {e} (he : e ∈ c.pathEdges) : Legal c.rods opts e := by
  induction c with
  | one r => exact Or.inl (by simpa [rodEdges, rods] using he)
  | more r b t ih =>
    obtain ⟨ht, hr, hn, h₁, h₂, hf⟩ := h
    rw [pathEdges_more] at he
    rcases mem_union.mp he with he | he
    · exact Or.inl (mem_biUnion.mpr ⟨r.rod, mem_insert_self .., he⟩)
    rcases mem_insert.mp he with rfl | he
    · exact legal_spoke (mem_insert_self ..) r.exit_tip h₁
    rcases mem_insert.mp he with rfl | he
    · exact legal_spoke (mem_insert_of_mem (t.first_mem)) t.first.entry_tip h₂
    · exact (ih ht he).mono (subset_insert ..)

/-- Appending a vertex to an open chain adds just one edge at its last exit. -/
theorem end_edges (c : Chain) (a : ℕ) :
    (links (c.nodes ++ [a])).toFinset = insert s(c.last.exit,a) c.pathEdges := by
  induction c with
  | one r => ext; simp [pathEdges, links, last]; tauto
  | more r b t ih =>
    have h₁ : (links ((more r b t).nodes ++ [a])).toFinset =
        insert s(r.entry,r.rod.b) (insert s(r.rod.b,r.exit) (insert s(r.exit,b)
        (insert s(b,t.first.entry) (links (t.nodes ++ [a])).toFinset))) := by
      rw [nodes_more]; simp only [nodes, List.cons_append, links, List.toFinset_cons]
    rw [h₁, ih, pathEdges_more, last, Piece.edges_eq]
    ext; simp [Sym2.eq_swap, or_assoc, or_comm, or_left_comm]

end Chain
end EG.Route
