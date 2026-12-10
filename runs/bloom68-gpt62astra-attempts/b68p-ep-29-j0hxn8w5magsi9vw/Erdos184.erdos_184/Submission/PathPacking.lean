import FormalConjecturesUtil

/-!
# A weak Lovász path partition

`EG184.exists_mathlib_path_partition` partitions every finite simple graph into
at most twice its number of vertices in nontrivial simple paths, with at most
four endpoint occurrences per vertex. Its output is a list of mathlib paths.
The internal interface `EG184.exists_bounded_path_partition` uses oriented
nonempty vertex lists (`EG184.Strand`) and gives separate bounds of two for
each kind of end. In either interface the edges, counted with multiplicity,
sum to `G.edgeFinset.val`: this is a partition, not just a cover.

The key operation rotates the initial segment of a simple path so as to change
which of two edges incident with a specified vertex is missing. Recursing on
*other* paths inserts an edge while moving one tip and keeping all bases.
To supply tips, begin with one zero-edge strand at every vertex. Break the
graph into trails with distinct starts and distinct stops by successively
taking a longest trail in the remaining edges. Add one extra zero-edge strand
per trail; move its tip along the trail by repeated insertion, always retaining
the original reserve of tips. The excess bases are the distinct starts, and the
excess tips are the distinct stops. Finally discard all zero-edge strands.

This is a weak variant, not an invocation of Lovász's sharp theorem. For
context on the edge-addition method see *Towards Gallai's path decomposition
conjecture*, arXiv:1911.04546, section on addible edges.
-/

namespace EG184

universe u
variable {V : Type u}

/-- A nonempty list of vertices, viewed from its movable tip towards its fixed base. -/
inductive Strand (V : Type u)
  | point : V → Strand V
  | cons : V → Strand V → Strand V
  deriving DecidableEq

namespace Strand

/-- The list of vertices in traversal order. -/
@[simp] def vertices : Strand V → List V
  | .point v => [v]
  | .cons v p => v :: p.vertices

/-- First vertex. -/
def tip : Strand V → V
  | .point v => v
  | .cons v _ => v

@[simp] theorem tip_point (v : V) : (point v).tip = v := rfl
@[simp] theorem tip_cons (v : V) (p : Strand V) : (cons v p).tip = v := rfl

/-- Last vertex. -/
@[simp] def base : Strand V → V
  | .point v => v
  | .cons _ p => p.base

/-- The multiset of consecutive unordered vertex pairs (with multiplicity). -/
@[simp] def edges : Strand V → Multiset (Sym2 V)
  | .point _ => 0
  | .cons v p => s(v, p.tip) ::ₘ p.edges

/-- Concatenate the vertex lists, introducing the edge from `p.base` to `q.tip`. -/
def join : Strand V → Strand V → Strand V
  | .point v, q => .cons v q
  | .cons v p, q => .cons v (p.join q)

@[simp] theorem vertices_join (p q : Strand V) : (p.join q).vertices = p.vertices ++ q.vertices := by
  induction p <;> simp [join, *]

@[simp] theorem tip_join (p q : Strand V) : (p.join q).tip = p.tip := by cases p <;> rfl

@[simp] theorem base_join (p q : Strand V) : (p.join q).base = q.base := by
  induction p <;> simp [join, *]

@[simp] theorem edges_join (p q : Strand V) :
    (p.join q).edges = s(p.base, q.tip) ::ₘ (p.edges + q.edges) := by
  induction p with
  | point v => simp [join]
  | cons v p ih => simp [join, ih, Multiset.cons_swap]

/-- Reverse traversal order. -/
def rev : Strand V → Strand V
  | .point v => .point v
  | .cons v p => p.rev.join (.point v)

@[simp] theorem vertices_rev (p : Strand V) : p.rev.vertices = p.vertices.reverse := by
  induction p <;> simp [rev, *]

@[simp] theorem base_rev (p : Strand V) : p.rev.base = p.tip := by cases p <;> simp [rev]

@[simp] theorem tip_rev (p : Strand V) : p.rev.tip = p.base := by induction p <;> simp [rev, *]

@[simp] theorem edges_rev (p : Strand V) : p.rev.edges = p.edges := by
  induction p <;> simp [rev, *, Sym2.eq_swap]

/-- Split just before the occurrence of `u`; there is a nonempty prefix since
`u` is not the tip. -/
private theorem split_at_vertex (p : Strand V) {u : V} (hu : u ∈ p.vertices) (hne : p.tip ≠ u) :
    ∃ a b : Strand V, p = a.join b ∧ b.tip = u := by
  induction p with
  | point x => simp_all
  | cons x p ih =>
    have hx : u ≠ x := Ne.symm hne
    have hm : u ∈ p.vertices := by simpa [hx] using hu
    by_cases he : p.tip = u
    · exact ⟨.point x, p, rfl, he⟩
    · obtain ⟨a, b, rfl, hb⟩ := ih hm he
      exact ⟨.cons x a, b, rfl, hb⟩

/-- If a simple strand with tip `x` already contains `u ≠ x`, reverse the part
strictly before `u`. The edge from `u` to the new tip is replaced by `ux`. -/
theorem rotate (p : Strand V) {u : V} (hu : u ∈ p.vertices) (hne : p.tip ≠ u)
    (hs : p.vertices.Nodup) :
    ∃ q : Strand V, q.vertices.Nodup ∧ q.base = p.base ∧
      s(u, q.tip) ∈ p.edges ∧
      s(u, q.tip) ::ₘ q.edges = s(u, p.tip) ::ₘ p.edges := by
  obtain ⟨a, b, rfl, rfl⟩ := split_at_vertex p hu hne
  refine ⟨a.rev.join b, ?_, by simp, ?_, ?_⟩
  · simpa only [vertices_join, vertices_rev] using
      ((List.reverse_perm a.vertices).append_right b.vertices).nodup_iff.mpr (by simpa using hs)
  · simp [Sym2.eq_swap]
  · simp [Sym2.eq_swap, Multiset.cons_swap]

@[simp] theorem tip_mem_vertices (p : Strand V) : p.tip ∈ p.vertices := by
  cases p <;> simp

/-- Simplicity rules out diagonal edges. -/
theorem diag_not_mem_edges (p : Strand V) (hp : p.vertices.Nodup) (x : V) :
    s(x, x) ∉ p.edges := by
  induction p with
  | point => simp
  | cons v p ih =>
    obtain ⟨hv, hp⟩ := List.nodup_cons.mp hp
    have hne : v ≠ p.tip := fun e => hv (e ▸ p.tip_mem_vertices)
    simp only [edges, Multiset.mem_cons, Sym2.eq_iff]
    grind

end Strand

open Strand

/-- Insert the absent edge `ux`, moving one tip from `x` to `u`. Only `x`
and the current neighbors of `u` need to possess tips. Multiplicities, not
just sets, are prescribed in the conclusion. -/
theorem insertPathEdge (D : Multiset (Strand V)) (u x : V)
    (hs : ∀ p ∈ D, p.vertices.Nodup) (hd : (D.bind edges).Nodup)
    (hne : x ≠ u) (hole : s(u, x) ∉ D.bind edges) (hx : x ∈ D.map tip)
    (hn : ∀ w, s(u, w) ∈ D.bind edges → w ∈ D.map tip) :
    ∃ D' : Multiset (Strand V), (∀ p ∈ D', p.vertices.Nodup) ∧
      D'.bind edges = s(u, x) ::ₘ D.bind edges ∧ D'.map base = D.map base ∧
      x ::ₘ D'.map tip = u ::ₘ D.map tip := by
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hp
  have hP := hs p (Multiset.mem_cons_self ..)
  have hR : ∀ q ∈ R, q.vertices.Nodup := fun q hq => hs q (Multiset.mem_cons_of_mem hq)
  by_cases inside : u ∈ p.vertices
  · obtain ⟨q, hq, hb, hmem, hswap⟩ := p.rotate inside hne hP
    have hdis := Multiset.nodup_add.mp (Multiset.cons_bind .. ▸ hd : (p.edges + R.bind edges).Nodup)
    have hnewHole := Multiset.disjoint_left.mp hdis.2.2 hmem
    have havail (w : V) (hw : s(u, w) ∈ p.edges + R.bind edges) : w ∈ R.map tip := by
      have hm : w ∈ p.tip ::ₘ R.map tip := by simpa using hn w (by simpa using hw)
      rcases Multiset.mem_cons.mp hm with he | he
      · exact False.elim (hole (by simpa [he] using hw))
      · exact he
    have hqu : q.tip ≠ u := by
      intro he
      exact p.diag_not_mem_edges hP u (he ▸ hmem)
    obtain ⟨R', hs', he', hb', ht'⟩ := insertPathEdge R u q.tip hR hdis.2.1 hqu
      hnewHole (havail _ (Multiset.mem_add.mpr (Or.inl hmem)))
      (fun w hw => havail w (Multiset.mem_add.mpr (Or.inr hw)))
    refine ⟨q ::ₘ R', ?_, ?_, ?_, ?_⟩
    · simpa only [Multiset.forall_mem_cons] using And.intro hq hs'
    · simp only [Multiset.cons_bind, he', Multiset.add_cons]
      rw [← Multiset.cons_add, hswap, Multiset.cons_add]
    · simp [hb, hb']
    · simp only [Multiset.map_cons, ht', Multiset.cons_swap p.tip u]
  · refine ⟨p.cons u ::ₘ R, ?_, ?_, ?_, ?_⟩
    · exact Multiset.forall_mem_cons.mpr ⟨List.nodup_cons.mpr ⟨inside, hP⟩, hR⟩
    · simp
    · simp
    · simp [Multiset.cons_swap]
termination_by D.card

/-- Insert a trail from its base to its tip. The reserve multiset `T` is
unchanged; a single extra tip travels along the trail. -/
theorem insertPathTrail (t : Strand V) (D : Multiset (Strand V)) (T : Multiset V)
    (reserve : ∀ v, v ∈ T) (hs : ∀ p ∈ D, p.vertices.Nodup)
    (ht : D.map tip = t.base ::ₘ T) (hd : (t.edges + D.bind edges).Nodup)
    (hl : ∀ v, s(v, v) ∉ t.edges) :
    ∃ D' : Multiset (Strand V), (∀ p ∈ D', p.vertices.Nodup) ∧
      D'.bind edges = t.edges + D.bind edges ∧ D'.map base = D.map base ∧
      D'.map tip = t.tip ::ₘ T := by
  induction t with
  | point x => exact ⟨D, hs, by simp, rfl, ht⟩
  | cons u t ih =>
    have hstep : (s(u, t.tip) ::ₘ (t.edges + D.bind edges)).Nodup := by simpa using hd
    obtain ⟨hole, hdist⟩ := Multiset.nodup_cons.mp hstep
    have hne : t.tip ≠ u := by
      intro he
      exact hl u (by simp [he])
    obtain ⟨D', hs', he', hb', ht'⟩ := ih ht hdist (fun v h => hl v (Multiset.mem_cons_of_mem h))
    obtain ⟨D'', hs'', he'', hb'', ht''⟩ := insertPathEdge D' u t.tip hs' (he' ▸ hdist) hne
      (he' ▸ hole) (by simp [ht']) (fun w _ => by simp [ht', reserve w])
    refine ⟨D'', hs'', by simp [he'', he'], hb''.trans hb', ?_⟩
    rw [ht', Multiset.cons_swap u t.tip] at ht''
    exact (Multiset.cons_inj_right _).mp ht''

private theorem tip_incident (p : Strand V) (hp : p.edges ≠ 0) :
    ∃ w, s(p.tip, w) ∈ p.edges := by
  cases p with
  | point => simp at hp
  | cons v q => exact ⟨q.tip, Multiset.mem_cons_self ..⟩

private theorem base_incident (p : Strand V) (hp : p.edges ≠ 0) :
    ∃ w, s(p.base, w) ∈ p.edges := by
  simpa using tip_incident p.rev (by simpa using hp)

/-- A longest strand using the available edge multiplicities exhausts both
its endpoints: otherwise an unused incident edge would extend it. -/
private theorem extractTrail (E : Multiset (Sym2 V)) (hE : E ≠ 0) :
    ∃ (p : Strand V) (R : Multiset (Sym2 V)), E = p.edges + R ∧ p.edges ≠ 0 ∧
      (∀ w, s(p.tip, w) ∉ R) ∧ (∀ w, s(p.base, w) ∉ R) := by
  classical
  let P (k : ℕ) := ∃ t : Strand V, t.edges ≤ E ∧ t.edges.card = k
  have h1 : P 1 := by
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hE
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨cons x (point y), Multiset.singleton_le.mpr he, by simp⟩
  have hm : P (Nat.findGreatest P E.card) := Nat.findGreatest_spec (Multiset.card_pos.mpr hE) h1
  obtain ⟨p, hp, hmax⟩ := hm
  obtain ⟨R, hr⟩ := Multiset.le_iff_exists_add.mp hp
  have hpos := Nat.le_findGreatest (Multiset.card_pos.mpr hE) h1
  have top (t : Strand V) (ht : t.edges ≤ E) : t.edges.card ≤ p.edges.card := by
    rw [hmax]
    exact Nat.le_findGreatest (Multiset.card_le_card ht) ⟨t, ht, rfl⟩
  have stop (q : Strand V) (hq : q.edges = p.edges) (w : V) (hw : s(q.tip, w) ∈ R) : False := by
    obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem hw
    have he : (cons w q).edges ≤ E := by
      rw [edges, hq, hr, hR', Multiset.add_cons, Sym2.eq_swap (a := w) (b := q.tip)]
      exact Multiset.cons_le_cons _ le_self_add
    have hn := top _ he
    simp [hq] at hn
  exact ⟨p, R, hr, Multiset.card_pos.mp (by omega), stop p rfl, by simpa using stop p.rev (by simp)⟩

/-- Partition any finite edge bag into nontrivial trails with distinct tips
and distinct bases. For a simple edge bag all the trails are edge-simple;
they need not be vertex-simple. -/
theorem endpointDistinctTrails (E : Multiset (Sym2 V)) :
    ∃ L : Multiset (Strand V), L.bind edges = E ∧ (L.map tip).Nodup ∧
      (L.map base).Nodup ∧ ∀ t ∈ L, t.edges ≠ 0 := by
  by_cases h0 : E = 0
  · exact ⟨0, by simp [h0], by simp, by simp, by simp⟩
  obtain ⟨p, R, hr, hp, ht, hb⟩ := extractTrail E h0
  obtain ⟨L, he, ht', hb', hn⟩ := endpointDistinctTrails R
  refine ⟨p ::ₘ L, by simp [he, hr], ?_, ?_, Multiset.forall_mem_cons.mpr ⟨hp, hn⟩⟩
  · rw [Multiset.map_cons, Multiset.nodup_cons]
    refine ⟨?_, ht'⟩
    intro hm
    obtain ⟨q, hq, eq⟩ := Multiset.mem_map.mp hm
    obtain ⟨w, hw⟩ := tip_incident q (hn q hq)
    exact ht w (he ▸ Multiset.mem_bind.mpr ⟨q, hq, eq ▸ hw⟩)
  · rw [Multiset.map_cons, Multiset.nodup_cons]
    refine ⟨?_, hb'⟩
    intro hm
    obtain ⟨q, hq, eq⟩ := Multiset.mem_map.mp hm
    obtain ⟨w, hw⟩ := base_incident q (hn q hq)
    exact hb w (he ▸ Multiset.mem_bind.mpr ⟨q, hq, eq ▸ hw⟩)
termination_by E.card
decreasing_by
  rw [hr, Multiset.card_add]
  have := Multiset.card_pos.mpr hp
  omega

/-- Turn a trail partition into a path partition, adding one stationary tip
and one stationary base at each vertex. Zero-edge strands are still allowed.
There is no vertex-simplicity assumption on the input trails. -/
theorem straightenTrails [Fintype V] (L : Multiset (Strand V))
    (hd : (L.bind edges).Nodup) (hl : ∀ v, s(v, v) ∉ L.bind edges) :
    ∃ D : Multiset (Strand V), (∀ p ∈ D, p.vertices.Nodup) ∧
      D.bind edges = L.bind edges ∧
      D.map base = Finset.univ.val + L.map base ∧ D.map tip = Finset.univ.val + L.map tip := by
  induction L using Multiset.induction with
  | empty =>
    refine ⟨Finset.univ.val.map point, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hp
      simp
    · simp [Multiset.bind_map]
    · simp [Multiset.map_map, Function.comp_def]
    · simp [Multiset.map_map, Function.comp_def]
  | cons t L ih =>
    rw [Multiset.cons_bind] at hd hl
    obtain ⟨D, hs, he, hb, ht⟩ := ih (Multiset.nodup_add.mp hd).2.1
      (fun v h => hl v (Multiset.mem_add.mpr (Or.inr h)))
    obtain ⟨D', hs', he', hb', ht'⟩ := insertPathTrail t (point t.base ::ₘ D) (D.map tip)
      (by simp [ht]) (Multiset.forall_mem_cons.mpr ⟨by simp, hs⟩) (by simp)
      (by simpa [he] using hd) (fun v h => hl v (Multiset.mem_add.mpr (Or.inl h)))
    exact ⟨D', hs', by simpa [he] using he', by simpa [hb] using hb', by simpa [ht] using ht'⟩

private theorem discardTrivial_edges (D : Multiset (Strand V)) :
    open scoped Classical in
    (D.filter (fun p => p.edges ≠ 0)).bind edges = D.bind edges := by
  classical
  induction D using Multiset.induction with
  | empty => simp
  | cons p D ih => by_cases h : p.edges = 0 <;> simp [h, ih]

/-- An edge partition into nontrivial simple paths. `Strand.vertices` gives
ordinary vertex lists; multiset equality means every graph edge is traversed
exactly once and no non-edge is traversed. -/
structure IsPathPartition [Fintype V] (G : SimpleGraph V) (P : List (Strand V)) : Prop where
  simple : ∀ p ∈ P, p.vertices.Nodup
  nontrivial : ∀ p ∈ P, p.edges ≠ 0
  partition : open scoped Classical in (P : Multiset (Strand V)).bind edges = G.edgeFinset.val

/-- **Weak Lovász theorem with bounded endpoint load**: at most `2n` paths
suffice, with each vertex the first vertex of at most two paths and the last
vertex of at most two paths. In particular, cycles and endpoint trims are not
needed for the linear bound or for `O(√n)` endpoint load. -/
theorem exists_bounded_path_partition [Fintype V] (G : SimpleGraph V) :
    open scoped Classical in
    ∃ P : List (Strand V), IsPathPartition G P ∧ P.length ≤ 2 * Fintype.card V ∧
      ∀ v, (P.map tip).count v ≤ 2 ∧ (P.map base).count v ≤ 2 := by
  classical
  obtain ⟨L, hL, ltips, lbases, _⟩ := endpointDistinctTrails G.edgeFinset.val
  obtain ⟨D, hs, he, hb, ht⟩ := straightenTrails L (hL ▸ G.edgeFinset.nodup) (by simp [hL])
  let D' := D.filter (fun p => p.edges ≠ 0)
  have sub : D' ≤ D := Multiset.filter_le ..
  have grid (f : Strand V → V) (hf : D.map f = Finset.univ.val + L.map f) (hn : (L.map f).Nodup) :
      D'.map f ≤ Finset.univ.val + Finset.univ.val := by
    calc D'.map f ≤ D.map f := Multiset.map_le_map sub
      _ = _ := hf
      _ ≤ _ := add_le_add_right ((Multiset.le_iff_subset hn).mpr (fun v _ => Finset.mem_univ v)) _
  have htip := grid tip ht ltips
  have hbase := grid base hb lbases
  refine ⟨D'.toList, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    exact hs p (Multiset.mem_of_le sub (Multiset.mem_toList.mp hp))
  · intro p hp
    exact (Multiset.mem_filter.mp (Multiset.mem_toList.mp hp : p ∈ D')).2
  · rw [Multiset.coe_toList]
    exact (discardTrivial_edges D).trans (he.trans hL)
  · simpa [two_mul] using Multiset.card_le_card htip
  · intro v
    have count_bound (f : Strand V → V) (h : D'.map f ≤ Finset.univ.val + Finset.univ.val) :
        (D'.toList.map f).count v ≤ 2 := by
      have hc := Multiset.count_le_of_le v h
      have h1 : Finset.univ.val.count v = 1 :=
        Multiset.count_eq_one_of_mem Finset.univ.nodup (by simp)
      rw [← Multiset.coe_count, ← Multiset.map_coe, Multiset.coe_toList]
      simpa [h1] using hc
    exact ⟨count_bound tip htip, count_bound base hbase⟩

namespace Strand

/-- Interpret a strand with graph edges as a mathlib walk. -/
def toWalk (G : SimpleGraph V) : (p : Strand V) →
    (∀ e ∈ p.edges, e ∈ G.edgeSet) → G.Walk p.tip p.base
  | .point _, _ => .nil
  | .cons _ p, h => .cons ((G.mem_edgeSet).mp (h _ (Multiset.mem_cons_self ..)))
      (p.toWalk G (fun e he => h e (Multiset.mem_cons_of_mem he)))

@[simp] theorem support_toWalk (G : SimpleGraph V) (p : Strand V) (h) :
    (p.toWalk G h).support = p.vertices := by
  induction p with
  | point => rfl
  | cons v p ih =>
    change v :: (p.toWalk G _).support = v :: p.vertices
    rw [ih]

@[simp] theorem edges_toWalk (G : SimpleGraph V) (p : Strand V) (h) :
    (↑(p.toWalk G h).edges : Multiset (Sym2 V)) = p.edges := by
  induction p with
  | point => rfl
  | cons v p ih =>
    change s(v, p.tip) ::ₘ (↑(p.toWalk G _).edges : Multiset _) = s(v, p.tip) ::ₘ p.edges
    rw [ih]

end Strand

/-- Read off the mathlib simple path corresponding to a partition member. -/
def IsPathPartition.pathOfMem [Fintype V] {G : SimpleGraph V} {P : List (Strand V)}
    (hP : IsPathPartition G P) (p : Strand V) (hp : p ∈ P) : G.Path p.tip p.base := by
  have h : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    classical
    intro e he
    apply SimpleGraph.mem_edgeFinset.mp
    change e ∈ G.edgeFinset.val
    rw [← hP.partition]
    exact Multiset.mem_bind.mpr ⟨p, hp, he⟩
  exact ⟨p.toWalk G h, (SimpleGraph.Walk.isPath_def _).mpr (by simpa using hP.simple p hp)⟩

@[simp] theorem IsPathPartition.edges_pathOfMem [Fintype V] {G : SimpleGraph V}
    {P : List (Strand V)} (hP : IsPathPartition G P) (p : Strand V) (hp : p ∈ P) :
    (↑(hP.pathOfMem p hp).val.edges : Multiset (Sym2 V)) = p.edges := edges_toWalk ..

/-- The weak Lovász partition using **only mathlib types** in the interface.
`flatMap` concatenates the edge lists; its multiset is precisely the graph's
edge finset. Each path has positive length, and the last inequality counts
both kinds of endpoints, including multiplicities. -/
theorem exists_mathlib_path_partition [Fintype V] (G : SimpleGraph V) :
    open scoped Classical in
    ∃ Q : List (Σ a b, G.Path a b), (∀ q ∈ Q, 0 < q.2.2.val.length) ∧
      (↑(Q.flatMap (fun q => q.2.2.val.edges)) : Multiset (Sym2 V)) = G.edgeFinset.val ∧
      Q.length ≤ 2 * Fintype.card V ∧
      ∀ v, (Q.map (·.1)).count v + (Q.map (·.2.1)).count v ≤ 4 := by
  classical
  obtain ⟨P, hP, hlen, hends⟩ := exists_bounded_path_partition G
  let f (a : {p // p ∈ P}) : Σ x y, G.Path x y :=
    ⟨a.val.tip, a.val.base, hP.pathOfMem a.val a.property⟩
  refine ⟨P.attach.map f, ?_, ?_, by simpa using hlen, ?_⟩
  · intro q hq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
    have hp := Multiset.card_pos.mpr (hP.nontrivial a.val a.property)
    rwa [← hP.edges_pathOfMem a.val a.property, Multiset.coe_card, SimpleGraph.Walk.length_edges] at hp
  · rw [List.flatMap_map, ← Multiset.coe_bind]
    calc
      _ = (↑P.attach : Multiset {p // p ∈ P}).bind (fun a => a.val.edges) :=
        Multiset.bind_congr (fun a _ => hP.edges_pathOfMem a.val a.property)
      _ = (↑P : Multiset (Strand V)).bind edges := by
        rw [← Multiset.bind_map _ edges Subtype.val, Multiset.map_coe, List.attach_map_subtype_val]
      _ = _ := hP.partition
  · intro v
    obtain ⟨ht, hb⟩ := hends v
    simpa [List.map_map, Function.comp_def, f] using Nat.add_le_add ht hb

end EG184
