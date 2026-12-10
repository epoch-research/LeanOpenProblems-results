import Submission.RainbowSetForest
import Submission.CycleSubgraph

/-!
# Substituting original paths into set-rainbow auxiliary walks

A `PathRepresentation H G f L` represents each oriented edge of `H` by a
simple path in `G` between its embedded terminals.  Internal vertices lie in
that edge's label set, and labels on actual edges avoid all terminals.

The recursive substitution `PathRepresentation.lift` preserves simple paths
and cycles when the auxiliary walk's distinct edges have disjoint label sets.
No global edge-disjointness or reverse-consistency assumption is needed.
This is only a path-lifting helper, not an extremal or decomposition theorem.
-/

namespace LongRainbow

open SimpleGraph

variable {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
  {f : U → V} {L : Sym2 U → Finset V}

/-- Simple original paths representing auxiliary edges.  The label sets may
contain unused vertices, but on actual edges they must avoid the terminal range.
No compatibility between the two orientations of an edge is imposed. -/
structure PathRepresentation (H : SimpleGraph U) (G : SimpleGraph V)
    (f : U → V) (L : Sym2 U → Finset V) where
  injective : Function.Injective f
  path : ∀ {u v}, H.Adj u v → G.Walk (f u) (f v)
  isPath : ∀ {u v} (h : H.Adj u v), (path h).IsPath
  internal_mem : ∀ {u v} (h : H.Adj u v) {x}, x ∈ (path h).support →
    x ≠ f u → x ≠ f v → x ∈ L s(u, v)
  labels_avoid : ∀ e ∈ H.edgeSet, ∀ x ∈ L e, x ∉ Set.range f

namespace PathRepresentation

variable (R : PathRepresentation H G f L)

/-- Replace each oriented auxiliary edge by its representing original path. -/
def lift (R : PathRepresentation H G f L) {u v : U} :
    H.Walk u v → G.Walk (f u) (f v)
  | .nil => .nil
  | .cons h p => (R.path h).append (lift R p)

@[simp]
lemma lift_nil {u : U} : R.lift (.nil : H.Walk u u) = .nil := rfl

@[simp]
lemma lift_cons {u v w : U} (h : H.Adj u v) (p : H.Walk v w) :
    R.lift (.cons h p) = (R.path h).append (R.lift p) := rfl

@[simp]
lemma lift_append {u v w : U} (p : H.Walk u v) (q : H.Walk v w) :
    R.lift (p.append q) = (R.lift p).append (R.lift q) := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, Walk.append_assoc]

/-- Exact additive length, with the orientation supplied by the auxiliary walk. -/
lemma length_lift {u v : U} (p : H.Walk u v) :
    (R.lift p).length = (p.darts.map (fun d => (R.path d.adj).length)).sum := by
  induction p with
  | nil => simp [Walk.darts]
  | cons h p ih => simp [Walk.darts, ih]

/-- Exact edge list, before passing to a union of edge sets. -/
lemma edges_lift {u v : U} (p : H.Walk u v) :
    (R.lift p).edges = p.darts.flatMap (fun d => (R.path d.adj).edges) := by
  induction p with
  | nil => simp [Walk.darts]
  | cons h p ih => simp [Walk.darts, ih]

/-- Exact edge support: no represented edge is lost or added. -/
lemma edgeSet_lift {u v : U} (p : H.Walk u v) :
    (R.lift p).edgeSet = ⋃ d ∈ p.darts, (R.path d.adj).edgeSet := by
  induction p with
  | nil => simp [Walk.darts]
  | cons h p ih => simp [Walk.darts, Walk.edgeSet_append, ih]

/-- Exact vertex-support membership, including the source when the walk is empty. -/
lemma mem_support_lift_iff {u v : U} (p : H.Walk u v) (x : V) :
    x ∈ (R.lift p).support ↔
      x = f u ∨ ∃ d ∈ p.darts, x ∈ (R.path d.adj).support := by
  induction p with
  | nil => simp [Walk.darts]
  | @cons u v w h p ih =>
    simp only [lift_cons, Walk.mem_support_append_iff, ih, Walk.darts, List.mem_cons]
    constructor
    · rintro (hx | hx | ⟨d, hd, hx⟩)
      · exact Or.inr ⟨⟨(u, v), h⟩, Or.inl rfl, hx⟩
      · exact Or.inr ⟨⟨(u, v), h⟩, Or.inl rfl, hx ▸ (R.path h).end_mem_support⟩
      · exact Or.inr ⟨d, Or.inr hd, hx⟩
    · rintro (hx | ⟨d, hd, hx⟩)
      · exact Or.inl (hx ▸ (R.path h).start_mem_support)
      · rcases hd with rfl | hd
        · exact Or.inl hx
        · exact Or.inr (Or.inr ⟨d, hd, hx⟩)

lemma tail_support_lift {u v : U} (p : H.Walk u v) :
    (R.lift p).support.tail =
      p.darts.flatMap (fun d => (R.path d.adj).support.tail) := by
  induction p with
  | nil => simp [Walk.darts]
  | cons h p ih => simp [Walk.darts, Walk.tail_support_append, ih]

lemma path_length_pos {u v : U} (h : H.Adj u v) : 0 < (R.path h).length := by
  by_contra hn
  have he : f u = f v := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos hn)
  exact h.ne (R.injective he)

/-- Every auxiliary edge contributes at least one original edge. -/
lemma length_le_length_lift {u v : U} (p : H.Walk u v) :
    p.length ≤ (R.lift p).length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := R.path_length_pos h
    simp only [Walk.length_cons, lift_cons, Walk.length_append]
    omega

private lemma start_not_mem_tail {u v : U} (h : H.Adj u v) :
    f u ∉ (R.path h).support.tail := by
  have hn := (R.isPath h).support_nodup
  rw [← (R.path h).cons_tail_support, List.nodup_cons] at hn
  exact hn.1

private lemma mem_path_tail {u v : U} (h : H.Adj u v) {x : V}
    (hx : x ∈ (R.path h).support.tail) : x = f v ∨ x ∈ L s(u, v) := by
  by_cases he : x = f v
  · exact Or.inl he
  · exact Or.inr (R.internal_mem h (List.mem_of_mem_tail hx)
      (fun hu => R.start_not_mem_tail h (hu ▸ hx)) he)

/-- A vertex in the substituted tail is either a terminal in the auxiliary
tail, or a label of one of the auxiliary edges. -/
lemma mem_tail_support_lift {u v : U} (p : H.Walk u v) {x : V}
    (hx : x ∈ (R.lift p).support.tail) :
    (∃ w ∈ p.support.tail, f w = x) ∨ ∃ e ∈ p.edges, x ∈ L e := by
  induction p with
  | nil => simp at hx
  | @cons u v w h p ih =>
    rw [lift_cons, Walk.mem_tail_support_append_iff] at hx
    rcases hx with hx | hx
    · rcases R.mem_path_tail h hx with he | hl
      · exact Or.inl ⟨v, by simp, he.symm⟩
      · exact Or.inr ⟨s(u, v), by simp, hl⟩
    · rcases ih hx with ⟨a, ha, he⟩ | ⟨e, he, hl⟩
      · exact Or.inl ⟨a, by simpa using List.mem_of_mem_tail ha, he⟩
      · exact Or.inr ⟨e, by simp [he], hl⟩

/-- Key disjointness invariant.  A trail whose tail vertices are distinct
retains distinct tail vertices after substituting simple paths with disjoint
labels.  In particular this applies to both paths and cycles. -/
lemma nodup_tail_support_lift {u v : U} (p : H.Walk u v)
    (ht : p.IsTrail) (hv : p.support.tail.Nodup)
    (hr : p.edgeSet.Pairwise (fun e e' => Disjoint (L e) (L e'))) :
    (R.lift p).support.tail.Nodup := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have ht' := (Walk.isTrail_cons h p).mp ht
    have hv' : p.support.Nodup := hv
    have hstart : v ∉ p.support.tail := by
      have hn := hv'
      rw [← p.cons_tail_support, List.nodup_cons] at hn
      exact hn.1
    have hr' : p.edgeSet.Pairwise (fun e e' => Disjoint (L e) (L e')) := by
      intro e he e' he' hne
      exact hr (by simpa using Or.inr he) (by simpa using Or.inr he') hne
    rw [lift_cons, Walk.tail_support_append, List.nodup_append']
    refine ⟨(R.isPath h).support_nodup.tail, ih ht'.1 hv'.tail hr', ?_⟩
    intro x hx hy
    rcases R.mem_path_tail h hx with he | hl
    · rcases R.mem_tail_support_lift p hy with ⟨a, ha, hax⟩ | ⟨e, he', hx'⟩
      · have hav : a = v := R.injective (hax.trans he)
        exact hstart (hav ▸ ha)
      · exact R.labels_avoid e (p.edges_subset_edgeSet he') x hx' ⟨v, he.symm⟩
    · rcases R.mem_tail_support_lift p hy with ⟨a, ha, hax⟩ | ⟨e, he', hx'⟩
      · exact R.labels_avoid s(u, v) h x hl ⟨a, hax⟩
      · have hne : s(u, v) ≠ e := by
          rintro rfl
          exact ht'.2 he'
        have hd := hr (by simp) (by simpa using Or.inr he') hne
        exact Finset.disjoint_left.mp hd hl hx'

/-- Set-rainbow simple auxiliary paths lift to simple original paths. -/
theorem isPath_lift {u v : U} {p : H.Walk u v} (hp : p.IsPath)
    (hr : p.edgeSet.Pairwise (fun e e' => Disjoint (L e) (L e'))) :
    (R.lift p).IsPath := by
  apply Walk.IsPath.mk'
  rw [← (R.lift p).cons_tail_support, List.nodup_cons]
  refine ⟨?_, R.nodup_tail_support_lift p hp.isTrail hp.support_nodup.tail hr⟩
  intro hx
  rcases R.mem_tail_support_lift p hx with ⟨a, ha, hax⟩ | ⟨e, he, hx⟩
  · have hau : a = u := R.injective hax
    have hn := hp.support_nodup
    rw [← p.cons_tail_support, List.nodup_cons] at hn
    exact hn.1 (hau ▸ ha)
  · exact R.labels_avoid e (p.edges_subset_edgeSet he) (f u) hx ⟨u, rfl⟩

/-- Set-rainbow auxiliary cycles lift to genuine original cycles, without
assuming that the entire family of represented paths is edge-disjoint. -/
theorem isCycle_lift {u : U} {p : H.Walk u u} (hp : p.IsCycle)
    (hr : p.edgeSet.Pairwise (fun e e' => Disjoint (L e) (L e'))) :
    (R.lift p).IsCycle := by
  have hl : 3 ≤ (R.lift p).length := hp.three_le_length.trans (R.length_le_length_lift p)
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨Walk.IsPath.mk' ?_, hl⟩
  rw [(R.lift p).support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega))]
  exact R.nodup_tail_support_lift p hp.isTrail hp.support_nodup hr

end PathRepresentation

section CyclicWalk

variable {n : ℕ}

/-- The forward dart indexed by a cyclic vertex map. -/
def cyclicDart (q : Fin n → U) (ha : ∀ i, H.Adj (q i) (q (finRotate n i)))
    (i : Fin n) : H.Dart := ⟨(q i, q (finRotate n i)), ha i⟩

private lemma cyclicDarts_ne_nil (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    List.ofFn (cyclicDart q ha) ≠ [] := by
  intro hh
  have hlen := congrArg List.length hh
  simp only [List.length_ofFn, List.length_nil] at hlen
  omega

private lemma cyclicDarts_chain (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    (List.ofFn (cyclicDart q ha)).IsChain H.DartAdj := by
  rw [List.isChain_ofFn]
  intro i hi
  change q (finRotate n ⟨i, _⟩) = q ⟨i + 1, hi⟩
  apply congrArg q
  cases n with
  | zero => omega
  | succ n => exact finRotate_of_lt (by omega)

/-- The forward closed walk of a cyclic vertex map.  Unlike an arbitrary
cycle-existence witness, its oriented dart list is exactly `List.ofFn` of the
specified cyclic edges, so no reverse consistency is needed when lifting it. -/
def cyclicWalk (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    H.Walk (q ⟨0, by omega⟩) (q ⟨0, by omega⟩) :=
  (Walk.ofDarts (List.ofFn (cyclicDart q ha)) (cyclicDarts_ne_nil hn q ha)
    (cyclicDarts_chain q ha)).copy
    (by rw [List.head_ofFn]; rfl)
    (by
      rw [List.getLast_ofFn]
      change q (finRotate n ⟨n - 1, _⟩) = q ⟨0, _⟩
      apply congrArg q
      cases n with
      | zero => omega
      | succ n => exact finRotate_last')

@[simp]
lemma darts_cyclicWalk (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    (cyclicWalk hn q ha).darts = List.ofFn (cyclicDart q ha) := by
  simp [cyclicWalk]

@[simp]
lemma length_cyclicWalk (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    (cyclicWalk hn q ha).length = n := by
  simp [cyclicWalk]

lemma tail_support_cyclicWalk (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    (cyclicWalk hn q ha).support.tail = List.ofFn (fun i => q (finRotate n i)) := by
  rw [← (cyclicWalk hn q ha).map_snd_darts, darts_cyclicWalk, List.map_ofFn]
  rfl

@[simp]
lemma edgeSet_cyclicWalk (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    (cyclicWalk hn q ha).edgeSet = Set.range (fun i => s(q i, q (finRotate n i))) := by
  ext e
  simp [Walk.edgeSet, Walk.edges, cyclicDart]

lemma isCycle_cyclicWalk (hn : 3 ≤ n) (q : Fin n → U) (hq : Function.Injective q)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    (cyclicWalk hn q ha).IsCycle := by
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨Walk.IsPath.mk' ?_, by simpa using hn⟩
  rw [(cyclicWalk hn q ha).support_tail_of_not_nil
    (Walk.not_nil_iff_lt_length.mpr (by simpa using (show 0 < n by omega))),
    tail_support_cyclicWalk]
  exact List.nodup_ofFn.mpr (hq.comp (finRotate n).injective)

lemma pairwise_edgeSet_cyclicWalk (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i)))
    (hr : Pairwise (fun i j => Disjoint (L s(q i, q (finRotate n i)))
      (L s(q j, q (finRotate n j))))) :
    (cyclicWalk hn q ha).edgeSet.Pairwise (fun e e' => Disjoint (L e) (L e')) := by
  rw [edgeSet_cyclicWalk]
  rintro e ⟨i, rfl⟩ e' ⟨j, rfl⟩ hne
  exact hr (fun hij => hne (hij ▸ rfl))

end CyclicWalk

namespace PathRepresentation

variable (R : PathRepresentation H G f L) {n : ℕ}

/-- Exact sum over the forward cyclic edges in the user's cyclic map. -/
lemma length_lift_cyclicWalk (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    (R.lift (cyclicWalk hn q ha)).length = ∑ i, (R.path (ha i)).length := by
  rw [R.length_lift, darts_cyclicWalk, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Exact union over the forward cyclic edges; no paths in the reverse
orientation are substituted implicitly. -/
lemma edgeSet_lift_cyclicWalk (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    (R.lift (cyclicWalk hn q ha)).edgeSet = ⋃ i, (R.path (ha i)).edgeSet := by
  rw [R.edgeSet_lift, darts_cyclicWalk]
  ext e
  simp only [Set.mem_iUnion, List.mem_ofFn]
  constructor
  · rintro ⟨d, ⟨i, rfl⟩, he⟩
    exact ⟨i, he⟩
  · rintro ⟨i, he⟩
    exact ⟨cyclicDart q ha i, ⟨i, rfl⟩, he⟩

/-- Exact vertex union of all substituted segments of a cyclic walk. -/
lemma support_lift_cyclicWalk (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    {x | x ∈ (R.lift (cyclicWalk hn q ha)).support} =
      ⋃ i, {x | x ∈ (R.path (ha i)).support} := by
  ext x
  simp only [Set.mem_ofPred_eq, R.mem_support_lift_iff, darts_cyclicWalk,
    Set.mem_iUnion, List.mem_ofFn]
  constructor
  · rintro (hx | ⟨d, ⟨i, rfl⟩, hx⟩)
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [hx]
      exact (R.path (ha ⟨0, by omega⟩)).start_mem_support
    · exact ⟨i, hx⟩
  · rintro ⟨i, hx⟩
    exact Or.inr ⟨cyclicDart q ha i, ⟨i, rfl⟩, hx⟩

/-- Lower bounds on the segment lengths add along the lifted cycle. -/
lemma mul_le_length_lift_cyclicWalk (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) (k : ℕ)
    (hk : ∀ i, k ≤ (R.path (ha i)).length) :
    n * k ≤ (R.lift (cyclicWalk hn q ha)).length := by
  rw [R.length_lift_cyclicWalk]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hk i)

/-- Constant-length substitutions multiply the auxiliary cycle length. -/
lemma length_lift_cyclicWalk_of_const (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) (k : ℕ)
    (hk : ∀ i, (R.path (ha i)).length = k) :
    (R.lift (cyclicWalk hn q ha)).length = n * k := by
  simp [R.length_lift_cyclicWalk, hk]

/-- The generic set-rainbow cycle-lifting theorem, with explicit cyclic data. -/
theorem isCycle_lift_cyclicWalk (hn : 3 ≤ n) (q : Fin n → U)
    (hq : Function.Injective q) (ha : ∀ i, H.Adj (q i) (q (finRotate n i)))
    (hr : Pairwise (fun i j => Disjoint (L s(q i, q (finRotate n i)))
      (L s(q j, q (finRotate n j))))) :
    (R.lift (cyclicWalk hn q ha)).IsCycle :=
  R.isCycle_lift (isCycle_cyclicWalk hn q hq ha)
    (pairwise_edgeSet_cyclicWalk hn q ha hr)

/-- Edge-disjointness of the selected original paths is a conclusion, not a
hypothesis: it follows from the lifted walk being a genuine cycle. -/
theorem pairwise_disjoint_cyclic_path_edgeSet (hn : 3 ≤ n) (q : Fin n → U)
    (hq : Function.Injective q) (ha : ∀ i, H.Adj (q i) (q (finRotate n i)))
    (hr : Pairwise (fun i j => Disjoint (L s(q i, q (finRotate n i)))
      (L s(q j, q (finRotate n j))))) :
    Pairwise (fun i j => Disjoint (R.path (ha i)).edgeSet (R.path (ha j)).edgeSet) := by
  have hn := (R.isCycle_lift_cyclicWalk hn q hq ha hr).isTrail.edges_nodup
  rw [R.edges_lift, darts_cyclicWalk, List.nodup_flatMap] at hn
  have hd := List.pairwise_ofFn.mp hn.2
  intro i j hij
  have hd' : (R.path (ha i)).edges.Disjoint (R.path (ha j)).edges := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hd hlt
    · exact (hd hgt).symm
  exact Set.disjoint_left.mpr (fun _ he he' => hd' he he')

/-- The concrete original cycle subgraph associated to cyclic auxiliary data. -/
def cyclicLiftSubgraph (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) : G.Subgraph :=
  (R.lift (cyclicWalk hn q ha)).toSubgraph

@[simp]
lemma cyclicLiftSubgraph_edgeSet (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    (R.cyclicLiftSubgraph hn q ha).edgeSet = ⋃ i, (R.path (ha i)).edgeSet := by
  rw [cyclicLiftSubgraph, Walk.edgeSet_toSubgraph, R.edgeSet_lift_cyclicWalk]

@[simp]
lemma cyclicLiftSubgraph_verts (hn : 3 ≤ n) (q : Fin n → U)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    (R.cyclicLiftSubgraph hn q ha).verts = ⋃ i, {x | x ∈ (R.path (ha i)).support} := by
  rw [cyclicLiftSubgraph, Walk.verts_toSubgraph, R.support_lift_cyclicWalk]

open scoped Classical in
/-- The lifted cycle subgraph is connected and 2-regular, with exactly the sum
of the segment lengths as its number of edges, and at least `n` edges. -/
theorem cyclicLiftSubgraph_spec [Fintype V] (hn : 3 ≤ n) (q : Fin n → U)
    (hq : Function.Injective q) (ha : ∀ i, H.Adj (q i) (q (finRotate n i)))
    (hr : Pairwise (fun i j => Disjoint (L s(q i, q (finRotate n i)))
      (L s(q j, q (finRotate n j))))) :
    ((R.cyclicLiftSubgraph hn q ha).coe.Connected ∧
      (R.cyclicLiftSubgraph hn q ha).coe.IsRegularOfDegree 2) ∧
    (R.cyclicLiftSubgraph hn q ha).coe.edgeFinset.card = ∑ i, (R.path (ha i)).length ∧
    n ≤ (R.cyclicLiftSubgraph hn q ha).coe.edgeFinset.card := by
  have hp := R.isCycle_lift_cyclicWalk hn q hq ha hr
  refine ⟨hp.connected_regular_coe_toSubgraph, ?_, ?_⟩
  · exact hp.isTrail.coe_toSubgraph_edgeFinset_card.trans (R.length_lift_cyclicWalk hn q ha)
  · change n ≤ (R.lift (cyclicWalk hn q ha)).toSubgraph.coe.edgeFinset.card
    rw [hp.isTrail.coe_toSubgraph_edgeFinset_card]
    simpa using R.length_le_length_lift (cyclicWalk hn q ha)

end PathRepresentation

variable {n : ℕ}

/-- Existential entry point from `SetRainbowCycle`.  It returns the cyclic map
and its forward adjacencies, a genuine closed original cycle, exact edge and
vertex unions, the exact sum of the represented lengths, and the lower bound
`n`.  Neither vertex type needs to be finite. -/
theorem SetRainbowCycle.exists_lift (h : SetRainbowCycle H L n)
    (R : PathRepresentation H G f L) :
    ∃ (q : Fin n → U) (ha : ∀ i, H.Adj (q i) (q (finRotate n i)))
      (v : V) (p : G.Walk v v),
      Function.Injective q ∧ p.IsCycle ∧
      p.length = ∑ i, (R.path (ha i)).length ∧ n ≤ p.length ∧
      p.edgeSet = ⋃ i, (R.path (ha i)).edgeSet ∧
      {x | x ∈ p.support} = ⋃ i, {x | x ∈ (R.path (ha i)).support} := by
  obtain ⟨hn, q, hq, ha, hr⟩ := h
  refine ⟨q, ha, f (q ⟨0, by omega⟩), R.lift (cyclicWalk hn q ha), hq,
    R.isCycle_lift_cyclicWalk hn q hq ha hr, R.length_lift_cyclicWalk hn q ha, ?_,
    R.edgeSet_lift_cyclicWalk hn q ha, R.support_lift_cyclicWalk hn q ha⟩
  simpa using R.length_le_length_lift (cyclicWalk hn q ha)

open scoped Classical in
/-- Finite-ambient entry point returning both the closed cycle and its concrete
subgraph `p.toSubgraph`, with connectedness, regularity, exact cardinality, and
exact edge/vertex support.  No finiteness of the auxiliary vertex type is needed. -/
theorem SetRainbowCycle.exists_lift_with_subgraph [Fintype V]
    (h : SetRainbowCycle H L n) (R : PathRepresentation H G f L) :
    ∃ (q : Fin n → U) (ha : ∀ i, H.Adj (q i) (q (finRotate n i)))
      (v : V) (p : G.Walk v v),
      Function.Injective q ∧ p.IsCycle ∧
      (p.toSubgraph.coe.Connected ∧ p.toSubgraph.coe.IsRegularOfDegree 2) ∧
      p.length = ∑ i, (R.path (ha i)).length ∧
      p.toSubgraph.coe.edgeFinset.card = ∑ i, (R.path (ha i)).length ∧
      n ≤ p.toSubgraph.coe.edgeFinset.card ∧
      p.toSubgraph.edgeSet = ⋃ i, (R.path (ha i)).edgeSet ∧
      p.toSubgraph.verts = ⋃ i, {x | x ∈ (R.path (ha i)).support} := by
  obtain ⟨q, ha, v, p, hq, hp, hlen, hge, he, hv⟩ := h.exists_lift R
  refine ⟨q, ha, v, p, hq, hp, hp.connected_regular_coe_toSubgraph, hlen,
    hp.isTrail.coe_toSubgraph_edgeFinset_card.trans hlen, ?_, ?_, ?_⟩
  · simpa only [hp.isTrail.coe_toSubgraph_edgeFinset_card] using hge
  · simpa only [Walk.edgeSet_toSubgraph] using he
  · simpa only [Walk.verts_toSubgraph] using hv

end LongRainbow
