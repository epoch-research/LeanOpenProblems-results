import FormalConjecturesUtil
import Submission.CycleBlockIndex

/-!
# Simple cycles obtained by replacing their edges by equal-length paths

All terminals and internal vertices live in the same ambient type. The disjointness
hypotheses explicitly prohibit an internal vertex from being any terminal of the
cycle; no disjoint-sum model or injective projection is assumed.

The cyclic-image construction below follows the independently verified supporting
construction `LongRainbow.cyclicSubgraph` of the swarm's `RainbowCycleBridge.lean`,
with a separate namespace and no dependency on a rainbow-color representation.
-/

namespace UniformCycleLift

open SimpleGraph CycleBlockIndex

variable {V : Type*} {G : SimpleGraph V} {n l : ℕ}

private lemma cycleGraph_adj_rotate (hn : 2 ≤ n) {i j : Fin n} :
    (cycleGraph n).Adj i j ↔ i = finRotate n j ∨ j = finRotate n i := by
  match n with
  | 0 | 1 => omega
  | k + 2 =>
    rw [cycleGraph_adj, finRotate_apply, finRotate_apply]
    simp only [sub_eq_iff_eq_add, add_comm]

private lemma cycleGraph_edgeSet_eq_range (hn : 2 ≤ n) :
    (cycleGraph n).edgeSet = Set.range (fun i : Fin n => s(i, finRotate n i)) := by
  ext z
  induction z using Sym2.ind with
  | _ i j =>
    constructor
    · intro hij
      rcases (cycleGraph_adj_rotate hn).mp hij with hi | hj
      · change i = finRotate n j at hi
        exact ⟨j, by dsimp; rw [hi, Sym2.eq_swap]⟩
      · change j = finRotate n i at hj
        exact ⟨i, by dsimp; rw [hj]⟩
    · rintro ⟨a, ha⟩
      dsimp at ha
      have hmem : s(a, finRotate n a) ∈ (cycleGraph n).edgeSet :=
        (cycleGraph_adj_rotate hn).mpr (Or.inr rfl)
      rwa [ha] at hmem

/-- A cyclic sequence determines a homomorphism from the cycle graph. -/
def cyclicHom (hn : 3 ≤ n) (q : Fin n → V)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) : cycleGraph n →g G where
  toFun := q
  map_rel' := by
    intro i j hij
    rcases (cycleGraph_adj_rotate (by omega)).mp hij with h | h
    · rw [h]
      exact (ha j).symm
    · rw [h]
      exact ha i

/-- The original-graph image of an explicit cyclic sequence. -/
def cyclicSubgraph (hn : 3 ≤ n) (q : Fin n → V)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) : G.Subgraph :=
  (⊤ : (cycleGraph n).Subgraph).map (cyclicHom hn q ha)

@[simp] theorem cyclicSubgraph_edgeSet (hn : 3 ≤ n) (q : Fin n → V)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    (cyclicSubgraph hn q ha).edgeSet =
      Set.range (fun i => s(q i, q (finRotate n i))) := by
  rw [cyclicSubgraph, Subgraph.edgeSet_map, Subgraph.edgeSet_top,
    cycleGraph_edgeSet_eq_range (by omega), ← Set.range_comp]
  rfl

@[simp] theorem cyclicSubgraph_verts (hn : 3 ≤ n) (q : Fin n → V)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    (cyclicSubgraph hn q ha).verts = Set.range q := by
  simp [cyclicSubgraph, cyclicHom]

/-- An injective cyclic sequence identifies its image with a cycle graph. -/
noncomputable def cyclicIso (hn : 3 ≤ n) (q : Fin n → V) (hq : Function.Injective q)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    cycleGraph n ≃g (cyclicSubgraph hn q ha).coe where
  toEquiv := Equiv.ofBijective (fun i => ⟨q i, by simp⟩) (by
    constructor
    · intro i j h
      exact hq (congrArg Subtype.val h)
    · intro v
      have hv : v.val ∈ Set.range q := by simpa using v.property
      obtain ⟨i, hi⟩ := hv
      exact ⟨i, Subtype.ext hi⟩)
  map_rel_iff' := by
    intro i j
    change (∃ a b, (cycleGraph n).Adj a b ∧ q a = q i ∧ q b = q j) ↔ _
    constructor
    · rintro ⟨a, b, hab, hai, hbj⟩
      simpa only [hq hai, hq hbj] using hab
    · intro hij
      exact ⟨i, j, hij, rfl, rfl⟩

private lemma cycleGraph_regular (hn : 3 ≤ n) : (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 m]
  intro i
  exact cycleGraph_degree_three_le

open scoped Classical in
/-- The image of an injective cyclic sequence is a genuine simple cycle. -/
theorem cyclicSubgraph_connected_regular [Fintype V] (hn : 3 ≤ n)
    (q : Fin n → V) (hq : Function.Injective q)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    (cyclicSubgraph hn q ha).coe.Connected ∧
      (cyclicSubgraph hn q ha).coe.IsRegularOfDegree 2 := by
  classical
  let e := cyclicIso hn q hq ha
  have hc : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 3 + m = (m + 2) + 1 by omega]
    exact cycleGraph_connected
  refine ⟨e.connected_iff.mp hc, ?_⟩
  intro v
  obtain ⟨i, rfl⟩ := e.surjective v
  rw [e.degree_eq]
  exact cycleGraph_regular hn i

open scoped Classical in
/-- The image has exactly one edge per cyclic position. -/
theorem cyclicSubgraph_edgeFinset_card [Fintype V] (hn : 3 ≤ n)
    (q : Fin n → V) (hq : Function.Injective q)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    (cyclicSubgraph hn q ha).coe.edgeFinset.card = n := by
  classical
  rw [← (cyclicIso hn q hq ha).card_edgeFinset_eq]
  have hsum := (cycleGraph n).sum_degrees_eq_twice_card_edges
  simp_rw [(cycleGraph_regular hn).degree_eq] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- Flatten the token number and its offset into a single cyclic sequence. -/
def flatten (v : Fin n × Fin l → V) : Fin (n * l) → V := v ∘ decode

@[simp] theorem flatten_encode (v : Fin n × Fin l → V) (i : Fin n) (j : Fin l) :
    flatten v (encode i j) = v (i, j) := by simp [flatten]

/-- No vertices are identified when the block-coordinate data is injective. -/
theorem flatten_injective {v : Fin n × Fin l → V} (hv : Function.Injective v) :
    Function.Injective (flatten v) := hv.comp decode.injective

/-- Consecutive block-coordinate adjacency becomes ordinary cyclic adjacency. -/
theorem flatten_adj (hl : 0 < l) {v : Fin n × Fin l → V}
    (ha : ∀ p, G.Adj (v p) (v (blockNext hl p))) :
    ∀ z, G.Adj (flatten v z) (flatten v (finRotate (n * l) z)) := by
  intro z
  simpa only [flatten, Function.comp_apply, decode_rotate hl] using ha (decode z)

/-- The exact union of the consecutive original edges of all tokens. -/
def blockEdges (hl : 0 < l) (v : Fin n × Fin l → V) : Set (Sym2 V) :=
  Set.range (fun p => s(v p, v (blockNext hl p)))

/-- Cyclic flattening preserves the exact original-edge ledger. -/
theorem flatten_edges (hl : 0 < l) (v : Fin n × Fin l → V) :
    Set.range (fun z => s(flatten v z, flatten v (finRotate (n * l) z))) =
      blockEdges hl v :=
  range_rotate_eq hl (fun p q => s(v p, v q))

open scoped Classical in
/-- A uniform-length subdivision of a simple cycle, with no vertex identifications,
forms a genuine original-graph simple cycle and preserves every represented edge. -/
theorem exists_block_cycle [Fintype V] (hn : 3 ≤ n) (hl : 0 < l)
    (v : Fin n × Fin l → V) (hv : Function.Injective v)
    (ha : ∀ p, G.Adj (v p) (v (blockNext hl p))) :
    ∃ H : G.Subgraph,
      (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.edgeSet = blockEdges hl v ∧ H.verts = Set.range v ∧
      H.coe.edgeFinset.card = n * l := by
  have hnl : 3 ≤ n * l := (Nat.le_mul_of_pos_right n hl).trans' hn
  let q := flatten v
  have hq : Function.Injective q := flatten_injective hv
  have hqa := flatten_adj hl ha
  refine ⟨cyclicSubgraph hnl q hqa, cyclicSubgraph_connected_regular hnl q hq hqa,
    ?_, ?_, cyclicSubgraph_edgeFinset_card hnl q hq hqa⟩
  · exact (cyclicSubgraph_edgeSet _ _ _).trans (flatten_edges hl v)
  · rw [cyclicSubgraph_verts]
    exact decode.surjective.range_comp v

/-- The same subdivision gives Mathlib's walk-based simple-cycle witness. -/
theorem exists_block_cycle_walk (hn : 3 ≤ n) (hl : 0 < l)
    (v : Fin n × Fin l → V) (hv : Function.Injective v)
    (ha : ∀ p, G.Adj (v p) (v (blockNext hl p))) :
    ∃ u : V, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = n * l := by
  have hnl : 3 ≤ n * l := (Nat.le_mul_of_pos_right n hl).trans' hn
  apply (cycleGraph_isContained_iff (by omega)).mp
  exact ⟨⟨cyclicHom hnl (flatten v) (flatten_adj hl ha), flatten_injective hv⟩⟩

/-- A length-`l` token is represented by its `l+1` successive vertices.
The last vertex is omitted in the block coordinates because it is the next
block's first vertex. -/
def pathBlocks (p : Fin n → Fin (l + 1) → V) : Fin n × Fin l → V :=
  fun x => p x.1 x.2.castSucc

/-- The exact original edge set represented by one token. -/
def pathEdges (p : Fin n → Fin (l + 1) → V) (i : Fin n) : Set (Sym2 V) :=
  Set.range (fun j : Fin l => s(p i j.castSucc, p i j.succ))

/-- The internal original vertices of a token, excluding both terminals. -/
def pathInterior (p : Fin n → Fin (l + 1) → V) (i : Fin n) : Set V :=
  {x | ∃ j : Fin (l + 1), 0 < j.val ∧ j.val < l ∧ p i j = x}

/-- Local simplicity, distinct terminals, and disjoint interiors prevent all
identifications in the flattened cyclic sequence. -/
theorem pathBlocks_injective (_hl : 0 < l) (p : Fin n → Fin (l + 1) → V)
    (hpath : ∀ i, Function.Injective (p i))
    (hstart : Function.Injective (fun i => p i 0))
    (hdisj : Pairwise (fun i j => Disjoint (pathInterior p i) (pathInterior p j)))
    (havoid : ∀ i j, p j 0 ∉ pathInterior p i) :
    Function.Injective (pathBlocks p) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ heq
  change p i a.castSucc = p j b.castSucc at heq
  have hij : i = j := by
    by_contra hij
    by_cases ha : a.val = 0
    · have haz : a.castSucc = 0 := Fin.ext ha
      rw [haz] at heq
      by_cases hb : b.val = 0
      · have hbz : b.castSucc = 0 := Fin.ext hb
        rw [hbz] at heq
        exact hij (hstart heq)
      · exact havoid j i ⟨b.castSucc, by simpa using Nat.pos_of_ne_zero hb,
          b.isLt, heq.symm⟩
    · by_cases hb : b.val = 0
      · have hbz : b.castSucc = 0 := Fin.ext hb
        rw [hbz] at heq
        exact havoid i j ⟨a.castSucc, by simpa using Nat.pos_of_ne_zero ha,
          a.isLt, heq⟩
      · exact Set.disjoint_left.mp (hdisj hij)
          ⟨a.castSucc, by simpa using Nat.pos_of_ne_zero ha, a.isLt, rfl⟩
          ⟨b.castSucc, by simpa using Nat.pos_of_ne_zero hb, b.isLt, heq.symm⟩
  subst j
  exact Prod.ext rfl (Fin.castSucc_injective l (hpath i heq))

/-- The adjacency of each original token, with its endpoints glued cyclically,
is exactly the block-coordinate adjacency. -/
theorem pathBlocks_adj (hl : 0 < l) (p : Fin n → Fin (l + 1) → V)
    (hclose : ∀ i, p i (Fin.last l) = p (finRotate n i) 0)
    (hadj : ∀ i (j : Fin l), G.Adj (p i j.castSucc) (p i j.succ)) :
    ∀ x, G.Adj (pathBlocks p x) (pathBlocks p (blockNext hl x)) := by
  rintro ⟨i, j⟩
  by_cases hj : j.val + 1 < l
  · rw [blockNext_of_lt hl i j hj]
    exact hadj i j
  · have hjl : j.val + 1 = l := by omega
    rw [blockNext_of_last hl i j hjl]
    change G.Adj (p i j.castSucc) (p (finRotate n i) 0)
    rw [← hclose i]
    have hlast : j.succ = Fin.last l := Fin.ext hjl
    simpa only [hlast] using hadj i j

/-- Every consecutive block edge is exactly the corresponding original token edge. -/
theorem pathBlocks_edge (hl : 0 < l) (p : Fin n → Fin (l + 1) → V)
    (hclose : ∀ i, p i (Fin.last l) = p (finRotate n i) 0)
    (i : Fin n) (j : Fin l) :
    s(pathBlocks p (i, j), pathBlocks p (blockNext hl (i, j))) =
      s(p i j.castSucc, p i j.succ) := by
  by_cases hj : j.val + 1 < l
  · rw [blockNext_of_lt hl i j hj]
    rfl
  · have hjl : j.val + 1 = l := by omega
    rw [blockNext_of_last hl i j hjl]
    change s(p i j.castSucc, p (finRotate n i) 0) = _
    rw [← hclose i]
    have hlast : j.succ = Fin.last l := Fin.ext hjl
    rw [hlast]

/-- Exact edge-ledger identity: cyclic lifting uses every represented original edge,
not merely an edge set of the same size. -/
theorem pathBlocks_edges (hl : 0 < l) (p : Fin n → Fin (l + 1) → V)
    (hclose : ∀ i, p i (Fin.last l) = p (finRotate n i) 0) :
    blockEdges hl (pathBlocks p) = ⋃ i, pathEdges p i := by
  ext e
  constructor
  · rintro ⟨⟨i, j⟩, he⟩
    exact Set.mem_iUnion.mpr ⟨i, j, (pathBlocks_edge hl p hclose i j).symm.trans he⟩
  · intro he
    obtain ⟨i, j, hj⟩ := Set.mem_iUnion.mp he
    exact ⟨(i, j), (pathBlocks_edge hl p hclose i j).trans hj⟩

open scoped Classical in
/-- A cycle of pairwise internally disjoint simple equal-length paths lifts to
one genuine original simple cycle. Interior vertices must avoid ALL terminals. -/
theorem exists_cycle_of_paths [Fintype V] (hn : 3 ≤ n) (hl : 0 < l)
    (p : Fin n → Fin (l + 1) → V)
    (hpath : ∀ i, Function.Injective (p i))
    (hstart : Function.Injective (fun i => p i 0))
    (hclose : ∀ i, p i (Fin.last l) = p (finRotate n i) 0)
    (hadj : ∀ i (j : Fin l), G.Adj (p i j.castSucc) (p i j.succ))
    (hdisj : Pairwise (fun i j => Disjoint (pathInterior p i) (pathInterior p j)))
    (havoid : ∀ i j, p j 0 ∉ pathInterior p i) :
    ∃ H : G.Subgraph,
      (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.edgeSet = ⋃ i, pathEdges p i ∧ H.coe.edgeFinset.card = n * l := by
  obtain ⟨H, hH, hedges, _, hcard⟩ := exists_block_cycle hn hl (pathBlocks p)
    (pathBlocks_injective hl p hpath hstart hdisj havoid)
    (pathBlocks_adj hl p hclose hadj)
  exact ⟨H, hH, hedges.trans (pathBlocks_edges hl p hclose), hcard⟩

open scoped Classical in
/-- Label-set wrapper for the mixed-role rainbow-cycle engine. Labels need not be
proper on the auxiliary graph, and terminals may label OTHER unselected tokens.
Only the selected cycle's label sets are disjoint and avoid its own terminals. -/
theorem exists_cycle_of_labels [Fintype V] (hn : 3 ≤ n) (hl : 0 < l)
    (p : Fin n → Fin (l + 1) → V) (labels : Fin n → Set V)
    (hpath : ∀ i, Function.Injective (p i))
    (hstart : Function.Injective (fun i => p i 0))
    (hclose : ∀ i, p i (Fin.last l) = p (finRotate n i) 0)
    (hadj : ∀ i (j : Fin l), G.Adj (p i j.castSucc) (p i j.succ))
    (hlabels : ∀ i, pathInterior p i ⊆ labels i)
    (hdisj : Pairwise (fun i j => Disjoint (labels i) (labels j)))
    (havoid : ∀ i j, p j 0 ∉ labels i) :
    ∃ H : G.Subgraph,
      (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.edgeSet = ⋃ i, pathEdges p i ∧ H.coe.edgeFinset.card = n * l := by
  apply exists_cycle_of_paths hn hl p hpath hstart hclose hadj
  · intro i j hij
    exact (hdisj hij).mono (hlabels i) (hlabels j)
  · intro i j hj
    exact havoid i j (hlabels i hj)

end UniformCycleLift
