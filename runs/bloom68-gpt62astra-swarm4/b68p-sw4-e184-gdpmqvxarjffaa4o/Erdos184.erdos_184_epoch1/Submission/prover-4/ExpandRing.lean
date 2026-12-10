import Submission.CostDefs

/-! # Cyclic orders and expansion of simple cycles

A `Ring V` labels the positions of a cyclic order of length at least three injectively by `V`.
The direction and starting position are data, although its edges are unoriented. No finiteness
assumption on the ambient vertex type is needed.

* `Ring.piece` and `Piece.exists_ring` pass between rings and non-singleton pieces.
* `Ring.expand` concatenates the lists at the ring positions; `Ring.edges_expand` splits its
  edges exactly into the union of `Ring.pathEdges` inside the lists and the `Ring.connector`s.
* `Ring.piece_expand` gives the piece on that union directly; `Ring.piece_expand_walks` accepts
  simple walks, including nil walks for singleton blocks.
-/

namespace EG184

open SimpleGraph
open scoped Classical

/-- A linearization of an oriented simple cycle, without a repeated closing vertex. -/
structure Ring (V : Type*) where
  n : ℕ
  three_le : 3 ≤ n
  v : Fin n ↪ V

namespace Ring

variable {V W : Type*}

/-- Next position, including the last-to-first step. -/
abbrev next (R : Ring V) := finRotate R.n

/-- Previous position. -/
abbrev prev (R : Ring V) := R.next.symm

@[simp] theorem next_prev (R : Ring V) (i : Fin R.n) : R.next (R.prev i) = i :=
  R.next.apply_symm_apply i

@[simp] theorem prev_next (R : Ring V) (i : Fin R.n) : R.prev (R.next i) = i :=
  R.next.symm_apply_apply i

private theorem val_finRotate {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  let _ := i.neZero
  simp [finRotate_apply, Fin.val_add]

theorem next_next_ne (R : Ring V) (i : Fin R.n) : R.next (R.next i) ≠ i := by
  let _ := i.neZero
  have hn : 2 < R.n := R.three_le
  intro he
  have he' : (i + (1 + 1) : Fin R.n) = i + 0 := by
    simpa only [next, finRotate_apply, add_assoc, add_zero] using he
  have hval := congrArg Fin.val (add_left_cancel he')
  have h₁ : 1 < R.n := by omega
  simp [Fin.val_add, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h₁] at hval

theorem next_ne (R : Ring V) (i : Fin R.n) : R.next i ≠ i := fun h ↦
  R.next_next_ne i ((congrArg R.next h).trans h)

theorem prev_ne_next (R : Ring V) (i : Fin R.n) : R.prev i ≠ R.next i := by
  intro h
  exact R.next_next_ne i ((congrArg R.next h).symm.trans (R.next_prev i))

/-- Edge starting at position `i` in the chosen orientation. -/
def edge (R : Ring V) (i : Fin R.n) : Sym2 V := s(R.v i, R.v (R.next i))

theorem edge_prev (R : Ring V) (i : Fin R.n) : R.edge (R.prev i) = s(R.v (R.prev i), R.v i) := by
  rw [edge, next_prev]

/-- The unoriented edges in this cyclic traversal. -/
noncomputable def edges (R : Ring V) : Finset (Sym2 V) := Finset.univ.image R.edge

theorem edges_eq_image [DecidableEq (Sym2 V)] (R : Ring V) :
    R.edges = Finset.univ.image R.edge := by ext e; simp [edges]

theorem mem_edges {R : Ring V} {e : Sym2 V} : e ∈ R.edges ↔ ∃ i, R.edge i = e := by
  simp [edges]

@[simp] theorem edge_mem (R : Ring V) (i : Fin R.n) : R.edge i ∈ R.edges :=
  mem_edges.mpr ⟨i, rfl⟩

theorem coe_edges (R : Ring V) : (R.edges : Set (Sym2 V)) = Set.range R.edge :=
  Set.ext fun _ ↦ mem_edges

theorem edge_injective (R : Ring V) : Function.Injective R.edge := by
  intro i j he
  rcases Sym2.eq_iff.mp he with h | ⟨hi, hj⟩
  · exact R.v.injective h.1
  · exact (R.next_next_ne i ((congrArg R.next (R.v.injective hj)).trans
      (R.v.injective hi).symm)).elim

@[simp] theorem card_edges (R : Ring V) : R.edges.card = R.n := by
  simp [edges, Finset.card_image_of_injective _ R.edge_injective]

/-- At an original vertex the only incident ring edges lead to its successor and predecessor. -/
theorem mk_mem_edges_iff_neighbor (R : Ring V) (i : Fin R.n) (w : V) :
    s(R.v i, w) ∈ R.edges ↔ w = R.v (R.next i) ∨ w = R.v (R.prev i) := by
  constructor
  · rintro he
    obtain ⟨k, hk⟩ := mem_edges.mp he
    rcases Sym2.eq_iff.mp hk with ⟨hki, hkj⟩ | ⟨hkj, hki⟩
    · exact Or.inl <| hkj.symm.trans (congrArg (fun k ↦ R.v (R.next k)) (R.v.injective hki))
    · exact Or.inr <| hkj.symm.trans (congrArg R.v (R.next.eq_symm_apply.mpr (R.v.injective hki)))
  · rintro (rfl | rfl)
    · exact R.edge_mem i
    · exact mem_edges.mpr ⟨R.prev i, by rw [edge, R.next_prev]; exact Sym2.eq_swap⟩

theorem mk_mem_edges_iff (R : Ring V) (i j : Fin R.n) :
    s(R.v i, R.v j) ∈ R.edges ↔ j = R.next i ∨ j = R.prev i := by
  simp only [mk_mem_edges_iff_neighbor, R.v.injective.eq_iff]

/-- `R` in traversal order, visiting each vertex just once. -/
def vertices (R : Ring V) : List V := List.ofFn R.v

@[simp] theorem length_vertices (R : Ring V) : R.vertices.length = R.n := List.length_ofFn

theorem vertices_nodup (R : Ring V) : R.vertices.Nodup :=
  List.nodup_ofFn_ofInjective R.v.injective

/-- Use any list of distinct vertices of length at least three as a cyclic order. -/
def ofList (l : List V) (hl : l.Nodup) (h₃ : 3 ≤ l.length) : Ring V :=
  ⟨l.length, h₃, ⟨l.get, List.nodup_iff_injective_get.mp hl⟩⟩

@[simp] theorem vertices_ofList (l : List V) (hl h₃) : (ofList l hl h₃).vertices = l :=
  List.ofFn_getElem

/-- The list of traversed edges, in order. -/
def edgeList (R : Ring V) : List (Sym2 V) := List.ofFn R.edge

@[simp] theorem toFinset_edgeList [DecidableEq (Sym2 V)] (R : Ring V) :
    R.edgeList.toFinset = R.edges := by
  ext e
  simp only [edgeList, List.mem_toFinset, List.mem_ofFn, mem_edges]

private theorem zipWith_rotate_ofFn {α β : Type*} {n : ℕ} (f : α → α → β) (a : Fin n → α) :
    (List.ofFn a).zipWith f ((List.ofFn a).rotate 1) =
      List.ofFn (fun i ↦ f (a i) (a (finRotate n i))) := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have hin : i < n := by simpa using hi
    have h : (⟨(i + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hin)⟩ : Fin n) =
        finRotate n ⟨i, hin⟩ := Fin.ext (val_finRotate (⟨i, hin⟩ : Fin n)).symm
    simpa only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_rotate, List.length_ofFn]
      using congrArg (fun j ↦ f (a ⟨i, hin⟩) (a j)) h

theorem edgeList_eq_zipWith (R : Ring V) :
    R.edgeList = R.vertices.zipWith (s(·, ·)) (R.vertices.rotate 1) :=
  (zipWith_rotate_ofFn _ R.v).symm

/-- Inside edges of a (not cyclically closed) vertex list. -/
noncomputable def pathEdges (l : List V) : Finset (Sym2 V) :=
  (l.zipWith (s(·, ·)) l.tail).toFinset

@[simp] theorem pathEdges_singleton (v : V) : pathEdges [v] = ∅ := rfl

theorem pathEdges_eq_zipWith [DecidableEq (Sym2 V)] (l : List V) :
    pathEdges l = (l.zipWith (s(·, ·)) l.tail).toFinset := by ext; simp [pathEdges]

@[simp] theorem pathEdges_support [DecidableEq (Sym2 V)] {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) : pathEdges p.support = p.edges.toFinset := by
  rw [pathEdges_eq_zipWith, Walk.edges_eq_zipWith_support]

/-- Mapping a path support maps exactly its inside edges. -/
theorem pathEdges_map (l : List V) (f : V ↪ W) :
    pathEdges (l.map f) = (pathEdges l).map f.sym2Map := by
  have h : (l.map f).zipWith (s(·, ·)) (l.map f).tail =
      (l.zipWith (s(·, ·)) l.tail).map f.sym2Map := by
    rw [← List.map_tail, List.zipWith_map, List.map_zipWith]
    rfl
  ext e
  simp only [pathEdges, h, List.mem_toFinset, List.mem_map, Finset.mem_map]

/- `zipTo f l z` visits each vertex of `l`, using `z` as successor of its last vertex. -/
private def zipTo {α β : Type*} (f : α → α → β) (l : List α) (z : α) : List β :=
  l.zipWith f (l.tail ++ [z])

private theorem zipRotate_eq_zipTo {α β : Type*} (f : α → α → β) (l : List α) (h : l ≠ []) :
    l.zipWith f (l.rotate 1) = zipTo f l (l.head h) := by
  cases l with
  | nil => contradiction
  | cons x l => simp [zipTo]

private theorem zipTo_eq_append {α β : Type*} (f : α → α → β) (l : List α) (h : l ≠ []) (z : α) :
    zipTo f l z = l.zipWith f l.tail ++ [f (l.getLast h) z] := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y ys => exact congrArg (f x y :: ·) (ih (List.cons_ne_nil y ys))

/-- A closed walk following the specified order: the support is precisely the vertex list
with its first vertex appended, and even the *list* of edges (not just the finset) agrees. -/
theorem exists_cycle_ordered (R : Ring V) : ∃ (x : V) (p : (⊤ : SimpleGraph V).Walk x x),
    p.IsCycle ∧ p.support = R.vertices ++ [x] ∧ p.edges = R.edgeList := by
  let l := R.vertices
  have hl : 3 ≤ l.length := R.length_vertices.symm ▸ R.three_le
  have hn : l ≠ [] := fun h ↦ by simp [h] at hl
  have hd : l.Nodup := R.vertices_nodup
  let q := Walk.ofSupport (G := (⊤ : SimpleGraph V)) l hn hd.isChain
  have ha : (⊤ : SimpleGraph V).Adj (l.getLast hn) (l.head hn) := by
    intro he
    obtain ⟨x, hx⟩ := (hd.head_eq_getLast_iff hn).mp he.symm
    simp [hx] at hl
  refine ⟨_, q.concat ha, ?_, ?_, ?_⟩
  · apply Walk.isCycle_reverse.mp
    rw [Walk.reverse_concat, Walk.isCycle_iff_isPath_tail_and_le_length]
    constructor
    · simpa [q, Walk.isPath_def] using hd
    · simp only [Walk.length_cons, Walk.length_reverse, q, Walk.length_ofSupport]; omega
  · simp [q, l]
  · have hq : q.edges = l.zipWith (s(·, ·)) l.tail := by
      rw [Walk.edges_eq_zipWith_support]; simp [q]
    rw [R.edgeList_eq_zipWith, Walk.edges_concat, hq, List.concat_eq_append]
    change _ = l.zipWith _ (l.rotate 1)
    rw [zipRotate_eq_zipTo _ _ hn, zipTo_eq_append _ _ hn]

/-- Realize the exact edge finset by a simple closed walk in the complete graph. -/
theorem exists_cycle [DecidableEq (Sym2 V)] (R : Ring V) :
    ∃ (x : V) (p : (⊤ : SimpleGraph V).Walk x x), p.IsCycle ∧ p.edges.toFinset = R.edges := by
  obtain ⟨x, p, hp, _, he⟩ := R.exists_cycle_ordered
  exact ⟨x, p, hp, by rw [he, toFinset_edgeList]⟩

/-- A ring is always a cycle piece, not merely a singleton piece. -/
theorem piece (R : Ring V) : Piece R.edges := Or.inr R.exists_cycle

/-- Extract cyclic positions directly from the vertices of a simple closed walk (up to, but not
including, its repeated final vertex). -/
def ofCycle {G : SimpleGraph V} {x : V} (p : G.Walk x x) (hp : p.IsCycle) : Ring V where
  n := p.length
  three_le := hp.three_le_length
  v := ⟨fun i ↦ p.getVert i.val, fun i j h ↦ Fin.ext <| hp.getVert_injOn'
    (show i.val ≤ p.length - 1 by omega) (show j.val ≤ p.length - 1 by omega) h⟩

theorem edgeList_ofCycle {G : SimpleGraph V} {x : V} (p : G.Walk x x) (hp : p.IsCycle) :
    (ofCycle p hp).edgeList = p.edges := by
  apply List.ext_getElem
  · simp [edgeList, ofCycle]
  · intro i _ hi
    have hin : i < p.length := by simpa using hi
    simp only [edgeList, List.getElem_ofFn, Walk.getElem_edges]
    change s(p.getVert i, p.getVert (finRotate p.length ⟨i, hin⟩).val) = _
    rw [val_finRotate]
    by_cases h : i + 1 < p.length
    · simp [Nat.mod_eq_of_lt h]
    · have he : i + 1 = p.length := by omega
      simp [he]

@[simp] theorem edges_ofCycle [DecidableEq (Sym2 V)] {G : SimpleGraph V} {x : V}
    (p : G.Walk x x) (hp : p.IsCycle) : (ofCycle p hp).edges = p.edges.toFinset := by
  rw [← toFinset_edgeList, edgeList_ofCycle]

/-- Apply an injective relabeling, retaining the same positions and direction. -/
def map (R : Ring V) (f : V ↪ W) : Ring W := ⟨R.n, R.three_le, R.v.trans f⟩

@[simp] theorem edges_map (R : Ring V) (f : V ↪ W) :
    (R.map f).edges = R.edges.map f.sym2Map := by
  simp only [edges, Finset.map_eq_image, Finset.image_image]
  rfl

theorem coe_edges_map (R : Ring V) (f : V ↪ W) :
    ((R.map f).edges : Set (Sym2 W)) = Sym2.map f '' (R.edges : Set (Sym2 V)) := by
  rw [edges_map, Finset.coe_map]; rfl

/- Concatenating replacement blocks. -/

private theorem zipTo_cons {α β : Type*} (f : α → α → β) (x : α) (l : List α) (z : α) :
    zipTo f (x :: l) z = f x (l.headD z) :: zipTo f l z := by cases l <;> rfl

private theorem zipTo_append {α β : Type*} (f : α → α → β) (l t : List α) (z : α) :
    zipTo f (l ++ t) z = zipTo f l (t.headD z) ++ zipTo f t z := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.cons_append, zipTo_cons, ih, zipTo_cons, List.cons_append]
    cases l <;> rfl

private theorem headD_append_of_ne_nil {α : Type*} (l t : List α) (h : l ≠ []) (z : α) :
    (l ++ t).headD z = l.head h := by
  cases l with
  | nil => exact (h rfl).elim
  | cons x l => rfl

private theorem headD_flatMap {ι : Type*} (B : ι → List W) (h : ∀ i, B i ≠ []) (l : List ι)
    (z : ι) : (l.flatMap B).headD ((B z).head (h z)) = (B (l.headD z)).head (h _) := by
  cases l with
  | nil => rfl
  | cons x l => exact headD_append_of_ne_nil (B x) _ (h x) _

/-- The contribution of block `i` when followed by block `j`, still in traversal order. -/
private def blockStep {ι β : Type*} (f : W → W → β) (B : ι → List W) (h : ∀ i, B i ≠ [])
    (i j : ι) : List β := (B i).zipWith f (B i).tail ++ [f ((B i).getLast (h i)) ((B j).head (h j))]

private theorem zipTo_flatMap {ι β : Type*} (f : W → W → β) (B : ι → List W)
    (h : ∀ i, B i ≠ []) (l : List ι) (z : ι) :
    zipTo f (l.flatMap B) ((B z).head (h z)) = (zipTo (blockStep f B h) l z).flatten := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, zipTo_append, headD_flatMap, zipTo_eq_append _ _ (h x), ih,
      zipTo_cons, List.flatten_cons]
    rfl

private theorem zipRotate_flatMap {ι β : Type*} (f : W → W → β) (B : ι → List W)
    (h : ∀ i, B i ≠ []) (l : List ι) :
    (l.flatMap B).zipWith f ((l.flatMap B).rotate 1) =
      (l.zipWith (blockStep f B h) (l.rotate 1)).flatten := by
  cases l with
  | nil => rfl
  | cons x l =>
    have hn : (x :: l).flatMap B ≠ [] := by simp [h x]
    rw [zipRotate_eq_zipTo _ _ hn, zipRotate_eq_zipTo _ _ (List.cons_ne_nil x l)]
    have hx : ((x :: l).flatMap B).head hn = (B x).head (h x) := List.head_append_left (h x)
    rw [hx]
    exact zipTo_flatMap f B h (x :: l) x

section Expand

variable (R : Ring V) (B : Fin R.n → List W)

/-- The actual expanded vertex list: concatenate the blocks in position order. -/
def expandedVertices : List W := (List.ofFn B).flatten

theorem expandedVertices_eq_flatMap : R.expandedVertices B = (List.finRange R.n).flatMap B := by
  rw [expandedVertices, List.flatMap, ← List.ofFn_eq_map]

@[simp] theorem mem_expandedVertices {w : W} : w ∈ R.expandedVertices B ↔ ∃ i, w ∈ B i := by
  simp [expandedVertices_eq_flatMap]

theorem length_expandedVertices : (R.expandedVertices B).length = ∑ i, (B i).length := by
  simp [expandedVertices, List.sum_ofFn, Function.comp_def]

theorem le_length_expandedVertices (hne : ∀ i, B i ≠ []) : R.n ≤ (R.expandedVertices B).length := by
  rw [length_expandedVertices]
  calc R.n = ∑ _i : Fin R.n, 1 := by simp
       _ ≤ _ := Finset.sum_le_sum fun i _ ↦ List.length_pos_iff.mpr (hne i)

theorem nodup_expandedVertices (hnd : ∀ i, (B i).Nodup)
    (hd : Pairwise fun i j ↦ (B i).Disjoint (B j)) : (R.expandedVertices B).Nodup := by
  rw [expandedVertices_eq_flatMap, List.nodup_flatMap]
  exact ⟨fun i _ ↦ hnd i, (List.nodup_finRange R.n).imp fun hij ↦ hd hij⟩

variable (hne : ∀ i, B i ≠ []) (hnd : ∀ i, (B i).Nodup)
  (hd : Pairwise fun i j ↦ (B i).Disjoint (B j))

/-- Replace each position by a nonempty simple path on its own vertex support. -/
def expand : Ring W := ofList (R.expandedVertices B) (R.nodup_expandedVertices B hnd hd)
  (R.three_le.trans (R.le_length_expandedVertices B hne))

@[simp] theorem vertices_expand : (R.expand B hne hnd hd).vertices = R.expandedVertices B :=
  vertices_ofList ..

theorem n_expand : (R.expand B hne hnd hd).n = ∑ i, (B i).length := R.length_expandedVertices B

/-- The oriented choice of endpoints of the *unoriented* edge between consecutive blocks. -/
def connector : Fin R.n → Sym2 W :=
  fun i ↦ s((B i).getLast (hne i), (B (R.next i)).head (hne _))

theorem connector_eq : R.connector B hne =
    fun i ↦ s((B i).getLast (hne i), (B (R.next i)).head (hne _)) := rfl

/-- Package the connectors as the image of the *original edge finset* when a prescribed lift
of edges agrees at the individual positions. The lift need not be a global vertex map. -/
theorem connectors_eq_image [DecidableEq (Sym2 W)] (lift : Sym2 V → Sym2 W)
    (hlift : ∀ i, R.connector B hne i = lift (R.edge i)) :
    Finset.univ.image (R.connector B hne) = R.edges.image lift := by
  rw [edges, Finset.image_image]
  exact Finset.image_congr fun i _ ↦ hlift i

/-- Stronger, ordered form of the expansion formula: exhaust the inside edges of block `i`, then
traverse its one connector to the next block (also for the final block). -/
theorem edgeList_expand : (R.expand B hne hnd hd).edgeList =
    (List.ofFn fun i ↦ (B i).zipWith (s(·, ·)) (B i).tail ++ [R.connector B hne i]).flatten := by
  rw [edgeList_eq_zipWith, vertices_expand, expandedVertices_eq_flatMap, zipRotate_flatMap _ _ hne,
    ← List.ofFn_id, zipWith_rotate_ofFn]
  rfl

/-- **Exact expansion formula.** The certificate contains all the inside edges, all the external
connectors, and no other edge. -/
theorem edges_expand [DecidableEq (Sym2 W)] : (R.expand B hne hnd hd).edges =
    Finset.univ.biUnion (fun i ↦ pathEdges (B i)) ∪ Finset.univ.image (R.connector B hne) := by
  rw [← toFinset_edgeList, edgeList_expand, List.ofFn_eq_map]
  ext e
  change (e ∈ ((List.finRange R.n).flatMap _).toFinset) ↔ _
  simp [pathEdges, exists_or, eq_comm (a := e)]

/-- Set version for coercions in edge-set calculations. -/
theorem coe_edges_expand : ((R.expand B hne hnd hd).edges : Set (Sym2 W)) =
    (⋃ i, (pathEdges (B i) : Set (Sym2 W))) ∪ Set.range (R.connector B hne) := by
  simp [edges_expand, Finset.coe_biUnion]

include hnd hd in
/-- Direct `Piece` conclusion on the specified union, without having to choose another walk. -/
theorem piece_expand [DecidableEq (Sym2 W)] : Piece (Finset.univ.biUnion (fun i ↦ pathEdges (B i)) ∪
    Finset.univ.image (R.connector B hne)) := by
  rw [← R.edges_expand B hne hnd hd]
  exact (R.expand B hne hnd hd).piece

end Expand

@[simp] theorem connector_support (R : Ring V) {G : SimpleGraph W} {a b : Fin R.n → W}
    (p : ∀ i, G.Walk (a i) (b i)) :
    R.connector (fun i ↦ (p i).support) (fun i ↦ (p i).support_ne_nil) =
      fun i ↦ s(b i, a (R.next i)) := by
  funext i
  simp only [connector, Walk.getLast_support, Walk.head_support]

/-- Walk-support version: `a i` is the entrance and `b i` the exit of position `i`. A singleton
block is represented by `Walk.nil`; the formula requires no separate equal-endpoint case. -/
theorem piece_expand_walks [DecidableEq (Sym2 W)] (R : Ring V) {G : SimpleGraph W}
    {a b : Fin R.n → W} (p : ∀ i, G.Walk (a i) (b i)) (hp : ∀ i, (p i).IsPath)
    (hd : Pairwise fun i j ↦ (p i).support.Disjoint (p j).support) :
    Piece (Finset.univ.biUnion (fun i ↦ (p i).edges.toFinset) ∪
      Finset.univ.image (fun i ↦ s(b i, a (R.next i)))) := by
  simpa only [pathEdges_support, connector_support] using
    R.piece_expand (fun i ↦ (p i).support) (fun i ↦ (p i).support_ne_nil)
      (fun i ↦ (hp i).support_nodup) hd

end Ring

/-- Recover a ring with exactly the given edges from the non-singleton branch of `Piece`. -/
theorem Piece.exists_ring {V : Type*} {s : Finset (Sym2 V)} (hs : Piece s) (h : s.card ≠ 1) :
    ∃ R : Ring V, R.edges = s := by
  obtain ⟨x, p, hp, he⟩ := hs.resolve_left h
  exact ⟨Ring.ofCycle p hp, (Ring.edges_ofCycle p hp).trans he⟩

end EG184
