import FormalConjecturesUtil

/-!
# Vertex-List Representation of Path Decompositions

This file provides a non-dependent representation of simple paths in `G : SimpleGraph V` as
nodup vertex lists `p : List V`, together with `pathEdges p : Finset (Sym2 V)` and the bridge
to `Erdos583.IsPathSubgraph` and `SimpleGraph.IsDecomposition`.
-/

open SimpleGraph

namespace Erdos583

universe u

variable {V : Type u}

/-- The finset of edges traversed by a vertex list `p : List V`. -/
def pathEdges [DecidableEq V] : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | u :: v :: rest => insert s(u, v) (pathEdges (v :: rest))

@[simp]
lemma pathEdges_nil [DecidableEq V] : pathEdges ([] : List V) = ∅ := rfl

@[simp]
lemma pathEdges_singleton [DecidableEq V] (u : V) : pathEdges [u] = ∅ := rfl

@[simp]
lemma pathEdges_cons_cons [DecidableEq V] (u v : V) (rest : List V) :
    pathEdges (u :: v :: rest) = insert s(u, v) (pathEdges (v :: rest)) := rfl

lemma pathEdges_two [DecidableEq V] (u v : V) : pathEdges [u, v] = {s(u, v)} := rfl

lemma pathEdges_append_cons [DecidableEq V] :
    ∀ (p1 : List V) (u : V) (p2 : List V),
    pathEdges (p1 ++ u :: p2) = pathEdges (p1 ++ [u]) ∪ pathEdges (u :: p2)
  | [], _, _ => by simp
  | [a], u, p2 => by simp [pathEdges_cons_cons]
  | a :: b :: rest, u, p2 => by
    change insert s(a, b) (pathEdges ((b :: rest) ++ u :: p2)) =
      insert s(a, b) (pathEdges ((b :: rest) ++ [u])) ∪ pathEdges (u :: p2)
    rw [Finset.insert_union, pathEdges_append_cons (b :: rest) u p2]

lemma pathEdges_snoc [DecidableEq V] (p : List V) (u v : V) :
    pathEdges (p ++ [u, v]) = insert s(u, v) (pathEdges (p ++ [u])) := by
  have h := pathEdges_append_cons p u [v]
  simpa [Finset.union_comm, pathEdges_two] using h

lemma pathEdges_append_singleton [DecidableEq V] :
    ∀ (q1 : List V) (hq1 : q1 ≠ []) (u : V),
    pathEdges (q1 ++ [u]) = insert s(q1.getLast hq1, u) (pathEdges q1)
  | [], hq1, _ => absurd rfl hq1
  | [a], _, u => by simp
  | a :: b :: rest, _, u => by
    change insert s(a, b) (pathEdges ((b :: rest) ++ [u])) =
      insert s((b :: rest).getLast (List.cons_ne_nil b rest), u)
        (insert s(a, b) (pathEdges (b :: rest)))
    rw [pathEdges_append_singleton (b :: rest) (List.cons_ne_nil b rest) u, Finset.insert_comm]

lemma pathEdges_append_of_ne_nil [DecidableEq V] {q1 q2 : List V} (hq1 : q1 ≠ []) (hq2 : q2 ≠ []) :
    pathEdges (q1 ++ q2) =
      insert s(q1.getLast hq1, q2.head hq2) (pathEdges q1 ∪ pathEdges q2) := by
  cases q2 with
  | nil => exact absurd rfl hq2
  | cons u r2 =>
    rw [pathEdges_append_cons, pathEdges_append_singleton q1 hq1 u, Finset.insert_union]
    rfl

@[simp]
lemma pathEdges_reverse [DecidableEq V] :
    ∀ (p : List V), pathEdges p.reverse = pathEdges p
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
    have hrev : (u :: v :: rest).reverse = rest.reverse ++ [v, u] := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev, pathEdges_snoc]
    have hrev2 : (v :: rest).reverse = rest.reverse ++ [v] := by
      simp [List.reverse_cons]
    rw [← hrev2, pathEdges_reverse (v :: rest), Sym2.eq_swap, pathEdges_cons_cons]

lemma fst_snd_mem_of_mem_pathEdges [DecidableEq V] :
    ∀ {p : List V} {a b : V}, s(a, b) ∈ pathEdges p → a ∈ p ∧ b ∈ p
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | u :: v :: rest, a, b, h => by
    rw [pathEdges_cons_cons, Finset.mem_insert, Sym2.eq_iff] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrest
    · simp
    · simp
    · obtain ⟨ha, hb⟩ := fst_snd_mem_of_mem_pathEdges hrest
      exact ⟨by simp [ha], by simp [hb]⟩

lemma not_mem_pathEdges_of_not_mem_left [DecidableEq V] {p : List V} {a b : V} (ha : a ∉ p) :
    s(a, b) ∉ pathEdges p :=
  fun h ↦ ha (fst_snd_mem_of_mem_pathEdges h).1

lemma not_mem_pathEdges_of_not_mem_right [DecidableEq V] {p : List V} {a b : V} (hb : b ∉ p) :
    s(a, b) ∉ pathEdges p :=
  fun h ↦ hb (fst_snd_mem_of_mem_pathEdges h).2

lemma pathEdges_append_cons_cons [DecidableEq V] (p1 : List V) (x y : V) (p2 : List V) :
    pathEdges (p1 ++ x :: y :: p2) =
      insert s(x, y) (pathEdges (p1 ++ [x]) ∪ pathEdges (y :: p2)) := by
  rw [pathEdges_append_cons p1 x (y :: p2), pathEdges_cons_cons, Finset.union_insert]

lemma not_mem_split_pathEdges_of_nodup [DecidableEq V] {p1 : List V} {x y : V} {p2 : List V}
    (hnodup : (p1 ++ x :: y :: p2).Nodup) :
    s(x, y) ∉ pathEdges (p1 ++ [x]) ∪ pathEdges (y :: p2) := by
  have h1 : p1 ++ x :: y :: p2 = (p1 ++ [x]) ++ (y :: p2) := by simp
  rw [h1, List.nodup_append] at hnodup
  rcases hnodup with ⟨_, _, hdisj⟩
  rw [Finset.mem_union, not_or]
  refine ⟨not_mem_pathEdges_of_not_mem_right ?_, not_mem_pathEdges_of_not_mem_left ?_⟩
  · intro hy
    exact hdisj y hy y List.mem_cons_self rfl
  · intro hx
    exact hdisj x (by simp) x hx rfl

lemma erase_pathEdges_append_cons_cons [DecidableEq V] {p1 : List V} {x y : V} {p2 : List V}
    (hnodup : (p1 ++ x :: y :: p2).Nodup) :
    (pathEdges (p1 ++ x :: y :: p2)).erase s(x, y) =
      pathEdges (p1 ++ [x]) ∪ pathEdges (y :: p2) := by
  rw [pathEdges_append_cons_cons, Finset.erase_insert (not_mem_split_pathEdges_of_nodup hnodup)]

/-- Lollipop flip of `p1 ++ x :: y :: p2` reversing the suffix `y :: p2`. -/
def lollipopFlip (p1 : List V) (x y : V) (p2 : List V) : List V :=
  (p1 ++ [x]) ++ (y :: p2).reverse

lemma lollipopFlip_ne_nil (p1 : List V) (x y : V) (p2 : List V) :
    lollipopFlip p1 x y p2 ≠ [] := by
  simp [lollipopFlip]

lemma lollipopFlip_perm (p1 : List V) (x y : V) (p2 : List V) :
    (lollipopFlip p1 x y p2).Perm (p1 ++ x :: y :: p2) := by
  have h : p1 ++ x :: y :: p2 = (p1 ++ [x]) ++ (y :: p2) := by simp
  rw [h, lollipopFlip]
  exact List.Perm.append (List.Perm.refl _) (List.reverse_perm (y :: p2))

lemma lollipopFlip_nodup {p1 : List V} {x y : V} {p2 : List V}
    (hnodup : (p1 ++ x :: y :: p2).Nodup) :
    (lollipopFlip p1 x y p2).Nodup :=
  (lollipopFlip_perm p1 x y p2).nodup_iff.mpr hnodup

lemma pathEdges_lollipopFlip [DecidableEq V] {p1 : List V} {x y : V} {p2 : List V}
    (hnodup : (p1 ++ x :: y :: p2).Nodup) :
    pathEdges (lollipopFlip p1 x y p2) =
      insert s(x, (y :: p2).getLast (List.cons_ne_nil y p2))
        ((pathEdges (p1 ++ x :: y :: p2)).erase s(x, y)) := by
  have hq1 : p1 ++ [x] ≠ [] := by simp
  have hq2 : (y :: p2).reverse ≠ [] := by simp
  rw [lollipopFlip, pathEdges_append_of_ne_nil hq1 hq2]
  have hlast : (p1 ++ [x]).getLast hq1 = x := by simp
  have hhead : (y :: p2).reverse.head hq2 = (y :: p2).getLast (List.cons_ne_nil y p2) :=
    List.head_reverse hq2
  rw [hlast, hhead, pathEdges_reverse, erase_pathEdges_append_cons_cons hnodup]

/-- Cycle rotation of `p1 ++ x :: y :: p2` across the edge `s(x, y)`. -/
def cycleRotate (p1 : List V) (x y : V) (p2 : List V) : List V :=
  (y :: p2) ++ (p1 ++ [x])

lemma cycleRotate_ne_nil (p1 : List V) (x y : V) (p2 : List V) :
    cycleRotate p1 x y p2 ≠ [] := by
  simp [cycleRotate]

lemma cycleRotate_perm (p1 : List V) (x y : V) (p2 : List V) :
    (cycleRotate p1 x y p2).Perm (p1 ++ x :: y :: p2) := by
  have h : p1 ++ x :: y :: p2 = (p1 ++ [x]) ++ (y :: p2) := by simp
  rw [h, cycleRotate]
  exact List.perm_append_comm

lemma cycleRotate_nodup {p1 : List V} {x y : V} {p2 : List V}
    (hnodup : (p1 ++ x :: y :: p2).Nodup) :
    (cycleRotate p1 x y p2).Nodup :=
  (cycleRotate_perm p1 x y p2).nodup_iff.mpr hnodup

lemma pathEdges_cycleRotate [DecidableEq V] {p1 : List V} {x y : V} {p2 : List V}
    (hnodup : (p1 ++ x :: y :: p2).Nodup) :
    pathEdges (cycleRotate p1 x y p2) =
      insert s((y :: p2).getLast (List.cons_ne_nil y p2), (p1 ++ [x]).head (by simp))
        ((pathEdges (p1 ++ x :: y :: p2)).erase s(x, y)) := by
  have hq1 : y :: p2 ≠ [] := List.cons_ne_nil y p2
  have hq2 : p1 ++ [x] ≠ [] := by simp
  rw [cycleRotate, pathEdges_append_of_ne_nil hq1 hq2, Finset.union_comm,
    erase_pathEdges_append_cons_cons hnodup]

lemma exists_split_of_mem_ne_getLast :
    ∀ {p : List V} (hp : p ≠ []) {a : V}, a ∈ p → a ≠ p.getLast hp →
    ∃ p1 w p2, p = p1 ++ a :: w :: p2
  | [], hp, _, _, _ => absurd rfl hp
  | [u], _, a, ha, hne => by
    simp only [List.mem_singleton] at ha
    exact absurd (ha.trans rfl) hne
  | u :: v :: rest, _, a, ha, hne => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨[], v, rest, rfl⟩
    · have hne' : a ≠ (v :: rest).getLast (List.cons_ne_nil v rest) := hne
      obtain ⟨p1, w, p2, hsplit⟩ :=
        exists_split_of_mem_ne_getLast (List.cons_ne_nil v rest) ha' hne'
      exact ⟨u :: p1, w, p2, by simp [hsplit]⟩

lemma exists_split_of_mem_pathEdges [DecidableEq V] :
    ∀ {p : List V} {x y : V}, s(x, y) ∈ pathEdges p →
    (∃ p1 p2, p = p1 ++ x :: y :: p2) ∨ (∃ p1 p2, p = p1 ++ y :: x :: p2)
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | u :: v :: rest, x, y, h => by
    rw [pathEdges_cons_cons, Finset.mem_insert, Sym2.eq_iff] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrest
    · exact Or.inl ⟨[], rest, rfl⟩
    · exact Or.inr ⟨[], rest, rfl⟩
    · rcases exists_split_of_mem_pathEdges hrest with ⟨p1, p2, hp⟩ | ⟨p1, p2, hp⟩
      · exact Or.inl ⟨u :: p1, p2, by simp [hp]⟩
      · exact Or.inr ⟨u :: p1, p2, by simp [hp]⟩

/-- Converting a vertex list `u :: rest` satisfying `(u :: rest).IsChain G.Adj` into a `G.Walk`. -/
def listToWalkAux (G : SimpleGraph V) :
    (u : V) → (rest : List V) → (hchain : (u :: rest).IsChain (fun a b ↦ G.Adj a b)) →
    G.Walk u ((u :: rest).getLast (List.cons_ne_nil u rest))
  | _, [], _ => Walk.nil
  | _, v :: rest, hchain =>
    Walk.cons (List.isChain_cons_cons.mp hchain).1
      (listToWalkAux G v rest (List.isChain_cons_cons.mp hchain).2)

@[simp]
lemma listToWalkAux_support (G : SimpleGraph V) :
    ∀ (u : V) (rest : List V) (hchain : (u :: rest).IsChain (fun a b ↦ G.Adj a b)),
    (listToWalkAux G u rest hchain).support = u :: rest
  | _, [], _ => rfl
  | u, v :: rest, hchain => by
    rw [listToWalkAux]
    exact congrArg (u :: ·) (listToWalkAux_support G v rest (List.isChain_cons_cons.mp hchain).2)

lemma listToWalkAux_edges [DecidableEq V] (G : SimpleGraph V) :
    ∀ (u : V) (rest : List V) (hchain : (u :: rest).IsChain (fun a b ↦ G.Adj a b)),
    (listToWalkAux G u rest hchain).edges.toFinset = pathEdges (u :: rest)
  | _, [], _ => rfl
  | u, v :: rest, hchain => by
    rw [listToWalkAux]
    change (s(u, v) :: (listToWalkAux G v rest (List.isChain_cons_cons.mp hchain).2).edges).toFinset =
      insert s(u, v) (pathEdges (v :: rest))
    rw [List.toFinset_cons, listToWalkAux_edges G v rest (List.isChain_cons_cons.mp hchain).2]

/-- Converting a non-empty vertex list `p` satisfying `p.IsChain G.Adj` into a `G.Walk`. -/
def listToWalk (G : SimpleGraph V) (p : List V) (hp : p ≠ [])
    (hchain : p.IsChain (fun u v ↦ G.Adj u v)) : G.Walk (p.head hp) (p.getLast hp) :=
  match p, hp, hchain with
  | u :: rest, _, hchain => listToWalkAux G u rest hchain

@[simp]
lemma listToWalk_support (G : SimpleGraph V) (p : List V) (hp : p ≠ [])
    (hchain : p.IsChain (fun u v ↦ G.Adj u v)) :
    (listToWalk G p hp hchain).support = p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons u rest => exact listToWalkAux_support G u rest hchain

lemma listToWalk_isPath (G : SimpleGraph V) (p : List V) (hp : p ≠ [])
    (hchain : p.IsChain (fun u v ↦ G.Adj u v)) (hnodup : p.Nodup) :
    (listToWalk G p hp hchain).IsPath := by
  rw [Walk.isPath_def, listToWalk_support]
  exact hnodup

lemma listToWalk_edges [DecidableEq V] (G : SimpleGraph V) (p : List V) (hp : p ≠ [])
    (hchain : p.IsChain (fun u v ↦ G.Adj u v)) :
    (listToWalk G p hp hchain).edges.toFinset = pathEdges p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons u rest => exact listToWalkAux_edges G u rest hchain

lemma listToWalk_edgeSet [DecidableEq V] (G : SimpleGraph V) (p : List V) (hp : p ≠ [])
    (hchain : p.IsChain (fun u v ↦ G.Adj u v)) :
    (listToWalk G p hp hchain).toSubgraph.edgeSet = (pathEdges p : Set (Sym2 V)) := by
  ext e
  rw [Walk.mem_edges_toSubgraph, ← List.mem_toFinset, listToWalk_edges G p hp hchain,
    Finset.mem_coe]

lemma isChain_adj_of_pathEdges_subset [DecidableEq V] (G : SimpleGraph V) :
    ∀ (p : List V), (pathEdges p : Set (Sym2 V)) ⊆ G.edgeSet →
    p.IsChain (fun u v ↦ G.Adj u v)
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | u :: v :: rest, hsub => by
    rw [pathEdges_cons_cons, Finset.coe_insert, Set.insert_subset_iff] at hsub
    have hadj : G.Adj u v := by simpa [mem_edgeSet] using hsub.1
    exact List.IsChain.cons_cons hadj (isChain_adj_of_pathEdges_subset G (v :: rest) hsub.2)

/-- Union of `pathEdges` over a list of vertex lists. -/
def decompEdges [DecidableEq V] (D : List (List V)) : Finset (Sym2 V) :=
  D.foldr (fun p acc ↦ pathEdges p ∪ acc) ∅

@[simp]
lemma decompEdges_nil [DecidableEq V] : decompEdges ([] : List (List V)) = ∅ := rfl

@[simp]
lemma decompEdges_cons [DecidableEq V] (p : List V) (D : List (List V)) :
    decompEdges (p :: D) = pathEdges p ∪ decompEdges D := rfl

@[simp]
lemma decompEdges_append [DecidableEq V] :
    ∀ (D1 D2 : List (List V)), decompEdges (D1 ++ D2) = decompEdges D1 ∪ decompEdges D2
  | [], _ => by simp
  | p :: D1, D2 => by
    simp [decompEdges_cons, decompEdges_append D1 D2, Finset.union_assoc]

lemma mem_decompEdges_iff [DecidableEq V] {D : List (List V)} {e : Sym2 V} :
    e ∈ decompEdges D ↔ ∃ p ∈ D, e ∈ pathEdges p := by
  induction D with
  | nil => simp [decompEdges]
  | cons p D ih =>
    simp only [decompEdges_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (he | ⟨q, hq, he⟩)
      · exact ⟨p, Or.inl rfl, he⟩
      · exact ⟨q, Or.inr hq, he⟩
    · rintro ⟨q, rfl | hq, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨q, hq, he⟩

/-- A list of vertex lists `D` is a valid path decomposition of `G`. -/
structure IsPathListDecomp [DecidableEq V] (G : SimpleGraph V) (D : List (List V)) : Prop where
  ne_nil : ∀ p ∈ D, p ≠ []
  nodup : ∀ p ∈ D, p.Nodup
  pairwise_disjoint : D.Pairwise (fun p1 p2 ↦ Disjoint (pathEdges p1) (pathEdges p2))
  coe_decompEdges : (decompEdges D : Set (Sym2 V)) = G.edgeSet

lemma IsPathListDecomp.pathEdges_subset [DecidableEq V] {G : SimpleGraph V} {D : List (List V)}
    (hD : IsPathListDecomp G D) {p : List V} (hp : p ∈ D) :
    (pathEdges p : Set (Sym2 V)) ⊆ G.edgeSet := by
  rw [← hD.coe_decompEdges]
  intro e he
  rw [Finset.mem_coe, mem_decompEdges_iff]
  exact ⟨p, hp, he⟩

lemma IsPathListDecomp.disjoint_pathEdges [DecidableEq V] {G : SimpleGraph V} {D : List (List V)}
    (hD : IsPathListDecomp G D) {p1 p2 : List V} (hp1 : p1 ∈ D) (hp2 : p2 ∈ D) (hne : p1 ≠ p2) :
    Disjoint (pathEdges p1) (pathEdges p2) := by
  have h := hD.pairwise_disjoint
  clear hD
  induction h with
  | nil => cases hp1
  | @cons a l ha hl ih =>
    rcases List.mem_cons.mp hp1 with rfl | hp1'
    · rcases List.mem_cons.mp hp2 with rfl | hp2'
      · exact absurd rfl hne
      · exact ha p2 hp2'
    · rcases List.mem_cons.mp hp2 with rfl | hp2'
      · exact (ha p1 hp1').symm
      · exact ih hp1' hp2'

/-- Convert an element `p ∈ D` of a path-list decomposition into a `G.Subgraph`. -/
noncomputable def IsPathListDecomp.toSubgraph [DecidableEq V] {G : SimpleGraph V}
    {D : List (List V)} (hD : IsPathListDecomp G D) (p : List V) : G.Subgraph := by
  classical
  exact if hp : p ∈ D then
    (listToWalk G p (hD.ne_nil p hp)
      (isChain_adj_of_pathEdges_subset G p (hD.pathEdges_subset hp))).toSubgraph
  else
    ⊥

lemma IsPathListDecomp.toSubgraph_isPathSubgraph [DecidableEq V] {G : SimpleGraph V}
    {D : List (List V)} (hD : IsPathListDecomp G D) {p : List V} (hp : p ∈ D) :
    ∃ (u v : V) (w : G.Walk u v), w.IsPath ∧ hD.toSubgraph p = w.toSubgraph := by
  classical
  have hdef : hD.toSubgraph p =
      (listToWalk G p (hD.ne_nil p hp)
        (isChain_adj_of_pathEdges_subset G p (hD.pathEdges_subset hp))).toSubgraph := by
    simp [IsPathListDecomp.toSubgraph, hp]
  refine ⟨p.head (hD.ne_nil p hp), p.getLast (hD.ne_nil p hp),
    listToWalk G p (hD.ne_nil p hp)
      (isChain_adj_of_pathEdges_subset G p (hD.pathEdges_subset hp)),
    listToWalk_isPath G p (hD.ne_nil p hp) _ (hD.nodup p hp), hdef⟩

lemma IsPathListDecomp.toSubgraph_edgeSet [DecidableEq V] {G : SimpleGraph V}
    {D : List (List V)} (hD : IsPathListDecomp G D) {p : List V} (hp : p ∈ D) :
    (hD.toSubgraph p).edgeSet = (pathEdges p : Set (Sym2 V)) := by
  classical
  have hdef : hD.toSubgraph p =
      (listToWalk G p (hD.ne_nil p hp)
        (isChain_adj_of_pathEdges_subset G p (hD.pathEdges_subset hp))).toSubgraph := by
    simp [IsPathListDecomp.toSubgraph, hp]
  rw [hdef, listToWalk_edgeSet]

/-- Bridge theorem: any `IsPathListDecomp G D` yields a `Finset G.Subgraph` decomposing `G` into
at most `D.length` path subgraphs. -/
theorem exists_subgraph_decomp_of_isPathListDecomp [DecidableEq V] (G : SimpleGraph V)
    {D : List (List V)} (hD : IsPathListDecomp G D) :
    ∃ S : Finset G.Subgraph,
      (∀ H ∈ S, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ H = p.toSubgraph) ∧
      IsDecomposition G S ∧
      S.card ≤ D.length := by
  classical
  let S : Finset G.Subgraph := (D.map hD.toSubgraph).toFinset
  refine ⟨S, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rw [List.mem_toFinset, List.mem_map] at hH
    obtain ⟨p, hp, rfl⟩ := hH
    exact hD.toSubgraph_isPathSubgraph hp
  · intro H1 hH1 H2 hH2 hne
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hH1 hH2
    obtain ⟨p1, hp1, rfl⟩ := hH1
    obtain ⟨p2, hp2, rfl⟩ := hH2
    have hp_ne : p1 ≠ p2 := fun h ↦ hne (congrArg hD.toSubgraph h)
    change Disjoint (hD.toSubgraph p1).edgeSet (hD.toSubgraph p2).edgeSet
    rw [hD.toSubgraph_edgeSet hp1, hD.toSubgraph_edgeSet hp2, Finset.disjoint_coe]
    exact hD.disjoint_pathEdges hp1 hp2 hp_ne
  · ext e
    rw [Set.mem_iUnion₂]
    rw [← hD.coe_decompEdges, Finset.mem_coe, mem_decompEdges_iff]
    constructor
    · rintro ⟨H, hH, he⟩
      rw [List.mem_toFinset, List.mem_map] at hH
      obtain ⟨p, hp, rfl⟩ := hH
      rw [hD.toSubgraph_edgeSet hp, Finset.mem_coe] at he
      exact ⟨p, hp, he⟩
    · rintro ⟨p, hp, he⟩
      refine ⟨hD.toSubgraph p, ?_, ?_⟩
      · rw [List.mem_toFinset, List.mem_map]
        exact ⟨p, hp, rfl⟩
      · rw [hD.toSubgraph_edgeSet hp, Finset.mem_coe]
        exact he
  · calc
      S.card ≤ (D.map hD.toSubgraph).length := List.toFinset_card_le _
      _ = D.length := List.length_map _

lemma pairwise_disjoint_replace [DecidableEq V] {D1 D2 : List (List V)} {p p' : List V}
    (hpw : (D1 ++ p :: D2).Pairwise (fun p1 p2 ↦ Disjoint (pathEdges p1) (pathEdges p2)))
    (hsub : ∀ q, (q ∈ D1 ∨ q ∈ D2) → Disjoint (pathEdges p) (pathEdges q) →
      Disjoint (pathEdges p') (pathEdges q)) :
    (D1 ++ p' :: D2).Pairwise (fun p1 p2 ↦ Disjoint (pathEdges p1) (pathEdges p2)) := by
  rw [List.pairwise_append, List.pairwise_cons] at hpw ⊢
  rcases hpw with ⟨hpw1, ⟨hp2, hpw2⟩, hcross⟩
  refine ⟨hpw1, ⟨?_, hpw2⟩, ?_⟩
  · intro q hq
    exact hsub q (Or.inr hq) (hp2 q hq)
  · intro q1 hq1 q2 hq2
    rcases List.mem_cons.mp hq2 with rfl | hq2'
    · exact (hsub q1 (Or.inl hq1) (hcross q1 hq1 p List.mem_cons_self).symm).symm
    · exact hcross q1 hq1 q2 (List.mem_cons_of_mem p hq2')

lemma IsPathListDecomp.extend_single [DecidableEq V] {G G' : SimpleGraph V}
    {D1 D2 : List (List V)} {p p' : List V} {e : Sym2 V}
    (hD : IsPathListDecomp G' (D1 ++ p :: D2))
    (hp'_ne : p' ≠ []) (hp'_nodup : p'.Nodup)
    (hp'_edges : pathEdges p' = insert e (pathEdges p))
    (he_not_mem : e ∉ G'.edgeSet)
    (hG_edges : G.edgeSet = insert e G'.edgeSet) :
    IsPathListDecomp G (D1 ++ p' :: D2) := by
  have he_not_in_q : ∀ q, (q ∈ D1 ∨ q ∈ D2) → e ∉ pathEdges q := by
    intro q hq heq
    have hq_mem : q ∈ D1 ++ p :: D2 := by
      rcases hq with hq1 | hq2
      · exact List.mem_append_left _ hq1
      · exact List.mem_append_right _ (List.mem_cons_of_mem p hq2)
    exact he_not_mem (hD.pathEdges_subset hq_mem heq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [List.mem_append, List.mem_cons] at hq
    rcases hq with hq1 | rfl | hq2
    · exact hD.ne_nil q (List.mem_append_left _ hq1)
    · exact hp'_ne
    · exact hD.ne_nil q (List.mem_append_right _ (List.mem_cons_of_mem p hq2))
  · intro q hq
    rw [List.mem_append, List.mem_cons] at hq
    rcases hq with hq1 | rfl | hq2
    · exact hD.nodup q (List.mem_append_left _ hq1)
    · exact hp'_nodup
    · exact hD.nodup q (List.mem_append_right _ (List.mem_cons_of_mem p hq2))
  · refine pairwise_disjoint_replace hD.pairwise_disjoint (fun q hq hdisj ↦ ?_)
    rw [hp'_edges, Finset.disjoint_insert_left]
    exact ⟨he_not_in_q q hq, hdisj⟩
  · have hdecomp : decompEdges (D1 ++ p' :: D2) = insert e (decompEdges (D1 ++ p :: D2)) := by
      simp [decompEdges_append, decompEdges_cons, hp'_edges, Finset.insert_union,
        Finset.union_insert]
    rw [hdecomp, Finset.coe_insert, hD.coe_decompEdges, hG_edges]

lemma IsPathListDecomp.exchange_single [DecidableEq V] {G1 G2 : SimpleGraph V}
    {D1 D2 : List (List V)} {p p' : List V} {e_in e_out : Sym2 V}
    (hD : IsPathListDecomp G1 (D1 ++ p :: D2))
    (hp'_ne : p' ≠ []) (hp'_nodup : p'.Nodup)
    (he_out : e_out ∈ pathEdges p)
    (hp'_edges : pathEdges p' = insert e_in ((pathEdges p).erase e_out))
    (he_in_not_mem : e_in ∉ G1.edgeSet)
    (hG2_edges : G2.edgeSet = insert e_in (G1.edgeSet \ {e_out})) :
    IsPathListDecomp G2 (D1 ++ p' :: D2) := by
  have he_in_not_in_q : ∀ q, (q ∈ D1 ∨ q ∈ D2) → e_in ∉ pathEdges q := by
    intro q hq heq
    have hq_mem : q ∈ D1 ++ p :: D2 := by
      rcases hq with hq1 | hq2
      · exact List.mem_append_left _ hq1
      · exact List.mem_append_right _ (List.mem_cons_of_mem p hq2)
    exact he_in_not_mem (hD.pathEdges_subset hq_mem heq)
  have he_out_not_in_rest : e_out ∉ decompEdges D1 ∪ decompEdges D2 := by
    have hpw := hD.pairwise_disjoint
    rw [List.pairwise_append, List.pairwise_cons] at hpw
    rcases hpw with ⟨_, ⟨hp2, _⟩, hcross⟩
    rw [Finset.mem_union, mem_decompEdges_iff, mem_decompEdges_iff, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, heq⟩
      exact Finset.disjoint_left.mp (hcross q hq p List.mem_cons_self) heq he_out
    · rintro ⟨q, hq, heq⟩
      exact Finset.disjoint_left.mp (hp2 q hq) he_out heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [List.mem_append, List.mem_cons] at hq
    rcases hq with hq1 | rfl | hq2
    · exact hD.ne_nil q (List.mem_append_left _ hq1)
    · exact hp'_ne
    · exact hD.ne_nil q (List.mem_append_right _ (List.mem_cons_of_mem p hq2))
  · intro q hq
    rw [List.mem_append, List.mem_cons] at hq
    rcases hq with hq1 | rfl | hq2
    · exact hD.nodup q (List.mem_append_left _ hq1)
    · exact hp'_nodup
    · exact hD.nodup q (List.mem_append_right _ (List.mem_cons_of_mem p hq2))
  · refine pairwise_disjoint_replace hD.pairwise_disjoint (fun q hq hdisj ↦ ?_)
    rw [hp'_edges, Finset.disjoint_insert_left]
    exact ⟨he_in_not_in_q q hq, Disjoint.mono_left (Finset.erase_subset _ _) hdisj⟩
  · have hdecomp : decompEdges (D1 ++ p' :: D2) =
        insert e_in ((decompEdges (D1 ++ p :: D2)).erase e_out) := by
      ext e
      simp only [decompEdges_append, decompEdges_cons, hp'_edges, Finset.mem_union,
        Finset.mem_insert, Finset.mem_erase]
      have hnot : e = e_out → ¬(e ∈ decompEdges D1 ∨ e ∈ decompEdges D2) := by
        rintro rfl
        simpa [Finset.mem_union] using he_out_not_in_rest
      tauto
    rw [hdecomp, Finset.coe_insert, Finset.coe_erase, hD.coe_decompEdges, hG2_edges]

lemma IsPathListDecomp.bot [DecidableEq V] :
    IsPathListDecomp (⊥ : SimpleGraph V) [] :=
  ⟨by simp, by simp, List.Pairwise.nil, by simp⟩

lemma IsPathListDecomp.cons_edge [DecidableEq V] {G G' : SimpleGraph V}
    {D : List (List V)} {a b : V}
    (hD : IsPathListDecomp G' D) (hab : a ≠ b)
    (he_not_mem : s(a, b) ∉ G'.edgeSet)
    (hG_edges : G.edgeSet = insert s(a, b) G'.edgeSet) :
    IsPathListDecomp G ([a, b] :: D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp
    · exact hD.ne_nil q hq'
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp [hab]
    · exact hD.nodup q hq'
  · rw [List.pairwise_cons]
    refine ⟨fun q hq ↦ ?_, hD.pairwise_disjoint⟩
    rw [pathEdges_two, Finset.disjoint_singleton_left]
    intro heq
    exact he_not_mem (hD.pathEdges_subset hq heq)
  · rw [decompEdges_cons, pathEdges_two, Finset.singleton_union, Finset.coe_insert,
      hD.coe_decompEdges, hG_edges]

lemma exists_edge_of_mem_ne_singleton [DecidableEq V] :
    ∀ {p : List V} {w : V}, w ∈ p → p ≠ [w] → ∃ x, s(w, x) ∈ pathEdges p
  | [], _, hw, _ => by cases hw
  | [a], w, hw, hne => by
    simp only [List.mem_singleton] at hw
    subst hw
    exact absurd rfl hne
  | a :: b :: rest, w, hw, _ => by
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨b, by simp⟩
    · by_cases hbw : b :: rest = [w]
      · injection hbw with h1 h2
        subst h1
        exact ⟨a, by simp [Sym2.eq_swap]⟩
      · obtain ⟨x, hx⟩ := exists_edge_of_mem_ne_singleton hw' hbw
        exact ⟨x, Finset.mem_insert_of_mem hx⟩

lemma not_mem_of_no_incident_edge [DecidableEq V] {G : SimpleGraph V} {p : List V} {w u0 : V}
    (hsub : (pathEdges p : Set (Sym2 V)) ⊆ G.edgeSet)
    (hw : ∀ x, G.Adj w x ↔ x = u0)
    (hno : s(w, u0) ∉ pathEdges p) (hp_ne : p ≠ [w]) :
    w ∉ p := by
  intro hw_mem
  obtain ⟨x, hx⟩ := exists_edge_of_mem_ne_singleton hw_mem hp_ne
  have hadj : G.Adj w x := by simpa [mem_edgeSet] using hsub hx
  rw [hw] at hadj
  subst hadj
  exact hno hx

lemma leaf_path_structure [DecidableEq V] {G : SimpleGraph V} {p : List V} {w u0 : V}
    (hsub : (pathEdges p : Set (Sym2 V)) ⊆ G.edgeSet)
    (hnodup : p.Nodup)
    (hw : ∀ x, G.Adj w x ↔ x = u0)
    (he : s(w, u0) ∈ pathEdges p) :
    (∃ p2, p = w :: u0 :: p2) ∨ (∃ p1, p = p1 ++ [u0, w]) := by
  rcases exists_split_of_mem_pathEdges he with ⟨p1, p2, rfl⟩ | ⟨p1, p2, rfl⟩
  · by_cases hp1 : p1 = []
    · subst hp1
      exact Or.inl ⟨p2, rfl⟩
    · exfalso
      let x := p1.getLast hp1
      have hx_edge : s(x, w) ∈ pathEdges (p1 ++ w :: u0 :: p2) := by
        rw [pathEdges_append_cons, pathEdges_append_singleton p1 hp1 w]
        exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      have hadj : G.Adj w x := by
        have hmem : G.Adj x w := by simpa [mem_edgeSet] using hsub hx_edge
        exact hmem.symm
      have hxu0 : x = u0 := (hw x).mp hadj
      have hu0_mem : u0 ∈ p1 := hxu0 ▸ List.getLast_mem hp1
      rw [List.nodup_append] at hnodup
      exact hnodup.2.2 u0 hu0_mem u0 (by simp) rfl
  · by_cases hp2 : p2 = []
    · subst hp2
      exact Or.inr ⟨p1, by simp⟩
    · exfalso
      cases p2 with
      | nil => exact absurd rfl hp2
      | cons x r2 =>
        have hx_edge : s(w, x) ∈ pathEdges (p1 ++ u0 :: w :: x :: r2) := by
          rw [pathEdges_append_cons_cons, pathEdges_cons_cons]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        have hadj : G.Adj w x := by simpa [mem_edgeSet] using hsub hx_edge
        have hxu0 : x = u0 := (hw x).mp hadj
        subst hxu0
        rw [List.nodup_append] at hnodup
        have hnodup2 := hnodup.2.1
        simp at hnodup2

/-- Replace `[w]` with `[u0]`, leaving all other vertex lists unchanged. -/
def cleanSingleton [DecidableEq V] (w u0 : V) (q : List V) : List V :=
  if q = [w] then [u0] else q

lemma cleanSingleton_ne_nil [DecidableEq V] {w u0 : V} {q : List V} (hq : q ≠ []) :
    cleanSingleton w u0 q ≠ [] := by
  unfold cleanSingleton
  split_ifs <;> simp [hq]

lemma cleanSingleton_nodup [DecidableEq V] {w u0 : V} {q : List V} (hq : q.Nodup) :
    (cleanSingleton w u0 q).Nodup := by
  unfold cleanSingleton
  split_ifs
  · exact List.nodup_singleton u0
  · exact hq

@[simp]
lemma pathEdges_cleanSingleton [DecidableEq V] (w u0 : V) (q : List V) :
    pathEdges (cleanSingleton w u0 q) = pathEdges q := by
  unfold cleanSingleton
  split_ifs with h
  · subst h
    rfl
  · rfl

@[simp]
lemma decompEdges_map_cleanSingleton [DecidableEq V] (w u0 : V) :
    ∀ (L : List (List V)), decompEdges (L.map (cleanSingleton w u0)) = decompEdges L
  | [] => rfl
  | q :: L => by
    simp [decompEdges_cons, decompEdges_map_cleanSingleton w u0 L]

lemma not_mem_cleanSingleton [DecidableEq V] {G : SimpleGraph V} {w u0 : V} {q : List V}
    (hwu0 : w ≠ u0) (hsub : (pathEdges q : Set (Sym2 V)) ⊆ G.edgeSet)
    (hw : ∀ x, G.Adj w x ↔ x = u0) (hno : s(w, u0) ∉ pathEdges q) :
    w ∉ cleanSingleton w u0 q := by
  unfold cleanSingleton
  split_ifs with h
  · simp [hwu0]
  · exact not_mem_of_no_incident_edge hsub hw hno h

/-- Strip a degree-1 leaf `w` (with unique neighbor `u0`) from a path-list decomposition `D` of `G`,
yielding a path-list decomposition `D1' ++ p' :: D2'` of `G' = G \ {s(w, u0)}` of the same length,
where `w` does not appear in any path and `p'` has `u0` as its `head` or `getLast`. -/
lemma strip_leaf_decomp [DecidableEq V] {G G' : SimpleGraph V} {D : List (List V)} {w u0 : V}
    (hD : IsPathListDecomp G D)
    (hw : ∀ x, G.Adj w x ↔ x = u0) (hwu0 : w ≠ u0)
    (hG'_edges : G'.edgeSet = G.edgeSet \ {s(w, u0)}) :
    ∃ (D1' D2' : List (List V)) (p' : List V) (hp'_ne : p' ≠ []),
      IsPathListDecomp G' (D1' ++ p' :: D2') ∧
      (D1' ++ p' :: D2').length = D.length ∧
      (∀ q ∈ D1' ++ p' :: D2', w ∉ q) ∧
      (p'.head hp'_ne = u0 ∨ p'.getLast hp'_ne = u0) := by
  have he_mem_G : s(w, u0) ∈ G.edgeSet := by
    rw [mem_edgeSet, hw]
  rw [← hD.coe_decompEdges, Finset.mem_coe, mem_decompEdges_iff] at he_mem_G
  obtain ⟨p, hp_mem, he_p⟩ := he_mem_G
  obtain ⟨D1, D2, rfl⟩ := List.append_of_mem hp_mem
  have hp_nodup : p.Nodup := hD.nodup p (by simp)
  have hp_sub : (pathEdges p : Set (Sym2 V)) ⊆ G.edgeSet := hD.pathEdges_subset (by simp)
  have hp'_exists : ∃ (p' : List V) (hp'_ne : p' ≠ []),
      p'.Nodup ∧ w ∉ p' ∧
      pathEdges p' = (pathEdges p).erase s(w, u0) ∧
      (p'.head hp'_ne = u0 ∨ p'.getLast hp'_ne = u0) := by
    rcases leaf_path_structure hp_sub hp_nodup hw he_p with ⟨p2, rfl⟩ | ⟨p1, rfl⟩
    · refine ⟨u0 :: p2, List.cons_ne_nil u0 p2, (List.nodup_cons.mp hp_nodup).2,
        (List.nodup_cons.mp hp_nodup).1, ?_, Or.inl rfl⟩
      have hnot : s(w, u0) ∉ pathEdges (u0 :: p2) :=
        not_mem_pathEdges_of_not_mem_left (List.nodup_cons.mp hp_nodup).1
      rw [pathEdges_cons_cons, Finset.erase_insert hnot]
    · have hp'_ne : p1 ++ [u0] ≠ [] := by simp
      have h1 : p1 ++ [u0, w] = (p1 ++ [u0]) ++ [w] := by simp
      rw [h1, List.nodup_append] at hp_nodup
      have hw_not : w ∉ p1 ++ [u0] := fun h ↦ hp_nodup.2.2 w h w List.mem_cons_self rfl
      refine ⟨p1 ++ [u0], hp'_ne, hp_nodup.1, hw_not, ?_, Or.inr (by simp)⟩
      have hnot : s(w, u0) ∉ pathEdges (p1 ++ [u0]) :=
        not_mem_pathEdges_of_not_mem_left hw_not
      rw [pathEdges_snoc, Sym2.eq_swap, Finset.erase_insert hnot]
  obtain ⟨p', hp'_ne, hp'_nodup, hw_not_p', hp'_edges, hp'_end⟩ := hp'_exists
  let D1' := D1.map (cleanSingleton w u0)
  let D2' := D2.map (cleanSingleton w u0)
  have hpw := hD.pairwise_disjoint
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  rcases hpw with ⟨hpw1, ⟨hp2, hpw2⟩, hcross⟩
  have hno_D1 : ∀ q ∈ D1, s(w, u0) ∉ pathEdges q :=
    fun q hq hmem ↦ Finset.disjoint_left.mp (hcross q hq p List.mem_cons_self) hmem he_p
  have hno_D2 : ∀ q ∈ D2, s(w, u0) ∉ pathEdges q :=
    fun q hq hmem ↦ Finset.disjoint_left.mp (hp2 q hq) he_p hmem
  refine ⟨D1', D2', p', hp'_ne, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, hp'_end⟩
  · intro q hq
    simp only [D1', D2', List.mem_append, List.mem_cons, List.mem_map] at hq
    rcases hq with ⟨q0, hq0, rfl⟩ | rfl | ⟨q0, hq0, rfl⟩
    · exact cleanSingleton_ne_nil (hD.ne_nil q0 (by simp [hq0]))
    · exact hp'_ne
    · exact cleanSingleton_ne_nil (hD.ne_nil q0 (by simp [hq0]))
  · intro q hq
    simp only [D1', D2', List.mem_append, List.mem_cons, List.mem_map] at hq
    rcases hq with ⟨q0, hq0, rfl⟩ | rfl | ⟨q0, hq0, rfl⟩
    · exact cleanSingleton_nodup (hD.nodup q0 (by simp [hq0]))
    · exact hp'_nodup
    · exact cleanSingleton_nodup (hD.nodup q0 (by simp [hq0]))
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · rw [List.pairwise_map]
      exact hpw1.imp (by simp)
    · intro q hq
      rw [List.mem_map] at hq
      obtain ⟨q0, hq0, rfl⟩ := hq
      rw [pathEdges_cleanSingleton, hp'_edges]
      exact Disjoint.mono_left (Finset.erase_subset _ _) (hp2 q0 hq0)
    · rw [List.pairwise_map]
      exact hpw2.imp (by simp)
    · intro q1 hq1 q2 hq2
      rw [List.mem_map] at hq1
      obtain ⟨q10, hq10, rfl⟩ := hq1
      rcases List.mem_cons.mp hq2 with rfl | hq2'
      · rw [pathEdges_cleanSingleton, hp'_edges]
        exact Disjoint.mono_right (Finset.erase_subset _ _) (hcross q10 hq10 p List.mem_cons_self)
      · rw [List.mem_map] at hq2'
        obtain ⟨q20, hq20, rfl⟩ := hq2'
        simpa using hcross q10 hq10 q20 (List.mem_cons_of_mem p hq20)
  · have hdecomp : decompEdges (D1' ++ p' :: D2') =
        (decompEdges (D1 ++ p :: D2)).erase s(w, u0) := by
      ext e
      simp only [D1', D2', decompEdges_append, decompEdges_cons, decompEdges_map_cleanSingleton,
        hp'_edges, Finset.mem_union, Finset.mem_erase]
      have hnot : e = s(w, u0) → ¬(e ∈ decompEdges D1 ∨ e ∈ decompEdges D2) := by
        rintro rfl
        rw [mem_decompEdges_iff, mem_decompEdges_iff, not_or]
        exact ⟨fun ⟨q, hq, heq⟩ ↦ hno_D1 q hq heq, fun ⟨q, hq, heq⟩ ↦ hno_D2 q hq heq⟩
      tauto
    rw [hdecomp, Finset.coe_erase, hD.coe_decompEdges, hG'_edges]
  · simp [D1', D2']
  · intro q hq
    simp only [D1', D2', List.mem_append, List.mem_cons, List.mem_map] at hq
    rcases hq with ⟨q0, hq0, rfl⟩ | rfl | ⟨q0, hq0, rfl⟩
    · exact not_mem_cleanSingleton hwu0 (hD.pathEdges_subset (by simp [hq0])) hw (hno_D1 q0 hq0)
    · exact hw_not_p'
    · exact not_mem_cleanSingleton hwu0 (hD.pathEdges_subset (by simp [hq0])) hw (hno_D2 q0 hq0)

lemma map_some_filterMap_id :
    ∀ {q : List (Option V)}, (∀ x ∈ q, x ≠ none) → (q.filterMap id).map some = q
  | [], _ => rfl
  | none :: _, h => absurd rfl (h none List.mem_cons_self)
  | some a :: _rest, h =>
    congrArg (some a :: ·)
      (map_some_filterMap_id (fun x hx ↦ h x (List.mem_cons_of_mem (some a) hx)))

lemma pathEdges_map_some [DecidableEq V] :
    ∀ (q0 : List V),
    pathEdges (q0.map some) =
      (pathEdges q0).map ⟨Sym2.map some, Sym2.map.injective (Option.some_injective V)⟩
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
    change insert s(some u, some v) (pathEdges ((v :: rest).map some)) =
      (insert s(u, v) (pathEdges (v :: rest))).map
        ⟨Sym2.map some, Sym2.map.injective (Option.some_injective V)⟩
    rw [Finset.map_insert, pathEdges_map_some (v :: rest)]
    rfl

lemma decompEdges_map_map_some [DecidableEq V] :
    ∀ (D0 : List (List V)),
    decompEdges (D0.map (List.map some)) =
      (decompEdges D0).map ⟨Sym2.map some, Sym2.map.injective (Option.some_injective V)⟩
  | [] => rfl
  | q0 :: D0 => by
    simp [decompEdges_cons, pathEdges_map_some, decompEdges_map_map_some D0, Finset.map_union]

/-- Adjacency relation obtained from `G : SimpleGraph V` by adding a new vertex `none : Option V`
adjacent only to `some u0`. -/
def addLeafAdj (G : SimpleGraph V) (u0 : V) : Option V → Option V → Prop
  | some x, some y => G.Adj x y
  | none, some x => x = u0
  | some x, none => x = u0
  | none, none => False

/-- The graph on `Option V` obtained by attaching a degree-1 leaf `none` to `some u0`. -/
def addLeafGraph (G : SimpleGraph V) (u0 : V) : SimpleGraph (Option V) where
  Adj := addLeafAdj G u0
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> simp only [addLeafAdj] at h ⊢
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro a h
    cases a <;> simp only [addLeafAdj] at h
    exact G.loopless.irrefl _ h⟩

@[simp]
lemma addLeafGraph_adj_some_some (G : SimpleGraph V) (u0 x y : V) :
    (addLeafGraph G u0).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

@[simp]
lemma addLeafGraph_adj_none (G : SimpleGraph V) (u0 : V) (x : Option V) :
    (addLeafGraph G u0).Adj none x ↔ x = some u0 := by
  cases x <;> simp [addLeafGraph, addLeafAdj]

@[simp]
lemma addLeafGraph_adj_some_none (G : SimpleGraph V) (u0 x : V) :
    (addLeafGraph G u0).Adj (some x) none ↔ x = u0 := Iff.rfl

/-- Embedding `G` into `addLeafGraph G u0` via `some`. -/
def addLeafHom (G : SimpleGraph V) (u0 : V) : G →g addLeafGraph G u0 where
  toFun := some
  map_rel' h := h

lemma addLeafGraph_connected {G : SimpleGraph V} (hG : G.Connected) (u0 : V) :
    (addLeafGraph G u0).Connected := by
  refine Connected.mk (fun a b ↦ ?_)
  have reach_some : ∀ x : V, (addLeafGraph G u0).Reachable (some u0) (some x) := by
    intro x
    obtain ⟨w⟩ := hG u0 x
    exact ⟨w.map (addLeafHom G u0)⟩
  have reach_from_u0 : ∀ a : Option V, (addLeafGraph G u0).Reachable (some u0) a := by
    rintro (_ | x)
    · exact Adj.reachable (by simp)
    · exact reach_some x
  exact (reach_from_u0 a).symm.trans (reach_from_u0 b)

/-- Stripping the leaf `none` from any path decomposition `D` of `addLeafGraph G u0` yields a
path decomposition `D1 ++ p0 :: D2` of `G` of the same length where `p0` starts or ends at `u0`. -/
lemma strip_addLeafGraph_decomp [DecidableEq V] (G : SimpleGraph V) (u0 : V)
    {D : List (List (Option V))} (hD : IsPathListDecomp (addLeafGraph G u0) D) :
    ∃ (D1 D2 : List (List V)) (p0 : List V) (hp0 : p0 ≠ []),
      IsPathListDecomp G (D1 ++ p0 :: D2) ∧
      (D1 ++ p0 :: D2).length = D.length ∧
      (p0.head hp0 = u0 ∨ p0.getLast hp0 = u0) := by
  let G' := (addLeafGraph G u0).deleteEdges {s(none, some u0)}
  have hG'_edges : G'.edgeSet = (addLeafGraph G u0).edgeSet \ {s(none, some u0)} := by
    simp [G', edgeSet_deleteEdges]
  obtain ⟨D1', D2', p', hp'_ne, hD', hlen, hno_none, hp'_end⟩ :=
    strip_leaf_decomp hD (addLeafGraph_adj_none G u0) (by simp) hG'_edges
  let D1 := D1'.map (List.filterMap id)
  let D2 := D2'.map (List.filterMap id)
  let p0 := p'.filterMap id
  have hp0_map : p0.map some = p' :=
    map_some_filterMap_id (fun x hx hnone ↦ hno_none p' (by simp) (hnone ▸ hx))
  have hD1_map : D1.map (List.map some) = D1' := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id D1']
    refine List.map_congr_left (fun q hq ↦ ?_)
    exact map_some_filterMap_id (fun x hx hnone ↦ hno_none q (by simp [hq]) (hnone ▸ hx))
  have hD2_map : D2.map (List.map some) = D2' := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id D2']
    refine List.map_congr_left (fun q hq ↦ ?_)
    exact map_some_filterMap_id (fun x hx hnone ↦ hno_none q (by simp [hq]) (hnone ▸ hx))
  have hD0_map : (D1 ++ p0 :: D2).map (List.map some) = D1' ++ p' :: D2' := by
    simp [hD1_map, hp0_map, hD2_map]
  have hp0_ne : p0 ≠ [] := by
    intro h
    apply hp'_ne
    rw [← hp0_map, h]
    rfl
  refine ⟨D1, D2, p0, hp0_ne, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro q0 hq0 hnil
    have hq_mem : q0.map some ∈ D1' ++ p' :: D2' := by
      rw [← hD0_map]
      exact List.mem_map_of_mem hq0
    exact hD'.ne_nil (q0.map some) hq_mem (by simp [hnil])
  · intro q0 hq0
    have hq_mem : q0.map some ∈ D1' ++ p' :: D2' := by
      rw [← hD0_map]
      exact List.mem_map_of_mem hq0
    exact (List.nodup_map_iff (Option.some_injective V)).mp (hD'.nodup (q0.map some) hq_mem)
  · have hpw := hD'.pairwise_disjoint
    rw [← hD0_map, List.pairwise_map] at hpw
    refine hpw.imp ?_
    intro q1 q2 hdisj
    rw [pathEdges_map_some, pathEdges_map_some, Finset.disjoint_map] at hdisj
    exact hdisj
  · ext e
    induction e using Sym2.ind with
    | _ x y =>
      have hmem : s(some x, some y) ∈ (decompEdges (D1' ++ p' :: D2') : Set (Sym2 (Option V))) ↔
          s(some x, some y) ∈ G'.edgeSet := by
        rw [hD'.coe_decompEdges]
      rw [← hD0_map, decompEdges_map_map_some, Finset.mem_coe, Finset.mem_map,
        Function.Embedding.coeFn_mk] at hmem
      have hmem_lhs : (∃ a ∈ decompEdges (D1 ++ p0 :: D2),
          Sym2.map some a = s(some x, some y)) ↔ s(x, y) ∈ decompEdges (D1 ++ p0 :: D2) := by
        constructor
        · rintro ⟨a, ha, heq⟩
          have ha_eq : a = s(x, y) := Sym2.map.injective (Option.some_injective V) heq
          exact ha_eq ▸ ha
        · intro ha
          exact ⟨s(x, y), ha, rfl⟩
      have hmem_rhs : s(some x, some y) ∈ G'.edgeSet ↔ s(x, y) ∈ G.edgeSet := by
        simp [hG'_edges, mem_edgeSet]
      rw [Finset.mem_coe, ← hmem_lhs, hmem, hmem_rhs]
  · rw [← hlen, ← hD0_map, List.length_map]
  · rcases hp'_end with hhead | hlast
    · left
      have h : (p0.map some).head (by simp [hp0_ne]) = some (p0.head hp0_ne) := by simp
      have h2 : (p0.map some).head (by simp [hp0_ne]) = some u0 := by
        simpa [hp0_map] using hhead
      exact Option.some_injective V (h.symm.trans h2)
    · right
      have h : (p0.map some).getLast (by simp [hp0_ne]) = some (p0.getLast hp0_ne) := by simp
      have h2 : (p0.map some).getLast (by simp [hp0_ne]) = some u0 := by
        simpa [hp0_map] using hlast
      exact Option.some_injective V (h.symm.trans h2)

lemma half_le_ceil_div_two (n : ℕ) :
    n / 2 ≤ ⌈(n : ℚ) / 2⌉₊ := by
  have h1 : (n / 2 : ℕ) * 2 ≤ n := Nat.div_mul_le_self n 2
  have h2 : ((n / 2 : ℕ) : ℚ) * 2 ≤ (n : ℚ) := by exact_mod_cast h1
  have h3 : ((n / 2 : ℕ) : ℚ) ≤ ⌈(n : ℚ) / 2⌉₊ := by
    linarith [Nat.le_ceil ((n : ℚ) / 2)]
  exact_mod_cast h3

lemma add_one_half_le_ceil_div_two_of_odd {n : ℕ} (hn : Odd n) :
    (n + 1) / 2 ≤ ⌈(n : ℚ) / 2⌉₊ := by
  rcases hn with ⟨m, rfl⟩
  have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hdiv]
  have hlt : ((m : ℕ) : ℚ) < (⌈((2 * m + 1 : ℕ) : ℚ) / 2⌉₊ : ℚ) := by
    have hceil := Nat.le_ceil (((2 * m + 1 : ℕ) : ℚ) / 2)
    push_cast at hceil ⊢
    linarith
  have hlt_nat : m < ⌈((2 * m + 1 : ℕ) : ℚ) / 2⌉₊ := by exact_mod_cast hlt
  omega

/-- Odd-to-Even Leaf Reduction: if every connected graph on an even number `2m` of vertices has a
path-list decomposition of length at most `m`, then `Erdos583.erdos_583` holds for all connected
graphs (both even and odd order). -/
theorem erdos_583_of_even_card [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (heven : ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      H.Connected → Even (Fintype.card W) →
      ∃ D : List (List W), IsPathListDecomp H D ∧ D.length ≤ Fintype.card W / 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ H = p.toSubgraph) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  rcases Nat.even_or_odd (Fintype.card V) with h_ev | h_odd
  · obtain ⟨D, hD, hlen⟩ := heven V G hG h_ev
    obtain ⟨S, hpath, hdecomp, hcard⟩ := exists_subgraph_decomp_of_isPathListDecomp G hD
    exact ⟨S, hpath, hdecomp, hcard.trans (hlen.trans (half_le_ceil_div_two (Fintype.card V)))⟩
  · have h_ev_opt : Even (Fintype.card (Option V)) := by
      rw [Fintype.card_option]
      rcases h_odd with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩
    let u0 : V := hG.nonempty.some
    obtain ⟨D_opt, hD_opt, hlen_opt⟩ :=
      heven (Option V) (addLeafGraph G u0) (addLeafGraph_connected hG u0) h_ev_opt
    obtain ⟨D1, D2, p0, _, hD, hlen_eq, _⟩ := strip_addLeafGraph_decomp G u0 hD_opt
    obtain ⟨S, hpath, hdecomp, hcard⟩ := exists_subgraph_decomp_of_isPathListDecomp G hD
    refine ⟨S, hpath, hdecomp, ?_⟩
    rw [Fintype.card_option] at hlen_opt
    exact hcard.trans ((hlen_eq.trans_le hlen_opt).trans (add_one_half_le_ceil_div_two_of_odd h_odd))

end Erdos583
