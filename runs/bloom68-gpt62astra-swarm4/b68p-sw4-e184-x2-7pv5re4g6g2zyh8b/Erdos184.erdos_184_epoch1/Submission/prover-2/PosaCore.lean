import FormalConjecturesUtil

/-!
# Reachable heads under Pósa rotations

A front rotation reverses a nonempty initial segment and rejoins its old head to
an adjacent pivot. It keeps the terminal vertex fixed. To bound the neighbors of
reachable heads, we carry a symmetric relation on consecutive vertices through
these rotations.
-/

namespace Erdos184Aux

variable {V : Type*}

/-- Paths obtained by any finite sequence of rotations of the front end. -/
private inductive FrontPath (G : SimpleGraph V) (l : List V) : List V → Prop where
  | start : FrontPath G l l
  | turn {x v : V} {p q : List V} (old : FrontPath G l ((x :: p) ++ v :: q))
      (chord : G.Adj x v) : FrontPath G l ((x :: p).reverse ++ v :: q)

variable {G : SimpleGraph V} {l L : List V}

/-- For any symmetric chain relation, only the new edge needs to be checked. -/
private theorem turn_chain {R : V → V → Prop} (hs : ∀ ⦃a b⦄, R a b → R b a)
    {x v : V} {p q : List V} (h : ((x :: p) ++ v :: q).IsChain R) (hxv : R x v) :
    ((x :: p).reverse ++ v :: q).IsChain R := by
  apply List.IsChain.append (List.isChain_reverse.mpr (h.left_of_append.imp hs)) h.right_of_append
  simpa only [List.getLast?_reverse, List.head?_cons, Option.mem_def, Option.some.injEq,
    forall_eq'] using hxv

private theorem front_spec (h : FrontPath G l L) (hc : l.IsChain G.Adj) :
    L.Perm l ∧ L.IsChain G.Adj ∧ L.getLast? = l.getLast? := by
  induction h with
  | start => exact ⟨.refl _, hc, rfl⟩
  | turn old chord ih =>
    refine ⟨((List.reverse_perm _).append_right _).trans ih.1,
      turn_chain (fun {_ _} hab => G.adj_symm hab) ih.2.1 chord, ?_⟩
    simpa only [List.getLast?_append_cons] using ih.2.2

private noncomputable def frontEnds [Fintype V] (G : SimpleGraph V) (l : List V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => ∃ P : List V, FrontPath G l P ∧ P.head? = some x

private theorem mem_frontEnds [Fintype V] {x : V} :
    x ∈ frontEnds G l ↔ ∃ P : List V, FrontPath G l P ∧ P.head? = some x := by
  classical
  simp [frontEnds]

private theorem front_head_mem [Fintype V] {x : V} (h : FrontPath G l L) (hx : L.head? = some x) :
    x ∈ frontEnds G l := mem_frontEnds.mpr ⟨L, h, hx⟩

/-- The other endpoint of each path edge touching `S` is accounted for by `C`. -/
private def CoverEdge (S C : Finset V) (a b : V) : Prop :=
  (a ∈ S → b ∈ C) ∧ (b ∈ S → a ∈ C)

/-- The vertex immediately before the pivot becomes a reachable head. Applying
`CoverEdge` to the old edge thus puts the pivot in `C`. -/
private theorem pivot_mem [Fintype V] {C : Finset V} {x v : V} {p q : List V}
    (old : FrontPath G l ((x :: p) ++ v :: q)) (chord : G.Adj x v)
    (h : ((x :: p) ++ v :: q).IsChain (CoverEdge (frontEnds G l) C)) : v ∈ C := by
  have hp : x :: p ≠ [] := List.cons_ne_nil x p
  have hu : (x :: p).getLast hp ∈ frontEnds G l := by
    apply front_head_mem (old.turn chord)
    rw [List.head?_append_of_ne_nil _ (fun he => hp (List.reverse_eq_nil_iff.mp he)),
      List.head?_reverse, List.getLast?_eq_some_getLast hp]
  exact (h.rel_getLast_head_of_append hp (List.cons_ne_nil v q)).1 hu

/-- If `C` contains all reachable heads and covers their original path neighbors,
it still covers their path neighbors after any sequence of rotations. -/
private theorem front_covered [Fintype V] {C : Finset V} (hSC : frontEnds G l ⊆ C)
    (hc : l.IsChain (CoverEdge (frontEnds G l) C)) (h : FrontPath G l L) :
    L.IsChain (CoverEdge (frontEnds G l) C) := by
  induction h with
  | start => exact hc
  | turn old chord ih =>
    apply turn_chain (R := CoverEdge (frontEnds G l) C) (fun {_ _} hab => ⟨hab.2, hab.1⟩) ih
    exact ⟨fun _ => pivot_mem old chord ih, fun _ => hSC (front_head_mem old rfl)⟩

/-- Any graph neighbor on the list of a reachable head can serve as a pivot. -/
private theorem front_neighbor_mem [Fintype V] {C : Finset V} (hSC : frontEnds G l ⊆ C)
    (horig : l.IsChain (CoverEdge (frontEnds G l) C)) (hc : l.IsChain G.Adj)
    {x y : V} (hx : x ∈ frontEnds G l) (hy : y ∈ l) (hxy : G.Adj x y) : y ∈ C := by
  obtain ⟨P, old, hhead⟩ := mem_frontEnds.mp hx
  have hyP : y ∈ P := (front_spec old hc).1.mem_iff.mpr hy
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hhead
  obtain ⟨p, q, rfl⟩ := List.append_of_mem ((List.mem_cons.mp hyP).resolve_left hxy.ne.symm)
  have hprev : FrontPath G l ((x :: p) ++ y :: q) := old
  exact pivot_mem hprev hxy (front_covered hSC horig hprev)

/-- On a nodup list, predecessor and successor are functions of the vertex.
Together with `S`, their images of `S` give the initial cover. -/
private theorem original_cover [DecidableEq V] (hn : l.Nodup) (S : Finset V) :
    ∃ C : Finset V, S ⊆ C ∧ l.IsChain (CoverEdge S C) ∧ C.card ≤ 3 * S.card := by
  let succOf (x : V) := l.getD (l.idxOf x + 1) x
  let predOf (x : V) := l.getD (l.idxOf x - 1) x
  refine ⟨S ∪ (S.image succOf ∪ S.image predOf), Finset.subset_union_left, ?_, ?_⟩
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    have hi' : i < l.length := by omega
    have hs : succOf l[i] = l[i + 1] := by
      simp only [succOf, hn.idxOf_getElem, List.getD_eq_getElem l _ hi]
    have hp : predOf l[i + 1] = l[i] := by
      simp only [predOf, hn.idxOf_getElem, Nat.add_sub_cancel, List.getD_eq_getElem l _ hi']
    constructor
    · intro ha
      exact Finset.mem_union_right _ <| Finset.mem_union_left _ <|
        Finset.mem_image.mpr ⟨_, ha, hs⟩
    · intro hb
      exact Finset.mem_union_right _ <| Finset.mem_union_right _ <|
        Finset.mem_image.mpr ⟨_, hb, hp⟩
  · calc
      _ ≤ S.card + (S.image succOf ∪ S.image predOf).card := Finset.card_union_le _ _
      _ ≤ S.card + ((S.image succOf).card + (S.image predOf).card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ S.card + (S.card + S.card) :=
        Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
      _ = 3 * S.card := by omega

open scoped Classical in
/-- Reachable front ends of a path have at most three times their number of
vertices in their closed neighborhood on the path. Each has a path witness
with the same vertex multiset and the same last vertex. -/
theorem posa_ends {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : List V)
    (hne : l ≠ []) (hn : l.Nodup) (hc : l.IsChain G.Adj) :
    ∃ S : Finset V, S.Nonempty ∧ S ⊆ l.toFinset ∧
      (S ∪ (l.toFinset.filter fun u => ∃ v ∈ S, G.Adj v u)).card ≤ 3 * S.card ∧
      (∀ x ∈ S, ∃ L : List V, L.Perm l ∧ L.IsChain G.Adj ∧
        L.getLast? = l.getLast? ∧ L.head? = some x) := by
  classical
  let S := frontEnds G l
  obtain ⟨C, hSC, horig, hC⟩ := original_cover hn S
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · exact ⟨l.head hne, front_head_mem FrontPath.start (List.head?_eq_some_head hne)⟩
  · intro x hx
    obtain ⟨P, hP, hh⟩ := mem_frontEnds.mp hx
    exact List.mem_toFinset.mpr ((front_spec hP hc).1.subset (List.mem_of_head? hh))
  · refine (Finset.card_le_card (t := C) ?_).trans hC
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hSC hy
    obtain ⟨hyl, x, hx, hxy⟩ := Finset.mem_filter.mp hy
    exact front_neighbor_mem hSC horig hc hx (List.mem_toFinset.mp hyl) hxy
  · intro x hx
    obtain ⟨P, hP, hh⟩ := mem_frontEnds.mp hx
    obtain ⟨hp, hcP, hl⟩ := front_spec hP hc
    exact ⟨P, hp, hcP, hl, hh⟩

end Erdos184Aux
