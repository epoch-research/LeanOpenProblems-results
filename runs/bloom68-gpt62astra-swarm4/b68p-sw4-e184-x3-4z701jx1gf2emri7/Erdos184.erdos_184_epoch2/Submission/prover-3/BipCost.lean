import Submission.EGCore
import Submission.BipMainGrid

/-!
# Cost of a two-colored edge set

Only the support is finite. Its color classes give a finite grid whose cells project
injectively to unordered edges. Reading each simple grid cycle alternately on the
two sides gives a cycle in the sense of `EG.IsPiece`.
-/

namespace Erdos184.Bip

variable {A B V : Type*}

private def altVertices (f : A → V) (g : B → V) (L : List (A × B)) : List V :=
  L.flatMap fun p => [f p.1, g p.2]

private def cellEdge (f : A → V) (g : B → V) (p : A × B) : Sym2 V := s(f p.1, g p.2)

open scoped Classical in
private theorem walkEdges_cons_cons (x y : V) (l : List V) :
    EG.walkEdges (x :: y :: l) = insert s(x,y) (EG.walkEdges (y :: l)) := by
  simp [EG.walkEdges]

open scoped Classical in
/-- Read an open list of cells, ending at the row of `z`. The red edges use the
cells themselves and the blue edges use each cell's column and the next row. -/
private theorem walk_alt_to (f : A → V) (g : B → V) (x z : A × B) (l : List (A × B)) :
    EG.walkEdges (altVertices f g (x :: l) ++ [f z.1]) =
      ((x :: l).map (cellEdge f g)).toFinset ∪
        ((List.zipWith (fun p q : A × B => (q.1, p.2)) (x :: l) (l ++ [z])).map
          (cellEdge f g)).toFinset := by
  induction l generalizing x with
  | nil =>
    simp [altVertices, EG.walkEdges, cellEdge, Sym2.eq_swap (a := g x.2) (b := f z.1)]
  | cons y l ih =>
    change EG.walkEdges (f x.1 :: g x.2 :: f y.1 :: g y.2 :: (altVertices f g l ++ [f z.1])) = _
    rw [walkEdges_cons_cons, walkEdges_cons_cons]
    change insert _ (insert _ (EG.walkEdges (altVertices f g (y :: l) ++ [f z.1]))) = _
    rw [ih y, Sym2.eq_swap (a := g x.2) (b := f y.1)]
    simp only [List.map_cons, List.cons_append, List.zipWith_cons_cons, List.toFinset_cons,
      cellEdge, Finset.insert_union, Finset.union_insert]
    exact Finset.insert_comm ..

open scoped Classical in
/-- Closing the alternating vertex list projects exactly the grid edges, including
its last blue edge. -/
private theorem cycleEdges_alt (f : A → V) (g : B → V) (L : List (A × B)) :
    EG.cycleEdges (altVertices f g L) = ((gridEdges L).map (cellEdge f g)).toFinset := by
  cases L with
  | nil => simp [EG.cycleEdges, EG.walkEdges, altVertices, gridEdges, cyclicGridBlue]
  | cons x l =>
    have ht : (altVertices f g (x :: l)).take 1 = [f x.1] := rfl
    rw [EG.cycleEdges, ht, walk_alt_to f g x x l]
    simp [gridEdges, cyclicGridBlue]

open scoped Classical in
private theorem piece_of_gridSimple (f : A → V) (g : B → V) (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ a b, f a ≠ g b) {L : List (A × B)} (hL : gridSimple L) :
    EG.IsPiece (((gridEdges L).map (cellEdge f g)).toFinset) := by
  obtain ⟨hlen, ha, hb⟩ := hL
  let left (p : A × B) := f p.1
  let right (p : A × B) := g p.2
  have perm : (L.map left ++ L.map right).Perm (altVertices f g L) := by
    simpa only [← List.map_eq_flatMap, altVertices, left, right] using
      List.map_append_flatMap_perm L left (fun p => [right p])
  have hl : (L.map left).Nodup := by simpa [List.map_map, Function.comp_def, left] using ha.map hf
  have hr : (L.map right).Nodup := by simpa [List.map_map, Function.comp_def, right] using hb.map hg
  have hd : (L.map left).Disjoint (L.map right) := by
    intro v hv hw
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    obtain ⟨q, _, he⟩ := List.mem_map.mp hw
    exact hfg p.1 q.2 he.symm
  refine Or.inr ⟨altVertices f g L, (hl.append hr hd).perm perm, ?_, cycleEdges_alt f g L⟩
  rw [← perm.length_eq, List.length_append, List.length_map, List.length_map]
  omega

open scoped Classical in
/-- A block sum with no repeated edge yields *disjoint* EG pieces, not just a cover. -/
private theorem admits_blocks (C : Multiset (Multiset (Sym2 V))) (hn : C.sum.Nodup)
    (hp : ∀ b ∈ C, EG.IsPiece b.toFinset) : EG.Admits C.sum.toFinset C.card := by
  induction C using Multiset.induction_on with
  | empty => exact ⟨∅, by simp, ⟨by simp, by simp⟩, by simp⟩
  | cons b C ih =>
    rw [Multiset.sum_cons, Multiset.nodup_add] at hn
    obtain ⟨D, hD, ⟨hd, hu⟩, hcard⟩ := ih hn.2.1 (fun d h => hp d (Multiset.mem_cons_of_mem h))
    have hdis : Disjoint b.toFinset (D.biUnion id) := hu.symm ▸ Multiset.disjoint_toFinset.mpr hn.2.2
    refine ⟨insert b.toFinset D, (Finset.forall_mem_insert _ _ _).mpr
      ⟨hp b (Multiset.mem_cons_self _ _), hD⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.coe_insert]
      exact hd.insert fun j hj _ => hdis.mono_right (Finset.subset_biUnion_of_mem id hj)
    · rw [Finset.biUnion_insert, hu, Multiset.sum_cons, Multiset.toFinset_add]
      rfl
    · rw [Multiset.card_cons]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard)

private theorem cost_projected_grid [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B]
    (f : A → V) (g : B → V) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ a b, f a ≠ g b) (G : Finset (A × B)) (E : EG.Edges V)
    (hE : G.val.map (cellEdge f g) = E.val) : EG.cost E ≤ 2 * (Fintype.card A + Fintype.card B) := by
  classical
  obtain ⟨T, F, hs, he, hc⟩ := grid_decomp G
  let C := F.map gridEdges + T.val.map (fun p => ({p} : Multiset (A × B)))
  let blocks := C.map (Multiset.map (cellEdge f g))
  have hC : C.sum = G.val := by simpa only [C, Multiset.sum_add, Multiset.sum_map_singleton] using he
  have hsum : blocks.sum = E.val := calc
    blocks.sum = C.sum.map (cellEdge f g) := C.sum_hom (Multiset.mapAddMonoidHom (cellEdge f g))
    _ = E.val := by rw [hC, hE]
  have hp (b : Multiset (Sym2 V)) (hb : b ∈ blocks) : EG.IsPiece b.toFinset := by
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hb
    rcases Multiset.mem_add.mp hd with h | h
    · obtain ⟨L, hL, rfl⟩ := Multiset.mem_map.mp h
      exact piece_of_gridSimple f g hf hg hfg (hs L hL)
    · obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp h
      exact Or.inl (by simp)
  have hadm := admits_blocks blocks (hsum.symm ▸ E.nodup) hp
  rw [hsum, Finset.val_toFinset] at hadm
  apply (Nat.sInf_le (s := {k | EG.Admits E k}) hadm).trans
  simpa only [blocks, C, Multiset.card_map, Multiset.card_add, Finset.card_val] using hc

/-- A two-colored edge set supported on `S` costs at most twice the size of `S`.
No finiteness or ordering on the ambient vertex type is required. -/
theorem bip_cost {V : Type*} (S : Finset V) (E : EG.Edges V) (hs : EG.Supported E S)
    (c : V → Bool) (hc : ∀ {u v}, s(u,v) ∈ E → c u ≠ c v) : EG.cost E ≤ 2 * S.card := by
  classical
  let A := S.filter fun v => c v = false
  let B := S.filter fun v => c v ≠ false
  let f (a : A) : V := a.val
  let g (b : B) : V := b.val
  let : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  let : LinearOrder B := LinearOrder.lift' (Fintype.equivFin B) (Fintype.equivFin B).injective
  have hfg (a : A) (b : B) : f a ≠ g b := by
    intro hab
    change a.val = b.val at hab
    exact (Finset.mem_filter.mp b.property).2 (hab ▸ (Finset.mem_filter.mp a.property).2)
  let edge : (A × B) ↪ Sym2 V := ⟨cellEdge f g, by
    intro p q h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    · exact (hfg p.1 q.2 h₁).elim⟩
  let G := Finset.univ.filter fun p : A × B => edge p ∈ E
  have orient {u v : V} (h : s(u,v) ∈ E) (hu : c u = false) (hv : c v ≠ false) :
      s(u,v) ∈ G.map edge := by
    let p : A × B := (⟨u, Finset.mem_filter.mpr ⟨hs _ h _ (Sym2.mem_mk_left u v), hu⟩⟩,
      ⟨v, Finset.mem_filter.mpr ⟨hs _ h _ (Sym2.mem_mk_right u v), hv⟩⟩)
    exact Finset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  have hE : G.map edge = E := by
    apply Finset.Subset.antisymm
    · intro e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp he
      exact (Finset.mem_filter.mp hp).2
    · intro e
      induction e using Sym2.ind with
      | h u v =>
        intro huv
        by_cases hu : c u = false
        · exact orient huv hu (fun hv => hc huv (hu.trans hv.symm))
        · have hv : c v = false := Bool.eq_false_of_not_eq_true fun h =>
            hc huv ((Bool.eq_true_of_not_eq_false hu).trans h.symm)
          rw [Sym2.eq_swap (a := u) (b := v)] at huv ⊢
          exact orient huv hv hu
  have hcard : Fintype.card A + Fintype.card B = S.card := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact S.card_filter_add_card_filter_not _
  rw [← hcard]
  exact cost_projected_grid f g Subtype.val_injective Subtype.val_injective hfg G E
    (congrArg Finset.val hE)

end Erdos184.Bip
