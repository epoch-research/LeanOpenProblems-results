import Submission.EGExtractDefs

/-! # Restricting the boundary on a depth-first stack

The stack is ordered from the most recent ancestor to the root.  If a vertex in
an active component sees the `i`th ancestor, a simple path inside the component
can be closed along the first `i + 1` stack vertices. -/

namespace Erdos184.BackupExtraction.Sep
open EG
variable {V : Type*} {G : SimpleGraph V} {E : Edges V}

private theorem edges_of_chain (he : ∀ {a b}, G.Adj a b → s(a,b) ∈ E) :
    ∀ {l : List V}, l.IsChain G.Adj → walkEdges l ⊆ E
  | [], _ => by simp [walkEdges]
  | [_], _ => by simp [walkEdges]
  | a :: b :: l, h => by
    classical
    rw [show walkEdges (a :: b :: l) = insert s(a,b) (walkEdges (b :: l)) by simp [walkEdges]]
    exact Finset.insert_subset (he h.rel) (edges_of_chain he h.tail)

/-- A neighbor of a vertex `y` reachable inside the active component from its entry `x`
which lies on the stack must be among its first `k` vertices. -/
theorem near_ancestor (he : ∀ {a b}, G.Adj a b → s(a,b) ∈ E) {k : ℕ}
    (hk : 2 ≤ k) (hshort : Short E k) {x y v : V} (p : G.Walk y x)
    (hp : p.support.Nodup) {stack : List V} (hs : stack.Nodup)
    (hc : (x :: stack).IsChain G.Adj) (hd : ∀ w ∈ p.support, w ∉ stack)
    (hv : v ∈ stack) (hyv : G.Adj y v) : v ∈ stack.take k := by
  classical
  let i := stack.idxOf v
  have hi : i < stack.length := List.idxOf_lt_length_iff.mpr hv
  apply (List.mem_take_iff_idxOf_lt hv).mpr
  change i < k
  by_contra! hfar
  have ht : stack.take (i+1) = stack.take i ++ [v] := by
    rw [List.take_succ_eq_append_getElem hi]; simp [i]
  have hpre : (stack.take i ++ [v]) <+: stack := ht ▸ List.take_prefix _ _
  let L := (p.support ++ stack.take i) ++ [v]
  have hn : L.Nodup := by
    change ((p.support ++ stack.take i) ++ [v]).Nodup
    rw [List.append_assoc]
    exact hp.append (hs.sublist hpre.sublist) (fun w ha hb => hd w ha (hpre.subset hb))
  have hpath : L.IsChain G.Adj := by
    change ((p.support ++ stack.take i) ++ [v]).IsChain G.Adj
    rw [List.append_assoc, ← p.dropLast_support_concat, List.append_assoc]
    apply List.isChain_split.mpr
    refine ⟨p.dropLast_support_concat.symm ▸ p.isChain_adj_support, hc.prefix ?_⟩
    obtain ⟨t, ht'⟩ := hpre
    exact ⟨t, congrArg (x :: ·) ht'⟩
  have hcycle : cycleEdges L ⊆ E := by
    apply edges_of_chain he
    have hfirst : L.take 1 = [y] := by
      dsimp [L]; rw [← p.cons_tail_support]; rfl
    rw [hfirst]
    change (((p.support ++ stack.take i) ++ [v]) ++ [y]).IsChain G.Adj
    rw [List.append_assoc]
    exact List.isChain_split.mpr ⟨hpath, List.isChain_pair.mpr hyv.symm⟩
  have hlen : L.length = p.length + 1 + i + 1 := by
    simp [L, List.length_take, Nat.min_eq_left hi.le, Nat.add_assoc]
  have htoo := hshort L hn (by omega) hcycle
  omega

end Erdos184.BackupExtraction.Sep
