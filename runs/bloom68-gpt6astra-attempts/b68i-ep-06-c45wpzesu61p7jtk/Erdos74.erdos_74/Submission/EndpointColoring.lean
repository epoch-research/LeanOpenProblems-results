import Submission.Basic

/-!
# Finite obstructions and endpoint recoloring

Short even closed walks suffice for bipartiteness on a finite vertex set.  Applied to the
endpoints of a finite edge-deletion set, this permits repairing a binary coloring with one
additional color.  The deletion set may contain nonedges and vertices outside the induced set.
-/

open SimpleGraph

namespace E74

universe u
variable {V : Type u}

/-- A finite graph is bipartite if its closed walks of length at most twice its number of
vertices plus one are even. -/
lemma finite_shortEven_bipartite [Fintype V] (H : SimpleGraph V)
    (hshort : ShortEven H (2 * Fintype.card V + 1)) : H.IsBipartite := by
  classical
  apply colorable_iff_forall_connectedComponent.mpr
  intro C
  obtain ⟨r, hr⟩ := C.nonempty_supp
  choose p hp using fun a : C => (C.reachable_of_mem_supp hr a.property).exists_isPath
  refine ⟨Coloring.mk (fun a => Fin.ofNat 2 (p a).length) ?_⟩
  intro a b hab he
  change H.Adj a.val b.val at hab
  have ha := (hp a).length_lt
  have hb := (hp b).length_lt
  have hloop := hshort r (((p a).concat hab).append (p b).reverse) (by
    simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    omega)
  have he' : (p a).length % 2 = (p b).length % 2 := by
    simpa using congrArg Fin.val he
  simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse,
    Nat.even_iff] at hloop
  omega

/-- If every edge of `H` missing from a bipartite graph `K` has both endpoints in `Z`,
and `H[Z]` is bipartite, then `H` is three-colorable.  No inclusion between `H` and `K`
is required. -/
lemma colorable_three_of_bipartite_exceptions {H K : SimpleGraph V} (Z : Set V)
    (hK : K.IsBipartite) (hZ : (H.induce Z).IsBipartite)
    (hexceptions : ∀ ⦃v w : V⦄, H.Adj v w → ¬ K.Adj v w → v ∈ Z ∧ w ∈ Z) :
    H.Colorable 3 := by
  classical
  obtain ⟨c⟩ := hK
  obtain ⟨d⟩ := hZ
  let I : Set V := {v | ∃ hv : v ∈ Z, d ⟨v, hv⟩ = 0}
  refine ⟨Coloring.mk (fun v => if v ∈ I then (2 : Fin 3) else (c v).castSucc) ?_⟩
  intro v w hvw
  by_cases hv : v ∈ I <;> by_cases hw : w ∈ I
  · obtain ⟨hvZ, hv0⟩ := hv
    obtain ⟨hwZ, hw0⟩ := hw
    exact False.elim (d.valid (show (H.induce Z).Adj ⟨v, hvZ⟩ ⟨w, hwZ⟩ from hvw)
      (hv0.trans hw0.symm))
  · simp only [if_pos hv, if_neg hw]
    exact ne_of_gt (show (c w).castSucc < (2 : Fin 3) from (c w).isLt)
  · simp only [if_neg hv, if_pos hw]
    exact ne_of_lt (show (c v).castSucc < (2 : Fin 3) from (c v).isLt)
  · simp only [if_neg hv, if_neg hw]
    intro he
    have hc : c v = c w := Fin.castSucc_injective 2 he
    by_cases hKvw : K.Adj v w
    · exact c.valid hKvw hc
    · obtain ⟨hvZ, hwZ⟩ := hexceptions hvw hKvw
      have hv0 : d ⟨v, hvZ⟩ ≠ 0 := fun h => hv ⟨hvZ, h⟩
      have hw0 : d ⟨w, hwZ⟩ ≠ 0 := fun h => hw ⟨hwZ, h⟩
      apply d.valid (show (H.induce Z).Adj ⟨v, hvZ⟩ ⟨w, hwZ⟩ from hvw)
      have hdv := (d ⟨v, hvZ⟩).isLt
      have hdw := (d ⟨w, hwZ⟩).isLt
      simp only [ne_eq, Fin.ext_iff] at hv0 hw0 ⊢
      omega

/-- A binary coloring after deleting `F` can be repaired with a third color if the induced
graph has only even closed walks up to length `4 * F.card + 1`.  Neither finiteness of `V`
or `S`, nor the assumption that `F` consists of actual edges, is needed. -/
lemma induce_colorable_three_of_deleteEdges_bipartite_shortEven
    (G : SimpleGraph V) (S : Set V) (F : Finset (Sym2 V))
    (hdelete : ((G.deleteEdges (F : Set (Sym2 V))).induce S).IsBipartite)
    (hshort : ShortEven (G.induce S) (4 * F.card + 1)) :
    (G.induce S).Colorable 3 := by
  classical
  let Z : Finset S := (endpoints F).subtype (· ∈ S)
  have hcard : Fintype.card (Z : Set S) ≤ 2 * F.card := by
    change Fintype.card Z ≤ 2 * F.card
    rw [Fintype.card_coe]
    calc
      Z.card = ((endpoints F).filter (· ∈ S)).card := Finset.card_subtype _ _
      _ ≤ (endpoints F).card := Finset.card_filter_le _ _
      _ ≤ 2 * F.card := endpoints_card F
  have hZ : ((G.induce S).induce (Z : Set S)).IsBipartite := by
    apply finite_shortEven_bipartite
    exact (hshort.induce (Z : Set S)).mono_length (by omega)
  apply colorable_three_of_bipartite_exceptions (Z : Set S) hdelete hZ
  intro v w hvw hnot
  have he : s(v.val, w.val) ∈ F := by
    by_contra he
    apply hnot
    change (G.deleteEdges (F : Set (Sym2 V))).Adj v.val w.val
    exact deleteEdges_adj.mpr ⟨hvw, he⟩
  constructor
  · change v ∈ (endpoints F).subtype (· ∈ S)
    exact Finset.mem_subtype.mpr (left_mem_endpoints he)
  · change w ∈ (endpoints F).subtype (· ∈ S)
    exact Finset.mem_subtype.mpr (right_mem_endpoints he)

end E74
