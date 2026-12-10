import Submission.GraphTools

/-!
# Finite certificates for bounded edge deletion

If no deletion of at most `k` edges makes every induced graph on at most `L`
vertices bipartite, there is a witness on at most `certSize L k` vertices.
The induction branches over ordered pairs in a small nonbipartite induced
subgraph, so its size bound needs only the cardinality of a finite product.
-/

open SimpleGraph

namespace Erdos74Proof

universe u
variable {V : Type u}

private theorem onSet_deleteEdges (G : SimpleGraph V) (S : Set V)
    (D : Set (Sym2 V)) :
    onSet (G.deleteEdges D) S = (onSet G S).deleteEdges D := by
  ext v w
  simp only [onSet_adj, SimpleGraph.deleteEdges_adj]
  tauto

private theorem bipartite_mono {G H : SimpleGraph V} (hGH : G ≤ H)
    (hH : H.IsBipartite) : G.IsBipartite :=
  SimpleGraph.Colorable.mono_left hGH hH

private theorem smallDeletion_of_deleteEdge {G : SimpleGraph V} {L k : ℕ}
    (e : Sym2 V) (h : SmallDeletion (G.deleteEdges {e}) L k) :
    SmallDeletion G L (k + 1) := by
  classical
  obtain ⟨D, hD, hlocal⟩ := h
  refine ⟨insert e D, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hD 1), ?_⟩
  simpa only [SimpleGraph.deleteEdges_deleteEdges, Finset.coe_insert,
    Set.singleton_union] using hlocal

private theorem exists_nonbipartite_onSet (G : SimpleGraph V) (L k : ℕ)
    (hnot : ¬ SmallDeletion G L k) :
    ∃ S : Finset V, S.card ≤ L ∧ ¬ (onSet G (S : Set V)).IsBipartite := by
  classical
  by_contra! hlocal
  apply hnot
  refine ⟨∅, by simp, ?_⟩
  simpa only [Finset.coe_empty, SimpleGraph.deleteEdges_empty, LocallyBipartite] using hlocal

private theorem exists_certificate_of_not_smallDeletion (G : SimpleGraph V) (L k : ℕ)
    (hnot : ¬ SmallDeletion G L k) :
    ∃ U : Finset V, U.card ≤ certSize L k ∧
      ∀ D : Finset (Sym2 V), D.card ≤ k →
        ¬ ((onSet G (U : Set V)).deleteEdges (D : Set (Sym2 V))).IsBipartite := by
  classical
  induction k generalizing G with
  | zero =>
      obtain ⟨S, hS, hbad⟩ := exists_nonbipartite_onSet G L 0 hnot
      refine ⟨S, hS, ?_⟩
      intro D hD hB
      have hDempty : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
      apply hbad
      simpa only [hDempty, Finset.coe_empty, SimpleGraph.deleteEdges_empty] using hB
  | succ k ih =>
      obtain ⟨S₀, hS₀, hbad⟩ := exists_nonbipartite_onSet G L (k + 1) hnot
      have hchild (p : V × V) :
          ∃ T : Finset V, T.card ≤ certSize L k ∧
            ∀ D : Finset (Sym2 V), D.card ≤ k →
              ¬ ((onSet (G.deleteEdges {s(p.1, p.2)}) (T : Set V)).deleteEdges
                (D : Set (Sym2 V))).IsBipartite := by
        apply ih
        intro h
        exact hnot (smallDeletion_of_deleteEdge s(p.1, p.2) h)
      choose T hTcard hTbad using hchild
      let P : Finset (V × V) := S₀ ×ˢ S₀
      let U : Finset V := S₀ ∪ P.biUnion T
      have hUcard : U.card ≤ certSize L (k + 1) := by
        calc
          U.card ≤ S₀.card + (P.biUnion T).card := Finset.card_union_le _ _
          _ ≤ S₀.card + ∑ p ∈ P, (T p).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ S₀.card + ∑ _p ∈ P, certSize L k :=
            Nat.add_le_add_left (Finset.sum_le_sum fun p _ => hTcard p) _
          _ = S₀.card + (S₀.card * S₀.card) * certSize L k := by
            simp [P]
          _ ≤ L + (L * L) * certSize L k :=
            Nat.add_le_add hS₀ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hS₀ hS₀))
          _ = certSize L (k + 1) := rfl
      refine ⟨U, hUcard, ?_⟩
      intro D hD hB
      have hS₀U : (S₀ : Set V) ⊆ (U : Set V) := by
        intro v hv
        exact Finset.mem_union_left _ hv
      have hhit : ∃ v ∈ S₀, ∃ w ∈ S₀, G.Adj v w ∧ s(v, w) ∈ D := by
        by_contra! hmiss
        apply hbad
        apply bipartite_mono ?_ hB
        intro v w hvw
        exact SimpleGraph.deleteEdges_adj.mpr
          ⟨⟨hvw.1, hS₀U hvw.2.1, hS₀U hvw.2.2⟩,
            hmiss v hvw.2.1 w hvw.2.2 hvw.1⟩
      obtain ⟨v, hv, w, hw, _hvw, heD⟩ := hhit
      have hp : (v, w) ∈ P := Finset.mem_product.mpr ⟨hv, hw⟩
      have hTU : (T (v, w) : Set V) ⊆ (U : Set V) := by
        intro x hx
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(v, w), hp, hx⟩)
      have herase : (D.erase s(v, w)).card ≤ k := by
        have hcard := Finset.card_erase_add_one heD
        omega
      apply hTbad (v, w) (D.erase s(v, w)) herase
      have hrestrict :
          ((onSet G (T (v, w) : Set V)).deleteEdges (D : Set (Sym2 V))).IsBipartite :=
        bipartite_mono (SimpleGraph.deleteEdges_mono (onSet_mono le_rfl hTU)) hB
      simpa only [onSet_deleteEdges, SimpleGraph.deleteEdges_deleteEdges,
        Set.singleton_union, ← Finset.coe_insert, Finset.insert_erase heD] using hrestrict

/-- If every induced graph on at most `certSize L k` vertices can be made
bipartite by deleting at most `k` edges, one deletion of at most `k` edges makes
all induced graphs on at most `L` vertices bipartite simultaneously. -/
theorem smallDeletion_of_local (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ S : Finset V, S.card ≤ certSize L k →
      ∃ D : Finset (Sym2 V), D.card ≤ k ∧
        ((onSet G (S : Set V)).deleteEdges (D : Set (Sym2 V))).IsBipartite) :
    SmallDeletion G L k := by
  classical
  by_contra hnot
  obtain ⟨U, hU, hbad⟩ := exists_certificate_of_not_smallDeletion G L k hnot
  obtain ⟨D, hD, hB⟩ := h U hU
  exact hbad D hD hB

end Erdos74Proof
