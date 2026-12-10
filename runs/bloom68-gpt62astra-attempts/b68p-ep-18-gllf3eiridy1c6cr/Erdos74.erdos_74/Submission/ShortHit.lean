import FormalConjecturesUtil

/-!
# Bounded certificates for hitting short odd closed walks

If no deletion set of size at most `k` hits all short odd closed walks, collect the
vertices of one such walk and recurse after deleting each of its edges in turn.
The vertex set collected this way witnesses failure of the local coloring hypothesis.
-/

namespace E74

open SimpleGraph

variable {V : Type*}

/-- A root walk uses at most `L + 1` vertices and has at most `L` edges to branch on. -/
def hitBound (L : ℕ) : ℕ → ℕ
  | 0 => L + 1
  | k + 1 => L + 1 + L * hitBound L k

private def Fixable (G : SimpleGraph V) (L k : ℕ) : Prop :=
  ∃ D : Finset (Sym2 V), D.card ≤ k ∧
    ∀ x (w : (G.deleteEdges (D : Set (Sym2 V))).Walk x x), w.length ≤ L → Even w.length

/-- Taking the empty deletion set produces a root for the certificate. -/
private theorem bad_walk {G : SimpleGraph V} {L k : ℕ} (h : ¬ Fixable G L k) :
    ∃ (x : V) (w : G.Walk x x), w.length ≤ L ∧ ¬ Even w.length := by
  by_contra! hall
  refine h ⟨∅, by simp, ?_⟩
  rw [Finset.coe_empty, deleteEdges_empty]
  exact hall

/-- A closed walk contained in a two-colorable induced graph has even length. -/
private theorem even_on {G : SimpleGraph V} {s : Set V} (hc : (G.induce s).Colorable 2)
    {x : V} (w : G.Walk x x) (hs : ∀ v ∈ w.support, v ∈ s) : Even w.length := by
  let c : (G.induce s).Coloring Bool := (G.induce s).recolorOfEquiv finTwoEquiv hc.some
  have he := (c.even_length_iff_congr (w.induce s hs)).2 Iff.rfl
  have hlen := congrArg Walk.length (w.map_induce hs)
  rw [Walk.length_map] at hlen
  exact hlen ▸ he

/-- Failure with budget `k` is witnessed on a bounded set of vertices. -/
private theorem certificate (G : SimpleGraph V) (L k : ℕ) (h : ¬ Fixable G L k) :
    ∃ s : Finset V, s.card ≤ hitBound L k ∧
      ∀ D : Finset (Sym2 V), D.card ≤ k →
        ¬ ((G.deleteEdges (D : Set (Sym2 V))).induce (s : Set V)).Colorable 2 := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨x, w, hw, hodd⟩ := bad_walk h
    refine ⟨w.support.toFinset, ?_, ?_⟩
    · exact w.support.toFinset_card_le.trans (by
        simpa only [Walk.length_support, hitBound] using Nat.succ_le_succ hw)
    · intro D hD hc
      have h0 : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hD)
      subst D
      simp only [Finset.coe_empty, deleteEdges_empty] at hc
      exact hodd (even_on hc w (by simp))
  | succ k ih =>
    obtain ⟨x, w, hw, hodd⟩ := bad_walk h
    -- Predeleting any one edge leaves a graph which still fails with budget `k`.
    have fails (e : Sym2 V) : ¬ Fixable (G.deleteEdges {e}) L k := by
      rintro ⟨D, hD, good⟩
      apply h
      refine ⟨insert e D, (Finset.card_insert_le e D).trans (Nat.succ_le_succ hD), ?_⟩
      rw [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert] at good
      exact good
    choose child hcard hchild using fun e => ih (G.deleteEdges {e}) (fails e)
    let E := w.edges.toFinset
    let s := w.support.toFinset ∪ E.biUnion child
    refine ⟨s, ?_, ?_⟩
    · have hv : w.support.toFinset.card ≤ L + 1 :=
        w.support.toFinset_card_le.trans (by
          simpa only [Walk.length_support] using Nat.succ_le_succ hw)
      have hE : E.card ≤ L := w.edges.toFinset_card_le.trans (by simpa using hw)
      have hu := E.card_biUnion_le_card_mul child (hitBound L k) (fun e _ => hcard e)
      exact (Finset.card_union_le ..).trans
        (Nat.add_le_add hv (hu.trans (Nat.mul_le_mul_right _ hE)))
    · intro D hD hc
      by_cases hh : ∃ e ∈ w.edges, e ∈ D
      · -- Spend one deletion on the root; the other deletions must repair its child.
        obtain ⟨e, he, heD⟩ := hh
        have hrest : (D.erase e).card ≤ k := by
          rw [Finset.card_erase_of_mem heD]
          omega
        apply hchild e (D.erase e) hrest
        rw [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert,
          Finset.insert_erase heD]
        have hsub : child e ⊆ s :=
          (Finset.subset_biUnion_of_mem child (show e ∈ E from List.mem_toFinset.mpr he)).trans
            Finset.subset_union_right
        exact Colorable.of_hom
          ((G.deleteEdges (D : Set _)).induceHomOfLE (Finset.coe_subset.mpr hsub)).toHom hc
      · -- No deletion touches the root, so the root survives inside the colored graph.
        push Not at hh
        let p := w.toDeleteEdges (D : Set _) hh
        have hs : ∀ v ∈ p.support, v ∈ (s : Set V) := by
          intro v hv
          have hv' : v ∈ w.support := by simpa [p] using hv
          exact Finset.mem_union_left _ (List.mem_toFinset.mpr hv')
        have heven := even_on hc p hs
        exact hodd (by simpa [p] using heven)

/-- Local two-colorability after at most `k` deletions on every set of at most
`hitBound L k` vertices gives a global deletion set hitting all short odd closed walks. -/
theorem short_delete (G : SimpleGraph V) (L k : ℕ)
    (hloc : ∀ s : Finset V, s.card ≤ hitBound L k → ∃ D : Finset (Sym2 V),
      D.card ≤ k ∧ ((G.deleteEdges (D : Set (Sym2 V))).induce (s : Set V)).Colorable 2) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ∀ x (w : (G.deleteEdges (D : Set (Sym2 V))).Walk x x),
      w.length ≤ L → Even w.length := by
  by_contra h
  obtain ⟨s, hs, hbad⟩ := certificate G L k h
  obtain ⟨D, hD, hc⟩ := hloc s hs
  exact hbad D hD hc

end E74
