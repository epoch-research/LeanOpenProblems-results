import Submission.PPForest
import Submission.PPWalk

/-! Peel cycles to a forest, then put the cycles back, each time restoring the
balanced endpoint multisets. -/
namespace EG184.PP

open SimpleGraph

theorem balancedPacking (V : Finset ℕ) (E : Edges) (hE : On V E) :
    ∃ M : Family V, starts M = tokens V ∧ stops M = tokens V ∧
      (used M).Nodup ∧ (used M).toFinset ⊆ E ∧ (E \ (used M).toFinset).card ≤ V.card := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases ac : (graphOf E).IsAcyclic
    · obtain ⟨M, hf, hs, hu⟩ := initial V
      exact ⟨M, hf, hs, by simp [hu], by simp [hu], by simpa [hu] using forestBound hE ac⟩
    · have cyc : ∃ (x : ℕ) (w : (graphOf E).Walk x x), w.IsCycle := by
        by_contra! h
        exact ac (fun {_} w => h _ w)
      obtain ⟨x, w, hw⟩ := cyc
      let C := w.edges.toFinset
      have hC : C ⊆ E := by
        intro e he
        have h := w.edges_subset_edgeSet (List.mem_toFinset.mp he)
        rw [graphOf, edgeSet_fromEdgeSet] at h
        exact h.1
      have nonemptyC : C.Nonempty :=
        (List.toFinset_nonempty_iff _).mpr (Walk.edges_eq_nil.not.mpr hw.not_nil)
      obtain ⟨M, hf, hs, hd, hsub, hextra⟩ := ih (E \ C) (Finset.sdiff_ssubset hC nonemptyC)
        (hE.mono Finset.sdiff_subset)
      have hn : ((w.edges : Multiset (Sym2 ℕ)) + used M).Nodup := by
        refine Multiset.nodup_add.mpr ⟨Multiset.coe_nodup.mpr hw.edges_nodup, hd,
          Multiset.disjoint_left.mpr fun hmem hu => ?_⟩
        exact (Finset.mem_sdiff.mp (hsub (Multiset.mem_toFinset.mpr hu))).2
          (List.mem_toFinset.mpr hmem)
      have hx : x ∈ V := (hE (w.adj_snd hw.not_nil).1).1
      obtain ⟨Q, hf', hs', hQ⟩ := absorbClosed (G := graphOf E) (fun h => (hE h.1).2.1)
        hx w hs hn
      have hcover : (used Q).toFinset = C ∪ (used M).toFinset := by
        rw [hQ, Multiset.toFinset_add]; rfl
      refine ⟨Q, hf'.trans hf, hs', hQ ▸ hn, hcover ▸ Finset.union_subset hC
        (hsub.trans Finset.sdiff_subset), ?_⟩
      have heq : E \ (used Q).toFinset = (E \ C) \ (used M).toFinset := by
        ext e; simp [hcover]; tauto
      rwa [heq]

end EG184.PP
