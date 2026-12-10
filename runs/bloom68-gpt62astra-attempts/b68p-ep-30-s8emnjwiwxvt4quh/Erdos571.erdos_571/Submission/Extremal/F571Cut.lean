import Mathlib

/-! # Passing to a bipartite host at a cost of at most a factor two -/
namespace Family571
open SimpleGraph Fintype Finset
noncomputable section
open Classical

private def cut {V : Type} (G : SimpleGraph V) (c : V → Fin 2) :=
  G ⊓ (completeGraph (Fin 2)).comap c

/-- Every finite graph has a spanning bipartite subgraph retaining at least half its edges. -/
theorem exists_dense_cut {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ B : SimpleGraph V, B ≤ G ∧ B.IsBipartite ∧ #G.edgeFinset ≤ 2 * #B.edgeFinset := by
  let C := V → Fin 2
  let good (e : Sym2 V) := univ.filter fun c : C ↦ e ∈ (cut G c).edgeFinset
  have half (e) (he : e ∈ G.edgeFinset) : Fintype.card C ≤ 2 * (good e).card := by
    induction e using Sym2.inductionOn with | hf v w =>
    have hvw : G.Adj v w := mem_edgeFinset.mp he
    let c' (c : C) : C := Function.update c v (Fin.rev (c w))
    have hc' (c : C) : c' c ∈ good s(v,w) := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      apply mem_edgeFinset.mpr
      exact And.intro hvw (by
        change c' c v ≠ c' c w
        simp only [c',Function.update_self, Function.update_of_ne hvw.ne.symm]
        generalize c w = j; fin_cases j <;> decide)
    let f (c : C) : Fin 2 × ↥(good s(v,w)) := (c v,⟨c' c,hc' c⟩)
    have hi : Function.Injective f := by
      intro c d h
      funext x
      by_cases hh : x = v
      · subst x; exact congrArg Prod.fst h
      · have h' := congrArg (fun p : Fin 2 × ↥(good s(v,w)) ↦ p.2.val x) h
        simpa [f,c',Function.update_of_ne hh] using h'
    simpa using Fintype.card_le_of_injective f hi
  have havg : Fintype.card C * #G.edgeFinset ≤ ∑ c : C, 2 * #(cut G c).edgeFinset := by
    calc
      _ = ∑ _ ∈ G.edgeFinset, Fintype.card C := by simp [mul_comm]
      _ ≤ ∑ e ∈ G.edgeFinset, 2 * (good e).card := sum_le_sum half
      _ = ∑ e ∈ G.edgeFinset, ∑ c : C, if e ∈ (cut G c).edgeFinset then 2 else 0 := by
        apply Finset.sum_congr rfl; intro e _
        rw [sum_ite]; simp [good, mul_comm]
      _ = ∑ c : C, ∑ e ∈ G.edgeFinset, if e ∈ (cut G c).edgeFinset then 2 else 0 := sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro c _
        have hs : (cut G c).edgeFinset ⊆ G.edgeFinset := edgeFinset_mono (show cut G c ≤ G from inf_le_left)
        have heq : G.edgeFinset.filter (· ∈ (cut G c).edgeFinset) = (cut G c).edgeFinset := by ext e; simp only [mem_filter, and_iff_right_of_imp (@hs e)]
        rw [sum_ite,heq]; simp [mul_comm]
  have hsome : ∃ c : C, #G.edgeFinset ≤ 2 * #(cut G c).edgeFinset := by
    by_contra! h
    have hlt := sum_lt_sum_of_nonempty (univ_nonempty (α := C)) (fun c _ ↦ h c)
    exact hlt.not_ge (by simpa using havg)
  obtain ⟨c,hc⟩ := hsome
  exact ⟨cut G c,inf_le_left,⟨Coloring.mk c (fun h ↦ h.2)⟩,hc⟩

end
end Family571
