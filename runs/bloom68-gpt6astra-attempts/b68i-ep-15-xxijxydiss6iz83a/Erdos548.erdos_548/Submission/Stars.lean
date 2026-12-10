import Submission.SmallCases

/-! The density assertion for targets whose edges share a common vertex. -/

open SimpleGraph

namespace Erdos548

theorem erdos_548_star (n k : ℕ) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (r : Fin (k + 1))
    (hstar : ∀ x y, T.Adj x y → x = r ∨ y = r) : T.IsContained G := by
  classical
  have hd : ((k : ℚ) - 1) * Fintype.card (Fin n) <
      2 * (G.edgeSet.ncard : ℚ) := by simp only [Fintype.card_fin]; linarith
  obtain ⟨w, hw⟩ := G.exists_degree_gt_of_strict_average ((k : ℚ) - 1) hd
  have hhigh : k ≤ G.degree w := by
    have hlt : (k : ℚ) < (G.degree w : ℚ) + 1 := by linarith
    have hn : k < G.degree w + 1 := by exact_mod_cast hlt
    omega
  have hc : Fintype.card {x : Fin (k + 1) // x ≠ r} = k := by
    simp [Fintype.card_subtype_compl]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card {x : Fin (k + 1) // x ≠ r} ≤ Fintype.card (G.neighborSet w) by
      rw [hc, G.card_neighborSet_eq_degree]; exact hhigh)
  let g : Fin (k + 1) → Fin n := fun x ↦ if h : x = r then w else f ⟨x, h⟩
  have gr : g r = w := by simp [g]
  have go (x : {x : Fin (k + 1) // x ≠ r}) : g x = f x := by simp [g, x.property]
  have gi : Function.Injective g := by
    intro x y he
    by_cases hx : x = r
    · subst x
      by_contra hy
      have hy : y ≠ r := Ne.symm hy
      have hy' : g y = f ⟨y, hy⟩ := go ⟨y, hy⟩
      rw [gr, hy'] at he
      exact (f ⟨y, hy⟩).property.ne he
    · by_cases hy : y = r
      · subst y
        rw [go ⟨x, hx⟩, gr] at he
        exact False.elim ((f ⟨x, hx⟩).property.ne he.symm)
      · have he' : (f ⟨x, hx⟩ : Fin n) = f ⟨y, hy⟩ := by
          simpa only [go ⟨x, hx⟩, go ⟨y, hy⟩] using he
        exact congrArg Subtype.val (f.injective (Subtype.ext he'))
  have gm : ∀ {x y}, T.Adj x y → G.Adj (g x) (g y) := by
    intro x y hxy
    rcases hstar x y hxy with hx | hy
    · subst x
      rw [gr, go ⟨y, hxy.ne.symm⟩]
      exact (f ⟨y, hxy.ne.symm⟩).property
    · subst y
      rw [go ⟨x, hxy.ne⟩, gr]
      exact (f ⟨x, hxy.ne⟩).property.symm
  exact ⟨{ toHom := { toFun := g, map_rel' := gm }, injective' := gi }⟩

end Erdos548

