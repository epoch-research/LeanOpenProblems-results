import Submission.PatternStep

namespace Apex571
open Power571 SimpleGraph Function

private def seedPattern : Pattern 1 1 1 where
  u _ := .inl 0
  v _ := .inr 0
  ne _ := Sum.inl_ne_inr
  uniqueEdge := fun _ _ _ => Subsingleton.elim _ _
  nonroot _ := Or.inr rfl

private def seedColor : Colored seedPattern where
  col := Sum.isRight
  edge _ := Bool.false_ne_true

/-- If every degree were below `t`, the sum of the degrees would be too small. -/
private theorem seed_neighbors {W : Type} [Fintype W] (G : SimpleGraph W) (t : ℕ)
    (hd : (t + 1) * Fintype.card W < ec G) :
    ∃ x : W, Nonempty (Fin t ↪ G.neighborSet x) := by
  classical
  have hcenter : ∃ x, t ≤ G.degree x := by
    by_contra! h
    apply hd.not_ge
    calc
      ec G ≤ 2 * ec G := by omega
      _ = ∑ x, G.degree x := by simpa only [ec] using G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _x : W, (t + 1) := Finset.sum_le_sum fun x _ => (h x).le.trans (Nat.le_succ t)
      _ = (t + 1) * Fintype.card W := by simp [mul_comm]
  obtain ⟨x, hx⟩ := hcenter
  refine ⟨x, Embedding.nonempty_iff_card_le.mpr ?_⟩
  rwa [Fintype.card_fin, G.card_neighborSet_eq_degree]

/-- The one-edge pattern rooted at its false end has stars as its powers. -/
theorem seed : ∃ (P : Power571.Pattern 1 1 1) (co : Colored P),
    ∀ t : ℕ, 1 ≤ t → Upper (co.bi t) 0 := by
  refine ⟨seedPattern, seedColor, ?_⟩
  intro t _
  refine ⟨(t : ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg t), ?_⟩
  intro W _ G c hc hdense
  have hd : (t + 1) * Fintype.card W < ec G := by
    simp only [add_zero, Real.rpow_one] at hdense
    exact_mod_cast hdense
  obtain ⟨x, ⟨a⟩⟩ := seed_neighbors G t hd
  have ha (j : Fin t) : G.Adj x (a j) := (a j).property
  let f : PowerV 1 1 t ↪ W := {
    toFun := Sum.elim (fun _ => x) (fun p => (a p.1 : W))
    inj' := Sum.elim_injective.mpr ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun p q h => Prod.ext (a.injective (Subtype.ext h)) (Subsingleton.elim _ _),
      fun _ p => (ha p.1).ne⟩ }
  refine ⟨f, ?_, (seedColor.bi_edges_iff t f).2 (fun j _ => ha j)⟩
  have hleaf (j : Fin t) : c (a j) = !(c x) := Bool.eq_not_of_ne (hc (ha j)).symm
  cases hroot : c x
  · left
    rintro (r | ⟨j,v⟩)
    · exact hroot
    · change c (a j) = true
      simpa only [hroot, Bool.not_false] using hleaf j
  · right
    rintro (r | ⟨j,v⟩)
    · exact hroot
    · change c (a j) = false
      simpa only [hroot, Bool.not_true] using hleaf j

end Apex571
