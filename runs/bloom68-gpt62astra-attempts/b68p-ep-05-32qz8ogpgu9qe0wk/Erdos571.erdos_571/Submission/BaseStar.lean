import Submission.Common

/-! A single rooted edge forces stars at the linear edge threshold. -/
namespace Ex571
open SimpleGraph Finset
noncomputable section
open scoped Classical

/-- The low end of the edge is the shared root; the high end is free. -/
private def singleEdge : Tpl where
  R := Unit
  I := Unit
  E := Unit
  lo := fun _ => .inl ()
  hi := fun _ => .inr ()
  col := Sum.isRight
  clo _ := rfl
  chi _ := rfl
  uniq := fun _ _ _ => Subsingleton.elim _ _
  touched _ := Or.inr rfl

private theorem exists_center {V : Type} [Fintype V] (G : SimpleGraph V) {t : ℕ}
    (h : t * Fintype.card V < G.edgeFinset.card) : ∃ v, t ≤ G.degree v := by
  by_contra! hsmall
  have hsum : 2 * G.edgeFinset.card ≤ t * Fintype.card V := calc
    _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _ : V, t := sum_le_sum fun v _ => (hsmall v).le
    _ = _ := by simp [mul_comm]
  omega

private theorem singleEdge_seen {V : Type} {t : ℕ} {G : SimpleGraph V} {c : V → Bool}
    (hc : Proper G c) (v : V) (leaf : Fin t ↪ G.neighborSet v) : singleEdge.Seen t G c := by
  have adj (i : Fin t) : G.Adj v (leaf i) := (leaf i).property
  let f : Unit ⊕ (Fin t × Unit) → V := Sum.elim (fun _ => v) (fun p => (leaf p.1).val)
  have hf : Function.Injective f := by
    rintro (⟨⟩ | ⟨i, ⟨⟩⟩) (⟨⟩ | ⟨j, ⟨⟩⟩) h
    · rfl
    · exact ((adj j).ne h).elim
    · exact ((adj i).ne h.symm).elim
    · have hij : i = j := leaf.injective (Subtype.ext h)
      cases hij
      rfl
  refine ⟨⟨f, hf⟩, c v, ?_, ?_⟩
  · rintro (r | ⟨i, u⟩)
    · exact (Bool.false_xor (c v)).symm
    · exact (Bool.eq_not_of_ne (hc (adj i)).symm).trans (Bool.true_xor (c v)).symm
  · intro i _
    exact adj i

theorem base_template : ∃ T : Tpl, T.a = 1 ∧ T.b = 1 ∧ ∀ t : ℕ, 0 < t → Forces T t 0 := by
  refine ⟨singleEdge, Fintype.card_unit, Fintype.card_unit, ?_⟩
  intro t ht
  refine ⟨t, by exact_mod_cast ht, ?_⟩
  intro V _ G c hc h
  have hr : (t : ℝ) * (Fintype.card V : ℝ) < G.edgeFinset.card := by
    simpa only [add_zero, Real.rpow_one] using h
  have hn : t * Fintype.card V < G.edgeFinset.card := by exact_mod_cast hr
  obtain ⟨v, hv⟩ := exists_center G hn
  obtain ⟨leaf⟩ : Nonempty (Fin t ↪ G.neighborSet v) := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using hv)
  exact singleEdge_seen hc v leaf

end
end Ex571
