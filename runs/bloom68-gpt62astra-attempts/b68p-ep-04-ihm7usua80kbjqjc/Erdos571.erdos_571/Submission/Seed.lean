import Submission.Core

/-! # The single rooted edge and its star powers -/

namespace E571

/-- A single edge from a root on the false side to a private vertex on the true side. -/
def seed : Rooted where
  Root := PUnit
  Inn := PUnit
  E := PUnit
  fr := inferInstance
  fi := inferInstance
  fe := inferInstance
  side := Sum.elim (fun _ => false) (fun _ => true)
  left _ := .inl .unit
  right _ := .inr .unit
  left_side _ := rfl
  right_side _ := rfl
  simple := fun _ _ _ => Subsingleton.elim _ _
  private_end _ := Or.inr ⟨.unit, rfl⟩

@[simp] theorem card_seed_inn : Fintype.card seed.Inn = 1 := Fintype.card_punit

@[simp] theorem card_seed_edge : Fintype.card seed.E = 1 := Fintype.card_punit

/-- A host with more than `t` edges per vertex contains a fitted `t`-leaf star. -/
theorem upper_seed (t : ℕ) (ht : 0 < t) : Upper (seed.power t) 0 := by
  classical
  refine ⟨(t : ℝ), Nat.cast_pos.mpr ht, ?_⟩
  intro V _ G c hc hG
  simp only [add_zero, Real.rpow_one] at hG
  have hd : t * Fintype.card V < G.edgeFinset.card := by exact_mod_cast hG
  have hs : ∑ _v : V, t < ∑ v : V, G.degree v := calc
    _ = t * Fintype.card V := by simp [Nat.mul_comm]
    _ < G.edgeFinset.card := hd
    _ ≤ 2 * G.edgeFinset.card := by omega
    _ = _ := G.sum_degrees_eq_twice_card_edges.symm
  obtain ⟨v, _, hv⟩ := Finset.exists_lt_of_sum_lt hs
  obtain ⟨leaf⟩ : Nonempty (Fin t × seed.Inn ↪ G.neighborSet v) :=
    Function.Embedding.nonempty_of_card_le (by simpa [G.card_neighborSet_eq_degree] using hv.le)
  have hadj (p : Fin t × seed.Inn) : G.Adj v (leaf p) := (leaf p).property
  let f : (seed.power t).V ↪ V :=
    ⟨Sum.elim (fun _ => v) (fun p => (leaf p).val), Sum.elim_injective.mpr
      ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _, Subtype.val_injective.comp leaf.injective,
        fun _ p => (hadj p).ne⟩⟩
  refine ⟨f, c v, ?_, ?_⟩
  · rintro (u | p)
    · exact (Bool.false_xor (c v)).symm
    · exact (Bool.eq_not_of_ne (hc (hadj p)).symm).trans (Bool.true_xor (c v)).symm
  · intro i
    exact hadj (i.1, .unit)

end E571
