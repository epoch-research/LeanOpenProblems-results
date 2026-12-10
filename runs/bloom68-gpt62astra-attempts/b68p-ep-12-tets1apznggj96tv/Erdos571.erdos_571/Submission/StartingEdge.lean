import Submission.Objects

/-! # The rooted edge and its star powers -/

namespace E571

/-- One edge oriented from its shared root to its free endpoint. -/
def startingEdge : Rooted where
  R := Unit
  F := Unit
  E := Unit
  col := Sum.elim (fun _ => false) (fun _ => true)
  src _ := .inl ()
  dst _ := .inr ()
  src_col _ := rfl
  dst_col _ := rfl
  simple := Function.injective_of_subsingleton _
  private_end _ := Or.inr ⟨(), rfl⟩

@[simp] theorem startingEdge_card_F : Fintype.card startingEdge.F = 1 := rfl

@[simp] theorem startingEdge_card_E : Fintype.card startingEdge.E = 1 := rfl

/-- More than `p` edges per host vertex forces a star with `p` leaves.
The image of the root determines the color flip for the whole star. -/
theorem startingEdge_upper (p : ℕ) (hp : 1 ≤ p) : (startingEdge.power p).Upper 0 := by
  refine ⟨p, by exact_mod_cast (show 0 < p from hp), ?_⟩
  intro W _ G _ c proper hdense
  simp only [add_zero, Real.rpow_one] at hdense
  have hcard : p * Fintype.card W < G.edgeFinset.card := by exact_mod_cast hdense
  obtain ⟨v, hv⟩ : ∃ v, p ≤ G.degree v := by
    by_contra! h
    have hsum : 2 * G.edgeFinset.card ≤ p * Fintype.card W := calc
      _ = ∑ w, G.degree w := G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _ : W, p := Finset.sum_le_sum fun w _ => (h w).le
      _ = _ := by simp [Nat.mul_comm]
    omega
  obtain ⟨leaf⟩ : Nonempty ((Fin p × Unit) ↪ G.neighborFinset v) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe]
      simpa using hv)
  have adj (x : Fin p × Unit) : G.Adj v (leaf x) :=
    (G.mem_neighborFinset v _).mp (leaf x).property
  let f : Unit ⊕ (Fin p × Unit) ↪ W :=
    ⟨Sum.elim (fun _ => v) (fun x => (leaf x).val),
      (Function.injective_of_subsingleton _).sumElim (Subtype.val_injective.comp leaf.injective)
        (fun _ x => (adj x).ne)⟩
  refine ⟨f, fun e => adj (e.1, ()), c v, ?_⟩
  rintro (r | x)
  · exact (Bool.xor_false _).symm
  · exact (Bool.eq_not_of_ne (proper (adj x)).symm).trans (Bool.xor_true _).symm

end E571
