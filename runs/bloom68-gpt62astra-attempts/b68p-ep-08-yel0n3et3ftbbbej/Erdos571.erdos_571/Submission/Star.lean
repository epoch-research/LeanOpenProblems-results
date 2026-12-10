import Submission.DegreeExponent

namespace Erdos571

private def rootedEdge : Template where
  R := Unit
  U := Unit
  E := Unit
  src := fun _ => .inl ()
  dst := fun _ => .inr ()
  col := Sum.isRight
  proper := fun _ => Bool.false_ne_true
  uniq := fun _ _ _ => Subsingleton.elim _ _
  independent := fun _ => Or.inr ⟨(), rfl⟩

private theorem starCopy {V : Type} (G : SimpleGraph V) {t : ℕ}
    (center : V) (leaves : Fin t ↪ G.neighborSet center) :
    Nonempty (GoodCopy rootedEdge t G) := by
  let f : rootedEdge.V t → V := Sum.elim (fun _ => center) (fun p => (leaves p.1 : V))
  have adj (i : Fin t) : G.Adj center (leaves i) := (leaves i).property
  have hf : Function.Injective f := by
    rintro (⟨⟩ | ⟨i, ⟨⟩⟩) (⟨⟩ | ⟨j, ⟨⟩⟩) h
    · rfl
    · exact ((adj j).ne h).elim
    · exact ((adj i).ne h.symm).elim
    · have hij : i = j := leaves.injective (Subtype.ext h)
      cases hij
      rfl
  refine ⟨{ f := ⟨f, hf⟩, mapEdge := fun i _ => adj i, recolor := ?_ }⟩
  intro c hc
  -- XOR with the center's color sends false to that color and true to its opposite.
  refine ⟨Bool.xor (c center), fun _ _ h => Bool.xor_right_inj.mp h, ?_⟩
  rintro (r | ⟨i, u⟩)
  · exact (Bool.xor_false _).symm
  · exact (Bool.eq_not_of_ne (hc _ _ (adj i)).symm).trans (Bool.xor_true _).symm

private theorem rootedEdge_upper : Upper rootedEdge 0 := by
  intro t ht
  refine ⟨(t : ℝ), by exact_mod_cast ht, ?_⟩
  intro V _ G _ h
  classical
  simp only [add_zero, Real.rpow_one] at h
  have hsum : (∑ _ : V, t) < ∑ v : V, G.degree v := calc
    (∑ _ : V, t) = t * Fintype.card V := by simp [Nat.mul_comm]
    _ < G.edgeFinset.card := by exact_mod_cast h
    _ ≤ 2 * G.edgeFinset.card := by omega
    _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
  obtain ⟨center, _, hdeg⟩ := Finset.exists_lt_of_sum_lt hsum
  have hcard : Fintype.card (Fin t) ≤ Fintype.card (G.neighborSet center) := by
    rw [Fintype.card_fin, G.card_neighborSet_eq_degree]
    exact hdeg.le
  obtain ⟨leaves⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact starCopy G center leaves

/-- A single edge rooted at one end: the powers are stars. -/
theorem realizes_zero : RealizesDegree 0 := by
  have hU : Fintype.card rootedEdge.U = 1 := Fintype.card_unit
  have hE : Fintype.card rootedEdge.E = 1 := Fintype.card_unit
  refine ⟨rootedEdge, ?_, ?_, le_rfl, ?_, rootedEdge_upper⟩ <;> simp [hU, hE]

end Erdos571
