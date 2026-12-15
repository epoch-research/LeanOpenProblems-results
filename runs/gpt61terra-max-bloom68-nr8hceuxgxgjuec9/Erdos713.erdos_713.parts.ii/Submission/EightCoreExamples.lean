import Submission.EightCoreClassification

/-!
# Named exceptional eight-vertex patterns

All graphs here use the left and right vertices `Fin 4`. The labels coincide
with the numerical matrices in `EightCorePatterns`.
-/
open SimpleGraph Filter Asymptotics
namespace Erdos713EightCore

abbrev C8 : SimpleGraph (Fin 4 ⊕ Fin 4) := matrixGraph (patternRows 0)
abbrev Theta333 : SimpleGraph (Fin 4 ⊕ Fin 4) := matrixGraph (patternRows 1)
abbrev JoinC6 : SimpleGraph (Fin 4 ⊕ Fin 4) := matrixGraph (patternRows 2)
abbrev Cube : SimpleGraph (Fin 4 ⊕ Fin 4) := matrixGraph (patternRows 3)
abbrev F12 : SimpleGraph (Fin 4 ⊕ Fin 4) := matrixGraph (patternRows 4)
abbrev F11 : SimpleGraph (Fin 4 ⊕ Fin 4) := matrixGraph (patternRows 5)
abbrev JoinP6 : SimpleGraph (Fin 4 ⊕ Fin 4) := matrixGraph (patternRows 6)
abbrev CubeMinus : SimpleGraph (Fin 4 ⊕ Fin 4) := matrixGraph (patternRows 7)
abbrev K44 : SimpleGraph (Fin 4 ⊕ Fin 4) := matrixGraph (patternRows 8)
abbrev F12Transposed : SimpleGraph (Fin 4 ⊕ Fin 4) := matrixGraph (patternRows 9)

/-- Swapping the two sides identifies the tenth tabulated matrix with `F12`. -/
def F12Transposed_iso : F12Transposed ≃g F12 where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j => fin_cases i <;> fin_cases j <;> decide
      | inr j => fin_cases i <;> fin_cases j <;> decide
    | inr i =>
      cases y with
      | inl j => fin_cases i <;> fin_cases j <;> decide
      | inr j => fin_cases i <;> fin_cases j <;> decide

/-- The pattern named C8 is the standard cycle graph. -/
noncomputable def C8_iso_cycle : C8 ≃g cycleGraph 8 := by
  let f : Fin 4 ⊕ Fin 4 → Fin 8 := Sum.elim ![0, 2, 4, 6] ![7, 1, 3, 5]
  have hf : Function.Injective f := by
    intro x y heq
    cases x with
    | inl i =>
      cases y with
      | inl j => fin_cases i <;> fin_cases j <;> simp_all [f]
      | inr j => fin_cases i <;> fin_cases j <;> simp_all [f]
    | inr i =>
      cases y with
      | inl j => fin_cases i <;> fin_cases j <;> simp_all [f]
      | inr j => fin_cases i <;> fin_cases j <;> simp_all [f]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩
  let e := Equiv.ofBijective f hbij
  refine ⟨e, ?_⟩
  intro x y
  change (cycleGraph 8).Adj (f x) (f y) ↔ C8.Adj x y
  dsimp [f]
  cases x with
  | inl i =>
    cases y with
    | inl j => fin_cases i <;> fin_cases j <;> decide
    | inr j => fin_cases i <;> fin_cases j <;> decide
  | inr i =>
    cases y with
    | inl j => fin_cases i <;> fin_cases j <;> decide
    | inr j => fin_cases i <;> fin_cases j <;> decide

/-- The complete pattern is literally `K₄,₄`. -/
theorem K44_eq_complete : K44 = completeBipartiteGraph (Fin 4) (Fin 4) := by
  let _ : DecidableRel (completeBipartiteGraph (Fin 4) (Fin 4)).Adj := fun x y =>
    inferInstanceAs (Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft))
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl j => fin_cases i <;> fin_cases j <;> decide
    | inr j => fin_cases i <;> fin_cases j <;> decide
  | inr i =>
    cases y with
    | inl j => fin_cases i <;> fin_cases j <;> decide
    | inr j => fin_cases i <;> fin_cases j <;> decide

/-- Concrete edge counts show, for example, that the patterns are not mere
renamings of one another when their displayed counts differ. -/
theorem pattern_edge_counts :
    C8.edgeFinset.card = 8 ∧ Theta333.edgeFinset.card = 9 ∧
    JoinC6.edgeFinset.card = 13 ∧ Cube.edgeFinset.card = 12 ∧
    F12.edgeFinset.card = 12 ∧ F11.edgeFinset.card = 11 ∧
    JoinP6.edgeFinset.card = 12 ∧ CubeMinus.edgeFinset.card = 11 ∧
    K44.edgeFinset.card = 16 := by decide

/-- The cube is obtained from K4,4 by deleting the perfect matching. -/
theorem Cube_adj_cross (i j : Fin 4) :
    Cube.Adj (.inl i) (.inr j) ↔ i ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The pattern 9 is redundant even without restricting isomorphisms to
preserve the sides. -/
theorem ten_patterns_reduce_to_nine {V : Type*} (G : SimpleGraph V)
    (h : ∃ k : Fin 10, Nonempty (matrixGraph (patternRows k) ≃g G)) :
    Nonempty (C8 ≃g G) ∨ Nonempty (Theta333 ≃g G) ∨ Nonempty (JoinC6 ≃g G) ∨
    Nonempty (Cube ≃g G) ∨ Nonempty (F12 ≃g G) ∨ Nonempty (F11 ≃g G) ∨
    Nonempty (JoinP6 ≃g G) ∨ Nonempty (CubeMinus ≃g G) ∨ Nonempty (K44 ≃g G) := by
  obtain ⟨k, ⟨e⟩⟩ := h
  fin_cases k
  · exact Or.inl ⟨e⟩
  · exact Or.inr (Or.inl ⟨e⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨F12Transposed_iso.symm.trans e⟩))))

#print axioms C8_iso_cycle
#print axioms K44_eq_complete
#print axioms Cube_adj_cross
#print axioms pattern_edge_counts
#print axioms ten_patterns_reduce_to_nine
end Erdos713EightCore
