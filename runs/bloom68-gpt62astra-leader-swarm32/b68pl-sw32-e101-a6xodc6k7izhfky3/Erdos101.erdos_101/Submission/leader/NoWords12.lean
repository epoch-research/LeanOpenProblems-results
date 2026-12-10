import Submission.WordData13

/-! Arithmetic boundary on the finite scenes themselves. All types supplied by
an actual source world (including its coordinate subfield) are small. -/
namespace Erdos101.GainWords13
open scoped Classical

/-- The field and the real embedding, as well as the sequence and its word
vectors, may all be chosen *after* the stationary scene is fixed. -/
def NoWords : Prop :=
  ∀ {F L : Type} [Field F] [CharZero F] [Algebra.EssFiniteType ℚ F] [Nonempty L]
    {p : L → Fin 3 → F} {κ ρ : ℕ → Type} [∀ n, Fintype (κ n)] [∀ n, Fintype (ρ n)]
    (D : LiftData12 p κ ρ) (_ : F →+* ℝ) (m : ℕ) (roots : ℕ → Finset (ℤ × ℤ)),
    Motifs D (Fin (m+1)) (fun n => ↥(roots n)) → False

end Erdos101.GainWords13
