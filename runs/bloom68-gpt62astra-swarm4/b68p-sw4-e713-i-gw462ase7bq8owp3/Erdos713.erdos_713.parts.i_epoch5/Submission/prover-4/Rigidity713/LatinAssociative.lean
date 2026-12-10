import Submission.Rigidity713.LatinNormalize

/-! # From commutations to associativity

In the operation `x * y := g x y` every left translation is a permutation. In
the three-variable associativity test, this lets us substitute `x * y` for
`y` when charging a failed swap with the third variable. No right translation
is assumed to be a permutation.
-/

open Finset Fintype
open scoped Classical
namespace Rigidity713.Latin

variable {V : Type*} [Fintype V]

/-- Total number of positions where the product law fails, at fixed left index. -/
noncomputable def assocRow (g : V → Equiv.Perm V) (x : V) : ℕ :=
  ∑ y, ham (g x * g y) (g (g x y))

theorem sum_assoc_le (g : V → Equiv.Perm V) :
    ∑ x, assocRow g x ≤ card V * swapMass g + (commMass g + card V * swapMass g) := by
  have pt (x y z : V) : diff ((g x * g y) z) (g (g x y) z) ≤ diff (g y z) (g z y) +
      (diff ((g x * g z) y) ((g z * g x) y) + diff (g z (g x y)) (g (g x y) z)) := by
    apply guard_bit (P := g y z = g z y) (diff_le_one _ _)
    intro hyz
    apply guard_bit (P := (g x * g z) y = (g z * g x) y) (diff_le_one _ _)
    intro he
    change g x (g z y) = g z (g x y) at he
    simp only [Equiv.Perm.mul_apply, hyz, he, le_refl]
  have mid (x : V) : (∑ y, ∑ z, diff ((g x * g z) y) ((g z * g x) y)) =
      ∑ z, ham (g x * g z) (g z * g x) := by
    rw [sum_comm]
    simp only [ham_as_sum]
  have lastTerm (x : V) : (∑ y, ∑ z, diff (g z (g x y)) (g (g x y) z)) = swapMass g :=
    (Equiv.sum_comp (g x) (fun w => ∑ z, diff (g z w) (g w z))).trans sum_comm
  calc
    _ = ∑ x, ∑ y, ∑ z, diff ((g x * g y) z) (g (g x y) z) := by simp only [assocRow, ham_as_sum]
    _ ≤ _ := sum_le_sum (fun x _ => sum_le_sum (fun y _ => sum_le_sum (fun z _ => pt x y z)))
    _ = _ := by
      simp only [sum_add_distrib, mid, lastTerm, sum_const, card_univ, Nat.nsmul_eq_mul]
      rfl

theorem Stats.assoc {g : V → Equiv.Perm V} {m : V → ℕ} {H : ℕ} (s : Stats g m H) :
    ∑ x, assocRow g x ≤ 40 * card V * H := by
  have h₁ := Nat.mul_le_mul_left (card V) s.swap
  have h₂ := s.comm
  exact (sum_assoc_le g).trans (by linarith)

end Rigidity713.Latin
