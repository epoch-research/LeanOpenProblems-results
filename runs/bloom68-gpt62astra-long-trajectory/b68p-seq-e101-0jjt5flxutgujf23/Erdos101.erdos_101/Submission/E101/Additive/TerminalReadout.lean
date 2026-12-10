import Mathlib

/-! Uniqueness of the vector readout from a four-slot projective parallelogram. -/

namespace E101.Terminal
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Another choice of nonzero representatives on the same four rays preserving the
labelled parallelogram relation can differ only by one common scalar. The assertion
also holds for zero scalars. The independent triple is chosen in the *actual* cap
lift, not at the physical limit. -/
theorem square_scales (x d y : V) (hi : LinearIndependent ℝ ![x, d, y])
    (a b c e : ℝ) (h : a • x + e • (y+d) = b • (x+d) + c • y) :
    a = b ∧ b = e ∧ c = e := by
  let z : Fin 3 → ℝ := ![a-b, e-b, e-c]
  have zero : ∑ i, z i • (![x,d,y] : Fin 3 → V) i = 0 := by
    rw [Fin.sum_univ_three]
    change (a-b) • x + (e-b) • d + (e-c) • y = 0
    calc
      _ = (a • x + e • (y+d)) - (b • (x+d) + c • y) := by
        simp only [sub_smul, smul_add]
        abel
      _ = 0 := sub_eq_zero.mpr h
  have hzero := Fintype.linearIndependent_iff.mp hi z zero
  have h0 : a-b=0 := hzero 0
  have h1 : e-b=0 := hzero 1
  have h2 : e-c=0 := hzero 2
  exact ⟨sub_eq_zero.mp h0,(sub_eq_zero.mp h1).symm,(sub_eq_zero.mp h2).symm⟩

/-- Fixing the functional of the difference kills the remaining scale. -/
theorem square_normalized (x d y : V) (hi : LinearIndependent ℝ ![x, d, y])
    (a b c e : ℝ) (h : a • x + e • (y+d) = b • (x+d) + c • y)
    (f : V →ₗ[ℝ] ℝ) (hd : f d = 1) (hnew : f (b • (x+d) - a • x) = 1) : a = 1 := by
  obtain ⟨rfl, _, _⟩ := square_scales x d y hi a b c e h
  simpa [← smul_sub, hd] using hnew

end
end E101.Terminal
