import Submission.PortScale

/-! # Casting the rectangular scaling bound back to integral matrices -/

namespace Erdos1.Port
open scoped BigOperators Matrix

theorem rectangular_choose_integer_scale {d : ℕ} (M : Matrix (Fin (d+1)) (Fin d) ℚ)
    (A E : Matrix (Fin (d+1)) (Fin d) ℤ) (l : ℚ) (hl : 0 < l)
    (hA : ∀ i j, (A i j : ℚ) = l * M i j) (m : ℚ)
    (hbound : ∀ i : Fin (d+1), |(M.submatrix i.succAbove id).det| < m)
    (hminor : (M.submatrix (Fin.last d).succAbove id).det ≠ 0)
    (hshort : ∀ z : Fin d → ℤ, (∀ i, |(M *ᵥ fun j => (z j : ℚ)) i| < 1) → z = 0) :
    ∃ h t : ℕ, 0 < h ∧
      (∀ z : Fin d → ℤ, (∀ i, |((t • A + E) *ᵥ z) i| < (2:ℤ)^h) → z=0) ∧
      (∀ i : Fin (d+1), ((|((t • A + E).submatrix i.succAbove id).det| : ℤ) : ℚ) < m * (2:ℚ)^(h*d)) := by
  classical
  let f := Int.castRingHom ℚ
  obtain ⟨h,t,hh,hsep,hmin⟩ := rectangular_choose_scale M (E.map f) l hl m hbound hminor hshort
  let B := t • A + E
  have heq : B.map f = ((t:ℚ) * l) • M + E.map f := by
    ext i j
    simp [B, Matrix.smul_apply, hA, f, mul_assoc]
  refine ⟨h,t,hh, ?_, ?_⟩
  · intro z hz
    apply hsep z
    intro i
    rw [← heq]
    have cast_z := f.map_mulVec B z i
    change ↑((B *ᵥ z) i) = ((B.map f) *ᵥ fun j => (z j : ℚ)) i at cast_z
    rw [← cast_z]
    exact_mod_cast hz i
  · intro i
    have hem : (B.map f).submatrix i.succAbove id = f.mapMatrix (B.submatrix i.succAbove id) := rfl
    have ht := hmin i
    rw [← heq, hem, ← RingHom.map_det] at ht
    rw [Int.cast_abs, pow_mul]
    exact ht

end Erdos1.Port
