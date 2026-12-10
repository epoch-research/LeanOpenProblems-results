import Mathlib
/-! # Integer parameters of the rational exponent -/
namespace BC

/-- Every rational `α ∈ [1,2)` is `2-a/b` with `0<a≤b`, including `α=1`. -/
theorem rational_parameters (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ (α:ℝ) = 2-(a:ℝ)/b := by
  let x := 2-α
  have hx : 0 < x := sub_pos.mpr h₂
  have hx' : x ≤ 1 := by dsimp [x]; linarith
  have hn := Rat.num_pos.mpr hx
  obtain ⟨a,ha⟩ := Int.eq_ofNat_of_zero_le hn.le
  have hrep := x.num_div_den
  rw [ha, Int.cast_natCast] at hrep
  have hd : 0 < (x.den:ℚ) := by exact_mod_cast x.den_pos
  refine ⟨a,x.den,by omega,?_,?_⟩
  · have hh := (div_le_iff₀ hd).mp (hrep.trans_le hx')
    exact_mod_cast (by simpa using hh : (a:ℚ) ≤ x.den)
  · have h' : (a:ℝ)/x.den = (x:ℝ) := by simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun q : ℚ ↦ (q:ℝ)) hrep
    rw [h']; simp [x]
end BC
