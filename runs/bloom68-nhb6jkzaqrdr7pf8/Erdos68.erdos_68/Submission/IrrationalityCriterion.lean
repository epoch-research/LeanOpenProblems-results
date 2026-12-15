import FormalConjecturesUtil

/-!
# Irrationality Criterion via Linear Forms
-/

namespace Erdos68

/-- If a real number `x` admits integer linear forms `0 < Q_n * x - P_n ≤ ε_n`
for all `n ≥ N₀` with `ε_n → 0`, then `x` is irrational. -/
theorem irrational_of_linear_forms (x : ℝ) (N₀ : ℕ)
    (Q P : ℕ → ℤ) (ε : ℕ → ℝ)
    (h_pos : ∀ n ≥ N₀, 0 < (Q n : ℝ) * x - (P n : ℝ))
    (h_le : ∀ n ≥ N₀, (Q n : ℝ) * x - (P n : ℝ) ≤ ε n)
    (h_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Irrational x := by
  rintro ⟨r, hr⟩
  have h_den_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  have h_mul_den : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num r
  have h_one_le : ∀ n ≥ N₀, (1 : ℝ) ≤ ε n * (r.den : ℝ) := by
    intro n hn
    let z : ℤ := Q n * r.num - P n * (r.den : ℤ)
    have hz_eq : (z : ℝ) = ((Q n : ℝ) * x - (P n : ℝ)) * (r.den : ℝ) := by
      push_cast [z]
      rw [← hr]
      calc (Q n : ℝ) * (r.num : ℝ) - (P n : ℝ) * (r.den : ℝ)
        _ = (Q n : ℝ) * ((r : ℝ) * (r.den : ℝ)) - (P n : ℝ) * (r.den : ℝ) := by rw [← h_mul_den]
        _ = ((Q n : ℝ) * (r : ℝ) - (P n : ℝ)) * (r.den : ℝ) := by ring
    have hz_pos_real : (0 : ℝ) < (z : ℝ) := by
      rw [hz_eq]
      exact mul_pos (h_pos n hn) h_den_pos
    have hz_pos : 0 < z := by exact_mod_cast hz_pos_real
    have hz_ge_one : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hz_pos
    calc (1 : ℝ) ≤ (z : ℝ) := hz_ge_one
      _ = ((Q n : ℝ) * x - (P n : ℝ)) * (r.den : ℝ) := hz_eq
      _ ≤ ε n * (r.den : ℝ) := mul_le_mul_of_nonneg_right (h_le n hn) (le_of_lt h_den_pos)
  have h_tendsto_mul : Filter.Tendsto (fun n ↦ ε n * (r.den : ℝ)) Filter.atTop (nhds 0) := by
    simpa using h_tendsto.mul_const (r.den : ℝ)
  have h_ev : ∀ᶠ n in Filter.atTop, ε n * (r.den : ℝ) < 1 :=
    h_tendsto_mul.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨M, hM⟩ := h_ev
  have h_lt := hM (max N₀ M) (le_max_right N₀ M)
  have h_ge := h_one_le (max N₀ M) (le_max_left N₀ M)
  linarith

end Erdos68
