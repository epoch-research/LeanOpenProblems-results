import FormalConjecturesUtil
/-! # Uniform spectator error against a weighted finite family -/
open Finset
open scoped BigOperators
namespace E713.RoleSelect
variable {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V]

theorem spectator_le (μ : X → ℝ) (bad : X → Finset V) {C : ℝ} (b : ℕ)
    (hμ : ∀ x, 0 ≤ μ x) (hC : ∑ x, μ x ≤ C)
    (hb : ∀ x, 0 < μ x → (bad x).card ≤ b) :
    (𝔼 z : V, ∑ x, if z ∈ bad x then μ x else 0) ≤ ((b : ℝ) / Fintype.card V) * C := by
  classical
  rw [Fintype.expect_eq_sum_div_card, sum_comm]
  calc
    _ ≤ ((∑ x : X, (b:ℝ) * μ x) / Fintype.card V) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro x _
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      by_cases hx : μ x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb x ((hμ x).lt_of_ne' hx)) (hμ x)
    _ ≤ _ := by
      rw [← mul_sum]
      calc
        _ ≤ ((b : ℝ) * C) / Fintype.card V :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ = _ := by ring

open scoped Classical in
theorem spectator_marks {W : Type*} (μ : X → ℝ) (marks : X → Finset W) (near : W → Finset V)
    {C : ℝ} (L J : ℕ) (hμ : ∀ x, 0 ≤ μ x) (hC : ∑ x, μ x ≤ C)
    (hL : ∀ x, 0 < μ x → (marks x).card ≤ L) (hJ : ∀ w, (near w).card ≤ J) :
    (𝔼 z : V, ∑ x, if ∃ w ∈ marks x, z ∈ near w then μ x else 0) ≤ ((L : ℝ) * J / Fintype.card V) * C := by
  classical
  simpa only [mem_biUnion, Nat.cast_mul] using
    (spectator_le μ (fun x ↦ (marks x).biUnion near) (L * J) hμ hC fun x hx ↦ by
      calc
        _ ≤ ∑ w ∈ marks x, (near w).card := card_biUnion_le
        _ ≤ ∑ _w ∈ marks x, J := sum_le_sum fun w _ ↦ hJ w
        _ ≤ _ := by simpa using Nat.mul_le_mul_right J (hL x hx))

end E713.RoleSelect
