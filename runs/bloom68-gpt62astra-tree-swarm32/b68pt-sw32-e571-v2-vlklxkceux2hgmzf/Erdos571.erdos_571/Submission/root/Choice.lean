import Submission.Threshold

namespace Erdos571.Heavy

/-- Degree requested for the tail tree, providing room also for all its vertices and the
vertices forbidden in the subsequent path-packing argument. -/
def room (k h : ℕ) : ℕ := 4*(h+2)^2*(k+4)

/-- The converse of the many-good-long-path counting estimate. -/
def scarcity (k K : ℕ) : ℕ := (2*2^(k+2)*(k+1)*(k+3))*K^(k+2)

theorem room_pos (k h : ℕ) : 0 < room k h := by unfold room; positivity

theorem room_fan {k j h : ℕ} (hj : j ≤ k) :
    2 + 2*h + h^2*(k-j) + j*h^2 < room k h := by
  unfold room
  have eq : h^2*(k-j) + j*h^2 = h^2*k := by
    rw [Nat.mul_comm j, ← Nat.mul_add, Nat.sub_add_cancel hj]
  nlinarith

theorem choose_bounds (k K h E : ℕ) :
    ∃ f : ℕ → ℕ, ∃ d₀ : ℕ, Monotone f ∧ f 0 = 1 ∧ f 1 = 1 ∧ (∀ j, 0 < f j) ∧
      ∀ j, 2 ≤ j → j ≤ k →
        let D := f (j-1)
        let C := E * D
        let Ky := K ^ (j-1)
        4*C*Ky*(h+1) ≤ d₀ ∧
        2*(room k h)*(2*C*Ky)*(K^j*(2*C*K*(4*C*Ky*K)^h)+K*D) < f j ∧
        room k h * j * D^2 < f j := by
  let cost := fun (j t : ℕ) => room k h * j * t^2
  obtain ⟨f, d₀, h0, h1, hm, hpos, hf⟩ := exists_caps_for_interface k E K h (room k h) cost
  refine ⟨f, d₀, hm, h0, h1, hpos, ?_⟩
  intro j h2 hk
  obtain ⟨ha, hb, hc⟩ := hf j hk h2
  exact ⟨hc, ha, hb⟩

end Erdos571.Heavy
