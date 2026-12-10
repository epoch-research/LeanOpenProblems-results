import Submission.Prep
import Submission.FrameMoments

/-! A weighted version of the codegree bound for the second degree moment.
On low pairs the unused capacity pays for a charge on *each* of their wedges. -/
namespace E713.Prepare
open Finset SimpleGraph E713.Frame
noncomputable section

/-- Wedges supported on ordered endpoint pairs of codegree below `q`.
The diagonal is allowed. -/
def lowMass {X : Type*} [Fintype X] (G : SimpleGraph X) (q : ℝ) : ℕ :=
  ∑ x, ∑ y, if (co G x y : ℝ) < q then co G x y else 0

theorem weighted_squares_le {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) {a R : ℝ}
    (ha : 0 ≤ a) (hR : 0 ≤ R) (ht : R ≤ t) :
    a * lowMass G ((1-a)*R) + (∑ x, deg G x ^ 2 : ℕ) ≤
      (t : ℝ) * n^2 + tail G t + arcs G := by
  have hp (x y : Fin n) :
      a * (if (co G x y : ℝ) < (1-a)*R then (co G x y : ℝ) else 0) + co G x y ≤
        (t : ℝ) + (if x ≠ y ∧ t ≤ co G x y then (co G x y : ℝ) else 0) +
          (if y = x then (deg G x : ℝ) else 0) := by
    by_cases low : (co G x y : ℝ) < (1-a)*R
    · rw [if_pos low]
      have hc : (co G x y : ℝ) ≤ R := by nlinarith only [low, mul_nonneg ha hR]
      have h : a * co G x y + co G x y ≤ t := by
        nlinarith only [mul_le_mul_of_nonneg_left hc ha, low, ht]
      apply h.trans
      split_ifs <;> linarith only [Nat.cast_nonneg (α := ℝ) (co G x y), Nat.cast_nonneg (α := ℝ) (deg G x)]
    · rw [if_neg low, mul_zero, zero_add]
      by_cases e : y = x
      · subst y; simp [co]
      · by_cases high : t ≤ co G x y
        · simp [e,Ne.symm e,high]
        · have hh : (co G x y : ℝ) ≤ t := by exact_mod_cast (le_of_not_ge high)
          simpa [e,high] using hh
  have hs := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hp x y
  rw [sum_deg_sq]; unfold lowMass tail arcs; push_cast
  simpa only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq', mem_univ, if_true, sq, mul_comm, mul_left_comm,
    mul_assoc] using hs

/-- The common budget before and after isolating. Diagonal codegrees cost just
`arcs G`; the two error budgets are at order `n²`, not `r n²`. -/
theorem moment_budget {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) {e a R m : ℝ}
    (he : 0 ≤ e) (ha : 0 ≤ a) (hr : 1 ≤ R) (ht₁ : R ≤ t) (ht₂ : (t : ℝ) ≤ (1+e)*R)
    (hm : m^2 = R*n) (light : (tail G t : ℝ) ≤ e*n^2) (diag : (arcs G : ℝ) ≤ e*n^2) :
    a * lowMass G ((1-a)*R) + (∑ x, deg G x ^ 2 : ℕ) ≤ (1+3*e) * (n*m^2) := by
  have hs := weighted_squares_le G t ha (by linarith) ht₁
  have er : e ≤ e*R := by simpa using mul_le_mul_of_nonneg_left hr he
  rw [hm]
  nlinarith only [hs, light, diag, mul_le_mul_of_nonneg_right ht₂ (sq_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_right er (sq_nonneg (n : ℝ))]

/-- The lower degree moment after isolation nearly exhausts the budget,
leaving little mass on low pairs. -/
theorem lowMass_le {n : ℕ} (G : SimpleGraph (Fin n)) {a e m q : ℝ}
    (ha : 0 < a) (he : 3*e ≤ a^2) (hm : 0 ≤ m)
    (many : (1-a^2)*n*m ≤ arcs G)
    (budget : a * lowMass G q + (∑ x, deg G x ^ 2 : ℕ) ≤ (1+3*e) * (n*m^2)) :
    (lowMass G q : ℝ) ≤ (3*a) * (n*m^2) := by
  have hv := variance G m
  simp only [Fintype.card_fin] at hv
  have nv : 0 ≤ ∑ x, ((deg G x : ℝ)-m)^2 := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left (a := a) _ ha
  nlinarith only [budget,hv,nv,mul_le_mul_of_nonneg_left many hm,
    mul_le_mul_of_nonneg_right he (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg m))]

end
end E713.Prepare
