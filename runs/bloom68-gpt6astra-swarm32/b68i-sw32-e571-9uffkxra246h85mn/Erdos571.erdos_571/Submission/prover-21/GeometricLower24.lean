import Submission.Padding

/-!
# Lower bounds from finite-field extension sizes

A construction at all sufficiently large powers of one fixed field size is
enough for the extremal lower bound at every vertex count. Only the usual
padding monotonicity for forbidden graphs without isolated vertices is used.
-/

namespace Erdos571.GeometricLower24

open Filter SimpleGraph

/-- Convert the edge scale of a balanced random-algebraic construction to the
corresponding real-power vertex scale. -/
theorem construction_scale_rpow (q a b : ℕ) (hb : 0 < b) (ha : a ≤ 2 * b) :
    ((2 * q ^ b : ℕ) : ℝ) ^ (2 - (a : ℝ) / b) =
      (2 : ℝ) ^ (2 - (a : ℝ) / b) * ((q ^ (2 * b - a) : ℕ) : ℝ) := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hexp : (b : ℝ) * (2 - (a : ℝ) / b) = ((2 * b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub ha]
    push_cast
    field_simp
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q), hexp, Real.rpow_natCast]
  simp

/-- Shift a sequence of field extensions without changing its geometric form. -/
theorem construction_size_shift (p b k₀ k : ℕ) :
    (2 * p ^ (b * k₀)) * (p ^ b) ^ k = 2 * (p ^ (k₀ + k)) ^ b := by
  rw [← pow_mul, ← pow_mul, Nat.add_mul, pow_add]
  simp only [Nat.mul_comm b k₀, Nat.mul_comm b k]
  ring

/-- The real exponent used by the construction is nonnegative. -/
theorem construction_exponent_nonneg (a b : ℕ) (hb : 0 < b) (ha : a ≤ 2 * b) :
    (0 : ℝ) ≤ 2 - (a : ℝ) / b := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have haR : (a : ℝ) ≤ 2 * b := by exact_mod_cast ha
  have := (div_le_iff₀ hbR).2 haR
  linarith

/-- Lower bounds at all sufficiently large fixed prime-power scales imply the
full asymptotic extremal lower bound. Primality itself is not needed here. -/
theorem rpow_isBigO_extremal_of_power_scales {W : Type*}
    (H : SimpleGraph W) (hH : ∀ w, ∃ z, H.Adj w z)
    (p a b k₀ : ℕ) (hp : 1 < p) (hb : 0 < b) (ha : a ≤ 2 * b)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ k : ℕ, k₀ ≤ k → ((p ^ k) ^ (2 * b - a) : ℕ) ≤
      C * (extremalNumber (2 * (p ^ k) ^ b) H : ℝ)) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  have hf : Monotone (fun n : ℕ => (extremalNumber n H : ℝ)) := by
    intro m n hmn
    change (extremalNumber m H : ℝ) ≤ (extremalNumber n H : ℝ)
    exact Nat.cast_le.mpr (extremalNumber_mono_of_no_isolated H hH hmn)
  apply rpow_isBigO_of_monotone_geometric_lower hf
    (2 * p ^ (b * k₀)) (p ^ b) (by positivity)
    (Nat.one_lt_pow hb.ne' hp) (2 - (a : ℝ) / b)
    ((2 : ℝ) ^ (2 - (a : ℝ) / b) * C)
    (construction_exponent_nonneg a b hb ha) (by positivity)
  intro k
  rw [construction_size_shift]
  rw [construction_scale_rpow (p ^ (k₀ + k)) a b hb ha]
  have hh := h (k₀ + k) (by omega)
  have hh' := mul_le_mul_of_nonneg_left hh
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 - (a : ℝ) / b))
  simpa only [mul_assoc] using hh'

/-- Rational-exponent form, matching the conjecture's cast convention. -/
theorem rat_rpow_isBigO_extremal_of_power_scales {W : Type*}
    (H : SimpleGraph W) (hH : ∀ w, ∃ z, H.Adj w z)
    (p a b k₀ : ℕ) (hp : 1 < p) (hb : 0 < b) (ha : a ≤ 2 * b)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ k : ℕ, k₀ ≤ k → ((p ^ k) ^ (2 * b - a) : ℕ) ≤
      C * (extremalNumber (2 * (p ^ k) ^ b) H : ℝ)) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (n : ℝ) ^ ((2 - (a : ℚ) / b : ℚ) : ℝ))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  simpa using rpow_isBigO_extremal_of_power_scales H hH p a b k₀ hp hb ha C hC h

open scoped Classical in
/-- Graph-construction interface: at each sufficiently large extension size,
a forbidden-free graph on exactly the construction-size vertex set suffices. -/
theorem rpow_isBigO_extremal_of_constructions {W : Type*}
    (H : SimpleGraph W) (hH : ∀ w, ∃ z, H.Adj w z)
    (p a b k₀ : ℕ) (hp : 1 < p) (hb : 0 < b) (ha : a ≤ 2 * b)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ k : ℕ, k₀ ≤ k → ∃ G : SimpleGraph (Fin (2 * (p ^ k) ^ b)),
      H.Free G ∧ ((p ^ k) ^ (2 * b - a) : ℕ) ≤ C * (G.edgeFinset.card : ℝ)) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  classical
  apply rpow_isBigO_extremal_of_power_scales H hH p a b k₀ hp hb ha C hC
  intro k hk
  obtain ⟨G, hG, he⟩ := h k hk
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact_mod_cast (show G.edgeFinset.card ≤ extremalNumber (2 * (p ^ k) ^ b) H from
    by simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hG)

end Erdos571.GeometricLower24
