import Mathlib

/-! # Scale bounds for sparse path transfer

After clearing the route-count loss `C * N`, the power of `d` left to absorb
this loss is `D = l + 2 - x`. It is positive even for `l = 0`.
-/

namespace Erdos571.Sparse

open Filter
open scoped Asymptotics

/-- An eventual power bound gives a single positive constant valid at every positive
natural number. No sign assumption on `f` or restriction on `x` is needed. -/
theorem eventually_bound_to_global {f : ℕ → ℝ} {x : ℝ}
    (hf : f =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + x))) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ B * (n : ℝ) ^ (1 + x) := by
  obtain ⟨B, hB, hbound⟩ := Asymptotics.bound_of_isBigO_nat_atTop hf
  refine ⟨B, hB, fun n hn => (Real.le_norm_self (f n)).trans ?_⟩
  have hp := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn : 0 < (n : ℝ)) (1 + x)
  simpa only [Real.norm_of_nonneg hp.le] using hbound (x := n) hp.ne'

/-- The scale constant can be chosen at least `C`, so the same hypothesis also
supplies the natural-number degree threshold `C ≤ d`. -/
theorem scale_forces_with_threshold (l K C : ℕ) (hK : 0 < K) (hC : 0 < C)
    {x B : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hB : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ (C : ℝ) ≤ A ∧ ∀ N d : ℕ, 0 < N → 0 < d →
      A * (N : ℝ) ^ (1 / ((l : ℝ) + 2 - x)) ≤ d →
      C ≤ d ∧ B * (2 * (K : ℝ) * d) ^ (1 + x) < (d : ℝ) ^ (l + 3 : ℕ) / ((C : ℝ) * N) := by
  let D : ℝ := (l : ℝ) + 2 - x
  have hD : 0 < D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) l]
  have hKr : 0 < 2 * (K : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hK)
  have hCr : 0 < (C : ℝ) := Nat.cast_pos.mpr hC
  let M : ℝ := (C : ℝ) * B * (2 * (K : ℝ)) ^ (1 + x)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hCr.le hB.le) (Real.rpow_nonneg hKr.le _)
  let A : ℝ := max (C : ℝ) ((M + 1) ^ D⁻¹)
  have hCA : (C : ℝ) ≤ A := le_max_left _ _
  have hA : 0 < A := hCr.trans_le hCA
  have hMA : M < A ^ D := (lt_add_one M).trans_le <|
    (Real.rpow_inv_le_iff_of_pos (add_nonneg hM zero_le_one) hA.le hD).mp (le_max_right _ _)
  refine ⟨A, hA, hCA, ?_⟩
  intro N d hN hd hscale
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdr : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs : A * (N : ℝ) ^ D⁻¹ ≤ d := by simpa only [D, one_div] using hscale
  constructor
  · have hone : 1 ≤ (N : ℝ) ^ D⁻¹ :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hN) (inv_nonneg.mpr hD.le)
    exact_mod_cast hCA.trans ((le_mul_of_one_le_right hA.le hone).trans hs)
  · have hlarge : M * N < (d : ℝ) ^ D := calc
      M * N < A ^ D * N := mul_lt_mul_of_pos_right hMA hNr
      _ = (A * (N : ℝ) ^ D⁻¹) ^ D := by
        rw [Real.mul_rpow hA.le (Real.rpow_nonneg hNr.le _), Real.rpow_inv_rpow hNr.le hD.ne']
      _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hA.le (Real.rpow_nonneg hNr.le _)) hs hD.le
    have hexp : D + (1 + x) = ((l + 3 : ℕ) : ℝ) := by push_cast; dsimp only [D]; ring
    apply (lt_div_iff₀ (mul_pos hCr hNr)).mpr
    calc
      _ = M * N * (d : ℝ) ^ (1 + x) := by
        rw [Real.mul_rpow hKr.le hdr.le]; dsimp only [M]; ring
      _ < (d : ℝ) ^ D * (d : ℝ) ^ (1 + x) :=
        mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hdr _)
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg hdr.le hD.le (add_nonneg zero_le_one hx0), hexp,
          Real.rpow_natCast]

/-- At the scale `N^(1/(l+2-x))`, the path lower bound strictly exceeds the
endpoint extremal bound. The constant is uniform in the host order and degree. -/
theorem scale_forces (l K C : ℕ) (hK : 0 < K) (hC : 0 < C)
    {x B : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hB : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ N d : ℕ, 0 < N → 0 < d →
      A * (N : ℝ) ^ (1 / ((l : ℝ) + 2 - x)) ≤ d →
      B * (2 * (K : ℝ) * d) ^ (1 + x) < (d : ℝ) ^ (l + 3 : ℕ) / ((C : ℝ) * N) := by
  obtain ⟨A, hA, _, h⟩ := scale_forces_with_threshold l K C hK hC hx0 hx1 hB
  exact ⟨A, hA, fun N d hN hd hs => (h N d hN hd hs).2⟩

end Erdos571.Sparse
