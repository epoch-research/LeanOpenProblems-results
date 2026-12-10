import Submission.E773.TailScale5

/-! Absorbing all constants and label multiplicities in the three-sector tail estimate. -/
noncomputable section
namespace E773.TailBudget5
open TailScale5

/-- The full (unnormalized) upper bound from the fourth moment of the bounded-register tails. -/
def raw (N Y J D G : ℕ) (C s : ℝ) : ℝ :=
  81 * ((3*(N:ℝ)+1)*(D:ℝ)^6*s^4*(J:ℝ)^3 +
    2*(2*(N:ℝ)+1)*3^4*(4*C^2*(J:ℝ)^3*(3+Real.log (Y:ℝ))/Real.sqrt (D:ℝ)) +
    (2*(N:ℝ)+1)*(3+9/s)^4*(6*C*(J:ℝ)^3*(1/(G:ℝ)+1/(Y:ℝ))))

/-- The exponent paid for the ambient budget, multiplicity, rare-tail coefficient, and log. -/
def loss (j m c l : ℕ) : ℕ := 30 + 3*j + 4*m + 2*c + l

private theorem coeffs {M n J C L s : ℝ} (_hM : 0≤M) (hn : 1≤n) (hJ : 0≤J)
    (hC : 1≤C) (hL : 1≤L) (hs : 0<s) (hs1 : s≤1) :
    let w := (2:ℝ)^30 * M^4*n*J^3*C^2*L
    81 * M^4 * (3*n+1)*J^3 ≤ w ∧
    81 * M^4 * (2*(2*n+1))*3^4*4*C^2*J^3*L ≤ w ∧
    81 * M^4 * (2*n+1)*(3*s+9)^4*6*C*J^3 ≤ w := by
  have hn0 := zero_le_one.trans hn
  have hC0 := zero_le_one.trans hC
  have hL0 := zero_le_one.trans hL
  have hC2 : C≤C^2 := by nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hC)]
  have hx : 3*n+1 ≤ 4*n := by linarith
  have hy : 2*n+1 ≤ 3*n := by linarith
  have hz : (3*s+9)^4 ≤ (12:ℝ)^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  dsimp only
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 81 * M^4 * (4*n)*J^3 := by gcongr
      _ = 324 * M^4*n*J^3*1*1 := by ring
      _ ≤ _ := by gcongr <;> first | exact one_le_pow₀ hC | norm_num
  · calc
      _ ≤ 81 * M^4 * (2*(3*n))*3^4*4*C^2*J^3*L := by gcongr
      _ = (157464:ℝ) * M^4*n*J^3*C^2*L := by ring
      _ ≤ _ := by gcongr; norm_num
  · calc
      _ ≤ 81 * M^4 * (3*n)*(12:ℝ)^4*6*C*J^3 := by gcongr
      _ = (30233088:ℝ)*M^4*n*J^3*C*1 := by ring
      _ ≤ _ := by gcongr; norm_num

private theorem coef_space {P j m c l : ℕ} {M N J C L : ℝ} (hP : 2≤P)
    (hM : 0≤M) (hN : 0≤N) (hJ : 0≤J) (hC : 0≤C) (hL : 0≤L)
    (hM' : M≤(P:ℝ)^m) (hJ' : J≤(P:ℝ)^j*N) (hC' : C≤(P:ℝ)^c)
    (hL' : L≤(P:ℝ)^l) :
    (2:ℝ)^30*M^4*N*J^3*C^2*L ≤ N^4*(P:ℝ)^(loss j m c l) := by
  have hP' : (2:ℝ)≤P := by exact_mod_cast hP
  calc
    _ ≤ (P:ℝ)^30 * ((P:ℝ)^m)^4 * N * ((P:ℝ)^j*N)^3 * ((P:ℝ)^c)^2 * (P:ℝ)^l := by gcongr
    _ = _ := by
      simp only [loss, pow_add, Nat.mul_comm 3 j, Nat.mul_comm 4 m, Nat.mul_comm 2 c, pow_mul]
      ring

/-- The raw bound on maximizing rows, after paying `M` for the label multiplicity, in
normalized form. All four budget exponents are independent. -/
theorem absorb {N Y J D G P j m c l : ℕ} {C s M : ℝ}
    (hP : 2≤P) (hN : 0<N) (hY : 0<Y) (hM : 0≤M) (hC : 1≤C)
    (hM' : M≤(P:ℝ)^m) (hJ : (J:ℝ)≤(P:ℝ)^j*N) (hC' : C≤(P:ℝ)^c)
    (hL : 3+Real.log (Y:ℝ) ≤ (P:ℝ)^l) (hs : 0<s) (hs1 : s≤1) :
    M^4*raw N Y J D G C s ≤ (N:ℝ)^4*(P:ℝ)^(loss j m c l)*price D G Y s := by
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1≤N from hN)
  have hY' : 1 ≤ (Y:ℝ) := by exact_mod_cast (show 1≤Y from hY)
  have hL' : 1 ≤ 3+Real.log (Y:ℝ) := by linarith [Real.log_nonneg hY']
  have ⟨h₁,h₂,h₃⟩ := coeffs hM hN' (Nat.cast_nonneg J) hC hL' hs hs1
  have hb := coef_space hP hM (Nat.cast_nonneg N) (Nat.cast_nonneg J)
    (zero_le_one.trans hC) (zero_le_one.trans hL') hM' hJ hC' hL
  have ht : (3+9/s)^4 = (3*s+9)^4/s^4 := by
    rw [← div_pow]; congr 1; field_simp
  unfold raw price
  rw [ht]
  calc
    _ = (81*M^4*(3*(N:ℝ)+1)*(J:ℝ)^3)*((D:ℝ)^6*s^4) +
          (81*M^4*(2*(2*(N:ℝ)+1))*3^4*4*C^2*(J:ℝ)^3*(3+Real.log Y))*(1/Real.sqrt D) +
          (81*M^4*(2*(N:ℝ)+1)*(3*s+9)^4*6*C*(J:ℝ)^3)*((1/(G:ℝ)+1/(Y:ℝ))/s^4) := by ring
    _ ≤ ((N:ℝ)^4*(P:ℝ)^(loss j m c l))*((D:ℝ)^6*s^4) +
          ((N:ℝ)^4*(P:ℝ)^(loss j m c l))*(1/Real.sqrt D) +
          ((N:ℝ)^4*(P:ℝ)^(loss j m c l))*((1/(G:ℝ)+1/(Y:ℝ))/s^4) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right (h₁.trans hb) (by positivity))
        (mul_le_mul_of_nonneg_right (h₂.trans hb) (by positivity)))
        (mul_le_mul_of_nonneg_right (h₃.trans hb) (by positivity))
    _ = _ := by ring

/-- Rescale from one maximizing representative per gap to all labels. `A` is the sum of
the maximum energies on the actual physical gaps, `B` the original label sum. -/
theorem label_bound {N Y J P j m c l p : ℕ} {C M A B : ℝ}
    (hP : 2≤P) (hN : 0<N) (hM : 0≤M) (hC : 1≤C)
    (hM' : M≤(P:ℝ)^m) (hJ : (J:ℝ)≤(P:ℝ)^j*N) (hC' : C≤(P:ℝ)^c)
    (hL : 3+Real.log (Y:ℝ) ≤ (P:ℝ)^l)
    (hY : height P (loss j m c l) p ≤ Y)
    (h4 : A^4 ≤ raw N Y J (D P (loss j m c l) p) (G P (loss j m c l) p) C
      (threshold P (loss j m c l) p)) (hB : B ≤ M*A) : B ≤ N/(P:ℝ)^p := by
  have hY0 := (height_pos hP).trans_le hY
  refine hB.trans (fourth_of_calibration hP hY (Nat.cast_nonneg N) ?_)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h4 (pow_nonneg hM _)).trans
    (absorb hP hN hY0 hM hC hM' hJ hC' hL (threshold_pos hP) (threshold_le_one hP))

end E773.TailBudget5
