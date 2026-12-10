import Submission.SeedStep
import Submission.Regularize
import Submission.FilterPaths
import Submission.HeavyPaths
import Submission.LightPaths

/-! # Transfer of an upper bound through one seed step -/

namespace E571

/-- The surplus factor `d^(s+2-α)` in the retained path count pays for
both the light-path constant and the loss `Z` from filtering. -/
private theorem light_mass_lt {s : ℕ} {α n d C₀ Z M : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hZ : 0 < Z)
    (hscale : C₀ * Z * n < d ^ ((s : ℝ) + 2 - α))
    (hmass : n * d ^ (s + 3) ≤ Z * M) : C₀ * n ^ 2 * d ^ (1 + α) < M := by
  have he : ((s : ℝ) + 2 - α) + (1 + α) = ((s + 3 : ℕ) : ℝ) := by push_cast; ring
  have hsplit : d ^ ((s : ℝ) + 2 - α) * d ^ (1 + α) = d ^ (s + 3) := by
    rw [← Real.rpow_add hd, he, Real.rpow_natCast]
  apply (mul_lt_mul_iff_right₀ hZ).mp
  calc
    Z * (C₀ * n ^ 2 * d ^ (1 + α)) = (C₀ * Z * n) * (n * d ^ (1 + α)) := by ring
    _ < d ^ ((s : ℝ) + 2 - α) * (n * d ^ (1 + α)) :=
      mul_lt_mul_of_pos_right hscale (mul_pos hn (Real.rpow_pos_of_pos hd _))
    _ = n * d ^ (s + 3) := by rw [mul_left_comm, hsplit]
    _ ≤ _ := hmass

/-- One seed step transfers excess exponent `α` to `1 / (s + 2 - α)` at the same power. -/
theorem step_upper (P : Seed) (s t : ℕ) [Nonempty P.E] (ht : 0 < t) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α < 1) (U : Upper (P.power t) α) :
    Upper ((stepSeed P s).power t) (1 / ((s : ℝ) + 2 - α)) := by
  let q : ℝ := (s : ℝ) + 2 - α
  have hq1 : 1 < q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hq : 0 < q := zero_lt_one.trans hq1
  rw [one_div]
  apply upper_of_regular _ (inv_pos.mpr hq) (inv_lt_one_of_one_lt₀ hq1)
  intro K hK
  obtain ⟨f, D, Z, hZ, good⟩ := good_or_lift (P.power t) s K hK
    (fun Q f j hj hjs hQ => heavy_forces (P.power t) s K Q f j hj hjs hK hQ)
  obtain ⟨C₀, hC₀, light⟩ := light_forces (P.power t) (power_simple P t) s K f h0 U
  let A := C₀ * (Z : ℝ) + 1
  let C := A ^ q⁻¹ + (D : ℝ) + 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hroot : 0 ≤ A ^ q⁻¹ := Real.rpow_nonneg hA.le _
  have hDC : (D : ℝ) < C := by dsimp only [C]; linarith only [hroot]
  have hC : 0 < C := (Nat.cast_nonneg D).trans_lt hDC
  have hpow : C₀ * Z < C ^ q := calc
    _ < A := by dsimp [A]; linarith
    _ ≤ C ^ q := (Real.rpow_inv_le_iff_of_pos hA.le hC.le hq).mp (by
      dsimp only [C]; linarith only [Nat.cast_nonneg (α := ℝ) D])
  refine ⟨C, hC, ?_⟩
  intro V _ G _ c hc hV d hd hdeg
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr hV
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr hV
  have hCd : C ≤ (d : ℝ) :=
    (le_mul_of_one_le_right hC.le (Real.one_le_rpow hn1 (inv_pos.mpr hq).le)).trans hd
  have hdpos : 0 < (d : ℝ) := hC.trans_le hCd
  have hDd : D ≤ d := Nat.cast_le.mp (hDC.le.trans hCd)
  let _ : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  apply step_placed P s t G c hc
  rcases good G c hc hV d hDd hdeg with hlift | ⟨F, hF, hb, hmass⟩
  · exact hlift
  · apply light G d (Nat.cast_pos.mp hdpos) (fun x => (hdeg x).2) F hF hb
    apply light_mass_lt (s := s) hn hdpos (Nat.cast_pos.mpr hZ)
    · calc
        C₀ * Z * n < C ^ q * n := mul_lt_mul_of_pos_right hpow hn
        _ = (C * n ^ q⁻¹) ^ q := by
          rw [Real.mul_rpow hC.le (Real.rpow_nonneg hn.le _), Real.rpow_inv_rpow hn.le hq.ne']
        _ ≤ (d : ℝ) ^ q := Real.rpow_le_rpow (mul_nonneg hC.le (Real.rpow_nonneg hn.le _)) hd hq.le
    · dsimp only [n]
      exact_mod_cast hmass

end E571
