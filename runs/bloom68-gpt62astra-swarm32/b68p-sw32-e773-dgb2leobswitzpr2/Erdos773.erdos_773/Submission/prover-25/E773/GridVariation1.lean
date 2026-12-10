import Submission.E773.GridModel1

/-!
# Horizontal variation of ungated grid waves

Along a multiple of the common modulus, the finite rotation phases are constant.
For a pair it is only the *difference* of the radial parameters that needs to be
close to torsion. After removing that torsion, all variation comes from ordinary
real polynomials of degree at most two.
-/

namespace E773.Grid1

noncomputable section

/-- The ungated character of a difference of two lifted model phases. -/
def pairWave (p p' : Lift) (b c z : ℤ × ℤ) : ℂ :=
  char1 (modelPhase p b z - modelPhase p' c z)

/-- The ungated character of one lifted model phase. -/
def singleWave (p : Lift) (b z : ℤ × ℤ) : ℂ := char1 (modelPhase p b z)

private def radialStep (g : ℝ) (z : ℤ × ℤ) (s : ℤ) : ℝ :=
  g * (((z.1 : ℝ) + s) ^ 2 - (z.1 : ℝ) ^ 2)

private def smoothStep (v : Smooth) (b z : ℤ × ℤ) (s : ℤ) : ℝ :=
  evalSm v (realRot b (gToReal (z.1 + s, z.2))) - evalSm v (realRot b (gToReal z))

-- A perturbation by a real representative `u` costs at most `2π |u|`.
private theorem norm_char1_sub_le {x y : AddCircle (1 : ℝ)} {u : ℝ}
    (h : x - y = (u : AddCircle (1 : ℝ))) : ‖char1 x - char1 y‖ ≤ 8 * |u| := by
  rw [sub_eq_iff_eq_add.mp h]
  change ‖(AddCircle.toCircle ((u : AddCircle (1 : ℝ)) + y) : ℂ) - (AddCircle.toCircle y : ℂ)‖ ≤ _
  rw [AddCircle.toCircle_add, Circle.coe_mul, ← sub_one_mul, norm_mul, Circle.norm_coe, mul_one,
    AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, mul_comm _ Complex.I]
  calc
    _ ≤ ‖2 * Real.pi * u‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ ≤ 8 * |u| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg u)

-- The change in the squared norm is a multiple of `q`, even if `q = 0`.
private theorem radial_shift {q : ℕ} {r : AddCircle (1 : ℝ)} (hr : (q : ℤ) • r = 0)
    (g : ℝ) (z : ℤ × ℤ) (j : ℤ) :
    (gNorm (z.1 + (q : ℤ) * j, z.2) - gNorm z) • (r + (g : AddCircle (1 : ℝ))) =
      (radialStep g z ((q : ℤ) * j) : AddCircle (1 : ℝ)) := by
  let s := (q : ℤ) * j
  have hd : gNorm (z.1 + s, z.2) - gNorm z = ((2 * z.1 + s) * j) * q := by
    dsimp [gNorm, s]
    ring
  have hzero : (gNorm (z.1 + s, z.2) - gNorm z) • r = 0 := by rw [hd, mul_smul, hr, smul_zero]
  rw [smul_add, hzero, zero_add, ← AddCircle.coe_zsmul]
  apply congrArg (fun x : ℝ => (x : AddCircle (1 : ℝ)))
  simp [radialStep, gNorm, zsmul_eq_mul]
  ring

private theorem pairPhase_shift_sub {q : ℕ} {p p' : Lift} {r : AddCircle (1 : ℝ)} {g : ℝ}
    (hp : rationalOk p) (hp' : rationalOk p') (hd : p.den ∣ q) (hd' : p'.den ∣ q)
    (hrad : p.rad - p'.rad = r + (g : AddCircle (1 : ℝ))) (hr : (q : ℤ) • r = 0)
    (b c z : ℤ × ℤ) (j : ℤ) :
    let s := (q : ℤ) * j
    let t : ℤ × ℤ := (z.1 + s, z.2)
    (modelPhase p b t - modelPhase p' c t) - (modelPhase p b z - modelPhase p' c z) =
      ((radialStep g z s + smoothStep p.sm b z s - smoothStep p'.sm c z s : ℝ) : AddCircle (1 : ℝ)) := by
  dsimp only
  let s := (q : ℤ) * j
  let t : ℤ × ℤ := (z.1 + s, z.2)
  have hrat := rotRatPhase_shift b z (Int.natCast_dvd_natCast.mpr hd) j hp.1 hp.2.1 hp.2.2
  have hrat' := rotRatPhase_shift c z (Int.natCast_dvd_natCast.mpr hd') j hp'.1 hp'.2.1 hp'.2.2
  calc
    _ = (gNorm t - gNorm z) • (p.rad - p'.rad) + (smoothStep p.sm b z s : AddCircle (1 : ℝ)) -
          (smoothStep p'.sm c z s : AddCircle (1 : ℝ)) := by
      simp only [modelPhase, t, s, hrat, hrat', sub_smul, smul_sub, smoothStep, AddCircle.coe_sub]
      abel
    _ = _ := by rw [hrad, radial_shift hr g z j, AddCircle.coe_sub, AddCircle.coe_add]

private theorem box_abs {N : ℕ} {z : ℤ × ℤ} (hz : z ∈ iSquare (3 * N)) :
    |(z.1 : ℝ)| ≤ 3 * N ∧ |(z.2 : ℝ)| ≤ 3 * N := by
  obtain ⟨hx, hy⟩ := mem_iSquare.mp hz
  constructor
  · exact_mod_cast abs_le.mpr hx
  · exact_mod_cast abs_le.mpr hy

private theorem abs_contract_mul {a : ℝ} (ha : |a| ≤ 1) (t : ℝ) : |a * t| ≤ |t| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg t) ha

-- The quadratic increment is a product of the step and the sum of the endpoints.
private theorem quadratic_step_le {n A a x d s : ℝ} (hn : 0 < n) (ha : |a| ≤ A / n ^ 2)
    (hx : |x| ≤ 6 * n) (hd : |d| ≤ |s|) (hs : |s| ≤ n) :
    |a * ((x + d)^2 - x^2)| ≤ 13 * (A * |s| / n) := by
  have hsum : |2 * x + d| ≤ 13 * n := calc
    _ ≤ |2 * x| + |d| := abs_add_le ..
    _ ≤ 2 * (6 * n) + n := by
      rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) (hd.trans hs)
    _ = _ := by ring
  rw [show (x + d)^2 - x^2 = (2 * x + d) * d by ring, abs_mul, abs_mul]
  calc
    _ ≤ (A / n ^ 2) * ((13 * n) * |s|) :=
      mul_le_mul ha (mul_le_mul hsum hd (abs_nonneg _) (by positivity)) (by positivity)
        ((abs_nonneg _).trans ha)
    _ = _ := by field_simp

private theorem linear_step_le {n A a d s : ℝ} (ha : |a| ≤ A / n) (hd : |d| ≤ |s|) :
    |a * d| ≤ A * |s| / n := calc
  _ = |a| * |d| := abs_mul ..
  _ ≤ (A / n) * |s| := mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha)
  _ = _ := by ring

private theorem abs_smoothStep_le {N : ℕ} {A : ℝ} {v : Smooth} {b z : ℤ × ℤ} {s : ℤ}
    (hN : 0 < (N : ℝ)) (hv : smoothOk N A v) (hz : z ∈ iSquare (3 * N))
    (hs : |(s : ℝ)| ≤ N) : |smoothStep v b z s| ≤ 15 * (A * |(s : ℝ)| / N) := by
  let x := (realRot b (gToReal z)).1
  let dx := rotCos b * (s : ℝ)
  let dy := rotSin b * (s : ℝ)
  have hdx : |dx| ≤ |(s : ℝ)| := abs_contract_mul (abs_rotCos_le_one b) _
  have hdy : |dy| ≤ |(s : ℝ)| := abs_contract_mul (abs_rotSin_le_one b) _
  have hx : |x| ≤ 6 * N := calc
    _ ≤ |rotCos b * (z.1 : ℝ)| + |rotSin b * (z.2 : ℝ)| := by
      simpa [x, realRot, gToReal, sub_eq_add_neg] using
        abs_add_le (rotCos b * (z.1 : ℝ)) (-(rotSin b * (z.2 : ℝ)))
    _ ≤ 3 * (N : ℝ) + 3 * N := add_le_add
      ((abs_contract_mul (abs_rotCos_le_one b) _).trans (box_abs hz).1)
      ((abs_contract_mul (abs_rotSin_le_one b) _).trans (box_abs hz).2)
    _ = _ := by ring
  have hstep : smoothStep v b z s = v.quad * ((x + dx)^2 - x^2) + v.linX * dx + v.linY * dy := by
    simp [smoothStep, evalSm, x, dx, dy, realRot, gToReal]
    ring
  rw [hstep]
  calc
    _ ≤ (|v.quad * ((x + dx)^2 - x^2)| + |v.linX * dx|) + |v.linY * dy| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ 13 * (A * |(s : ℝ)| / N) + (A * |(s : ℝ)| / N) + (A * |(s : ℝ)| / N) :=
      add_le_add (add_le_add (quadratic_step_le hN hv.1 hx hdx hs) (linear_step_le hv.2.1 hdx))
        (linear_step_le hv.2.2 hdy)
    _ = _ := by ring

/-- Horizontal variation of an ungated pair. Only the radial *difference* is constrained;
there is no coprimality hypothesis on either rotation and no box condition at the endpoint. -/
theorem norm_pairWave_shift {N q : ℕ} {A : ℝ} {p p' : Lift} {r : AddCircle (1 : ℝ)} {g : ℝ}
    (b c z : ℤ × ℤ) (j : ℤ) (hN : 1 ≤ N) (hA : 0 ≤ A)
    (hp : rationalOk p) (hp' : rationalOk p') (hv : smoothOk N A p.sm) (hv' : smoothOk N A p'.sm)
    (hd : p.den ∣ q) (hd' : p'.den ∣ q) (hrad : p.rad - p'.rad = r + (g : AddCircle (1 : ℝ)))
    (hr : (q : ℤ) • r = 0) (hg : |g| ≤ A / (N : ℝ)^2)
    (hz : z ∈ iSquare (3 * N)) (hs : |(q : ℤ) * j| ≤ (N : ℤ)) :
    ‖pairWave p p' b c (z.1 + (q : ℤ) * j, z.2) - pairWave p p' b c z‖ ≤
      1000 * A * |(q : ℤ) * j| / N := by
  let s := (q : ℤ) * j
  let M := A * |(s : ℝ)| / N
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs' : |(s : ℝ)| ≤ N := by exact_mod_cast hs
  have hx : |(z.1 : ℝ)| ≤ 6 * N := by linarith [(box_abs hz).1]
  have h₀ : |radialStep g z s| ≤ 13 * M := quadratic_step_le hn hg hx le_rfl hs'
  have h₁ : |smoothStep p.sm b z s| ≤ 15 * M := abs_smoothStep_le hn hv hz hs'
  have h₂ : |smoothStep p'.sm c z s| ≤ 15 * M := abs_smoothStep_le hn hv' hz hs'
  have hsum := abs_add_le (radialStep g z s) (smoothStep p.sm b z s)
  have hdiff := abs_add_le (radialStep g z s + smoothStep p.sm b z s) (-(smoothStep p'.sm c z s))
  rw [← sub_eq_add_neg, abs_neg] at hdiff
  calc
    _ ≤ 8 * |radialStep g z s + smoothStep p.sm b z s - smoothStep p'.sm c z s| :=
      norm_char1_sub_le (pairPhase_shift_sub hp hp' hd hd' hrad hr b c z j)
    _ ≤ 8 * (43 * M) := by linarith only [h₀, h₁, h₂, hsum, hdiff]
    _ ≤ 1000 * M := by linarith only [hM]
    _ = _ := by dsimp [M, s]; push_cast; ring

-- The identically zero phase has denominator one, so it is available at every modulus.
private def zeroLift : Lift := ⟨0, 1, 0, 0, 0, ⟨0, 0, 0⟩⟩

private theorem modelPhase_zeroLift (b z : ℤ × ℤ) : modelPhase zeroLift b z = 0 := by
  simp [modelPhase, zeroLift, rotRatPhase, evalSm]

/-- Variation of one ungated model wave, by comparing with the zero lift. -/
theorem norm_wave_shift {N q : ℕ} {A : ℝ} {p : Lift} {r : AddCircle (1 : ℝ)} {g : ℝ}
    (b z : ℤ × ℤ) (j : ℤ) (hN : 1 ≤ N) (hA : 0 ≤ A)
    (hp : rationalOk p) (hv : smoothOk N A p.sm) (hd : p.den ∣ q)
    (hrad : p.rad = r + (g : AddCircle (1 : ℝ))) (hr : (q : ℤ) • r = 0) (hg : |g| ≤ A / (N : ℝ)^2)
    (hz : z ∈ iSquare (3 * N)) (hs : |(q : ℤ) * j| ≤ (N : ℤ)) :
    ‖singleWave p b (z.1 + (q : ℤ) * j, z.2) - singleWave p b z‖ ≤ 1000 * A * |(q : ℤ) * j| / N := by
  have hrat : rationalOk zeroLift := by simp [rationalOk, zeroLift]
  have hsm : smoothOk N A zeroLift.sm := by
    dsimp [smoothOk, zeroLift]
    simp only [abs_zero]
    exact ⟨by positivity, by positivity, by positivity⟩
  simpa only [pairWave, modelPhase_zeroLift, sub_zero, singleWave] using
    norm_pairWave_shift (p' := zeroLift) b b z j hN hA hp hrat hv hsm hd (one_dvd q)
      (by simpa [zeroLift] using hrad) hr hg hz hs

end
end E773.Grid1
