import Submission.Perturbation

/-! Asymptotics of the signed cofactor weights at dyadic radices. -/

namespace DSS

open Filter Matrix Topology

variable {n : ℕ}

private lemma dyadic_atTop : Tendsto (fun k : ℕ => (2 : ℚ) ^ k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt one_lt_two

/-- Rounding down the quotient and adding the fixed offset both have vanishing
contribution after division by the radix. -/
private lemma factor_ratio_tendsto (h c : ℕ) :
    Tendsto (fun k => (factor h c k : ℚ) / (2 : ℚ) ^ k) atTop (𝓝 (1 / (h : ℚ))) := by
  have hfl := (tendsto_nat_floor_mul_div_atTop (a := 1 / (h : ℚ)) (by positivity)).comp
    dyadic_atTop
  have hoff : Tendsto (fun k : ℕ => (c : ℚ) / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop dyadic_atTop
  have hfloor (k : ℕ) : ⌊(1 / (h : ℚ)) * 2 ^ k⌋₊ = 2 ^ k / h := by
    rw [div_mul_eq_mul_div, one_mul]
    simpa using Nat.floor_div_eq_div (K := ℚ) (2 ^ k) h
  simpa only [Function.comp_apply, factor, Int.cast_natCast, Int.cast_add, Nat.cast_add, add_div, hfloor,
    add_zero] using hfl.add hoff

/-- In the Cramer vector for `eᵢ`, the distinguished coordinate is the
replacement determinant. Its charge is `det M`, since `eᵢ` sums to one. -/
private lemma replacement_det (P : Pack (Fin (n + 1))) (hp : P.p = Fin.last n)
    (i : Fin (n + 1)) :
    (P.M.updateCol (Fin.last n) (Pi.single i 1)).det = P.M.det / P.mass := by
  have hc := P.charge (P.M.cramer (Pi.single i 1))
  rw [mulVec_cramer, hp, cramer_apply] at hc
  apply (eq_div_iff P.mass_pos.ne').2
  simpa [Pi.smul_apply, Pi.single_apply, mul_ite, mul_comm] using hc.symm

/-- The integer matrix whose determinant defines `minorWeight`. -/
private def weightMatrix (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (H : Matrix (Fin (n + 1)) (Fin n) ℤ) (t : ℤ) (i : Fin (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  of fun r j => Fin.lastCases (if r = i then 1 else 0)
    (fun l : Fin n => (V * pert H t) r l) j

/-- Divide just the first `n` columns by `q`, leaving the coordinate column alone. -/
private def normalizeColumns (q : ℚ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  (A.map fun z => (z : ℚ)) * diagonal (Fin.lastCases 1 fun _ : Fin n => q⁻¹)

private lemma normalizeColumns_det (q : ℚ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    (normalizeColumns q A).det = (A.det : ℚ) / q ^ n := by
  simp [normalizeColumns, det_mul, det_diagonal, Fin.prod_univ_castSucc, ← Int.cast_det,
    div_eq_mul_inv]

private lemma pert_entry (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (H : Matrix (Fin (n + 1)) (Fin n) ℤ) (t : ℤ) (r : Fin (n + 1)) (j : Fin n) :
    (V * pert H t) r j = t * (V * H) r j + V r j.succ := by
  simp [mul_apply, pert, mul_add, mul_ite, mul_left_comm, Finset.sum_add_distrib, Finset.mul_sum]

private lemma normalizedWeight_tendsto (P : Pack (Fin (n + 1))) (hp : P.p = Fin.last n)
    (h : ℕ) (hh : 0 < h) (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (H : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (heq : ∀ i j, (((V * H) i j : ℤ) : ℚ) = (h : ℚ) * P.M i j.castSucc)
    (c : ℕ) (i : Fin (n + 1)) :
    Tendsto (fun k => (minorWeight V H (factor h c k) i : ℚ) / ((2 : ℚ) ^ k) ^ n)
      atTop (𝓝 (P.M.det / P.mass)) := by
  let W (k : ℕ) := normalizeColumns ((2 : ℚ) ^ k) (weightMatrix V H (factor h c k) i)
  let L := P.M.updateCol (Fin.last n) (Pi.single i 1)
  have hW : Tendsto W atTop (𝓝 L) := by
    refine tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun j => ?_
    cases j using Fin.lastCases with
    | last =>
      simp [W, L, normalizeColumns, weightMatrix, Pi.single_apply, eq_comm]
    | cast j =>
      have herr : Tendsto (fun k : ℕ => (V r j.succ : ℚ) / 2 ^ k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop dyadic_atTop
      have hlim := ((factor_ratio_tendsto h c).mul_const ((V * H) r j : ℚ)).add herr
      have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
      have he : (1 / (h : ℚ)) * ((V * H) r j : ℚ) + 0 = P.M r j.castSucc := by
        rw [heq, one_div, inv_mul_cancel_left₀ hh', add_zero]
      rw [he] at hlim
      simp only [L, updateCol_ne (Fin.castSucc_ne_last j)]
      refine hlim.congr fun k => ?_
      simp [W, normalizeColumns, weightMatrix, pert_entry, div_eq_mul_inv]
      ring
  have hdet : Tendsto (fun k => (W k).det) atTop (𝓝 L.det) :=
    (continuous_id.matrix_det.tendsto L).comp hW
  simpa only [W, L, normalizeColumns_det, replacement_det P hp, minorWeight, weightMatrix] using hdet

/-- The dyadically perturbed weights are eventually bounded simultaneously, with
strict slack since the absolute normalized limit is the positive cost. -/
theorem weight_bound {n : ℕ} (P : Pack (Fin (n + 1))) (hp : P.p = Fin.last n)
    (h : ℕ) (hh : 0 < h) (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (H : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (heq : ∀ i j, (((V * H) i j : ℤ) : ℚ) = (h : ℚ) * P.M i j.castSucc) (c : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ i, |(minorWeight V H (factor h c k) i : ℝ)| <
      (2 * (P.cost : ℝ)) * ((2 : ℝ) ^ k) ^ n := by
  have hmargin : |P.M.det / P.mass| < 2 * P.cost := by
    rw [abs_div, abs_of_pos P.mass_pos]
    change P.cost < 2 * P.cost
    linarith [P.cost_pos]
  apply eventually_all.mpr
  intro i
  have hlim := normalizedWeight_tendsto P hp h hh V H heq c i
  filter_upwards [hlim.abs.eventually_lt_const hmargin] with k hk
  have hpos : 0 < ((2 : ℚ) ^ k) ^ n := by positivity
  rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at hk
  exact_mod_cast hk

end DSS
