import Submission.PortStability

/-! # Simultaneous near-dyadic scaling for rectangular lattices -/

namespace Erdos1.Port
open Filter
open scoped BigOperators Matrix Topology

/-- A bounded perturbation and denominator rounding cost only an arbitrarily small
relative error in all maximal minors. -/
theorem rectangular_choose_scale {d : ℕ} (M E : Matrix (Fin (d+1)) (Fin d) ℚ)
    (l : ℚ) (hl : 0 < l) (m : ℚ) (hbound : ∀ i : Fin (d+1), |(M.submatrix i.succAbove id).det| < m)
    (hminor : (M.submatrix (Fin.last d).succAbove id).det ≠ 0)
    (hshort : ∀ z : Fin d → ℤ, (∀ i, |(M *ᵥ fun j => (z j : ℚ)) i| < 1) → z = 0) :
    ∃ h t : ℕ, 0 < h ∧
      (∀ z : Fin d → ℤ, (∀ i, |((((t:ℚ)*l) • M + E) *ᵥ fun j => (z j : ℚ)) i| < (2:ℚ)^h) → z=0) ∧
      (∀ i : Fin (d+1), |(((((t:ℚ)*l) • M + E)).submatrix i.succAbove id).det| < m * ((2:ℚ)^h)^d) := by
  obtain ⟨K, hK, hpres⟩ := rectangular_perturbation_bound M E (Fin.last d).succAbove hminor hshort
  let Q : ℕ → ℚ := fun h => 2^h
  let T : ℕ → ℕ := fun h => ⌈(Q h + K)/l⌉₊
  have hQ (h) : 0 < Q h := by dsimp [Q]; positivity
  have hLo (h) : Q h + K ≤ (T h : ℚ) * l := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hHi (h) : (T h : ℚ) * l ≤ Q h + K + l := by
    have hb : 0 ≤ (Q h + K)/l := by positivity [hQ h]
    have h := Nat.ceil_lt_add_one hb
    have h' := mul_lt_mul_of_pos_right h hl
    rw [add_mul, div_mul_cancel₀ _ hl.ne', one_mul] at h'
    exact h'.le
  have invt : Tendsto (fun h => (Q h)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℚ)<2)).inv_tendsto_atTop
  let P : ℕ → ℚ := fun h => (T h : ℚ) * l / Q h
  have hP : Tendsto P atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := (fun h => 1 + (K+l)*(Q h)⁻¹))
    · simpa using (tendsto_const_nhds (α := ℕ) (x := (1:ℚ))).add (invt.const_mul (K+l))
    · filter_upwards with h
      dsimp [P]
      rw [le_div_iff₀ (hQ h), one_mul]
      linarith [hLo h]
    · filter_upwards with h
      dsimp [P]
      rw [div_le_iff₀ (hQ h)]
      calc _ ≤ Q h + K + l := hHi _
        _ = (1 + (K+l)*(Q h)⁻¹) * Q h := by field_simp [(hQ h).ne']; ring
  let C : ℕ → Matrix (Fin (d+1)) (Fin d) ℚ := fun h => ((T h : ℚ)*l) • M + E
  have hminor' (i : Fin (d+1)) :
      ∀ᶠ h in atTop, |((C h).submatrix i.succAbove id).det| < m * (Q h)^d := by
    let D := M.submatrix i.succAbove id
    let F := E.submatrix i.succAbove id
    have hlim : Tendsto (fun h => P h • D + (Q h)⁻¹ • F) atTop (𝓝 D) := by
      simpa using (hP.smul (tendsto_const_nhds (x:=D))).add (invt.smul (tendsto_const_nhds (x:=F)))
    have hlt : ∀ᶠ h in atTop, |(P h • D + (Q h)⁻¹ • F).det| < m :=
      ((continuous_id.matrix_det.continuousAt.tendsto.comp hlim).abs).eventually_lt_const (hbound i)
    filter_upwards [hlt] with h hh
    have heq : (C h).submatrix i.succAbove id = Q h • (P h • D + (Q h)⁻¹ • F) := by
      ext j k
      simp only [C, D, F, P, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [(hQ h).ne']
    rw [heq, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos (hQ h)]
    simpa [mul_comm] using mul_lt_mul_of_pos_left hh (pow_pos (hQ h) _)
  obtain ⟨h, hi, hh⟩ := ((Filter.eventually_all.mpr hminor').and (eventually_ge_atTop 1)).exists
  exact ⟨h, T h, hh, hpres _ _ (hQ h).le (hLo h), hi⟩

end Erdos1.Port
