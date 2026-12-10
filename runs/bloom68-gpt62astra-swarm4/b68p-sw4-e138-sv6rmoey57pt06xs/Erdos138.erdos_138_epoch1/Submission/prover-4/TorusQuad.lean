import Submission.TorusGeomDefs

/-! # Quadratic bins on affine lifts of a sampled progression -/

namespace Torus138

/-- The squared norm along an affine line is quadratic, with leading coefficient `∑ i, γ i ^ 2`. -/
theorem sum_sq_affine {D : ℕ} (base γ : Fin D → ℝ) (r : ℝ) :
    (∑ i, (base i + r * γ i) ^ 2) =
      (∑ i, base i ^ 2) + (∑ i, 2 * base i * γ i) * r + (∑ i, γ i ^ 2) * r ^ 2 := by
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- On a globally affine lift a single quadratic produces the entire word of bins. -/
theorem exists_quad_coeffs {D k : ℕ} (y : Fin k → Fin D → ℝ) (base γ : Fin D → ℝ) (e : ℝ)
    (ha : ∀ t i, y t i = base i + (t.val : ℝ) * γ i) :
    ∃ A B C : ℝ, ∀ t : Fin k, quadBin e (y t) =
      ⌊(A + B * (t.val : ℝ) + C * (t.val : ℝ) ^ 2) / e⌋ := by
  refine ⟨∑ i, base i ^ 2, ∑ i, 2 * base i * γ i, ∑ i, γ i ^ 2, ?_⟩
  intro t
  simp only [quadBin, ha, sum_sq_affine]

/-- For two unit-separated times in the same bin, the secant slope has magnitude less than `e`. -/
private theorem abs_secant_lt {A B C a b e : ℝ} (he : 0 < e) (hab : 1 ≤ b - a)
    (hbin : ⌊(A + B * b + C * b ^ 2) / e⌋ = ⌊(A + B * a + C * a ^ 2) / e⌋) :
    |B + C * (a + b)| < e := by
  have h := Int.abs_sub_lt_one_of_floor_eq_floor hbin
  rw [← sub_div, abs_div, abs_of_pos he, div_lt_one he] at h
  have hdiff : (A + B * b + C * b ^ 2) - (A + B * a + C * a ^ 2) =
      (B + C * (a + b)) * (b - a) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (zero_le_one.trans hab)] at h
  exact (le_mul_of_one_le_right (abs_nonneg _) hab).trans_lt h

/-- If lifts are affine within each cell and their squared speed exceeds the bin width,
no joint cell/bin key occurs more than twice. -/
theorem quad_key_mult_le_two {D k : ℕ} {M : Type*} [DecidableEq M]
    (m : Fin k → M) (y : Fin k → Fin D → ℝ) (γ : Fin D → ℝ) (e : ℝ)
    (he : 0 < e) (hγ : e < ∑ i, γ i ^ 2)
    (ha : ∀ s t : Fin k, m s = m t → ∀ i, y t i - y s i =
      ((t.val : ℝ) - (s.val : ℝ)) * γ i) :
    ∀ x : M, ∀ z : ℤ, (Finset.univ.filter fun t : Fin k =>
      m t = x ∧ quadBin e (y t) = z).card ≤ 2 := by
  intro x z
  let S := Finset.univ.filter fun t : Fin k => m t = x ∧ quadBin e (y t) = z
  change S.card ≤ 2
  by_contra h
  have h₃ : 3 ≤ S.card := by omega
  let t := S.orderEmbOfCardLe h₃
  have hmem (j : Fin 3) : m (t j) = x ∧ quadBin e (y (t j)) = z :=
    (Finset.mem_filter.mp (S.orderEmbOfCardLe_mem h₃ j)).2
  let τ (j : Fin 3) : ℝ := (t j).val
  have gap (a b : Fin 3) (hab : a < b) : 1 ≤ τ b - τ a := by
    apply le_sub_iff_add_le'.2
    change ((t a).val : ℝ) + 1 ≤ (t b).val
    exact_mod_cast (t.strictMono hab : (t a).val + 1 ≤ (t b).val)
  -- Rebase at the first sample to obtain one quadratic on these three times.
  let base (i : Fin D) := y (t 0) i - τ 0 * γ i
  have hflat (j : Fin 3) (i : Fin D) : y (t j) i = base i + τ j * γ i := by
    dsimp only [base, τ]
    linarith only [ha (t 0) (t j) ((hmem 0).1.trans (hmem j).1.symm) i]
  let A := ∑ i, base i ^ 2
  let B := ∑ i, 2 * base i * γ i
  let C := ∑ i, γ i ^ 2
  have hbin (j : Fin 3) : ⌊(A + B * τ j + C * τ j ^ 2) / e⌋ = z := by
    simpa only [quadBin, hflat, sum_sq_affine, A, B, C] using (hmem j).2
  have h01 := gap 0 1 (by decide)
  have h12 := gap 1 2 (by decide)
  have hleft := (abs_lt.mp (abs_secant_lt he h01 ((hbin 1).trans (hbin 0).symm))).1
  have hright := (abs_lt.mp (abs_secant_lt he h12 ((hbin 2).trans (hbin 1).symm))).2
  -- The two slopes differ by C * (τ 2 - τ 0), which is at least 2*C > 2*e.
  have hspan : 2 ≤ τ 2 - τ 0 := by linarith only [h01, h12]
  have hC : e < C := hγ
  linarith only [hleft, hright, hC, mul_le_mul_of_nonneg_left hspan (he.trans hC).le]

end Torus138
