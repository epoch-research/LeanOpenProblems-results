import Submission.SiegelLevel
import Submission.SiegelResidue
import Submission.SiegelReal

/-!
# Siegel's lower bound for all real nonprincipal Dirichlet characters

The proof uses one fixed Taylor disk about 2, a positive Dirichlet product, and an
ineffective choice of either a point with uniform sign or a single exceptional seed
with a real zero. The test characters need not be primitive and the seed modulus
need not be coprime to the varying modulus.
-/

namespace Erdos970.Siegel

open DirichletCharacter Metric Set
open scoped ComplexOrder

private theorem two_residue {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ₂ : χ ^ 2 = 1) {ε β : ℝ} (hlo : 9 / 10 ≤ β) (hhi : β < 1)
    (hgap : 4 * (1 - β) ≤ ε) (hsign : (riemannZeta β * χ.LFunction β).re ≤ 0) :
    SiegelResidue.lowerConst 7 β * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ := by
  apply SiegelResidue.residue_lower_of_gap (F := SiegelPositive.twoProduct χ) (L := χ.LFunction)
    (M := 7 * q) (k := 1) (fun _ _ _ ↦ rfl) (differentiable_LFunction hχ).differentiableOn
    (fun _ hs ↦ SiegelDisk.norm_LFunction_le_on_closedBall hχ hs)
    (SiegelReal.LFunction_one_eq_norm hχ hχ₂) (norm_nonneg _)
    (SiegelPositive.twoProduct_coeff_nonneg hχ₂) (SiegelPositive.twoProduct_center hχ₂)
    hlo hhi hsign
  · exact_mod_cast NeZero.one_le (n := q)
  · norm_num
  · simp
  · simpa only [mul_one] using hgap

private theorem four_residue {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (hχ₂ : χ ^ 2 = 1) (hψ₂ : ψ ^ 2 = 1) (hη : SiegelPositive.productChar χ ψ ≠ 1)
    {δ β : ℝ} (hlo : 9 / 10 ≤ β) (hhi : β < 1) (hgap : 8 * (1 - β) ≤ δ)
    (hzero : ψ.LFunction β = 0) :
    SiegelResidue.lowerConst (343 * (r : ℝ)^2) β * (q : ℝ)^(-δ) ≤
      ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ * ‖(SiegelPositive.productChar χ ψ).LFunction 1‖ := by
  let η := SiegelPositive.productChar χ ψ
  let L := fun s : ℂ ↦ χ.LFunction s * ψ.LFunction s * η.LFunction s
  let F := SiegelPositive.fourProduct χ ψ η
  have hη₂ : η ^ 2 = 1 := SiegelPositive.productChar_sq hχ₂ hψ₂
  have hd : DifferentiableOn ℂ L (closedBall 2 (3 / 2)) :=
    (((differentiable_LFunction hχ).mul (differentiable_LFunction hψ)).mul
      (differentiable_LFunction hη)).differentiableOn
  have hM : ∀ s ∈ closedBall 2 (3 / 2), ‖L s‖ ≤ 343 * (r : ℝ)^2 * (q : ℝ)^2 := by
    intro s hs
    dsimp only [L]
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ((7 * (q : ℝ)) * (7 * (r : ℝ))) * (7 * ((q * r : ℕ) : ℝ)) := by
        exact mul_le_mul (mul_le_mul (SiegelDisk.norm_LFunction_le_on_closedBall hχ hs)
          (SiegelDisk.norm_LFunction_le_on_closedBall hψ hs) (norm_nonneg _) (by positivity))
          (SiegelDisk.norm_LFunction_le_on_closedBall hη hs) (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; ring
  have hr : L 1 = ((‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ * ‖η.LFunction 1‖ : ℝ) : ℂ) := by
    dsimp only [L]
    push_cast
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (SiegelReal.LFunction_one_eq_norm hχ hχ₂)
      (SiegelReal.LFunction_one_eq_norm hψ hψ₂)) (SiegelReal.LFunction_one_eq_norm hη hη₂)
  have hp := SiegelPositive.productChar_positivity hχ₂ hψ₂
  apply SiegelResidue.residue_lower_of_gap (L := L) (F := F) (k := 2) (M := _)
    (fun _ _ _ ↦ by simp [F, L, SiegelPositive.fourProduct, SiegelResidue.zetaProduct, mul_assoc])
    hd hM hr (by positivity) hp.2 hp.1 hlo hhi (by simp [F, SiegelPositive.fourProduct, hzero])
  · exact_mod_cast NeZero.one_le (n := q)
  · norm_num
  · simp
  · linarith

private theorem weak_siegel_norm_exceptional {r : ℕ} [NeZero r] {ψ : DirichletCharacter ℂ r}
    (hψ : ψ ≠ 1) (hψ₂ : ψ ^ 2 = 1) {β ε : ℝ} (hε : 0 < ε)
    (hβ : β ∈ Ioo (max (9 / 10) (1 - ε / 16)) 1) (hzero : ψ.LFunction β = 0) :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ ^ 2 = 1 → c * (q : ℝ)^(-ε) ≤ ‖χ.LFunction 1‖ := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hlo := (le_max_left _ _).trans hβ.1.le
  have hgap : 8 * (1 - β) ≤ δ := by dsimp [δ]; linarith [(le_max_right _ _).trans hβ.1.le]
  let K := SiegelResidue.lowerConst (343 * (r : ℝ)^2) β
  have hK : 0 < K := SiegelResidue.lowerConst_pos _ hβ.2
  let D := ‖ψ.LFunction 1‖ * (1 + δ⁻¹) * (r : ℝ)^δ
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  have hD : 0 < D := mul_pos (mul_pos (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ))
    (by positivity)) (Real.rpow_pos_of_pos hr _)
  obtain ⟨d, hd, hdiag⟩ := SiegelLevel.diagonal_lower hψ₂ hε
  refine ⟨min d (K / D), lt_min hd (div_pos hK hD), ?_⟩
  intro q _ χ hχ hχ₂
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let η := SiegelPositive.productChar χ ψ
  by_cases hη : η = 1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hq.le _)).trans
      (hdiag χ hχ hη)
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hq.le _)).trans
  have hR := four_residue hχ hψ hχ₂ hψ₂ hη hlo hβ.2 hgap hzero
  have hηU := SiegelDisk.norm_LFunction_one_le_rpow hη hδ
  rw [Nat.cast_mul, Real.mul_rpow hq.le hr.le] at hηU
  have hup : K * (q : ℝ)^(-δ) ≤ ‖χ.LFunction 1‖ * D * (q : ℝ)^δ := by
    apply hR.trans
    calc
      _ ≤ ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ * ((1 + δ⁻¹) * ((q : ℝ)^δ * (r : ℝ)^δ)) :=
        mul_le_mul_of_nonneg_left hηU (by positivity)
      _ = _ := by dsimp [D]; ring
  have hcancel : K * (q : ℝ)^(-ε) ≤ ‖χ.LFunction 1‖ * D := calc
    _ = (K * (q : ℝ)^(-δ)) * (q : ℝ)^(-δ) := by
      rw [mul_assoc, ← Real.rpow_add hq]; dsimp [δ]; ring_nf
    _ ≤ (‖χ.LFunction 1‖ * D * (q : ℝ)^δ) * (q : ℝ)^(-δ) :=
      mul_le_mul_of_nonneg_right hup (Real.rpow_nonneg hq.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero, mul_one]
  simpa only [div_mul_eq_mul_div] using (div_le_iff₀ hD).mpr hcancel

/-- Siegel's theorem in norm form. The implicit positive constant is ineffective because
we do not know which branch of the exceptional-zero dichotomy holds. -/
theorem weak_siegel_norm (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ ^ 2 = 1 → c * (q : ℝ)^(-ε) ≤ ‖χ.LFunction 1‖ := by
  rcases SiegelReal.exceptional_zero_or_uniform_nonpos (show 0 < ε / 16 by positivity) with
    ⟨r, _, ψ, hψ, hψ₂, β, hβ, hz⟩ | ⟨β, hβ, hs⟩
  · exact weak_siegel_norm_exceptional hψ hψ₂ hε hβ hz
  · refine ⟨_, SiegelResidue.lowerConst_pos 7 hβ.2, ?_⟩
    intro q _ χ hχ hχ₂
    apply two_residue hχ hχ₂ ((le_max_left _ _).trans hβ.1.le) hβ.2 _ (hs χ hχ hχ₂)
    linarith [(le_max_right _ _).trans hβ.1.le]

/-- Weak Siegel in the real-part convention. This is uniform in the modulus for every
fixed exponent, with no conductor or primitivity hypotheses. -/
theorem weak_siegel (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ ^ 2 = 1 → c * (q : ℝ)^(-ε) ≤ (χ.LFunction 1).re := by
  obtain ⟨c, hc, h⟩ := weak_siegel_norm ε hε
  exact ⟨c, hc, fun q _ χ hχ hχ₂ ↦ by
    calc
      _ ≤ ‖χ.LFunction 1‖ := h q χ hχ hχ₂
      _ = _ := (Complex.re_eq_norm.mpr (SiegelReal.LFunction_one_pos hχ hχ₂).le).symm⟩

/-- Equivalent quotient form for a character zero-free-region application. -/
theorem weak_siegel_norm_div (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ ^ 2 = 1 → c / (q : ℝ)^ε ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨c, hc, h⟩ := weak_siegel_norm ε hε
  exact ⟨c, hc, fun q _ χ hχ hχ₂ ↦ by
    simpa only [Real.rpow_neg (Nat.cast_nonneg q), div_eq_mul_inv] using h q χ hχ hχ₂⟩

end Erdos970.Siegel
