import Submission.SiegPos
import Submission.SiegL

/-!
# Landau's argument with a polynomial bound on a fixed disk

We apply `residue_lower` with `B` a small power of the level, times a constant.
There is just one choice of `N` (hence one test interval to the left of one)
for all the products of either type. We can shorten this interval arbitrarily,
paying a fixed cost in the implied constant, to reach an exceptional zero.
-/
set_option autoImplicit false
noncomputable section
namespace E970.Siegel
open Complex DirichletCharacter

/-- Bound the regular part by the maximum of the pole-removed function in a disk. -/
private lemma slope_bound {N : ℕ} {d : ℝ} (hd : 0 < d) (hd' : d ≤ radius N)
    {H : ℂ → ℂ} {M : ℝ} (hb : ∀ s : ℂ, ‖s-1‖ ≤ 1/2 → ‖H s‖ ≤ M)
    {s : ℂ} (hs : s ∈ Metric.sphere (↑(1+d : ℝ) : ℂ) (1/4)) :
    ‖dslope H 1 s‖ ≤ 16 * M := by
  let c : ℂ := ↑(1+d : ℝ)
  have h₁ : ‖s - c‖ = 1/4 := mem_sphere_iff_norm.mp hs
  have hc : ‖c - 1‖ = d := by
    rw [show c-1 = (d:ℂ) by simp [c], norm_real, Real.norm_eq_abs, abs_of_pos hd]
  have hd₁ := hd'.trans (radius_le _)
  have hu : ‖s-1‖ ≤ 1/2 := by linarith [norm_sub_le_norm_sub_add_norm_sub s c 1]
  have hl : 1/8 ≤ ‖s-1‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub s 1 c
    rw [norm_sub_rev 1 c] at this
    linarith
  have hn : s ≠ 1 := fun he ↦ by simp [he] at hl; norm_num at hl
  have hb₁ := hb 1 (by simp)
  rw [dslope_of_ne _ hn, slope_def_field, norm_div]
  exact (div_le_div₀ (add_nonneg ((norm_nonneg _).trans hb₁) ((norm_nonneg _).trans hb₁))
    (norm_sub_le_of_le (hb s hu) hb₁) (by norm_num) hl).trans_eq (by ring)

/-- A polynomial bound `C Q²` for H suffices to save every power of Q on its residue,
provided we know the right sign just a sufficiently small distance below one. -/
lemma power_residue {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ {C Q : ℝ}, 1 ≤ C → 1 ≤ Q → ∀ {d : ℝ}, 0 < d → d ≤ radius N →
      ∀ {H : ℂ → ℂ}, PositiveSeries H → Differentiable ℂ H →
      (∀ s : ℂ, ‖s-1‖ ≤ 1/2 → ‖H s‖ ≤ C * Q^2) →
      0 ≤ (H ↑(1-d : ℝ)).re → d / (1024*C) ≤ ‖H 1‖ * Q^a := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2/a)
  have hn : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr fun he ↦ by
    rw [he, Nat.cast_zero] at hN; exact (not_lt_of_ge (by positivity)) hN
  refine ⟨N, ?_⟩
  intro C Q hC hQ d hd hd' H hpos hdiff hmax hsign
  have hC' : 1 ≤ 128*C := by linarith
  have hp : 0 < Q := zero_lt_one.trans_le hQ
  have hb : 1 ≤ 128*C * Q^a := one_le_mul_of_one_le_of_one_le hC' (Real.one_le_rpow hQ ha.le)
  have hQn : Q^2 ≤ (Q^a)^N := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hQ
      (by rw [mul_comm]; exact ((div_lt_iff₀ ha).mp hN).le)
  have hCn : 128*C ≤ (128*C)^N := by simpa using pow_le_pow_right₀ hC' hn
  have hmax' : 16 * (C * Q^2) ≤ (128*C * Q^a)^N / 8 := by
    calc
      _ = 128*C * Q^2 / 8 := by ring
      _ ≤ _ := by rw [mul_pow]; gcongr
  have h := residue_lower hpos hdiff hd hd' hb
    (fun _ hs ↦ (slope_bound hd hd' hmax hs).trans hmax') hsign
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hp a)]
  rw [div_div, show 1024*C * Q^a = 8 * (128*C * Q^a) by ring]
  exact h

/-- One disk constant works at both levels and for both products. -/
lemma disk_bounds : ∃ C : ℝ, 1 ≤ C ∧
    (∀ q : ℕ, [NeZero q] → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ s : ℂ, ‖s-1‖ ≤ 1/2 → ‖single χ s‖ ≤ C * (q:ℝ)^2) ∧
    (∀ q r : ℕ, [NeZero q] → [NeZero r] → ∀ (χ : DirichletCharacter ℂ q)
      (ψ : DirichletCharacter ℂ r), χ ≠ 1 → ψ ≠ 1 → mix χ ψ ≠ 1 →
      ∀ s : ℂ, ‖s-1‖ ≤ 1/2 → ‖double χ ψ s‖ ≤ C * ((q*r : ℕ):ℝ)^2) := by
  obtain ⟨Z, hz⟩ := (isCompact_closedBall (1:ℂ) (1/2)).exists_bound_of_continuousOn
    diff_regZeta.continuous.continuousOn
  have hz₁ : 1 ≤ Z := by simpa using hz 1 (by simp)
  have hz₀ : 0 ≤ Z := by linarith
  have hb : ∀ s : ℂ, ‖s-1‖ ≤ 1/2 → ‖regZeta s‖ ≤ Z :=
    fun s hs ↦ hz s (mem_closedBall_iff_norm.mpr hs)
  refine ⟨64*Z, by linarith, ?_, ?_⟩
  · intro q hq χ hχ s hs
    have hq₁ : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    rw [single, norm_mul]
    calc
      _ ≤ Z * (4*q) := mul_le_mul (hb _ hs) (L_disk χ hχ hs) (norm_nonneg _) hz₀
      _ = 4*Z * (q:ℝ) := by ring
      _ ≤ _ := by gcongr <;> nlinarith
  · intro q r hq hr χ ψ hχ hψ hm s hs
    simp only [double, single, norm_mul]
    calc
      _ ≤ Z * (4*q) * ((4*r) * (4*((q*r:ℕ):ℝ))) := by
        gcongr
        · exact hb _ hs
        · exact L_disk χ hχ hs
        · exact L_disk ψ hψ hs
        · exact L_disk _ hm hs
      _ = _ := by push_cast; ring

end E970.Siegel
