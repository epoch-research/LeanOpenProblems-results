import Submission.VdcMesh

/-! Passing from the mesh parameters to a uniform power saving, including the
case of a very sparse grid where no differencing is needed. -/

noncomputable section
namespace E773.Vdc
open Finset Filter

private lemma mesh_params {A D : ℕ} {R U X j : ℝ} (hR : 0 < R) (hU : 1 ≤ U)
    (hu : U^(2*D+2*(A+1)) ≤ R) (hX : R/U^2 ≤ X) (hj : |j| ≤ R^A) :
    (U^2)^D ≤ X ∧ (U^2)^D * |j| ≤ X^(A+1) := by
  have hrx := (div_le_iff₀ (by positivity : 0 < U^2)).mp hX
  constructor
  · apply (mul_le_mul_iff_left₀ (by positivity : 0 < U^2)).mp
    rw [← pow_mul, ← pow_add]
    exact (pow_le_pow_right₀ hU (show 2*D+2 ≤ 2*D+2*(A+1) by omega)).trans (hu.trans hrx)
  · apply (mul_le_mul_iff_left₀ (by positivity : 0 < (U^2)^(A+1))).mp
    calc
      _ = U^(2*D+2*(A+1)) * |j| := by rw [pow_add U (2*D), pow_mul U 2, pow_mul U 2]; ring
      _ ≤ R * R^A := mul_le_mul hu hj (abs_nonneg _) hR.le
      _ = R^(A+1) := (pow_succ' R A).symm
      _ ≤ (X*U^2)^(A+1) := pow_le_pow_left₀ hR.le hrx _
      _ = _ := mul_pow _ _ _

private lemma sparse_mesh {R U X x j : ℝ} {n : ℕ} (hU : 10 ≤ U) (hu : U^2 ≤ R)
    (hX : 0 < X) (hs : X ≤ R/U^2) (hl : -4 ≤ x) (hr : x + n/X ≤ 4) :
    ‖∑ a ∈ range (n+1), E (j * Real.arctan (x + a/X))‖ ≤ R/U := by
  have u : 0 < U := by linarith
  have hh : 1 ≤ R/U^2 := (le_div_iff₀ (by positivity)).mpr (by simpa)
  have hn : (n:ℝ) ≤ 8*X := (div_le_iff₀ hX).mp (by linarith)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_E, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one]
  calc
    _ ≤ 9*(R/U^2) := by linarith
    _ ≤ U*(R/U^2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ = _ := by field_simp

private lemma save {K X U R : ℝ} (hK : 0 ≤ K) (hu : 2*K ≤ U) (hU : 0 < U)
    (hX : X ≤ 2*R) (hR : 0 ≤ R) : K * (X/U^2) ≤ R/U := by
  calc
    _ ≤ K * (2*R/U^2) := by gcongr
    _ = (2*K)*R/U^2 := by ring
    _ ≤ U*R/U^2 := by gcongr
    _ = _ := by field_simp

/-- Uniform cancellation on any grid in `[-4,4]` with spacing at least `1/(2R)`.
The frequency can be a real number of either sign. -/
theorem high_grid (A : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ R : ℕ in atTop,
      ∀ j : ℝ, (R:ℝ)^(1/4:ℝ) ≤ |j| → |j| ≤ (R:ℝ)^A →
      ∀ X : ℝ, 0 < X → X ≤ 2*R → ∀ x : ℝ, -4 ≤ x → ∀ n : ℕ, x + n/X ≤ 4 →
        ‖∑ a ∈ range (n+1), E (j * Real.arctan (x + a/X))‖ ≤ (R:ℝ)^(1-ε) := by
  obtain ⟨D, K, _, hk, ht⟩ := angle_mesh A
  let T := 2*D+2*(A+1)
  have ht0 : 0 < T := by unfold T; omega
  let ε : ℝ := (1/4) / (T:ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have hu : Tendsto (fun R : ℕ => (R:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  refine ⟨ε, he, ?_⟩
  filter_upwards [hu.eventually (eventually_ge_atTop (2*K)), eventually_ge_atTop (1:ℕ)] with R hu hr
  intro j hj hJ X hX hXR x hx n hn
  let U := (R:ℝ)^ε
  change 2*K ≤ U at hu
  have hu10 : 10 ≤ U := by linarith
  have u : 1 ≤ U := by linarith
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hr0 : (0:ℝ) < R := by linarith
  have hp : U^T = (R:ℝ)^(1/4:ℝ) := by
    unfold U ε
    rw [← Real.rpow_mul_natCast hr0.le, div_mul_cancel₀ _ (by positivity : (T:ℝ) ≠ 0)]
  have hp' : U^T ≤ R := by
    rw [hp]
    exact (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  rw [Real.rpow_sub hr0, Real.rpow_one]
  rcases le_total X ((R:ℝ)/U^2) with hs|hs
  · exact sparse_mesh hu10 ((pow_le_pow_right₀ u (show 2 ≤ T by unfold T; omega)).trans hp')
      hX hs hx hn
  obtain ⟨h1, h2⟩ := mesh_params hr0 u hp' hs hJ
  have h3 : (U^2)^D ≤ |j| := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ u (show 2*D ≤ T by unfold T; omega)).trans (hp.le.trans hj)
  have hK : K ≤ U^2 := le_trans (by linarith : K ≤ U) (le_self_pow₀ u (by decide))
  have hx1 : 1 ≤ X := (one_le_pow₀ (one_le_pow₀ u)).trans h1
  have hn' : x + ((n+1:ℕ):ℝ)/X ≤ 5 := by
    rw [Nat.cast_add, Nat.cast_one, add_div]
    linarith [div_le_one_of_le₀ hx1 hX.le]
  exact (ht hK h1 h3 h2 (by linarith) hn').trans
    (save (by linarith) hu (by linarith) hXR hr0.le)

end E773.Vdc
