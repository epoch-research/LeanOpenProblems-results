import Submission.NonFano.StarSepUnion

/-! # Scaling of separation errors

Writing `t = √n`, all six errors are bounded by `(B+1) M⁶/t + M⁴ δ`,
where `W = richMass G (B+1) ≤ δ n²` and `M` depends only on `K,z`.
In particular the coefficient multiplying the tail is independent of `B`.
-/
namespace NonFano.StarTest
open Finset

/-- One constant controlling `Δ/√n`, `n²/Z`, and `n*atomCap`. -/
noncomputable def sepScale (K z : ℝ) : ℝ :=
  max (max 1 K) (max (1/z) ((max 1 K)^2/z))

theorem one_le_sepScale (K z : ℝ) : 1 ≤ sepScale K z :=
  (le_max_left ..).trans (le_max_left ..)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sqCodegMass_le_scaled (B : ℕ) {t M δ : ℝ} (hn : (Fintype.card V : ℝ) = t^2)
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hD : (G.maxDegree : ℝ) ≤ M*t)
    (hW : (richMass G (B+1) : ℝ) ≤ δ*t^4) :
    sqCodegMass G ≤ ((B : ℝ)+1)*M^2*t^4 + M*δ*t^5 := by
  have hZ : Z G ≤ M^2*t^4 := calc
    _ ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ)^2 := sep_Z_le G
    _ ≤ t^2 * (M*t)^2 := by rw [hn]; gcongr
    _ = _ := by ring
  calc
    _ ≤ _ := sqCodegMass_le G B
    _ ≤ ((B : ℝ)+1)*(M^2*t^4) + (M*t)*(δ*t^4) := by gcongr
    _ = _ := by ring

omit [DecidableEq V] in
private theorem sep_scale_bounds {K z t : ℝ} (hz : 0 < z) (ht : 0 < t)
    (hn : (Fintype.card V : ℝ) = t^2) (hD : (G.maxDegree : ℝ) ≤ K*t)
    (hZ : z*(Fintype.card V : ℝ)^2 ≤ Z G) :
    (G.maxDegree : ℝ) ≤ sepScale K z * t ∧ atomCap G ≤ sepScale K z / t^2 ∧
      1 / Z G ≤ sepScale K z / t^4 := by
  let A := max 1 K
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hD' : (G.maxDegree : ℝ) ≤ A*t := hD.trans (mul_le_mul_of_nonneg_right (le_max_right ..) ht.le)
  have hzt : z*t^4 ≤ Z G := by rw [hn] at hZ; convert hZ using 1; ring
  have hzpos : 0 < z*t^4 := by positivity
  refine ⟨hD'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) ht.le), ?_, ?_⟩
  · calc
      atomCap G ≤ (A*t)^2/(z*t^4) := div_le_div₀ (sq_nonneg _)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hD' 2) hzpos hzt
      _ = (A^2/z)/t^2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (sq_nonneg _)
  · calc
      1/Z G ≤ 1/(z*t^4) := one_div_le_one_div_of_le hzpos hzt
      _ = (1/z)/t^4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (by positivity)

/-- Numeric domination of all local rates at order `n=t²`. Only the tail
coefficient (and not the cutoff) survives as the order grows. -/
theorem sepRatesLE_of_scale (B : ℕ) {M t δ : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t) (hδ : 0 ≤ δ)
    (hn : (Fintype.card V : ℝ) = t^2) (hD : (G.maxDegree : ℝ) ≤ M*t)
    (hC : atomCap G ≤ M/t^2) (hI : 1/Z G ≤ M/t^4) (hW : (richMass G (B+1) : ℝ) ≤ δ*t^4) :
    SepRatesLE G B (((B : ℝ)+1)*M^6/t + M^4*δ) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hC0 := atomCap_nonneg G
  have hZ0 := Z_nonneg G
  have hS0 := sqCodegMass_nonneg G
  have hS := sqCodegMass_le_scaled G B hn ht0.le hM0.le hD hW
  have small (k : ℕ) (hk : k ≤ 6) : M^k/t ≤ ((B : ℝ)+1)*M^6/t + M^4*δ := by
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply div_le_div_of_nonneg_right _ ht0.le
    exact (pow_le_pow_right₀ hM hk).trans (le_mul_of_one_le_left (by positivity) (by simp))
  constructor
  · calc
      _ ≤ t^2 * (M/t^2)^2 := by rw [hn]; gcongr
      _ = M^2/t^2 := by field_simp
      _ ≤ M^2/t := div_le_div_of_nonneg_left (sq_nonneg _) ht0 (by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht)])
      _ ≤ _ := small 2 (by decide)
  · calc
      _ ≤ t^2 * (M*t) * (M/t^2)^2 := by rw [hn]; gcongr
      _ = M^3/t := by field_simp
      _ ≤ _ := small 3 (by decide)
  · calc
      _ = (Fintype.card V : ℝ) * G.maxDegree * (1/Z G) := by ring
      _ ≤ t^2 * (M*t) * (M/t^4) := by rw [hn]; gcongr
      _ = M^2/t := by field_simp
      _ ≤ _ := small 2 (by decide)
  · calc
      _ = ((B : ℝ) * Fintype.card V * G.maxDegree + richMass G (B+1)) * (1/Z G) := by ring
      _ ≤ ((B : ℝ)*t^2*(M*t) + δ*t^4) * (M/t^4) := by rw [hn]; gcongr
      _ = (B : ℝ)*M^2/t + M*δ := by field_simp
      _ ≤ _ := by
        apply add_le_add
        · apply div_le_div_of_nonneg_right _ ht0.le
          exact mul_le_mul (by linarith) (pow_le_pow_right₀ hM (by decide : 2 ≤ 6)) (sq_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hM (by decide : 1 ≤ 4)) hδ
  · have hsum : (∑ v : V, (G.degree v : ℝ)^3) ≤ t^2*(M*t)^3 := calc
      _ ≤ ∑ _ : V, (M*t)^3 := sum_le_sum fun v _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
        ((show (G.degree v : ℝ) ≤ G.maxDegree by exact_mod_cast G.degree_le_maxDegree v).trans hD) 3
      _ = _ := by simp [hn]
    calc
      _ ≤ (t^2*(M*t)^3) * (M/t^2)^3 := by gcongr
      _ = M^6/t := by field_simp
      _ ≤ _ := small 6 le_rfl
  · calc
      _ = atomCap G * G.maxDegree * (1/Z G) * sqCodegMass G := by ring
      _ ≤ (M/t^2) * (M*t) * (M/t^4) * (((B : ℝ)+1)*M^2*t^4 + M*δ*t^5) := by gcongr
      _ = ((B : ℝ)+1)*M^5/t + M^4*δ := by field_simp
      _ ≤ _ := by gcongr; decide

/-- Direct finite error estimate. In particular the tail tolerance `δ` can
be fixed *before* its cutoff `B` is known. -/
theorem prob_not_separated_le_scaled (r b B : ℕ) {K z δ : ℝ} (hz : 0 < z) (hδ : 0 ≤ δ)
    (hn : 1 ≤ Fintype.card V) (hD : (G.maxDegree : ℝ) ≤ K * Real.sqrt (Fintype.card V))
    (hZ : z*(Fintype.card V : ℝ)^2 ≤ Z G)
    (hW : (richMass G (B+1) : ℝ) ≤ δ*(Fintype.card V : ℝ)^2) :
    prob G (fun a : Sample r b V => ¬Separated G a) ≤ (Fintype.card (SepTest r b) : ℝ) *
      (((B : ℝ)+1)*(sepScale K z)^6 / Real.sqrt (Fintype.card V) + (sepScale K z)^4*δ) := by
  let t := Real.sqrt (Fintype.card V)
  have hn' : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have ht : 1 ≤ t := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).2 (by simpa using hn')
  have he : (Fintype.card V : ℝ) = t^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  obtain ⟨hd,hc,hi⟩ := sep_scale_bounds G hz (zero_lt_one.trans_le ht) he hD hZ
  apply prob_not_separated_le_of_rates G r b ((show 0 < z*(Fintype.card V : ℝ)^2 by positivity).trans_le hZ)
  apply sepRatesLE_of_scale G B (one_le_sepScale K z) ht hδ he hd hc hi
  rw [he] at hW; convert hW using 1; ring

end NonFano.StarTest
