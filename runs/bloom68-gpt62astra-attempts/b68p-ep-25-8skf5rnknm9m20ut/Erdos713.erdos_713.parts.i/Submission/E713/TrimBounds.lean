import Submission.E713.Interface
import Submission.E713.TrimFinite

/-! # The polylogarithmic cutoff and its cost under `Bdd32`

The number of high vertices is `o(n)` by handshaking. Applying the hereditary
incident-edge bound to this set makes the edge loss `o(n^(3/2))`, uniformly in
the choice of a `J`-free host at each order.
-/

namespace E713.TrimProof
open SimpleGraph Filter
noncomputable section

def factor (n : ℕ) : ℝ := Real.log (2 * (n : ℝ)) ^ 12

def cutoff (n : ℕ) : ℝ := Real.sqrt n * factor n

def trimmed (F : Hosts) : Hosts := fun n ↦ prune (F n) (cutoff n)

private lemma two_n_atTop : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) atTop atTop :=
  Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop

private lemma factor_atTop : Tendsto factor atTop atTop :=
  (tendsto_pow_atTop (n := 12) (by decide)).comp (Real.tendsto_log_atTop.comp two_n_atTop)

private lemma factor_le_rpow {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, factor n ≤ (n : ℝ) ^ δ := by
  have h := ((isLittleO_log_rpow_rpow_atTop 12 hδ).comp_tendsto two_n_atTop).bound
    (show 0 < ((2 : ℝ) ^ δ)⁻¹ by positivity)
  filter_upwards [h] with n hn
  change ‖Real.log (2 * (n : ℝ)) ^ (12 : ℝ)‖ ≤ ((2 : ℝ) ^ δ)⁻¹ * ‖(2 * (n : ℝ)) ^ δ‖ at hn
  rw [Real.rpow_ofNat _ 12,
    Real.norm_of_nonneg (by positivity : 0 ≤ Real.log (2 * (n : ℝ)) ^ 12),
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 * (n : ℝ)) ^ δ),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n),
    inv_mul_cancel_left₀ (by positivity : (2 : ℝ) ^ δ ≠ 0)] at hn
  exact hn

lemma trimmed_avoids {F : Hosts} (hf : Avoids F) : Avoids (trimmed F) :=
  fun n h ↦ hf n (h.trans (.of_le (prune_le _ _)))

lemma trimmed_fineDeg (F : Hosts) : FineDeg (trimmed F) := by
  intro δ hδ
  filter_upwards [factor_le_rpow hδ] with n hn
  intro v
  calc
    _ ≤ Real.sqrt n * factor n := prune_degree (F n) (d := cutoff n) (by unfold cutoff factor; positivity) v
    _ ≤ Real.sqrt n * (n : ℝ) ^ δ := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) hδ.le]

open Classical in
lemma edges_le_ext {n : ℕ} {G : SimpleGraph (Fin n)} (hf : J.Free G) :
    (G.edgeFinset.card : ℝ) ≤ extremalNumber n J :=
  Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hf)

open Classical in
private lemma high_small {F : Hosts} {C : ℝ} (hC : 0 < C)
    (hE : ∀ n : ℕ, ((F n).edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((high (F n) (cutoff n)).card : ℝ) ≤ η * n := by
  filter_upwards [factor_atTop.eventually_ge_atTop (2 * C / η), eventually_gt_atTop 0] with n hL hn
  let j : ℝ := (high (F n) (cutoff n)).card
  have hj : j * factor n ≤ 2 * C * n := by
    apply le_of_mul_le_mul_right (a := Real.sqrt n) _ (by positivity)
    calc
      _ = j * cutoff n := by unfold cutoff; ring
      _ ≤ 2 * (C * (n : ℝ) ^ ((3 : ℝ) / 2)) :=
        (high_card_mul (F n) (cutoff n)).trans (mul_le_mul_of_nonneg_left (hE n) (by norm_num))
      _ = _ := by rw [rpow_three_halves (Nat.cast_nonneg n)]; ring
  apply le_of_mul_le_mul_right (a := factor n) _ ((div_pos (by positivity) hη).trans_le hL)
  calc
    _ ≤ _ := hj
    _ ≤ (factor n * η) * n := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hL) (Nat.cast_nonneg _)
    _ = _ := by ring

open Classical in
/-- The actual edge loss is `o(n^(3/2))`, in epsilon form. -/
theorem cost_small {F : Hosts} (hb : Bdd32) (hf : Avoids F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((F n).edgeFinset.card : ℝ) - (trimmed F n).edgeFinset.card ≤
      ε * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨C, hC, bound⟩ := hb
  have hE (n : ℕ) := (edges_le_ext (hf n)).trans (bound n)
  let a := ε / (4 * C)
  have ha : 0 < a := by dsimp [a]; positivity
  filter_upwards [high_small hC hE (by norm_num : (0 : ℝ) < 1 / 2),
    high_small hC hE (sq_pos_of_pos ha)] with n hhalf hj
  let s := high (F n) (cutoff n)
  have half : 2 * s.card ≤ n := by
    change (s.card : ℝ) ≤ 1 / 2 * n at hhalf
    exact_mod_cast (show (2 : ℝ) * s.card ≤ n by linarith only [hhalf])
  have hroot : Real.sqrt s.card ≤ a * Real.sqrt n := calc
    _ ≤ Real.sqrt (a ^ 2 * n) := Real.sqrt_le_sqrt hj
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  calc
    _ = ((MildProof.incidentEdges (F n) s).card : ℝ) := cost_eq _ _
    _ ≤ 4 * C * n * Real.sqrt s.card := incident_bound (hf n) hC.le bound s half
    _ ≤ 4 * C * n * (a * Real.sqrt n) := mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = _ := by rw [rpow_three_halves (Nat.cast_nonneg n)]; dsimp [a]; field_simp

end
end E713.TrimProof
