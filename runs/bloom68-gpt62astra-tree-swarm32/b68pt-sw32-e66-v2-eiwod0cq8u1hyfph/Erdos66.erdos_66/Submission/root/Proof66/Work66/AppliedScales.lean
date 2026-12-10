import Submission.Proof66.Work66.Compare
import Submission.Proof66.Work66.TrueBudget
import Submission.Proof66.Work66.ScaleNumerics
import Submission.Proof66.Work66.VirtualBoundary

/-! Uniform schedule bounds, in the stage and cell API. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Scheduled
open Filter Finset Real
open scoped Topology
variable {cost : ℕ → ℕ} {G : Grid cost} {L : Layout}

theorem card_targets (h : Scheduled G L) : ∀ᶠ j in atTop, ((L.targets j).card : ℝ) ≤ exp (2 * L.t j) :=
  h.card_Ico_targets_le

theorem active_count (h : Scheduled G L) (i : ℕ) : (L.active i).card = G.k i := by
  simp [Layout.active,h.bot_eq,G.index_sub_bottom]

theorem branches16 (h : Scheduled G L) : ∀ᶠ j in atTop, (16:ℝ)^(L.active j).card ≤ L.t j := by
  filter_upwards [G.smallK] with j hk
  apply le_trans _ (L.index_le_T j)
  rw [h.active_count]
  exact_mod_cast show (16:ℕ)^(G.k j) ≤ j from calc
    _ = 2^(4*G.k j) := by rw [pow_mul]; norm_num
    _ ≤ 2^((G.k j+10)^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ ≤ j := hk.trans (G.r_le _)

theorem farIdx_archive (h : Scheduled G L) : ∀ᶠ j in atTop, ∀ i ∈ L.farIdx j,
    (L.t j)^(0.8:ℝ) ≤ Real.log (L.D i) := by
  filter_upwards [h.far_archive_lo,L.T_tendsto.eventually_ge_atTop 1] with j hj ht i hi
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
  exact (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (0.8:ℝ)≤(19/20:ℝ))).trans (hj i (by omega) (by omega))

theorem target_log_upper (h : Scheduled G L) : ∀ᶠ j in atTop, ∀ n ∈ L.targets j, log (n:ℝ) ≤ 2*L.t j := by
  filter_upwards [h.log_max_target] with j hj n hn
  obtain ⟨h1,h2⟩ := mem_Ico.mp hn
  have hnpos : 0 < n := (L.M_pos _).trans_le h1
  apply le_trans _ hj
  exact Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast h2.le)

/-- The raw cell quotient factor in the compressed target. -/
theorem target_cell_entropy (h : Scheduled G L) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop,
    ∀ i ∈ Layout.nearIdx j, log (((2 * L.N (j+1)) / L.M i + 1 : ℕ) : ℝ) ≤ ε * L.t j := by
  filter_upwards [h.target_range 4 (half_pos hε), L.T_tendsto.eventually_ge_atTop (Real.log 2 / (ε/2))] with j hj h0 i hi
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  have hij : i ≤ j := by omega
  have hji : j ≤ i+4 := by omega
  let A := 2 * L.N (j+1)
  have hr : L.N j ≤ A := (L.N_strictMono.monotone (show j ≤ j+1 by omega)).trans (by dsimp only [A]; omega)
  have hN := (hj i hij hji A hr le_rfl).2.2
  have hMA : L.M i ≤ A := (L.M_strictMono.monotone (by omega : i ≤ j+4)).trans hr
  have hM : (0:ℝ)<L.M i := by exact_mod_cast L.M_pos i
  have hA : (0:ℝ)<A := by exact_mod_cast (L.M_pos i).trans_le hMA
  have qpos : (0:ℝ)<(A:ℝ) / L.M i := by positivity
  have hq : 1 ≤ (A:ℝ)/L.M i := (one_le_div hM).mpr (by exact_mod_cast hMA)
  have he := (div_le_iff₀ (half_pos hε)).mp h0
  change log ((A/L.M i+1:ℕ):ℝ) ≤ _
  calc
    _ ≤ log (2*((A:ℝ) / L.M i)) := by
      apply Real.log_le_log (by exact_mod_cast Nat.succ_pos _)
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hq,Nat.cast_div_le (m:=A) (n:=L.M i) (α:=ℝ)]
    _ = log 2 + log (A:ℝ) - L.T i := by
      rw [Real.log_mul (by norm_num) qpos.ne', Real.log_div hA.ne' hM.ne']
      dsimp [Layout.T]; ring
    _ ≤ _ := by change _ ≤ ε * L.T j; linarith only [he,hN]

end E66.Scheduled
