import Submission.Proof66.Work66.Physical

/-! Boundary errors of virtual coordinate guards and of the pinned archive. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Scheduled
open Filter Topology

variable {cost : ℕ → ℕ} {G : Grid cost} {L : Layout}

/-- Every active slot sees a tag floor at most one epoch behind the current
one. Thus the sum of single-digit guard errors tends to zero. -/
theorem active_guard_le (h : Scheduled G L) (hS : ∀ s, L.J s ≤ (L.slot s).S) (i : ℕ) :
    (∑ s ∈ L.active i, 1 / ((L.slot s).S : ℝ)) ≤ 2 * (G.k i : ℝ) / (2:ℝ)^(G.r i) := by
  have hp (s : ℕ) (hs : s ∈ L.active i) : 1 / ((L.slot s).S : ℝ) ≤ 2/(2:ℝ)^(G.r i) := by
    have hb := (Finset.mem_Ico.mp hs).1
    rw [h.bot_eq] at hb
    change i-G.k i ≤ s at hb
    have hr := G.coverWindow i s i (by omega) (by omega)
    have hs' := hS s
    rw [h.tags_eq] at hs'
    change 2 ^ (G.r s) ≤ (L.slot s).S at hs'
    have hh : 2^(G.r i) ≤ 2*(L.slot s).S := calc
      _ ≤ 2^(G.r s + 1) := Nat.pow_le_pow_right (by decide) hr
      _ = 2*2^(G.r s) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hs'
    have hpos : (0 : ℝ) < (L.slot s).S := by exact_mod_cast (show 0 < (L.slot s).S from (by omega : 0<1).trans (L.slot s).hS)
    rw [div_le_div_iff₀ hpos (by positivity),one_mul]
    exact_mod_cast hh
  have hc : (L.active i).card = G.k i := by
    rw [Layout.active,Nat.card_Ico,h.bot_eq,G.index_sub_bottom]
  calc
    _ ≤ ∑ _s ∈ L.active i, 2/(2:ℝ)^(G.r i) := Finset.sum_le_sum hp
    _ = _ := by simp [hc]; ring

theorem active_guard_tendsto (h : Scheduled G L) (hS : ∀ s, L.J s ≤ (L.slot s).S) :
    Tendsto (fun i => ∑ s ∈ L.active i, 1 / ((L.slot s).S : ℝ)) atTop (𝓝 0) := by
  have hx := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (r:=(2:ℝ)⁻¹) (by norm_num) (by norm_num)).comp G.r_tendsto
  have hu : Tendsto (fun i => 2 * (G.r i : ℝ)/(2:ℝ)^(G.r i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,inv_pow,div_eq_mul_inv,mul_assoc,mul_zero] using hx.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => by positivity)
  intro i
  exact (active_guard_le h hS i).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast G.k_le i) (by positivity)) (by positivity))

/-- The tag modulus is eventually bounded by the index. This coarse estimate
is sufficient against the much larger pinned archive. -/
theorem tag_le_index_eventually (h : Scheduled G L) : ∀ᶠ i : ℕ in atTop, L.J i ≤ i := by
  filter_upwards [G.roomMajorant] with i hi
  have hcost := hi 0 (by omega)
  rw [h.tags_eq]
  change 2^(G.r i) ≤ i
  let a := 2^((G.r i+10)^2)+cost 0
  have ha1 : 1 ≤ a := by
    dsimp [a]
    have hh : (0:ℕ) < 2^((G.r i+10)^2) := by positivity
    omega
  calc
    _ ≤ 2^((G.r i+10)^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
    _ ≤ a := Nat.le_add_right _ _
    _ = a^1 := (pow_one a).symm
    _ ≤ a^10 := Nat.pow_le_pow_right ha1 (by decide)
    _ ≤ _ := hcost

/-- The fixed prefix granularity overwhelms the growing number of tags. -/
theorem tag_archive_tendsto (h : Scheduled G L) :
    Tendsto (fun i => (2:ℝ)*(L.J i : ℝ) / (L.D i : ℝ)) atTop (𝓝 0) := by
  have hU : Tendsto (fun i => (48:ℝ)/L.T i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop L.T_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU (Filter.Eventually.of_forall fun _ => by positivity)
  filter_upwards [L.T_tendsto.eventually_ge_atTop (1 : ℝ), tag_le_index_eventually h, h.archive_bounds] with i hT hJ hD
  have hDpos : (0:ℝ) < L.D i := by exact_mod_cast L.M_pos (L.bot i)
  have hTpos : 0 < L.T i := zero_lt_one.trans_le hT
  have hS : Real.sqrt (L.T i) ≤ Real.log (L.D i) := calc
    _ = (L.T i)^(1/2:ℝ) := Real.sqrt_eq_rpow _
    _ ≤ (L.T i)^(19/20:ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    _ ≤ _ := hD.1
  have hD' : (L.T i)^2 / 24 ≤ (L.D i : ℝ) := calc
    _ = (Real.sqrt (L.T i))^4 / (Nat.factorial 4 : ℝ) := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hTpos.le]; norm_num
    _ ≤ Real.exp (Real.sqrt (L.T i)) := Real.pow_div_factorial_le_exp (Real.sqrt (L.T i)) (Real.sqrt_nonneg _) 4
    _ ≤ Real.exp (Real.log (L.D i)) := Real.exp_le_exp.mpr hS
    _ = _ := Real.exp_log hDpos
  have hJ' : (L.J i : ℝ) ≤ L.T i := (by exact_mod_cast hJ : (L.J i : ℝ) ≤ i).trans (L.index_le_T i)
  rw [div_le_div_iff₀ hDpos hTpos]
  nlinarith [mul_le_mul_of_nonneg_right hJ' hTpos.le]

end E66.Scheduled
