import Submission.StageData

/-! The separation of consecutive periods gives uniform kernel estimates.
Neither lookahead nor a new clock budget is required here. -/

noncomputable section
namespace Erdos66.NearMean
open Filter Finset Topology Schedule
variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {pad : Bool}
variable (S : Ladder P a r F c pad)

/-- Ratio paid for one unfinished period. -/
def gap (j : ℕ) : ℝ := (S.B j:ℝ)/S.B (j+1)

private lemma sqrt_log_ge (j : ℕ) : (j:ℝ)+S.A ≤ Real.sqrt (S.L j) := by
  have h : (1:ℝ) ≤ (j:ℝ)+S.A := by exact_mod_cast (show 1 ≤ j+S.A by have := S.offset_ge; omega)
  exact (Real.le_sqrt_of_sq_le ((pow_le_pow_right₀ h (by decide : 2 ≤ 4)).trans (S.large j)))

private lemma sqrt_log_tendsto : Tendsto (fun j ↦ Real.sqrt (S.L j)) atTop atTop :=
  tendsto_atTop_mono (sqrt_log_ge S) (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma exp_sqrt_log_le (j : ℕ) : Real.exp (Real.sqrt (S.L j)) ≤ (S.B (j+1):ℝ)/S.B j := by
  have hk : 0 < (S.k j:ℝ) := by exact_mod_cast S.W.positive j
  have hk' : (S.k j:ℝ) ≤ (j:ℝ)+S.A := by exact_mod_cast (show S.k j ≤ j+S.A by have := S.money j; omega)
  have h : Real.sqrt (S.L j) ≤ S.L j / S.k j := (le_div_iff₀ hk).2 <| calc
    _ ≤ Real.sqrt (S.L j)*Real.sqrt (S.L j) := by gcongr; exact hk'.trans (sqrt_log_ge S j)
    _ = _ := Real.mul_self_sqrt (S.L_pos j).le
  have hg := (S.gain_current j).1
  rw [add_mul,one_mul,one_div_mul_eq_div] at hg
  have hn : 0 < (S.B (j+1):ℝ) := by exact_mod_cast S.B_pos _
  have hp : 0 < (S.B j:ℝ) := by exact_mod_cast S.B_pos _
  rw [← Real.exp_log (div_pos hn hp),Real.exp_le_exp,Real.log_div hn.ne' hp.ne']
  change _ ≤ S.L (j+1)-S.L j; linarith only [h,hg]

theorem tendsto_period_quotient : Tendsto (fun j ↦ (S.B (j+1):ℝ)/S.B j) atTop atTop :=
  tendsto_atTop_mono (exp_sqrt_log_le S) (Real.tendsto_exp_atTop.comp (sqrt_log_tendsto S))

theorem tendsto_gap : Tendsto (gap S) atTop (𝓝 0) := by
  change Tendsto (fun j ↦ (S.B j:ℝ)/S.B (j+1)) atTop (𝓝 0)
  simpa only [gap,Pi.inv_def,inv_div] using (tendsto_period_quotient S).inv_tendsto_atTop

private lemma log_le_half {u : ℝ} (hu : 0 < u) : Real.log u ≤ u/2 := by
  have h := Real.log_le_sub_one_of_pos (half_pos hu)
  rw [Real.log_div hu.ne' (by norm_num)] at h
  linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]

/-- No clipping at any sampling point above the next period. -/
theorem eventually_no_saturation : ∀ᶠ j in atTop, ∀ y : ℕ, S.B (j+1) ≤ y →
    Kernel.ρ y * S.boost j ≤ 1 := by
  have hh := ((Real.tendsto_exp_div_pow_atTop 2).comp (sqrt_log_tendsto S)).eventually_ge_atTop 2
  filter_upwards [hh] with j hj
  have hL : 0 < S.L j := S.L_pos _
  change 2 ≤ Real.exp (Real.sqrt (S.L j)) / (Real.sqrt (S.L j))^2 at hj
  rw [Real.sq_sqrt hL.le,le_div_iff₀ hL] at hj
  intro y hy
  have hB : 0 < (S.B j:ℝ) := by exact_mod_cast S.B_pos _
  let u := ((y:ℝ)+1)/S.B j
  have hu : 0 < u := by dsimp [u]; positivity
  have h₂ : 2*S.L j ≤ u := (hj.trans (exp_sqrt_log_le S j)).trans <| by
    dsimp only [u]; gcongr; exact_mod_cast (show S.B (j+1) ≤ y+1 by omega)
  have hl := log_le_half hu
  dsimp only [u] at hl
  rw [Real.log_div (by positivity) hB.ne'] at hl
  change Real.log ((y:ℝ)+1) - S.L j ≤ u/2 at hl
  have ht : Real.log ((y:ℝ)+1) ≤ u := by linarith only [h₂,hl]
  have hq : (S.boost j:ℝ)^2 ≤ S.B j := by
    exact_mod_cast (le_trans (Nat.le_mul_of_pos_left _ (S.B_pos _)) (S.boost_sq_le j))
  have hn : 0 ≤ Real.log ((y:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y])
  have hr := pow_le_pow_left₀ (Kernel.rho_nonneg y) (Kernel.rho_le y) 2
  rw [Real.sq_sqrt (by positivity)] at hr
  have hs : (Kernel.ρ y * S.boost j)^2 ≤ 1 := calc
    _ = Kernel.ρ y ^ 2 * (S.boost j:ℝ)^2 := mul_pow ..
    _ ≤ (Real.log ((y:ℝ)+1) / ((y:ℝ)+1)) * S.B j := mul_le_mul hr hq (sq_nonneg _) (by positivity)
    _ ≤ 1 := by
      dsimp only [u] at ht
      rw [div_mul_eq_mul_div,div_le_one (by positivity)]; exact (le_div_iff₀ hB).1 ht
  exact le_trans (le_abs_self _) ((sq_le_one_iff_abs_le_one _).1 hs)

/-- Select witnesses for failure to obtain uniformity over an entire shell. -/
private lemma eventually_all {T : ℕ → Type*} (d : ∀ j, T j) (Q : ∀ j, T j → Prop)
    (h : ∀ g : ∀ j, T j, ∀ᶠ j in atTop, Q j (g j)) : ∀ᶠ j in atTop, ∀ v, Q j v := by
  classical
  let g j := if e : ∃ v, ¬Q j v then e.choose else d j
  filter_upwards [h g] with j hj v
  by_contra hn
  have e : ∃ v, ¬Q j v := ⟨v,hn⟩
  exact e.choose_spec (by simpa only [g,dif_pos e] using hj)

/-- Uniform slow variation for two positions differing by at most twice the
period. Applies both inside a block and between a position and the sampling
anchor of a different position in the block. -/
theorem eventually_flat {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ j in atTop, ∀ x y : ℕ,
    S.B (j+1) ≤ x → S.B (j+1) ≤ y → x ≤ y+2*S.B j → y ≤ x+2*S.B j →
    (1-δ)*Kernel.ρ x ≤ Kernel.ρ y ∧ Kernel.ρ y ≤ (1+δ)*Kernel.ρ x := by
  let T j := {z : ℕ × ℕ // S.B (j+1) ≤ z.1 ∧ S.B (j+1) ≤ z.2 ∧
    z.1 ≤ z.2+2*S.B j ∧ z.2 ≤ z.1+2*S.B j}
  let d (j) : T j := ⟨(S.B (j+1),S.B (j+1)),le_rfl,le_rfl,Nat.le_add_right ..,Nat.le_add_right ..⟩
  let Q j (z : T j) := (1-δ)*Kernel.ρ z.1.1 ≤ Kernel.ρ z.1.2 ∧ Kernel.ρ z.1.2 ≤ (1+δ)*Kernel.ρ z.1.1
  suffices h : ∀ᶠ j in atTop, ∀ v, Q j v by
    filter_upwards [h] with j hj x y hx hy h₁ h₂ using hj ⟨(x,y),hx,hy,h₁,h₂⟩
  apply eventually_all d Q
  intro g
  let x j := (g j).1.1; let y j := (g j).1.2
  have hx : Tendsto x atTop atTop := tendsto_atTop_mono (fun j ↦
    (Nat.le_succ _).trans ((S.B_strict.id_le _).trans (g j).2.1)) tendsto_id
  have hy : Tendsto y atTop atTop := tendsto_atTop_mono (fun j ↦
    (Nat.le_succ _).trans ((S.B_strict.id_le _).trans (g j).2.2.1)) tendsto_id
  have hpos (j) : 0 < (x j:ℝ) := by exact_mod_cast (S.B_pos _).trans_le (g j).2.1
  have hratio : Tendsto (fun j ↦ (y j:ℝ)/x j) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ (show Tendsto (fun j ↦ 2 * gap S j) atTop (𝓝 0) by
      simpa using (tendsto_gap S).const_mul 2)
    intro j
    rw [Real.dist_eq,div_sub_one (hpos j).ne',abs_div,abs_of_pos (hpos j)]
    have hh : |(y j:ℝ)-x j| ≤ 2*S.B j := abs_sub_le_iff.2 ⟨by
      have : (y j:ℝ) ≤ x j+2*S.B j := by exact_mod_cast (g j).2.2.2.2
      linarith, by
      have : (x j:ℝ) ≤ y j+2*S.B j := by exact_mod_cast (g j).2.2.2.1
      linarith⟩
    rw [gap,← mul_div_assoc]; gcongr
    · exact_mod_cast S.B_pos _
    · exact (g j).2.1
  have hv := Kernel.rho_slow_variation hy hx hratio
  filter_upwards [hv.eventually_const_lt (show 1-δ < 1 by linarith),
    hv.eventually_lt_const (show 1 < 1+δ by linarith)] with j hl hu
  have hp := Kernel.rho_pos (Nat.cast_pos.mp (hpos j))
  exact ⟨(le_div_iff₀ hp).1 hl.le,(div_le_iff₀ hp).1 hu.le⟩

end Erdos66.NearMean
