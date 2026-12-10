import Submission.ScheduleAdapter

/-! # Numerical consequences of the epoch schedule for key-graph probability estimates -/
namespace Erdos66.Sliding.Chain
open Filter Topology
noncomputable section

variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

theorem one_le_X (i : ℕ) : 1 ≤ s.X i := (Nat.one_le_cast.mpr (s.posr i)).trans (s.rx i)

theorem L_ge_index (i : ℕ) : (i : ℝ) ≤ s.L i := by
  have h := s.span_lower (Nat.zero_le i)
  rw [Nat.sub_zero] at h
  have hle := mul_le_mul_of_nonneg_left (s.one_le_X 0) (Nat.cast_nonneg (α:=ℝ) i)
  linarith only [h, hle, s.Lpos 0]

theorem L_tendsto : Tendsto s.L atTop atTop := tendsto_atTop_mono s.L_ge_index tendsto_natCast_atTop_atTop

theorem X_div_L : Tendsto (fun i ↦ s.X i / s.L i) atTop (𝓝 0) := by
  have hr : Tendsto (fun i : ℕ ↦ (s.r i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp s.rank_tendsto)
  refine hr.congr' (.of_forall fun i ↦ ?_)
  dsimp [X]
  field_simp [(s.rpos i).ne',(s.Lpos i).ne',L]
  exact (div_self (s.Lpos i).ne').symm

theorem L_le_Xsq (i : ℕ) : s.L i ≤ s.X i ^ 2 := by
  have h : (s.r i:ℝ) ≤ s.X i := s.rx i
  have hr : s.X i * s.r i = s.L i := div_mul_cancel₀ _ (s.rpos i).ne'
  nlinarith only [hr, mul_le_mul_of_nonneg_left h (s.Xpos i).le]

theorem logL_le (i : ℕ) : Real.log (s.L i) ≤ 2 * Real.log (s.X i) :=
  (Real.log_le_log (s.Lpos _) (s.L_le_Xsq i)).trans_eq (by simp [Real.log_pow])

/-- Multiplying by an arbitrary rank-dependent finite cost is harmless, even when all
older epochs must be counted. One simply builds its square into the `F` ledger. -/
theorem overhead_tendsto_of_bounds {A : ℕ → ℝ} (hA0 : ∀ k, 0 ≤ A k)
    (hA : ∀ i, (A (s.r i))^2 ≤ s.X i) :
    Tendsto (fun i : ℕ ↦ (((i:ℝ)+1)*A (s.r i))/s.L i) atTop (𝓝 0) := by
  let g := fun x : ℝ ↦ x ^ (1/2:ℝ)
  have hlog : Tendsto (fun i : ℕ ↦ Real.log (s.X i) / g (s.X i)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp s.X_tendsto
  have hg : Tendsto (fun i : ℕ ↦ (g (s.X i))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp s.X_tendsto)
  have hup : Tendsto (fun i : ℕ ↦ 4 * (Real.log (s.X i) / g (s.X i)) + (2*|Real.log (s.L 0)| + 1) * (g (s.X i))⁻¹) atTop (𝓝 0) := by
    simpa using (hlog.const_mul 4).add (hg.const_mul (2*|Real.log (s.L 0)| + 1))
  refine squeeze_zero' (.of_forall fun i ↦ ?_) (.of_forall fun i ↦ ?_) hup
  · exact div_nonneg (mul_nonneg (by positivity) (hA0 _)) (s.Lpos _).le
  · have hX := s.Xpos i
    have hr := s.rpos i
    have hg' : 0 < g (s.X i) := Real.rpow_pos_of_pos hX _
    have hg2 : g (s.X i) * g (s.X i) = s.X i := by
      dsimp [g]; rw [← Real.rpow_add hX]; norm_num
    have ha : A (s.r i) ≤ g (s.X i) := by
      have hao : (A (s.r i))^2 ≤ s.X i := hA i
      nlinarith only [hao,hg2,sq_nonneg (A (s.r i) - g (s.X i)),hg',hA0 (s.r i)]
    have hLog : 0 ≤ Real.log (s.X i) := Real.log_nonneg (s.one_le_X i)
    have hplog : 0 ≤ 2 * Real.log (s.X i) + |Real.log (s.L 0)| := by positivity
    have hindex := s.index_bound i
    have r1 : (1:ℝ) ≤ s.r i := Nat.one_le_cast.mpr (s.posr i)
    have hindex' : (i:ℝ) ≤ (2 * s.r i) * (2*Real.log (s.X i) + |Real.log (s.L 0)|) := by
      apply le_trans hindex
      gcongr
      · exact sub_nonneg.mpr (Real.log_le_log (s.Lpos 0) (s.Lmono.monotone (Nat.zero_le _)))
      · linarith only [r1]
      · linarith only [s.logL_le i, neg_le_abs (Real.log (s.L 0))]
    have hL : s.X i * s.r i = s.L i := div_mul_cancel₀ _ hr.ne'
    apply (div_le_iff₀ (s.Lpos i)).mpr
    have hbase : (i:ℝ)+1 ≤ s.r i * (4*Real.log (s.X i) + 2*|Real.log (s.L 0)| + 1) := by
      linarith only [hindex',r1]
    calc
      ((i:ℝ)+1) * A (s.r i) ≤ (s.r i * (4*Real.log (s.X i) + 2*|Real.log (s.L 0)| + 1)) * g (s.X i) := by
        gcongr; exact hA0 _
      _ = (4 * (Real.log (s.X i) / g (s.X i)) + (2*|Real.log (s.L 0)| + 1) * (g (s.X i))⁻¹) * s.L i := by
        have hL2 : s.L i = (g (s.X i) * g (s.X i)) * s.r i := by rw [hg2,hL]
        rw [hL2]; field_simp [hg'.ne']; ring

theorem overhead_tendsto {A : ℕ → ℝ} (hA0 : ∀ k, 0 ≤ A k) (hA : ∀ k, (A k)^2 ≤ F k) :
    Tendsto (fun i : ℕ ↦ (((i:ℝ)+1)*A (s.r i))/s.L i) atTop (𝓝 0) :=
  s.overhead_tendsto_of_bounds hA0 fun i ↦ (hA _).trans (s.dom i)

theorem index_div_L : Tendsto (fun i : ℕ ↦ (i:ℝ) / s.L i) atTop (𝓝 0) := by
  have h0 := s.overhead_tendsto_of_bounds (A:=fun _ ↦ 1) (by simp) (fun i ↦ by simpa using s.one_le_X i)
  simp only [mul_one] at h0
  refine squeeze_zero' (.of_forall fun i ↦ div_nonneg (Nat.cast_nonneg _) (s.Lpos _).le) (.of_forall fun i ↦ ?_) h0
  exact div_le_div_of_nonneg_right (by linarith : (i:ℝ) ≤ i+1) (s.Lpos _).le

theorem log_end_le_exp : ∀ᶠ j : ℕ in atTop, s.L (j+1) ≤ Real.exp (4*s.X j) := by
  filter_upwards [s.X_tendsto.eventually_ge_atTop 64] with j h64
  have hL := s.L_le_Xsq j
  have h := (s.bound j).2
  change Real.log (s.B j) ≤ 64*s.X j at h
  have hX := s.Xpos j
  have hlin : 2*s.X j ≤ Real.exp (2*s.X j) := by linarith only [Real.add_one_le_exp (2*s.X j)]
  calc s.L (j+1) = _ := s.Lstep j
       _ ≤ (2*s.X j)^2 := by nlinarith only [hL,h,mul_nonneg hX.le (sub_nonneg.mpr h64)]
       _ ≤ Real.exp (2*s.X j)^2 := by gcongr
       _ = Real.exp (4*s.X j) := by rw [←Real.exp_nat_mul]; norm_num; ring_nf

/-- Exponential scale and integer moment for rare-event bounds in the big target epoch. -/
def ldRoot (j : ℕ) : ℝ := Real.exp (s.X j / (s.r j + 1))
def ldPower (j : ℕ) : ℕ := 4096 * (s.r j + 1)^2

theorem ldRoot_ge_one (j : ℕ) : 1 ≤ s.ldRoot j :=
  Real.one_le_exp <| div_nonneg (s.Xpos _).le (by positivity)

theorem ldPower_lower (j : ℕ) : (s.Q (j+1):ℝ)^32 ≤ s.ldRoot j ^ s.ldPower j := by
  rw [ldRoot, ← Real.exp_nat_mul]
  have hL : s.X j * s.r j = s.L j := div_mul_cancel₀ _ (s.rpos _).ne'
  have hx := s.Xpos j
  have hq := (s.bound j).2
  change Real.log ↑(s.B j) ≤ 64*s.X j at hq
  rw [←Real.log_le_iff_le_exp (pow_pos (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (s.posQ (j+1)))) 32),Real.log_pow]
  change (32 : ℕ) * s.L (j+1) ≤ _
  rw [s.Lstep]
  dsimp [ldPower]
  push_cast
  field_simp
  nlinarith only [hx, hq, hL, mul_le_mul_of_nonneg_right hq (s.rpos j).le,
    congrArg (fun z : ℝ ↦ z * s.r j) hL, mul_nonneg (s.rpos j).le hx.le, mul_nonneg (sq_nonneg (s.r j:ℝ)) hx.le]

/-- The nominal LD power leaves room for a polynomial union bound over targets and
shells, still summably small in epoch number. -/
theorem stage_risk_decay (j : ℕ) : (s.Q (j+1):ℝ)^31 / (s.ldRoot j ^ s.ldPower j) ≤ Real.exp (-(j:ℝ)) := by
  have hq : 0 < (s.Q (j+1):ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (s.posQ _))
  calc (s.Q (j+1):ℝ)^31 / (s.ldRoot j ^ s.ldPower j) ≤ (s.Q (j+1):ℝ)^31 / (s.Q (j+1):ℝ)^32 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (s.ldPower_lower j)
       _ = (s.Q (j+1):ℝ)⁻¹ := by field_simp
       _ = Real.exp (-(s.L (j+1))) := by rw [Real.exp_neg, L, Real.exp_log hq]
       _ ≤ _ := by
         apply Real.exp_le_exp.mpr; linarith only [s.L_ge_index (j+1), Nat.cast_add_one (R:=ℝ) j]

/-- A common LD scale works for all contributing near/far shells at target epoch `J`.
In the very early shells the opposite raw prefix determines the argument, so no
conditional-degree bound on that endpoint is required. -/
theorem common_slack : ∀ᶠ J : ℕ in atTop, ∀ j ≤ J, J ≤ j+1 →
    Real.log (s.ldRoot J) ≤ s.X j ∧ ∀ i ≤ j, i+1 ≤ s.lo j ∨ Real.log (s.ldRoot J) ≤ s.X i := by
  obtain ⟨M,hM⟩ := s.far_slack.exists_forall_of_atTop
  filter_upwards [s.near_band_stable, eventually_ge_atTop (M+2)] with J hh hJ j hj hJj
  have hj' : s.hi J ≤ j := by change J-2048 ≤ j; omega
  have hXj := (hh j hj' hj).2
  have hrj := s.rank_mono hj
  have hpos := s.Xpos j
  simp only [ldRoot, Real.log_exp]
  have hR : (1:ℝ) ≤ s.r J := Nat.one_le_cast.mpr (s.posr _)
  have hRj : (s.r j : ℝ) ≤ s.r J := Nat.cast_le.mpr hrj
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hXj, mul_le_mul_of_nonneg_left hR hpos.le]
  · intro i hi
    by_cases h : i+1 ≤ s.lo j
    · exact Or.inl h
    · right
      have hsv := (hM j (by omega) i (by omega) hi).1
      change 192 * s.X j / s.r j ≤ s.X i at hsv
      have hz := (div_le_iff₀ (s.rpos j)).mp hsv
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hz,hXj,mul_le_mul_of_nonneg_left hRj (s.Xpos i).le,s.Xpos i,hpos]

end
end Erdos66.Sliding.Chain
