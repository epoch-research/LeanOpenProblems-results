import Submission.SlidingSchedule

/-! # Near epoch pairs, suffix errors, and the natural mixed-radix prefix convention -/
namespace Erdos66.Sliding.Chain

open Filter Topology Finset
noncomputable section
variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

/-- Insert the initial calibration prefix as an always-unconstrained physical radix. -/
def augB : ℕ → ℕ
  | 0 => s.Q 0
  | i+1 => s.B i

theorem aug_pos (j : ℕ) : 1 < s.augB j := by cases j <;> first | exact s.posQ _ | exact s.posB _

@[simp] theorem prod_aug (i : ℕ) : ∏ j ∈ range (i+1), s.augB j = s.Q i := by
  induction i with
  | zero => simp [augB]
  | succ i ih => rw [prod_range_succ, ih, s.step]; rfl

theorem log_period_ratio : ∀ᶠ i : ℕ in atTop,
    (s.Q (s.hi i):ℝ) / s.Q i ≤ Real.exp (-(1024*s.X i)) := by
  filter_upwards [s.suffix_bounds] with i hi
  have h₁ : 0 < (s.Q (s.hi i):ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (s.posQ _))
  have h₂ : 0 < (s.Q i:ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (s.posQ _))
  rw [←Real.log_le_iff_le_exp (div_pos h₁ h₂), Real.log_div h₁.ne' h₂.ne']
  change s.L (s.hi i) - s.L i ≤ _
  linarith only [hi.1]

theorem period_ratio_tendsto : Tendsto (fun i ↦ (s.Q (s.hi i):ℝ) / s.Q i) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun i ↦ by positivity)) s.log_period_ratio
  apply Real.tendsto_exp_atBot.comp
  exact tendsto_neg_atTop_atBot.comp (s.X_tendsto.const_mul_atTop (by norm_num : (0:ℝ)<1024))

theorem epoch_mono : Monotone s.epoch := by
  intro a b hab
  exact Nat.findGreatest_mono (P:=fun i ↦ s.Q i ≤ a) (Q:=fun i ↦ s.Q i ≤ b)
    (fun i hi ↦ hi.trans hab) hab

/-- At any sum target, the larger summand's epoch is the target epoch or the preceding epoch. -/
theorem adjacent_large {a b n : ℕ} (hab : a ≤ b) (hn : a+b=n) (hb : s.Q 0 ≤ b) :
    s.epoch b ≤ s.epoch n ∧ s.epoch n ≤ s.epoch b + 1 := by
  refine ⟨s.epoch_mono (by omega),?_⟩
  by_contra! hfar
  have hn' : s.Q 0 ≤ n := by omega
  have hl := s.Qmono.monotone (show s.epoch b+2 ≤ s.epoch n by omega)
  have hb' := (s.epoch_bounds hb).2
  have := (s.epoch_bounds hn').1
  have h2 : s.Q (s.epoch b + 1) * 2 ≤ s.Q (s.epoch b+2) := by
    rw [s.step (s.epoch b+1)]; gcongr; exact s.posB _
  omega

/-- A fixed list of at most `4098` epoch pairs covers the near contributors with the
smaller summand first. -/
def nearList (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range 2) ×ˢ (range 2049)).image (fun z ↦ (s.epoch n - z.1 - z.2, s.epoch n - z.1))

theorem card_nearList_le (n : ℕ) : (s.nearList n).card ≤ 4098 := by
  unfold nearList
  refine card_image_le.trans_eq ?_
  simp

theorem mem_nearList {a b n : ℕ} (hab : a ≤ b) (hn : a+b=n) (hb : s.Q 0 ≤ b)
    (hnear : s.hi (s.epoch b) ≤ s.epoch a) : (s.epoch a,s.epoch b) ∈ s.nearList n := by
  refine mem_image.mpr ⟨(s.epoch n - s.epoch b, s.epoch b - s.epoch a),?_,?_⟩
  · have := s.adjacent_large hab hn hb
    change s.epoch b - 2048 ≤ s.epoch a at hnear
    simp; omega
  · have := s.epoch_mono hab
    have := s.epoch_mono (show b ≤ n by omega)
    simp; omega

theorem near_period_le {a b : ℕ} (ha : s.Q 0 ≤ a) (hnear : s.hi (s.epoch b) ≤ s.epoch a) :
    s.Q (s.hi (s.epoch b)) ≤ a := (s.Qmono.monotone hnear).trans (s.epoch_bounds ha).1

/-- Uniform small boundary proportion for the larger summand's period on the near rows. -/
theorem eventually_suffix_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, a ≤ b → a+b=n →
      (s.Q (s.hi (s.epoch b)):ℝ)/n ≤ ε := by
  obtain ⟨M,hM⟩ := ((s.period_ratio_tendsto.eventually_lt_const he).filter_mono (le_refl _)).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (2*s.Q M), eventually_ge_atTop (2*s.Q 0)] with n h1 h2 a b hab hs
  have h0 : s.Q 0 ≤ b := by omega
  have hb : M ≤ s.epoch b := Nat.le_findGreatest ((s.prefix_lt_index _).le.trans (by omega : s.Q M ≤ b)) (by omega : s.Q M ≤ b)
  have hx := hM _ hb
  have hq : s.Q (s.epoch b) ≤ n := (s.epoch_bounds h0).1.trans (by omega)
  apply le_trans _ hx.le
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (s.posQ _))) (Nat.cast_le.mpr hq)

/-- Ranks of all structured digits in a near pair differ from the large summand's rank
by at most one. -/
theorem near_band_stable : ∀ᶠ j : ℕ in atTop, ∀ i, s.hi j ≤ i → i ≤ j →
    (∀ h, s.lo i ≤ h → h ≤ j → s.r j ≤ s.r h+1 ∧ s.r h ≤ s.r j) ∧
    s.X j ≤ 2*s.X i := by
  have hx : Tendsto s.hi atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b+2048)] with n hn
    change b ≤ n-2048; omega
  obtain ⟨M, hM⟩ := s.prefix_bounds.exists_forall_of_atTop
  filter_upwards [s.suffix_bounds,hx.eventually_ge_atTop M,s.rank_tendsto.eventually_ge_atTop 262146] with j hh hm hr i hi hij
  have hL : s.X j * s.r j = s.L j := div_mul_cancel₀ _ (s.rpos j).ne'
  have hr' : (262146:ℝ) ≤ s.r j := by exact_mod_cast hr
  have hjx := s.Xpos j
  have hl : s.L j ≤ 2*s.L i := by
    have h₁ := s.Lmono.monotone hi
    have h₂ := hh.2.1
    linarith only [h₁,h₂,hL, mul_nonneg hjx.le (sub_nonneg.mpr hr'), hjx]
  have hX : s.X j ≤ 2*s.X i := by
    unfold X
    rw [← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg zero_le_two (s.Lpos _).le) hl (s.rpos i) (Nat.cast_le.mpr (s.rank_mono hij))
  refine ⟨?_,hX⟩
  intro h hlo hhi
  have hLlo : s.X j ≤ s.L h := by
    have hli := (hM i (hm.trans hi)).1
    have hm' := s.Lmono.monotone hlo
    linarith only [hli,hX,hm',s.Xpos i]
  exact ⟨s.slowly hLlo,s.rank_mono hhi⟩

end
end Erdos66.Sliding.Chain
