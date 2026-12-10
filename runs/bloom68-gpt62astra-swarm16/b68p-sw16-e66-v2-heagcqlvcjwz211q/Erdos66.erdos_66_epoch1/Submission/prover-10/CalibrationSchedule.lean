import Submission.SlidingSchedule
import Submission.StreamCalibration

/-! # Uniform calibration for all recent input epochs on a sliding schedule -/
namespace Erdos66.CalibrationSchedule
open Filter Topology Erdos66.Sliding Erdos66.Stream Erdos66.StreamCal
variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

/-- Uniform tolerance at target `k`, for any summand in epochs `k−2050` to `k`. -/
noncomputable def eta (k : ℕ) : ℝ := 140000/(s.r k:ℝ)

theorem eta_pos (k : ℕ) : 0<eta s k := div_pos (by norm_num) (s.rpos k)

theorem eta_tendsto : Tendsto (eta s) atTop (𝓝 0) := by
  have hr : Tendsto (fun k ↦ (s.r k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp s.rank_tendsto
  change Tendsto (fun k ↦ 140000/(s.r k:ℝ)) _ _
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(140000:ℝ))).mul (tendsto_inv_atTop_zero.comp hr)

private theorem qpos (i : ℕ) : 0 < (s.Q i:ℝ) := by exact_mod_cast (by have := s.posQ i; omega : 0<s.Q i)

private theorem exp_L (i : ℕ) : Real.exp (s.L i) = s.Q i := Real.exp_log (qpos s i)

private theorem rank_span {i k : ℕ} (hik : i ≤ k) : s.r k ≤ s.r i+(k-i) := by
  induction k,hik using Nat.le_induction with
  | base => simp
  | succ k hik ih => have := s.rank_step k; omega

private theorem log_above (i : ℕ) : s.L (i+1) ≤ Real.exp (128*s.X i) := by
  have hr : (s.r i:ℝ) ≤ s.X i := s.rx i
  have hX1 : (1:ℝ) ≤ s.X i := le_trans (by exact_mod_cast s.posr i : (1:ℝ) ≤ s.r i) hr
  have hXr : s.X i * s.r i = s.L i := div_mul_cancel₀ _ (s.rpos i).ne'
  have hb : Real.log (s.B i) ≤ 64 * s.X i := (s.bound i).2
  have hs : s.L (i+1) ≤ s.X i * (s.X i+64) := by
    rw [s.Lstep]
    nlinarith [mul_le_mul_of_nonneg_left hr (s.Xpos i).le]
  have h1 := Real.add_one_le_exp (64*s.X i)
  have h2 : s.X i ≤ Real.exp (64*s.X i) := by linarith
  have h3 : s.X i+64 ≤ Real.exp (64*s.X i) := by linarith
  have h := mul_le_mul h2 h3 (by linarith) (Real.exp_nonneg _)
  rw [←Real.exp_add,show 64*s.X i+64*s.X i=128*s.X i by ring] at h
  exact hs.trans h

theorem eventually_recent_numeric (cut : ℕ) : ∀ᶠ k : ℕ in atTop,
    eta s k ≤ 1 ∧ ∀ i : ℕ, i ≤ k → k-i ≤ 2050 →
    cut ≤ i+1 ∧ s.lo i ≤ s.hi i ∧
    (s.Q (s.hi i):ℝ)*s.L (i+1) ≤ s.Q i ∧
    (s.Q (s.hi i):ℝ) ≤ eta s k*s.Q i ∧
    (∀ n : ℕ, s.Q k ≤ n → n ≤ s.Q (k+1) →
      (1-eta s k)*Real.log n ≤ s.L i) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp s.suffix_bounds
  filter_upwards [eventually_ge_atTop (a+cut+2050), s.rank_tendsto.eventually_ge_atTop 140000]
    with k hkk hrk
  have heta1 : eta s k ≤ 1 := (div_le_one (s.rpos k)).mpr (by exact_mod_cast hrk)
  refine ⟨heta1, ?_⟩
  intro i hik hki
  have hia : a ≤ i := by omega
  obtain ⟨hs,_,hlohi⟩ := ha i hia
  refine ⟨by omega,hlohi,?_,?_,?_⟩
  · have h := Real.exp_le_exp.mpr (show 128*s.X i+s.L (s.hi i) ≤ s.L i by linarith [s.Xpos i])
    rw [Real.exp_add, exp_L, exp_L] at h
    exact (mul_le_mul_of_nonneg_left (log_above s i) (qpos s _).le).trans (by rwa [mul_comm])
  · have hr : (s.r k:ℝ) ≤ s.r i + (2050:ℝ) := by
      exact_mod_cast ((rank_span s hik).trans (Nat.add_le_add_left hki _))
    have h1 : (s.r k:ℝ) ≤ 140000*Real.exp (1024*s.X i) := by
      have he := Real.add_one_le_exp (1024*s.X i)
      have hh : (s.r i:ℝ) ≤ s.X i := s.rx i
      linarith [s.Xpos i]
    have h2 := Real.exp_le_exp.mpr (show 1024*s.X i+s.L (s.hi i) ≤ s.L i by linarith only [hs])
    rw [Real.exp_add, exp_L, exp_L] at h2
    change _ ≤ 140000 / (s.r k:ℝ) * (s.Q i:ℝ)
    rw [div_mul_eq_mul_div,le_div_iff₀ (s.rpos k)]
    nlinarith only [mul_le_mul_of_nonneg_right h1 (qpos s (s.hi i)).le,
      mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 140000)]
  · intro n hnk hkn
    have hL1 : s.L k ≤ Real.log n := Real.log_le_log (qpos s _) (by exact_mod_cast hnk)
    have hL2 : Real.log n ≤ s.L (k+1) := Real.log_le_log ((qpos s _).trans_le (by exact_mod_cast hnk)) (by exact_mod_cast hkn)
    have hspan : (s.L k - s.L i) ≤ 2050*(64*s.X k) :=
      (s.span_upper hik).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hki) (by have := s.Xpos k; positivity))
    have hgap : s.L (k+1)-s.L i ≤ 131264 * s.X k := by
      have hb : Real.log (s.B k) ≤ 64*s.X k := (s.bound k).2
      rw [s.Lstep]; linarith only [hspan,hb]
    have hlow : eta s k * s.L k = 140000*s.X k := by dsimp [eta,Chain.X]; ring
    linarith [mul_le_mul_of_nonneg_left hL1 (eta_pos s k).le,s.Xpos k]

/-- Stream-configuration adapter. `hsq` is the elementary `p_j² ≤ B_j` in
each chart slot, and all three place identifications follow by simp for the
canonical augmented physical stream. -/
theorem scheduled_weight {arc : ℕ → ℝ} (hnn : ∀a, 0≤arc a) (hanti : Antitone arc)
    (hreg : Monotone fun a : ℕ ↦ (a:ℝ)*arc a) (harc : ∀a, (arc a)^2*((a:ℝ)+1)≤1)
    (C : Configuration) (prime : ℕ → ℕ) (cut : ℕ)
    (hB : ∀j,0<C.B j) (hsq : ∀j,prime j^2 ≤ C.B j)
    (hplace : ∀i, place C.B (i+1) = s.Q i)
    (hh : ∀i, C.hi (i+1)=s.hi i+1) (hl : ∀i, C.lo (i+1)=s.lo i+1) :
    ∀ᶠ k : ℕ in atTop, ∀ (i x n : ℕ), i ≤ k → k-i≤2050 → n∈C.cell (k+1) →
      x∈C.cell (i+1) → x≤n →
      (1-eta s k)*((boost C prime (i+1):ℝ)*arc x*Real.sqrt (Real.log n)) ≤ weight C arc prime cut (C.key (i+1) x) ∧
      weight C arc prime cut (C.key (i+1) x) ≤ (1+eta s k)*((boost C prime (i+1):ℝ)*arc x*Real.sqrt (Real.log n)) := by
  filter_upwards [eventually_recent_numeric s cut] with k hk
  intro i x n hik hki hn hx hxn
  obtain ⟨hcut,hband,hsep,hslow,hnear⟩ := hk.2 i hik hki
  have hchi : C.hi (i+1) ≤ i+1 := by
    rw [hh]
    exact Nat.add_le_add_right (Nat.sub_le ..) _
  apply weight_near C hnn hanti hreg harc hcut hB hchi hx hxn (eta_pos s k).le hk.1
  · have hpre := boost_sq_mul_prefix C (i+1) (by rw [hl,hh]; omega) (fun j _ ↦ hsq j)
    have hsq' : boost C prime (i+1)^2 ≤ place C.B (C.hi (i+1)) :=
      (Nat.le_mul_of_pos_right _ (place_pos hB _)).trans hpre
    rw [hh,hplace] at hsq'
    rw [hplace,hplace]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsq') (s.Lpos _).le).trans hsep
  · simpa [hh,hplace] using hslow
  · obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hn
    simp_rw [hplace] at h1 h2 ⊢
    exact hnear n h1 h2.le

end Erdos66.CalibrationSchedule
