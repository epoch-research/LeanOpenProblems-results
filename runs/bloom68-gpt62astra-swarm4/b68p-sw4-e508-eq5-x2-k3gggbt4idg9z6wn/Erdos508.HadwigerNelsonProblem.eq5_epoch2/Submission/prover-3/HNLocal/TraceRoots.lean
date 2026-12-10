import Submission.HNLocal.TraceMass

namespace HNLocal.Trace
open Set MeasureTheory Filter Metric Complex
open scoped ENNReal Topology symmDiff

/-- Simultaneously small masses arbitrarily near the root, in the essential sense. -/
def Sparse (C : Ink → Set ℂ) (p : ℂ) (T : Finset Ink) : Prop :=
  ∀ r > 0, ∀ δ > 0, 0 < volume (ball p r ∩ {x | ∑ i ∈ T, mass (C i) x < δ})

theorem sparse_empty (C : Ink → Set ℂ) (p : ℂ) : Sparse C p ∅ := by
  intro r hr δ hδ; simpa [hδ] using Metric.measure_ball_pos volume p hr

private noncomputable abbrev clip (S : Set ℂ) (p : ℂ) := S ∩ closedBall p 3
private noncomputable abbrev changes (S : Set ℂ) (x p : ℂ) :=
  ((fun z => x+z) ⁻¹' clip S p) ∆ ((fun z => p+z) ⁻¹' clip S p)
private noncomputable abbrev eps (n : ℕ) := ((2:ℝ)⁻¹)^n
private noncomputable abbrev epsE (n : ℕ) := ((2:ℝ≥0∞)⁻¹)^n

private lemma summable_errors {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : ℕ → Set α}
    (h : ∀ n, μ (E n) ≤ epsE n) : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n := by
  apply ae_eventually_notMem
  exact ne_top_of_le_ne_top (by simp [epsE]) (ENNReal.tsum_le_tsum h)

private theorem select_inputs {C : Ink → Set ℂ} (hm : ∀ i, MeasurableSet (C i))
    {p : ℂ} {T : Finset Ink} (hT : Sparse C p T) {W : ℂ → Prop} (hW : ∀ᵐ x, W x) :
    ∃ x : ℕ → ℂ, Tendsto x atTop (𝓝 p) ∧ (∀ n, W (x n)) ∧ (∀ n, dist (x n) p ≤ 1) ∧
    (∀ n, ∑ i ∈ T, mass (C i) (x n) < eps n / period) ∧
    (∀ n i, volume (changes (C i) (x n) p) ≤ epsE n) := by
  have hx (n : ℕ) : ∃ x, dist x p < eps n ∧ W x ∧
      (∑ i ∈ T, mass (C i) x) < eps n / period ∧ ∀ i, volume (changes (C i) x p) ≤ epsE n := by
    have hn : 0 < eps n := by positivity
    have hn' : 0 < epsE n := pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    have hh : ∀ᶠ x in 𝓝 p, ∀ i, volume (changes (C i) x p) ≤ epsE n :=
      eventually_all.mpr fun i => ENNReal.tendsto_nhds_zero.1
        (translate_symmDiff ((hm i).inter isClosed_closedBall.measurableSet)
        (ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono inter_subset_right)) p) _ hn'
    obtain ⟨r,hr,hrs⟩ := Metric.mem_nhds_iff.1 hh
    obtain ⟨x, ⟨hxr, hxδ⟩, hw⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (hT (min r (eps n)) (lt_min hr hn) (eps n / period) (div_pos hn Real.two_pi_pos)).ne' (ae_restrict_of_ae hW)
    rw [Metric.mem_ball] at hxr
    exact ⟨x, (lt_min_iff.mp hxr).2, hw, hxδ, hrs (Metric.mem_ball.mpr (lt_min_iff.mp hxr).1)⟩
  choose x hx hW' hs hv using hx
  refine ⟨x, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (hx n).le) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))), hW', ?_, hs, hv⟩
  exact fun n => (hx n).le.trans (pow_le_one₀ (by norm_num) (by norm_num))

private theorem in_clipBall {x p : ℂ} (hx : dist x p ≤ 1) (t s : ℝ) :
    x + (phase t + phase s) ∈ closedBall p 3 := by
  rw [dist_eq_norm] at hx
  rw [mem_closedBall_iff_norm, show x + (phase t + phase s) - p = (x-p) + (phase t + phase s) by ring]
  calc _ ≤ ‖x-p‖ + ‖phase t + phase s‖ := norm_add_le ..
       _ ≤ ‖x-p‖ + (‖phase t‖ + ‖phase s‖) := by gcongr; exact norm_add_le ..
       _ ≤ 3 := by simp; linarith

private theorem mass_limit_of_changes {S : Set ℂ} (hS : MeasurableSet S) {x : ℕ → ℂ} {p : ℂ}
    (hx : ∀ n, dist (x n) p ≤ 1) (hh : ∀ n, volume (changes S (x n) p) ≤ epsE n) :
    ∀ᵐ t : ℝ, Tendsto (fun n => mass S (x n + phase t)) atTop (𝓝 (mass S (p + phase t))) := by
  have hae := (phaseSum_qmp 0).ae (summable_errors hh)
  have hpair := Measure.ae_ae_of_ae_prod hae
  filter_upwards [hpair] with t ht
  simp_rw [mass_integral]
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n; exact ((measurable_const.indicator hS).comp (by fun_prop)).aestronglyMeasurable
  · exact integrable_const _
  · intro n; apply ae_of_all; intro s; by_cases h : x n + phase t + phase s ∈ S <;> simp [val,h]
  · filter_upwards [ae_restrict_of_ae ht] with s hs
    apply tendsto_const_nhds.congr'
    filter_upwards [hs] with n hn
    have h1 := in_clipBall (hx n) t s
    have h2 := in_clipBall (x := p) (p := p) (by simp) t s
    simp only [zero_add, changes, mem_symmDiff, mem_preimage, clip, mem_inter_iff, h1, h2, and_true] at hn
    by_cases h : p + (phase t + phase s) ∈ S <;> simp_all [val, add_assoc]

/-- Strong subsequential continuity along *any* sequence of centers approaching a root. -/
theorem trace_subseq {C : Ink → Set ℂ} (hm : ∀ i, MeasurableSet (C i))
    {p : ℂ} {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 p)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᵐ t : ℝ, ∀ i,
      Tendsto (fun n => mass (C i) (x (k n) + phase t)) atTop (𝓝 (mass (C i) (p + phase t))) := by
  have h (n : ℕ) : ∃ k ≥ n, dist (x k) p ≤ 1 ∧ ∀ i, volume (changes (C i) (x k) p) ≤ epsE n := by
    have hh : ∀ᶠ z in 𝓝 p, ∀ i, volume (changes (C i) z p) ≤ epsE n :=
      eventually_all.mpr fun i => ENNReal.tendsto_nhds_zero.1
        (translate_symmDiff ((hm i).inter isClosed_closedBall.measurableSet)
        (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_right)) p) _
        (pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
    exact ((eventually_ge_atTop n).and (((Metric.tendsto_nhds.mp hx 1 one_pos).mono (fun _ hn => hn.le)).and
      (hx.eventually hh))).exists
  choose k hkn hdist hvol using h
  exact ⟨k,tendsto_atTop_mono hkn tendsto_id, ae_all_iff.mpr (fun i =>
    mass_limit_of_changes (hm i) hdist (fun n => hvol n i))⟩

private theorem avoid_of_small {C : Ink → Set ℂ} (hm : ∀ i, MeasurableSet (C i)) {x : ℕ → ℂ} {T : Finset Ink}
    (hs : ∀ n, ∑ i ∈ T, mass (C i) (x n) < eps n / period) :
    ∀ᵐ t : ℝ, ∀ᶠ n in atTop, ∀ i ∈ T, x n + phase t ∉ C i := by
  apply ae_of_ae_angular (fun t => by rw [phase_periodic t])
  suffices h : ∀ i, ∀ᵐ t ∂angular, ∀ᶠ n in atTop, i ∈ T → x n + phase t ∉ C i by
    filter_upwards [ae_all_iff.2 h] with t ht; exact eventually_all.mpr ht
  intro i
  by_cases hi : i ∈ T
  · have hh (n : ℕ) : angular {t | x n + phase t ∈ C i} ≤ epsE n := by
      rw [angular_measure_eq (hm i), ← show ENNReal.ofReal (eps n) = epsE n by
        rw [ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
      apply ENNReal.ofReal_le_ofReal
      have h := Finset.single_le_sum (fun j (_ : j ∈ T) => mass_nonneg (C j) (x n)) hi
      nlinarith [(lt_div_iff₀ Real.two_pi_pos).1 (lt_of_le_of_lt h (hs n))]
    filter_upwards [summable_errors hh] with t ht; exact ht.mono fun n hn _ => hn
  · simp [hi]

/-- Pick typical centers approaching a prescribed root: all rim masses converge a.e. and
labels in a jointly sparse set eventually disappear at almost every angle. Extra conull
conditions on the selected centers may be imposed via `W`. -/
theorem roots {C : Ink → Set ℂ} (hm : ∀ i, MeasurableSet (C i)) {p : ℂ} {T : Finset Ink}
    (hT : Sparse C p T) {W : ℂ → Prop} (hW : ∀ᵐ x, W x) :
    ∃ x : ℕ → ℂ, Tendsto x atTop (𝓝 p) ∧ (∀ n, W (x n)) ∧
      (∀ᵐ t : ℝ, ∀ i, Tendsto (fun n => mass (C i) (x n + phase t)) atTop (𝓝 (mass (C i) (p + phase t)))) ∧
      (∀ᵐ t : ℝ, ∀ᶠ n in atTop, ∀ i ∈ T, x n + phase t ∉ C i) := by
  obtain ⟨x, hx, hw, h1, hs, hv⟩ := select_inputs hm hT hW
  exact ⟨x, hx, hw, ae_all_iff.mpr (fun i => mass_limit_of_changes (hm i) h1 (fun n => hv n i)), avoid_of_small hm hs⟩

/-- Along the chosen sequence an actual core label eventually belongs to the reduced list
at almost every nominal direction. -/
theorem actual_roots {C : Ink → Set ℂ} (hC : Core C) {p : ℂ} {T : Finset Ink} (hT : Sparse C p T) :
    ∃ x : ℕ → ℂ, Tendsto x atTop (𝓝 p) ∧
      ∀ᵐ t : ℝ, ∀ᶠ n in atTop, ∃ i ∈ lists C p t, i ∉ T ∧ x n + phase t ∈ C i := by
  obtain ⟨x,hx,hw,hl,ha⟩ := roots hC.meas hT (ae_rim_of_ae hC.cover)
  refine ⟨x,hx,?_⟩
  filter_upwards [ae_all_iff.mpr hw, hl, ha] with t ht hm havoid
  have h : ∀ᶠ n in atTop, ∀ i, x n + phase t ∈ C i → i ∈ lists C p t := by
    apply eventually_all.mpr; intro i
    by_cases hi : i ∈ lists C p t
    · simp [hi]
    · filter_upwards [(hm i).eventually_ne (mt mem_lists.mpr hi)] with n hn hc
      exact (hn (mass_zero_of_mem (hC.indep i) hc)).elim
  filter_upwards [h, havoid] with n hn hT'
  obtain ⟨i,hi⟩ := ht n
  exact ⟨i, hn i hi, fun hit => hT' i hit hi, hi⟩

end HNLocal.Trace
