import Submission.Core

/-! Tuning the third shell on a common sequence of scales. -/

noncomputable section

open Filter Set
open scoped Topology

namespace E97

private def trial (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private lemma trial_pos (n : ℕ) : 0 < trial n := by unfold trial; positivity

private lemma trial_lim : Tendsto trial atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private lemma beta_norm_pos {s : ℂ} (hs : s ≠ 1) : 0 < ‖beta s‖ := by
  apply norm_pos_iff.mpr
  intro hb
  exact hs (inv_eq_one.mp (sub_eq_zero.mp hb).symm)

section

variable {ι : Type} (P : Params ι)

private def h : ℂ := (P.g⁻¹) ^ 2

private lemma h_ne_zero : h P ≠ 0 := pow_ne_zero _ (inv_ne_zero P.gnz)

private def target : ℝ := kap P.u (h P) * smallS ^ 2

private def gain (e v : ℝ) : ℂ := circ P.u ‖beta P.g‖ (e * v)

private def residueAt (i : ι) (e y : ℝ) : ℝ :=
  res (h P) (gain P e (-P.x i) * gain P e y) e (target P)

private def cost (i : ι) (y : ℝ) : ℝ :=
  kap P.u P.g * (P.x i ^ 2 + y ^ 2) + kap P.u (h P) * (y - P.x i) ^ 2

private lemma gain_jet (C : CircRules) {e y : ℕ → ℝ} {v : ℝ} (hp : ∀ n, 0 < e n)
    (he : Tendsto e atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 v)) :
    Jet P.u e (fun n => gain P (e n) (y n)) v (kap P.u P.g * v ^ 2) :=
  C.jets P.unit (beta_norm_pos P.gone) hp he hy

/-- The limiting residue can be tested at fixed values of `y`, before choosing roots. -/
private lemma residueAt_lim (J : JetRules) (C : CircRules) (i : ι) (y : ℝ) :
    Tendsto (fun n => residueAt P i (trial n) y) atTop (𝓝 (target P - cost P i y)) := by
  have j₁ := gain_jet P C (y := fun _ => -P.x i) trial_pos trial_lim tendsto_const_nhds
  have j₂ := gain_jet P C (y := fun _ => y) trial_pos trial_lim tendsto_const_nhds
  have j := J.mul P.unit trial_pos trial_lim j₁ j₂
  rw [show target P - cost P i y = target P -
      (kap P.u P.g * (-P.x i) ^ 2 + kap P.u P.g * y ^ 2) -
      kap P.u (h P) * (-P.x i + y) ^ 2 by unfold cost; ring]
  exact J.residue P.unit (h_ne_zero P) P.hne P.alignH trial_pos trial_lim j

private lemma cost_strictMono (i : ι) : StrictMonoOn (cost P i) (Ici (P.x i)) := by
  intro a ha b hb hab
  change P.x i ≤ a at ha
  change P.x i ≤ b at hb
  have ha₀ := (P.xpos i).le.trans ha
  have hb₀ := (P.xpos i).le.trans hb
  apply add_lt_add
  · exact mul_lt_mul_of_pos_left (add_lt_add_right ((sq_lt_sq₀ ha₀ hb₀).mpr hab) _) P.kGpos
  · exact mul_lt_mul_of_pos_left
      ((sq_lt_sq₀ (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)).mpr (sub_lt_sub_right hab _)) P.kHpos

private lemma cost_target (i : ι) : cost P i (P.x i + P.z i) = target P := by
  unfold cost
  rw [add_sub_cancel_left]
  exact P.energy i

private lemma residueAt_continuous (C : CircRules) (i : ι) (e : ℝ) :
    Continuous (residueAt P i e) := by
  have cg : Continuous (gain P e) :=
    (C.cont P.u ‖beta P.g‖ (beta_norm_pos P.gone)).comp (continuous_const.mul continuous_id)
  let Z := fun y => gain P e (-P.x i) * gain P e y
  have cZ : Continuous Z := continuous_const.mul cg
  change Continuous (fun y => (Complex.normSq (h P - Z y) - (Complex.normSq (h P - 1) -
      2 * Complex.normSq (h P) * ‖beta (h P)‖ * target P * e ^ 2) * Complex.normSq (Z y)) /
      (2 * Complex.normSq (h P) * ‖beta (h P)‖ * e ^ 2))
  fun_prop

/-- Use finiteness only after fixing the desired accuracy, so one scale works for every label. -/
private lemma common_roots [Fintype ι] (J : JetRules) (C : CircRules) (n : ℕ) :
    ∃ k ≥ n, ∀ i : ι, ∃ y : ℝ,
      |y - (P.x i + P.z i)| ≤ trial n ∧ residueAt P i (trial k) y = 0 := by
  let y₀ (i : ι) := P.x i + P.z i
  let δ (i : ι) := min (P.z i / 2) (trial n)
  have hd i : 0 < δ i := lt_min (half_pos (P.zpos i)) (trial_pos n)
  have hl i : P.x i ≤ y₀ i - δ i := by
    dsimp only [y₀, δ]; linarith [min_le_left (P.z i / 2) (trial n), P.zpos i]
  have hc i : P.x i ≤ y₀ i := le_add_of_nonneg_right (P.zpos i).le
  have hr i : P.x i ≤ y₀ i + δ i := (hc i).trans (le_add_of_nonneg_right (hd i).le)
  have signs (i : ι) : ∀ᶠ k in atTop,
      0 < residueAt P i (trial k) (y₀ i - δ i) ∧ residueAt P i (trial k) (y₀ i + δ i) < 0 := by
    have hlow := cost_strictMono P i (a := y₀ i - δ i) (b := y₀ i) (hl i) (hc i) (by linarith [hd i])
    have hhigh := cost_strictMono P i (a := y₀ i) (b := y₀ i + δ i) (hc i) (hr i) (by linarith [hd i])
    have hmid : cost P i (y₀ i) = target P := cost_target P i
    rw [hmid] at hlow hhigh
    exact ((residueAt_lim P J C i _).eventually_const_lt (sub_pos.mpr hlow)).and
      ((residueAt_lim P J C i _).eventually_lt_const (sub_neg.mpr hhigh))
  obtain ⟨k, hkn, hk⟩ := ((eventually_ge_atTop n).and (eventually_all.mpr signs)).exists
  refine ⟨k, hkn, fun i => ?_⟩
  obtain ⟨hlo, hhi⟩ := hk i
  obtain ⟨y, hmem, hy⟩ := intermediate_value_Icc' (f := residueAt P i (trial k))
    (by linarith [hd i] : y₀ i - δ i ≤ y₀ i + δ i) (residueAt_continuous P C i _).continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hhi.le, hlo.le⟩)
  refine ⟨y, ?_, hy⟩
  have hd' : δ i ≤ trial n := min_le_right _ _
  change |y - y₀ i| ≤ trial n
  exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

end

private def shellSq (s : ℂ) (t K : ℝ) : ℝ :=
  Complex.normSq (s - 1) - 2 * Complex.normSq s * ‖beta s‖ * K * t ^ 2

/-- Since the denominator is positive, a root gives an exact shell equation. Its product
`Z` cannot vanish: that would make the equation read `normSq s = 0`. -/
private lemma shell_of_root {s Z : ℂ} {t K : ℝ} (hs : s ≠ 0) (hs₁ : s ≠ 1)
    (ht : 0 < t) (hr : res s Z t K = 0) :
    Z ≠ 0 ∧ ‖s / Z - 1‖ = Real.sqrt (shellSq s t K) := by
  have hd : 0 < 2 * Complex.normSq s * ‖beta s‖ * t ^ 2 :=
    mul_pos (mul_pos (mul_pos zero_lt_two (Complex.normSq_pos.mpr hs)) (beta_norm_pos hs₁))
      (sq_pos_of_pos ht)
  have heq : Complex.normSq (s - Z) = shellSq s t K * Complex.normSq Z :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp hr).resolve_right hd.ne')
  have hn : Z ≠ 0 := by
    rintro rfl
    exact hs (Complex.normSq_eq_zero.mp (by simpa using heq))
  refine ⟨hn, ?_⟩
  rw [show s / Z - 1 = (s - Z) / Z by rw [sub_div, div_self hn], Complex.norm_def,
    Complex.normSq_div, (div_eq_iff (Complex.normSq_pos.mpr hn).ne').mpr heq]

/-- Tune the two gain factors of every label at the same shrinking scales, with all three
shell equations holding exactly at each scale. -/
theorem exists_motion {ι : Type} [Fintype ι] (P : Params ι) (J : JetRules) (C : CircRules) :
    Nonempty (Motion P) := by
  classical
  choose k hk roots using common_roots P J C
  choose Y hY rY using roots
  let e (n : ℕ) := trial (k n)
  have hepos n : 0 < e n := trial_pos _
  have he : Tendsto e atTop (𝓝 0) := trial_lim.comp (tendsto_atTop_mono hk tendsto_id)
  have hy i : Tendsto (fun n => Y n i) atTop (𝓝 (P.x i + P.z i)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hY n i) trial_lim

  let a (i : ι) (n : ℕ) := gain P (e n) (-P.x i)
  let b (i : ι) (n : ℕ) := gain P (e n) (Y n i)
  let half (i : ι) (n : ℕ) := (P.g * a i n)⁻¹
  let full (i : ι) (n : ℕ) := P.g * b i n
  have root i n : a i n * b i n ≠ 0 ∧
      ‖h P / (a i n * b i n) - 1‖ = Real.sqrt (shellSq (h P) (e n) (target P)) :=
    shell_of_root (h_ne_zero P) P.hne (hepos n) (rY n i)
  have normH i n : half i n * P.g = (a i n)⁻¹ := by
    dsimp only [half]; rw [mul_inv_rev, inv_mul_cancel_right₀ P.gnz]
  have normF i n : full i n / P.g = b i n := mul_div_cancel_left₀ _ P.gnz

  refine ⟨{
    e := e, epos := hepos, elim0 := he
    H := half, F := full
    hnz := fun i n => inv_ne_zero (mul_ne_zero P.gnz (left_ne_zero_of_mul (root i n).1))
    fnz := fun i n => mul_ne_zero P.gnz (right_ne_zero_of_mul (root i n).1)
    jH := ?_, jF := ?_
    rhoA := fun _ => ‖P.g - 1‖, rhoC := fun _ => ‖P.g - 1‖
    rhoB := fun n => Real.sqrt (shellSq (h P) (e n) (target P))
    shellA := ?_, shellB := ?_, shellC := ?_ }⟩
  · intro i
    simp_rw [normH]
    have ja : Jet P.u e (a i) (-P.x i) (kap P.u P.g * (-P.x i) ^ 2) :=
      gain_jet P C (y := fun _ => -P.x i) hepos he tendsto_const_nhds
    simpa only [neg_neg, neg_sq] using J.inv P.unit hepos he ja
  · intro i
    simp_rw [normF]
    exact gain_jet P C hepos he (hy i)
  · intro i n
    exact C.shell P.gnz P.gone P.unit P.alignG _
  · intro i n
    have ratio : half i n / full i n = h P / (a i n * b i n) := by
      simp only [half, full, h, div_eq_mul_inv, mul_inv_rev, sq]
      ring
    rw [ratio]
    exact (root i n).2
  · intro i n
    rw [show (half i n)⁻¹ = P.g * a i n from inv_inv _]
    exact C.shell P.gnz P.gone P.unit P.alignG _

end E97
