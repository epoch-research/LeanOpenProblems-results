import Submission.Core

/-! Diagonal tuning of the third common circle using second jets and the intermediate value theorem. -/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate

namespace E97
namespace MotionTuning

private theorem beta_pos {g : ℂ} (hg : g ≠ 1) : 0 < ‖beta g‖ := by
  apply norm_pos_iff.mpr
  intro h
  have he : g⁻¹ = 1 := (sub_eq_zero.mp h).symm
  exact hg (inv_eq_one.mp he)

variable {ι : Type} (P : Params ι)

private def t (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
private lemma tpos (n : ℕ) : 0 < t n := by unfold t; positivity
private lemma tlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private def kg := kap P.u P.g
private def h := (P.g⁻¹)^2
private def kh := kap P.u (h P)
private def k := kh P * smallS^2
private def d := ‖beta P.g‖
private def G (i : ι) (e : ℝ) := circ P.u (d P) (e * (-P.x i))
private def F (y e : ℝ) := circ P.u (d P) (e*y)
private def eqn (i : ι) (e y : ℝ) := res (h P) (G P i e * F P y e) e (k P)
private def cost (i : ι) (y : ℝ) := kg P * (P.x i ^ 2 + y ^ 2) + kh P * (y - P.x i)^2

private lemma eqn_tendsto (J : JetRules) (C : CircRules) (i : ι) (y : ℝ) :
    Tendsto (fun n => eqn P i (t n) y) atTop (𝓝 (k P - cost P i y)) := by
  have jG := C.jets (e := t) (y := fun _ => -(P.x i)) P.unit (beta_pos P.gone) tpos tlim tendsto_const_nhds
  have jF := C.jets (e := t) (y := fun _ => y) P.unit (beta_pos P.gone) tpos tlim tendsto_const_nhds
  have h0 : h P ≠ 0 := pow_ne_zero _ (inv_ne_zero P.gnz)
  have jGF := J.mul P.unit tpos tlim jG jF
  have rr := J.residue (K := k P) P.unit h0 P.hne P.alignH tpos tlim jGF
  convert rr using 2
  · rfl
  · dsimp [cost, kg, kh, kap]; ring

private lemma cost_inc (i : ι) : StrictMonoOn (cost P i) (Set.Ici (P.x i)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  unfold cost
  have ha' : 0 ≤ a := (P.xpos i).le.trans ha
  apply add_lt_add
  · apply mul_lt_mul_of_pos_left _ P.kGpos
    nlinarith [sq_nonneg (b-a), mul_pos (sub_pos.mpr hab) (by linarith : 0 < a+b)]
  · apply mul_lt_mul_of_pos_left _ P.kHpos
    nlinarith [mul_pos (sub_pos.mpr hab) (by linarith : 0 < a+b-2*P.x i)]

private lemma cost_target (i : ι) : cost P i (P.x i + P.z i) = k P := by
  unfold cost; rw [add_sub_cancel_left]; exact P.energy i

private lemma eqn_continuous (C : CircRules) (i : ι) (e : ℝ) : Continuous (eqn P i e) := by
  have cf : Continuous (fun y => F P y e) := (C.cont P.u (d P) (beta_pos P.gone)).comp (continuous_const.mul continuous_id)
  let Z := fun y => G P i e * F P y e
  have cZ : Continuous Z := continuous_const.mul cf
  change Continuous (fun y => (Complex.normSq (h P - Z y) - (Complex.normSq (h P - 1) -
    2 * Complex.normSq (h P) * ‖beta (h P)‖ * k P * e ^ 2) * Complex.normSq (Z y)) /
    (2 * Complex.normSq (h P) * ‖beta (h P)‖ * e ^ 2))
  fun_prop

private lemma findRoot [Finite ι] (J : JetRules) (C : CircRules) (n : ℕ) :
    ∃ m ≥ n, ∀ i : ι, ∃ y, |y - (P.x i + P.z i)| ≤ t n ∧ eqn P i (t m) y = 0 := by
  let y0 := fun i => P.x i + P.z i
  let delta := fun i => min (t n) (P.z i/2)
  have hd i : 0 < delta i := lt_min (tpos _) (half_pos (P.zpos i))
  have hl i : P.x i ≤ y0 i - delta i := by
    dsimp [y0, delta]; linarith [min_le_right (t n) (P.z i/2), P.zpos i]
  have hh i : P.x i ≤ y0 i := by dsimp [y0]; linarith [P.zpos i]
  have hr i : P.x i ≤ y0 i + delta i := le_trans (hh _) (by linarith [hd i])
  have sign (i : ι) : ∀ᶠ m in atTop, 0 < eqn P i (t m) (y0 i-delta i) ∧ eqn P i (t m) (y0 i+delta i) < 0 := by
    have clo := cost_inc P i (a := y0 i - delta i) (b := y0 i) (hl i) (hh i) (by linarith [hd i])
    have chi := cost_inc P i (a := y0 i) (b := y0 i + delta i) (hh i) (hr i) (by linarith [hd i])
    have hc : cost P i (y0 i) = k P := cost_target P i
    exact ((eqn_tendsto P J C i _).eventually_const_lt (by linarith : 0 < k P - cost P i (y0 i - delta i))).and
      ((eqn_tendsto P J C i _).eventually_lt_const (by linarith : k P - cost P i (y0 i + delta i) < 0))
  obtain ⟨m, hmn, hm⟩ := ((eventually_ge_atTop n).and (eventually_all.mpr sign)).exists
  refine ⟨m, hmn, fun i => ?_⟩
  obtain ⟨hl', hr'⟩ := hm i
  obtain ⟨y, hmem, hy⟩ := intermediate_value_Icc' (f := eqn P i (t m))
    (by linarith [hd i] : y0 i - delta i ≤ y0 i + delta i) (eqn_continuous P C i _).continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hr'.le, hl'.le⟩)
  refine ⟨y, ?_,hy⟩
  have hd' : delta i ≤ t n := min_le_left _ _
  change |y - y0 i| ≤ t n
  exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma res_eq_shell {h Z : ℂ} {t K : ℝ} (hh : h ≠ 0) (hn : h ≠ 1) (hz : Z ≠ 0)
    (ht : 0 < t) (hr : res h Z t K = 0) :
    ‖h / Z - 1‖ = Real.sqrt (Complex.normSq (h-1) - 2 * Complex.normSq h * ‖beta h‖ * K * t^2) := by
  have ha := (beta_pos hn).ne'
  have hb : Complex.normSq h ≠ 0 := mt Complex.normSq_eq_zero.mp hh
  have hc : (2 * Complex.normSq h * ‖beta h‖ * t^2) ≠ 0 := by positivity
  have he := (div_eq_zero_iff.mp hr).resolve_right hc
  rw [← Real.sqrt_sq (norm_nonneg (h/Z - 1)), Complex.sq_norm]; congr 1
  rw [show h / Z - 1 = (h-Z)/Z by field_simp, Complex.normSq_div]
  apply (div_eq_iff (mt Complex.normSq_eq_zero.mp hz)).2
  exact sub_eq_zero.mp he

/-- Tune the gain circles independently at a common sequence of parameter values. -/
protected theorem motion_of_rules [Finite ι] (J : JetRules) (C : CircRules) : Nonempty (Motion P) := by
  classical
  choose m hm bound using findRoot P J C
  choose Y hY rY using bound
  let e := fun n => t (m n)
  have hmTo : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have he : Tendsto e atTop (𝓝 0) := tlim.comp hmTo
  have hepos n : 0 < e n := tpos (m n)
  have hy i : Tendsto (fun n => Y n i) atTop (𝓝 (P.x i + P.z i)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => hY n i) tlim
  have jG i : Jet P.u e (fun n => G P i (e n)) (-P.x i) (kg P * (-P.x i)^2) :=
    C.jets P.unit (beta_pos P.gone) hepos he tendsto_const_nhds
  have jF i : Jet P.u e (fun n => F P (Y n i) (e n)) (P.x i + P.z i) (kg P * (P.x i + P.z i)^2) :=
    C.jets P.unit (beta_pos P.gone) hepos he (hy i)
  have hn : ∀ᶠ n in atTop, ∀ i, G P i (e n) ≠ 0 ∧ F P (Y n i) (e n) ≠ 0 := by
    apply eventually_all.mpr; intro i
    exact ((J.lim P.unit hepos he (jG i)).eventually_ne one_ne_zero).and
      ((J.lim P.unit hepos he (jF i)).eventually_ne one_ne_zero)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  let s := fun n : ℕ => N+n
  have hs : Tendsto s atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id
  have nG i n := (hN (s n) (Nat.le_add_right _ _) i).1
  have nF i n := (hN (s n) (Nat.le_add_right _ _) i).2
  let half := fun i n => (P.g * G P i (e (s n)))⁻¹
  let full := fun i n => P.g * F P (Y (s n) i) (e (s n))
  have hh i n : half i n ≠ 0 := inv_ne_zero (mul_ne_zero P.gnz (nG i n))
  have hf i n : full i n ≠ 0 := mul_ne_zero P.gnz (nF i n)
  have normG i n : half i n * P.g = (G P i (e (s n)))⁻¹ := by
    dsimp [half]; field_simp [P.gnz,nG i n]
  have normF i n : full i n / P.g = F P (Y (s n) i) (e (s n)) := by
    dsimp [full]; field_simp [P.gnz]
  refine ⟨{ e := fun n => e (s n), epos := fun n => hepos _, elim0 := he.comp hs
            H := half, F := full, hnz := hh, fnz := hf
            jH := ?_, jF := ?_
            rhoA := fun _ => ‖P.g - 1‖, rhoC := fun _ => ‖P.g - 1‖
            rhoB := fun n => Real.sqrt (Complex.normSq (h P-1) - 2*Complex.normSq (h P)*‖beta (h P)‖ * k P * (e (s n))^2)
            shellA := ?_, shellB := ?_, shellC := ?_ }⟩
  · intro i; simp_rw [normG]
    have hj : Jet P.u (fun n => e (s n)) (fun n => G P i (e (s n))) (-P.x i) (kg P * (-P.x i)^2) :=
      ⟨(jG i).tan.comp hs, (jG i).nor.comp hs⟩
    have hi := J.inv P.unit (fun n => hepos (s n)) (he.comp hs) hj
    simpa only [kg, neg_neg, neg_sq] using hi
  · intro i; simp_rw [normF]; exact ⟨(jF i).tan.comp hs,(jF i).nor.comp hs⟩
  · intro i n; exact C.shell P.gnz P.gone P.unit P.alignG _
  · intro i n
    have eq : half i n / full i n = h P / (G P i (e (s n)) * F P (Y (s n) i) (e (s n))) := by
      dsimp [half,full,h]; field_simp [P.gnz,nG i n,nF i n]
    rw [eq]
    exact res_eq_shell (pow_ne_zero _ (inv_ne_zero P.gnz)) P.hne (mul_ne_zero (nG i n) (nF i n))
      (hepos _) (rY (s n) i)
  · intro i n; change ‖(P.g * G P i (e (s n)))⁻¹⁻¹ - 1‖ = _
    rw [inv_inv]; exact C.shell P.gnz P.gone P.unit P.alignG _

end MotionTuning
end E97
