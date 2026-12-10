import Submission.Regular.Basic
import Submission.Radial.Match

/-! # Measurable pixel colorings with vanishing local unit-step error

Only the Borel rounding of sites is integrated in space. The original coloring is
read at finitely many moved centers and need not be measurable.
-/

namespace Erdos508.Radial

/-- Moving the origin of a frame to `x` turns its pair readout into the single
oriented displacement `y - x`. -/
theorem mass_pair_eq_matchMean {k : ℕ} (M : PoseMean) (c : ℂ → Fin k) (x y : ℂ) :
    M.mass (fun q => if c (move x q).1 = c (move y q).1 then (1 : ℝ) else 0) =
      matchMean M c (y - x) := by
  let g (q : Frame) : ℝ := if c q.1 = c (move (y - x) q).1 then 1 else 0
  have hg : UB g := ⟨1, fun q => by dsimp [g]; split <;> simp⟩
  calc
    _ = M.mass (fun q => g (move x q)) := by
      apply congrArg M.mass
      funext q
      have he : (move (y - x) (move x q)).1 = (move y q).1 := by dsimp [move]; ring
      simp only [g, he]
    _ = _ := M.mass_move x hg

end Erdos508.Radial

namespace Erdos508.Regular
noncomputable section
open MeasureTheory Set Filter Topology Radial

private def pairHit (c : Coloring) (a : ℂ × ℂ) (q : Frame) : ℝ :=
  if c (move a.1 q).1 = c (move a.2 q).1 then 1 else 0

private theorem exists_small_pair_mass (M : PoseMean) (c : Coloring)
    (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : ℂ × ℂ, |dist a.1 a.2 - 1| < δ → M.mass (pairHit c a) < ε := by
  obtain ⟨K, hK, hmean⟩ := exists_match_profile M c
  have h₁ : K 1 = 0 := by
    have e := hmean 1 one_ne_zero
    rw [norm_one] at e
    rw [← e, matchMean]
    calc
      _ = M.mass (fun _ => 0) := by
        apply congrArg M.mass
        funext q
        have hd : dist q.1 (move 1 q).1 = 1 := by
          simpa [move, dist_eq_norm'] using (mem_sphere_zero_iff_norm.mp q.2.property)
        exact if_neg (hc _ _ hd)
      _ = 0 := M.mass_const 0
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp (hK.continuousAt (x := 1)) ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  rintro ⟨x, y⟩ hxy
  change |dist x y - 1| < min δ 1 at hxy
  have hne : y - x ≠ 0 := by
    intro h
    have := hxy.trans_le (min_le_right _ _)
    simp [sub_eq_zero.mp h] at this
  change M.mass (fun q => if c (move x q).1 = c (move y q).1 then (1 : ℝ) else 0) < ε
  rw [mass_pair_eq_matchMean, hmean _ hne, ← dist_eq_norm']
  have h := hsmall (x := dist x y) (by rw [Real.dist_eq]; exact hxy.trans_le (min_le_left _ _))
  rw [Real.dist_eq, h₁, sub_zero] at h
  exact (le_abs_self _).trans_lt h

/-- Resolve overlapping balls by giving the most recently inserted ball priority. -/
private theorem round_cover (t : Finset ℂ) (r : ℝ) :
    ∃ s : SimpleFunc ℂ ℂ, ∀ x, (∃ y ∈ t, x ∈ Metric.ball y r) → dist (s x) x < r := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨SimpleFunc.const _ 0, by simp⟩
  | insert i t _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨SimpleFunc.piecewise (Metric.ball i r) Metric.isOpen_ball.measurableSet
      (SimpleFunc.const _ i) s, ?_⟩
    intro x hx
    rw [SimpleFunc.piecewise_apply]
    by_cases hi : x ∈ Metric.ball i r
    · simpa only [if_pos hi, SimpleFunc.const_apply, dist_comm i x] using Metric.mem_ball.mp hi
    · rw [if_neg hi]
      apply hs
      simpa only [Finset.exists_mem_insert, hi, false_or] using hx

/-- The rounding has finite range and Borel fibers, and has a single default value
outside the compact window. -/
private theorem round_compact {S : Set ℂ} (hS : IsCompact S) {r : ℝ} (hr : 0 < r) :
    ∃ s : SimpleFunc ℂ ℂ, (∀ x ∈ S, dist (s x) x < r) ∧ (∀ x ∉ S, s x = 0) := by
  classical
  obtain ⟨t, -, ht, hcover⟩ := hS.finite_cover_balls hr
  obtain ⟨s, hs⟩ := round_cover ht.toFinset r
  refine ⟨SimpleFunc.piecewise S hS.measurableSet s (SimpleFunc.const _ 0), ?_, ?_⟩
  · intro x hx
    rw [SimpleFunc.piecewise_apply, if_pos hx]
    apply hs
    simpa using hcover hx
  · intro x hx
    rw [SimpleFunc.piecewise_apply, if_neg hx, SimpleFunc.const_apply]

private abbrev window (n : ℕ) := Metric.closedBall (0 : ℂ) (n + 1 : ℝ)

private theorem rounded_near_unit {n : ℕ} {r : ℝ} {s : SimpleFunc ℂ ℂ}
    (hs : ∀ z ∈ window (n + 1), dist (s z) z < r) {x d : ℂ} (hx : x ∈ window n) (hd : ‖d‖ = 1) :
    |dist (s x) (s (x + d)) - 1| < 2 * r := by
  have hx' := mem_closedBall_zero_iff.mp hx
  have h₁ := hs x (mem_closedBall_zero_iff.mpr (by push_cast; linarith))
  have h₂ := hs (x + d) (mem_closedBall_zero_iff.mpr (by
    push_cast; linarith [norm_add_le x d]))
  have he : dist x (x + d) = 1 := by simpa [dist_eq_norm'] using hd
  have h := dist_dist_dist_le (s x) (s (x + d)) x (x + d)
  rw [Real.dist_eq, he] at h
  linarith

/-- A spatial readout of a finite partition integrates with weights given by the
volumes of its fibers. There is no measurability hypothesis on `g`. -/
private theorem integral_readout {X A : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (s : SimpleFunc X A) (g : A → ℝ) :
    (∫ x, g (s x) ∂μ) = ∑ a ∈ s.range, μ.real (s ⁻¹' {a}) * g a := by
  classical
  let F (a : A) := (s ⁻¹' {a}).indicator (fun _ => g a)
  have he (x : X) : (∑ a ∈ s.range, F a x) = g (s x) := by
    simp [F, Set.indicator, s.mem_range_self]
  calc
    _ = ∫ x, ∑ a ∈ s.range, F a x ∂μ := integral_congr_ae (.of_forall fun x => (he x).symm)
    _ = ∑ a ∈ s.range, ∫ x, F a x ∂μ := integral_finsetSum _ fun a _ =>
      (integrable_const (g a)).indicator (s.measurableSet_preimage _)
    _ = _ := by simp only [F, integral_indicator (s.measurableSet_preimage _), setIntegral_const,
      smul_eq_mul]

private theorem mass_weighted_sum {A : Type*} (M : PoseMean) (t : Finset A)
    (w : A → ℝ) (F : A → Frame → ℝ) (hF : ∀ a, UB (F a)) :
    UB (fun q => ∑ a ∈ t, w a * F a q) ∧
      M.mass (fun q => ∑ a ∈ t, w a * F a q) = ∑ a ∈ t, w a * M.mass (F a) := by
  classical
  have hb (a : A) : UB (fun q => w a * F a q) := by
    obtain ⟨C, hC⟩ := hF a
    exact ⟨‖w a‖ * C, fun q => (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hC q) (norm_nonneg _))⟩
  have hs (u : Finset A) : UB (fun q => ∑ a ∈ u, w a * F a q) := by
    choose C hC using hb
    exact ⟨∑ a ∈ u, C a, fun q => (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hC a q)⟩
  refine ⟨hs t, ?_⟩
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, M.mass_const]
  | insert a t ha ih => simp only [Finset.sum_insert ha, M.mass_add (hb a) (hs t), M.mass_mul _ (hF a), ih]

/-- Interchange the two averages only for a *finite* spatial readout. In
particular the scalar weights in the frame sum do not depend on the frame. -/
private theorem mass_integral_readout {X A : Type*} [MeasurableSpace X] (M : PoseMean)
    (μ : Measure X) [IsFiniteMeasure μ] (s : SimpleFunc X A) (F : A → Frame → ℝ)
    (hF : ∀ a, UB (F a)) :
    UB (fun q => ∫ x, F (s x) q ∂μ) ∧
      M.mass (fun q => ∫ x, F (s x) q ∂μ) = ∫ x, M.mass (F (s x)) ∂μ := by
  have e := funext (fun q => integral_readout μ s (fun a => F a q))
  rw [e, integral_readout μ s (fun a => M.mass (F a))]
  exact mass_weighted_sum M _ _ _ hF

/-- Center pairs indexed by a starting site and a step. -/
private def endpoints {A : Type*} (s : SimpleFunc ℂ A) : SimpleFunc (ℂ × ℂ) (A × A) :=
  (s.comp Prod.fst measurable_fst).pair (s.comp (fun z : ℂ × ℂ => z.1 + z.2)
    (measurable_fst.add measurable_snd))

private theorem exists_window_coloring (M : PoseMean) (c : Coloring)
    (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y) (R : Rim) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ f : SimpleFunc ℂ Name, R.err f n < η := by
  let μ := (volume : Measure ℂ).restrict (window n)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  let ν := μ.prod R.law
  let L := ν.real univ
  have hL : 0 < L + 1 := by have : 0 ≤ L := measureReal_nonneg; linarith
  let ε := η / (L + 1)
  have hε : 0 < ε := div_pos hη hL
  have hbudget : L * ε < η := by
    rw [show L * ε = L * η / (L + 1) by dsimp [ε]; ring, div_lt_iff₀ hL]
    linarith
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_pair_mass M c hc hε
  obtain ⟨s, hs, -⟩ := round_compact (S := window (n + 1)) (isCompact_closedBall _ _) (half_pos hδ)
  let a := endpoints s
  have hF (z : ℂ × ℂ) : UB (pairHit c z) := ⟨1, fun q => by dsimp [pairHit]; split <;> simp⟩
  obtain ⟨hub, he⟩ := mass_integral_readout M ν a (pairHit c) hF
  have hmean : (∫ z, M.mass (pairHit c (a z)) ∂ν) ≤ L * ε := by
    calc
      _ ≤ ∫ _ : ℂ × ℂ, ε ∂ν := by
        apply integral_mono_ae (a.map (fun z => M.mass (pairHit c z))).integrable_of_isFiniteMeasure
          (integrable_const ε)
        have hx : ∀ᵐ z ∂ν, z.1 ∈ window n := Measure.quasiMeasurePreserving_fst.tendsto_ae
          (ae_restrict_mem Metric.isClosed_closedBall.measurableSet)
        have hd : ∀ᵐ z ∂ν, ‖z.2‖ = 1 := Measure.quasiMeasurePreserving_snd.tendsto_ae R.unit_ae
        filter_upwards [hx, hd] with z hzx hzd
        apply (hsmall (a z) _).le
        change |dist (s z.1) (s (z.1 + z.2)) - 1| < δ
        simpa only [two_mul, add_halves] using rounded_near_unit hs hzx hzd
      _ = _ := integral_const ε
  obtain ⟨q, hq⟩ : ∃ q, (∫ z, pairHit c (a z) q ∂ν) < η := by
    by_contra! h
    have hm := M.mass_mono (f := fun _ => η) ⟨‖η‖, fun _ => le_rfl⟩ hub h
    rw [M.mass_const, he] at hm
    exact hbudget.not_ge (hm.trans hmean)
  refine ⟨s.map (fun x => c (move x q).1), ?_⟩
  let k := a.map (fun z => pairHit c z q)
  have hi : Integrable k ν := k.integrable_of_isFiniteMeasure
  exact (integral_prod k hi).symm.trans_lt hq

private theorem err_mono (R : Rim) (f : SimpleFunc ℂ Name) : Monotone (R.err f) := by
  intro N n hN
  let μ := (volume : Measure ℂ).restrict (window n)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  let k := (endpoints f).map (fun a => if a.1 = a.2 then (1 : ℝ) else 0)
  have hi : Integrable k (μ.prod R.law) := k.integrable_of_isFiniteMeasure
  apply setIntegral_mono_set hi.integral_prod_left
  · refine .of_forall fun x => integral_nonneg fun d => ?_
    change 0 ≤ if f x = f (x + d) then (1 : ℝ) else 0
    positivity
  · have hsub : window N ⊆ window n := Metric.closedBall_subset_closedBall
        (by exact_mod_cast Nat.succ_le_succ hN)
    exact .of_forall fun _ hx => hsub hx

/-- Every (not necessarily measurable) proper five-coloring gives measurable
colorings whose unit-step errors tend to zero on every fixed window. -/
theorem exists_measurable_pixels (c : Coloring) (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y)
    (R : Rim) : ∃ f : ℕ → Coloring, (∀ n, Measurable (f n)) ∧
      ∀ N, Tendsto (fun n => R.err (f n) N) atTop (𝓝 0) := by
  obtain ⟨M⟩ := nonempty_poseMean
  have h (n : ℕ) := exists_window_coloring M c hc R n (η := 1 / ((n : ℝ) + 1)) (by positivity)
  choose f hf using h
  refine ⟨fun n => f n, fun n => (f n).measurable, fun N => ?_⟩
  refine squeeze_zero' ?_ ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  · refine .of_forall fun n => ?_
    unfold Rim.err
    exact integral_nonneg fun x => integral_nonneg fun d => by positivity
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact (err_mono R (f n) hn).trans (hf n).le

end
end Erdos508.Regular
