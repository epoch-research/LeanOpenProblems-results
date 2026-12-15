import Submission.JetSampling

/-!
# Testing the jet limit by local resampling

Scan with a continuous pulse supported strictly inside the admissible region. The
incidence defect in the extra label disappears in the limit. The new stationary laws
therefore satisfy the balance identities. Line and crossing tests pass to the jet
measure using finite approximations with controlled integral errors.
-/

/- The average affine defect of playback vanishes on pulses in the arena. -/
namespace Four
noncomputable section
open Filter Topology Finset

namespace Scene
variable {g : ℝ} {x : Scene g} {L : ℕ → Finset Wire} {U : ℕ → Wire → P}

/-- Subtracting an exact affine coordinate leaves only the playback error in the flaw. -/
private lemma fault_le_of_close {d : ℕ} {y : Scene g} (hy : y.live 0)
    {f : Slot → ℝ} {a : ℝ} (hf : ∀ k, flaw (y.vel 0) f k = 0)
    (he : ∀ k, |extra d (y.line 0 k).hue - f k| ≤ a) : fault d y ≤ 32 * a := by
  let e (k : Slot) := extra d (y.line 0 k).hue - f k
  have hv (j : Slot) : |y.vel 0 j - y.vel 0 0| ≤ 1 + 1 :=
    (abs_sub _ _).trans (add_le_add (y.line 0 j).hue.bound (y.line 0 0).hue.bound)
  have ht (j k : Slot) : |(y.vel 0 j - y.vel 0 0) * (e k - e 0)| ≤ (1 + 1) * (a + a) := by
    rw [abs_mul]
    exact mul_le_mul (hv j) ((abs_sub _ _).trans (add_le_add (he k) (he 0)))
      (abs_nonneg _) (by norm_num)
  rw [fault, if_pos hy]
  calc
    _ ≤ ∑ _ : Slot, ((1 + 1) * (a + a) + (1 + 1) * (a + a)) := by
      refine sum_le_sum fun k _ => ?_
      have h : flaw (y.vel 0) (fun j => extra d (y.line 0 j).hue) k =
          flaw (y.vel 0) e k + flaw (y.vel 0) f k := by
        unfold flaw e
        ring
      rw [h, hf k, add_zero]
      exact (abs_sub _ _).trans (add_le_add (ht 1 k) (ht k 1))
    _ = 32 * a := by norm_num [Slot]; ring

private lemma live_fault_le (d : ℕ) {y : Scene g} (hy : y.live 0) : fault d y ≤ 32 := by
  refine (fault_le_of_close (d := d) (f := fun _ => 0) (a := 1) hy ?_ ?_).trans_eq (mul_one _)
  · simp [flaw]
  · intro k
    rw [sub_zero]
    exact abs_le.mpr ((y.line 0 k).hue.tag d).property

private lemma playback_dist (x : Scene g) (n : ℕ) (i : Z) :
    ‖atScale n i - (n : ℝ)⁻¹ • x.pos i‖ ≤ (n : ℝ)⁻¹ := by
  rw [atScale, ← smul_sub, norm_smul, norm_sub_rev, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (x.bound i)

/-- A pulse with room for the site displacement sees all four wires in the zone. -/
private lemma zone_of_scaled_pos (hx : x.Fine) {n : ℕ} (hn : 0 < n) {i : Z} (hi : x.live i)
    (hy : (n : ℝ)⁻¹ • x.pos i ∈ arena) (j : Slot) : x.line i j ∈ x.zone n := by
  refine hx.zone_mem.mpr ⟨x.line_mem hi j, ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := hy (x.line i j).v (x.line i j).hue.bound
  change |(n : ℝ)⁻¹ * (x.pos i).2 - (n : ℝ)⁻¹ * (x.pos i).1 * (x.line i j).v| < _ at h
  rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn'), inv_mul_lt_iff₀ hn'] at h
  exact h.le

/-- The motion is affine at the true time, and playback uses a time within `1 / n`. -/
private lemma scan_fault_edge (d : ℕ) (hg : 0 < g) (hs : small U L) {n : ℕ}
    (hm : x.Motion n (L n) (U n)) {i : Z} (hi : i ∈ x.edges n (L n))
    (hy : ‖atScale n i‖ ≤ 4) : fault d (x.scan d U n i) ≤ 32 * (n : ℝ)⁻¹ := by
  classical
  have hl : x.live i := (mem_filter.mp hi).2.1
  have hv : (x.scan d U n i).vel 0 = x.vel i := by
    funext j
    change ((x.scan d U n i).line 0 j).hue.v = _
    rw [scan_hue]
    rfl
  refine fault_le_of_close ((x.scan_live d U n i).mpr hl)
    (f := fun j => wave (U n (x.line i j)) ((x.pos i).1 / n)) ?_ ?_
  · rw [hv]
    have hne : x.vel i 0 ≠ x.vel i 1 :=
      (lt_of_lt_of_le (lt_add_of_pos_right _ hg) (x.good.gap i hl i hl 0 1 (by decide))).ne
    exact (flat_flaw hne).mp (hm i hi)
  · intro j
    have hu := (hs n (x.line i j)).1
    have hplay : extra d (play d (atScale n i) (record d (x.line i j).hue (U n (x.line i j)))) =
        wave (U n (x.line i j)) (atScale n i).1 :=
      congrArg Prod.snd (asTag_play hu hy d (x.line i j).hue)
    have hA : |(U n (x.line i j)).1| ≤ 1 := (norm_fst_le _).trans (hu.trans (by norm_num))
    rw [scan_hue, hplay, wave, wave, add_sub_add_left_eq_sub, ← sub_mul, abs_mul, div_eq_inv_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hA).trans
      ((norm_fst_le (atScale n i - (n : ℝ)⁻¹ • x.pos i)).trans (playback_dist x n i))

open scoped Classical in
/-- A family of at most `δ * n` omitted wires costs at most `9 * δ * n^2` sites. -/
private lemma scan_cards (x : Scene g) {n : ℕ} (hn : 0 < n) {D : Finset Wire} {δ : ℝ}
    (hloss : (D.card : ℝ) ≤ δ * n) :
    ((sq (4*n)).card : ℝ) ≤ (9 * (n : ℝ))^2 ∧
    (((sq (4*n)).filter (fun i => x.live i ∧ ∃ j, x.line i j ∈ D)).card : ℝ) ≤
      (9 * n) * (δ * n) := by
  have hside : ((2 * (4*n) + 1 : ℕ) : ℝ) ≤ 9 * n := by
    exact_mod_cast (show 2 * (4*n) + 1 ≤ 9 * n by omega)
  constructor
  · rw [sq_card, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hside _
  · refine (Nat.cast_le.mpr (x.touches_card (4*n) D)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hside hloss (by positivity) (by positivity)

open scoped Classical in
/-- Sum the small error everywhere and the uniform bound on exceptional sites. -/
private lemma scan_sum_le (x : Scene g) {n : ℕ} (hn : 0 < n) {D : Finset Wire} {δ A : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) (hloss : (D.card : ℝ) ≤ δ * n) {w : Z → ℝ}
    (hw : ∀ i ∈ sq (4*n), |w i| ≤ A * δ + if x.live i ∧ ∃ j, x.line i j ∈ D then A else 0) :
    |∑ i ∈ sq (4*n), w i| ≤ (90 * A * δ) * (n : ℝ)^2 := by
  let bad (i : Z) := x.live i ∧ ∃ j, x.line i j ∈ D
  obtain ⟨hall, hbad⟩ := scan_cards x hn hloss
  calc
    _ ≤ ∑ i ∈ sq (4*n), |w i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ sq (4*n), (A * δ + if bad i then A else 0) := sum_le_sum hw
    _ = ((sq (4*n)).card : ℝ) * (A * δ) + (((sq (4*n)).filter bad).card : ℝ) * A := by
      rw [sum_add_distrib, ← sum_filter bad (fun _ => A)]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (9 * n)^2 * (A * δ) + (9 * n) * (δ * n) * A :=
      add_le_add (mul_le_mul_of_nonneg_right hall (by positivity))
        (mul_le_mul_of_nonneg_right hbad hA.le)
    _ = _ := by ring

theorem scanError : ScanError := by
  classical
  intro g μ d x L U k _ hk hg hx hs hm φ hφ
  obtain ⟨_, -, hcore⟩ := hx.core
  obtain ⟨r, hr, hslack⟩ := hφ.slack
  have hc : IsCompact (tsupport φ) := hφ.compact
  obtain ⟨B, hB, hb⟩ := (hc.image hφ.1).isBounded.exists_pos_norm_le
  let A := B * 32
  have hA : 0 < A := by unfold A; positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) k (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mono_left hk
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 2 / (90 * A)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : 90 * A * δ < ε := by
    rw [show 90 * A * δ = ε / 2 from mul_div_cancel₀ _ (by positivity)]
    exact half_lt_self hε
  filter_upwards [(eventually_gt_atTop 0).filter_mono hk, hm, (hcore.loss δ hδ).filter_mono hk,
      ht.eventually (ge_mem_nhds hr), ht.eventually (ge_mem_nhds hδ)] with n hn hmot hloss hrn hδn
  rw [dist_zero_right, Real.norm_eq_abs, probe, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ)),
    div_lt_iff₀ (by positivity)]
  refine lt_of_le_of_lt (scan_sum_le x hn hδ hA hloss ?_)
    (mul_lt_mul_of_pos_right hsmall (by positivity))
  intro i hi
  by_cases hp : φ (atScale n i) = 0
  · rw [hp, zero_mul, abs_zero]
    split <;> positivity
  by_cases hl : x.live i
  swap
  · rw [fault, if_neg (mt (x.scan_live d U n i).mp hl), mul_zero, abs_zero]
    split <;> positivity
  have hb' : |φ (atScale n i)| ≤ B := hb _ (Set.mem_image_of_mem φ (subset_tsupport φ hp))
  rw [abs_mul, abs_of_nonneg (fault_nn ..)]
  split
  · have h := live_fault_le d ((x.scan_live d U n i).mpr hl)
    exact (mul_le_mul hb' h (fault_nn ..) hB.le).trans (le_add_of_nonneg_left (by positivity))
  · rename_i hgood
    have hy := hslack _ hp _ ((playback_dist x n i).trans hrn)
    have hedge : i ∈ x.edges n (L n) := by
      refine mem_filter.mpr ⟨mem_sq.mpr ((mem_sq.mp hi).trans (Nat.cast_le.mpr (by omega))), hl, ?_⟩
      intro j
      by_contra hj
      exact hgood ⟨hl, j, mem_sdiff.mpr ⟨zone_of_scaled_pos hx.typical.1 hn hl hy j, hj⟩⟩
    have hy4 : ‖atScale n i‖ ≤ 4 := by simpa using (atScale_mem hn).mp hi
    have h := (scan_fault_edge d hg hs hmot hedge hy4).trans
      (mul_le_mul_of_nonneg_left hδn (by norm_num))
    rw [add_zero, show A * δ = B * (32 * δ) from mul_assoc B 32 δ]
    exact mul_le_mul hb' h (fault_nn ..) hB.le

end Scene
end
end Four

/- Scan limits of marked scenes and the two-scale identity for balanced tests. -/
namespace Four.Scene
noncomputable section
open Filter Topology MeasureTheory Finset

/-- A skew orbit limit projects to the original law, and vanishing scan error
puts the new label in the incidence-linear fiber. -/
theorem scanLemma (he : ScanError) : ScanLemma := by
  intro g r μ d x L U k _ hk hg _ hx hs hm φ hφ hn hp
  have hsupp : ∀ y : P, ((4 : ℕ) : ℝ) ≤ ‖y‖ → φ y = 0 :=
    fun _ hy => hφ.zero (le_trans (by norm_num) hy)
  obtain ⟨l, hl, hl', ξ, hi, ht⟩ := (act g).skew_law (openAt d) (cont_openAt d)
    (openAt_shift d) φ hφ.1 hn hp 4 hsupp (fun n => save d x (U n)) hk
  have htest : TestLimit (x.scan d U) φ l ξ := ht
  refine ⟨l, hl, hl', ξ, ⟨hi, ?_, ?_⟩, htest⟩
  · refine ⟨(cont_flush d).measurable, ?_⟩
    suffices ξ.map (cont_flush d).measurable.aemeasurable = μ from
      congrArg ProbabilityMeasure.toMeasure this
    apply prob_eq_of_integrals_eq
    intro f
    rw [ProbabilityMeasure.toMeasure_map, integral_map (cont_flush d).measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    apply mul_left_cancel₀ hp.ne'
    have htyp := hx.typical.2.1
    have hw := (act g).weighted_real (htyp f) (htyp ⟨fun y => |f y|, f.continuous.abs⟩)
      (fun _ => le_rfl) abs_integral_le_integral_abs φ hφ.1 4 hsupp
    refine tendsto_nhds_unique (htest (fun y => f (flush d y)) (f.continuous.comp (cont_flush d))) ?_
    refine (hw.mono_left (hl.trans hk)).congr' (Eventually.of_forall fun n => ?_)
    simp only [probe, flush_scan hx.fixed]
  · have hzero := tendsto_nhds_unique (htest (fault d) (cont_fault d))
      ((he hk hg hx hs hm φ hφ).mono_left hl)
    exact (mul_eq_zero.mp hzero).resolve_left hp.ne'

/-- Almost every scene of a frozen maximal law satisfies all four normality conditions. -/
theorem normal_ae {g r : ℝ} {d : ℕ} {μ : Law g} (hg : 0 < g) (h : Maximal μ r d)
    (hfr : Frozen μ d) : ∀ᵐ x ∂(μ : Measure (Scene g)), Normal μ d x := by
  have hi : Integrable debit (μ : Measure (Scene g)) :=
    (product hg h.ext h.spend (fun _ => 1) continuous_const).1
  have hm : Measurable (debit (g := g)) := (pairsMeasure hg 1).1
  filter_upwards [typical_ae h.ext h.spend, hfr.fixed, h.fits, macroLemma (act g) h.ext hi hm]
    with x ht hf hfit hd
  exact ⟨ht, hf, hfit, hd⟩

/-- Extend agreement of two probes from positive-mass nonnegative pulses to
signed pulses. The subtraction takes place in the finite sums, before passing
to the limit, so it needs no integrability hypothesis on the limiting tests. -/
private lemma probe_sub_tendsto {k : Filter ℕ} (a b : ℕ → Z → ℝ)
    (hn : ∀ ψ, Pulse ψ → (∀ y, 0 ≤ ψ y) → 0 < ∫ y, ψ y →
      Tendsto (fun n => probe ψ n (a n) - probe ψ n (b n)) k (𝓝 0))
    {φ : P → ℝ} (hφ : Pulse φ) :
    Tendsto (fun n => probe φ n (a n) - probe φ n (b n)) k (𝓝 0) := by
  have hnn (ψ : P → ℝ) (hψ : Pulse ψ) (hw : ∀ y, 0 ≤ ψ y) :
      Tendsto (fun n => probe ψ n (a n) - probe ψ n (b n)) k (𝓝 0) := by
    by_cases hz : ∀ y, ψ y = 0
    · simp [probe, hz]
      exact tendsto_const_nhds
    obtain ⟨y, hy⟩ := not_forall.mp hz
    exact hn ψ hψ hw (integral_pos_of_integrable_nonneg_nonzero hψ.1
      (hψ.1.integrable_of_hasCompactSupport hψ.compact) hw hy)
  have pulse (u : ℝ → ℝ) (hu : Continuous u) (hz : u 0 = 0) : Pulse (fun y => u (φ y)) := by
    refine ⟨hu.comp hφ.1, (closure_mono ?_).trans hφ.2⟩
    exact fun _ hy heq => hy ((congrArg u heq).trans hz)
  have ht := (hnn _ (pulse (fun t => t + |t|) (continuous_id.add continuous_id.abs) (by simp))
    (fun y => by linarith only [neg_le_abs (φ y)])).sub
    (hnn _ (pulse (fun t => |t|) continuous_id.abs (by simp)) (fun _ => abs_nonneg _))
  rw [sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [probe, add_mul, sum_add_distrib, add_div]
  rw [add_sub_add_comm, add_sub_cancel_right]

/-- For a balanced pair of tests the two scan limits agree on every pulse. -/
theorem harmonyLemma (hs : ScanLemma) (hu : UITransfer) (hb : BeamLimit) (hp : BeamPairLimit) :
    HarmonyLemma := by
  intro g r μ d x L U k _ ρ _ hk hg h hx hU hm hj φ hφ f F hf hF hzf hzF hbal
  let a : ℕ → Z → ℝ := fun n i => read (fun s => f (asTag d s)) (x.scan d U n i)
  let b : ℕ → Z → ℝ := fun n i =>
    pairs (fun p => F (asTag d p.1, asTag d p.2)) (x.scan d U n i)
  have hlim (ψ : P → ℝ) (hψ : Pulse ψ) :
      Tendsto (fun n => probe ψ n (a n) - probe ψ n (b n)) k
        (𝓝 ((∫ j, beam ψ f j ∂ρ) - ∫ j, ∫ i, beamPair g ψ F (j,i) ∂ρ ∂ρ)) :=
    (hb hk hx hU hj ψ hψ f hf hzf).sub (hp hk hg hx hU hj ψ hψ F hF hzF)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (hlim φ hφ)
  refine probe_sub_tendsto a b ?_ hφ
  intro ψ hψ hn hpos
  obtain ⟨l, hl, hl', ξ, hξ, ht⟩ := hs hk hg h hx hU hm ψ hψ hn hpos
  obtain ⟨ha, hb'⟩ := hu (hl.trans hk) hg h hx.toNormal hψ hn (hx.typical.1.scan d U)
    (flush_scan hx.fixed U) hξ ht (fun s => f (asTag d s)) (fun p => F (asTag d p.1, asTag d p.2))
    (hf.comp (cont_asTag d))
    (hF.comp (((cont_asTag d).comp continuous_fst).prodMk ((cont_asTag d).comp continuous_snd)))
  have heq := balance hg h f F hf hF hbal ξ hξ
  unfold Balanced at heq
  have hab := ha.sub hb'
  rw [heq, sub_self] at hab
  have hv := hlim ψ hψ
  rwa [tendsto_nhds_unique (hv.mono_left hl) hab] at hv

end
end Four.Scene

/- Transfer of weighted test limits to the line and crossing observables. -/
namespace Four.Scene
noncomputable section
open Filter Topology MeasureTheory Finset

variable {g : ℝ} {μ ξ : Law g} {d : ℕ} {x : Scene g} {k : Filter ℕ}
  {φ : P → ℝ} {Y : ℕ → Z → Scene g}

/-- Positive weights preserve a pointwise truncation estimate. -/
private lemma ui_probe_bound (hφ : ∀ y, 0 ≤ φ y) (n : ℕ) {f u b v : Z → ℝ} {c : ℝ}
    (h : ∀ i, |f i - u i| ≤ c * (b i - v i)) :
    |probe φ n f - probe φ n u| ≤ c * (probe φ n b - probe φ n v) := by
  unfold probe
  rw [← sub_div, ← sub_div, ← mul_div_assoc, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ)),
    ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (sq_nonneg _)
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hφ _), ← mul_sub, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h i) (hφ _)

/-- First take the sample limit at fixed truncation, then remove the truncation. -/
private lemma ui_squeeze {y : ℕ → ℝ} {u e : ℕ → ℕ → ℝ} {a b : ℕ → ℝ} {L : ℝ}
    (hu : ∀ m, Tendsto (u m) k (𝓝 (a m))) (he : ∀ m, Tendsto (e m) k (𝓝 (b m)))
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ m n, |y n - u m n| ≤ e m n) : Tendsto y k (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨m, hm⟩ := ((tendsto_order.mp (ha.sub hb)).1 s (by simpa using hs)).exists
    filter_upwards [(tendsto_order.mp ((hu m).sub (he m))).1 s hm] with n hn
    exact hn.trans_le (by linarith [(abs_le.mp (h m n)).1])
  · obtain ⟨m, hm⟩ := ((tendsto_order.mp (ha.add hb)).2 s (by simpa using hs)).exists
    filter_upwards [(tendsto_order.mp ((hu m).add (he m))).2 s hm] with n hn
    exact lt_of_le_of_lt (by linarith [(abs_le.mp (h m n)).2]) hn

/-- A cost unchanged by flushing has the base law's integral and actual orbit averages. -/
private lemma ui_envelope (hk : k ≤ atTop) (hφ : Pulse φ)
    (hY : ∀ n i, flush d (Y n i) = (act g).shift i x) (hp : Projects μ d ξ)
    {b : Scene g → ℝ} (hb : Integrable b (μ : Measure (Scene g))) (hb₀ : ∀ z, 0 ≤ b z)
    (hflush : ∀ z, b (flush d z) = b z)
    (hmac : (act g).Macro b (∫ z, b z ∂(μ : Measure (Scene g))) x) :
    Integrable b (ξ : Measure (Scene g)) ∧
    Tendsto (fun n => probe φ n (fun i => b (Y n i))) k
      (𝓝 ((∫ y, φ y) * ∫ z, b z ∂(ξ : Measure (Scene g)))) := by
  unfold Projects at hp
  have hcomp : b ∘ flush d = b := funext hflush
  have ieq : (∫ z, b z ∂(μ : Measure (Scene g))) = ∫ z, b z ∂(ξ : Measure (Scene g)) := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (f := b)
      (by rw [hp.map_eq]; exact hb.1)]
    simp only [hflush]
  constructor
  · simpa only [hcomp] using hp.integrable_comp_of_integrable hb
  · have hlim := (act g).weighted_real hmac hmac (fun z => (abs_of_nonneg (hb₀ z)).le)
      (abs_of_nonneg (integral_nonneg hb₀)).le φ hφ.1 4
      (fun _ hy => hφ.zero (by norm_num at hy; linarith))
    rw [ieq] at hlim
    refine (hlim.mono_left hk).congr' (Eventually.of_forall fun n => ?_)
    simp only [probe, ← hY n, hflush]

/-- Extend continuous tests using an integrable envelope whose own probe limit is known.
We use the scaled truncations `c * v m`, so the argument also works when `c = 0`. -/
private lemma ui_limit (hφ : ∀ y, 0 ≤ φ y) (hY : ∀ n i, (Y n i).Fine)
    (hfin : ∀ᵐ z ∂(ξ : Measure (Scene g)), Fine z) (ht : TestLimit Y φ k ξ)
    {f b : Scene g → ℝ} {u v : ℕ → Scene g → ℝ} {c : ℝ}
    (hb : Integrable b (ξ : Measure (Scene g)))
    (hblim : Tendsto (fun n => probe φ n (fun i => b (Y n i))) k
      (𝓝 ((∫ y, φ y) * ∫ z, b z ∂(ξ : Measure (Scene g)))))
    (hu : ∀ m, Continuous (u m)) (hv : ∀ m, Continuous (v m))
    (hv₀ : ∀ m z, 0 ≤ v m z) (hc : 0 ≤ c) (hf : ∀ z, |f z| ≤ c * b z)
    (heq : ∀ z : Scene g, z.Fine → ∀ᶠ m in atTop, v m z = b z)
    (hdiff : ∀ z : Scene g, z.Fine → ∀ m, |f z - u m z| ≤ c * (b z - v m z)) :
    Tendsto (fun n => probe φ n (fun i => f (Y n i))) k
      (𝓝 ((∫ y, φ y) * ∫ z, f z ∂(ξ : Measure (Scene g)))) := by
  let E (w : Scene g → ℝ) := (∫ y, φ y) * ∫ z, w z ∂(ξ : Measure (Scene g))
  let W (w : Scene g → ℝ) (n : ℕ) := probe φ n (fun i => w (Y n i))
  have hcv : Tendsto (fun m => c * E (v m)) atTop (𝓝 (c * E b)) := by
    have hl : Tendsto (fun m => ∫ z, c * v m z ∂(ξ : Measure (Scene g))) atTop
        (𝓝 (∫ z, c * b z ∂(ξ : Measure (Scene g)))) := by
      refine tendsto_integral_of_dominated_convergence (fun z => c * b z)
        (fun m => (continuous_const.mul (hv m)).aestronglyMeasurable) (hb.const_mul c) ?_ ?_
      · intro m
        filter_upwards [hfin] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (hv₀ m z))]
        have h := (abs_nonneg _).trans (hdiff z hz m)
        rw [mul_sub] at h
        exact sub_nonneg.mp h
      · filter_upwards [hfin] with z hz
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [heq z hz] with m hm
        rw [hm]
    simpa only [E, integral_const_mul, mul_left_comm] using hl.const_mul (∫ y, φ y)
  have he : Tendsto (fun m => c * (E b - E (v m))) atTop (𝓝 0) := by
    simpa only [mul_sub, sub_self] using (tendsto_const_nhds (x := c * E b)).sub hcv
  have ha : Tendsto (fun m => E (u m)) atTop (𝓝 (E f)) := by
    unfold E
    refine Filter.Tendsto.const_mul _ ?_
    refine tendsto_integral_of_dominated_convergence (fun z => c * b z + c * b z)
      (fun m => (hu m).aestronglyMeasurable) ((hb.const_mul c).add (hb.const_mul c)) ?_ ?_
    · intro m
      filter_upwards [hfin] with z hz
      rw [Real.norm_eq_abs]
      calc
        |u m z| = |f z - (f z - u m z)| := by rw [sub_sub_cancel]
        _ ≤ |f z| + |f z - u m z| := abs_sub _ _
        _ ≤ _ := add_le_add (hf z) ((hdiff z hz m).trans
          (mul_le_mul_of_nonneg_left (sub_le_self _ (hv₀ m z)) hc))
    · filter_upwards [hfin] with z hz
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [heq z hz] with m hm
      have h := hdiff z hz m
      rw [hm, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
      exact h.symm
  refine ui_squeeze (y := W f) (u := fun m => W (u m))
    (e := fun m n => c * (W b n - W (v m) n))
    (fun m => ht _ (hu m)) (fun m => (hblim.sub (ht _ (hv m))).const_mul c) ha he ?_
  intro m n
  exact ui_probe_bound hφ n (fun i => hdiff _ (hY n i) m)

theorem uiTransfer : UITransfer := by
  intro g r μ d x k _ φ Y ξ hk hg hμ hx hφ hφ₀ hY hproj hξ ht f F hf hF
  have hp : Projects μ d ξ := hξ.2.1
  have hs : Spend ξ (density μ / r) := fun m => by rw [hp.charge]; exact hμ.spend m
  have hfin := hs.fine hξ.1
  constructor
  · let t : C(Hue, ℝ) := ⟨f, hf⟩
    obtain ⟨hb, hblim⟩ := ui_envelope hk hφ hproj hp (b := fee)
      (hμ.spend.integrable hμ.ext.1) read_nn (fun z => flush_read d z (fun _ => 1))
      (hx.typical.2.2 (fun _ => 1) continuous_const)
    exact ui_limit hφ₀ hY hfin ht (f := read t) (u := obs t) (v := bill) (c := ‖t‖)
      hb hblim (fun m => cont_obs m hf) cont_bill (fun m z => z.bill_nn m) (norm_nonneg _)
      (read_le t) (fun _ hz => hz.bill_eventually) (fun _ hz => hz.obs_diff t)
  · let t : C(Duo, ℝ) := ⟨F, hF⟩
    obtain ⟨hb, hblim⟩ := ui_envelope hk hφ hproj hp (b := debit)
      (product hg hμ.ext hμ.spend (fun _ => 1) continuous_const).1 (pairsMeasure hg t).2.1
      (fun z => flush_pairs d z (fun _ => 1)) hx.debit
    refine ui_limit hφ₀ hY hfin ht (f := pairs t) (u := pairPatch t)
      (v := pairPatch (fun _ => 1)) (c := ‖t‖) hb hblim
      (fun m => cont_pairPatch hg m hF) (fun m => cont_pairPatch hg m continuous_const)
      ?_ (norm_nonneg _) (pairsMeasure hg t).2.2 (fun _ hz => hz.pair_eventually hg (fun _ => 1))
      (fun _ hz => hz.pair_diff hg t)
    intro m z
    simp only [pairPatch, mul_one]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => fares_nn ..

end
end Four.Scene

/- Transfer of a single-line test from the scanned scene to the sampled jets. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

namespace Scene
variable {g : ℝ} {φ : P → ℝ} {f : Deck → ℝ}

/-- Play the saved variation at the test point, weighting the result by the pulse. -/
private def beamTest (d : ℕ) (hφ : Pulse φ) (hf : Continuous f) : C(P, C(Hue, ℝ)) :=
  ContinuousMap.curry ⟨fun p : P × Hue => φ p.1 * f (asTag d (play d p.1 p.2)),
    (hφ.1.comp continuous_fst).mul (hf.comp ((cont_asTag d).comp (cont_play d)))⟩

private lemma beamTest_read (d : ℕ) (hφ : Pulse φ) (hf : Continuous f) (y : P) (z : Scene g) :
    read (beamTest d hφ hf y) z = φ y * read (fun s => f (asTag d s)) (openAt d y z) := by
  rw [openAt, dye_read z (fun s => (play d y s).tag)]
  change read (fun s => φ y * f (asTag d (play d y s))) z =
    φ y * read (fun s => f (asTag d (play d y s))) z
  simp only [read]
  split
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · rw [mul_zero]

private lemma beamTest_transit (d : ℕ) (hφ : Pulse φ) (hf : Continuous f)
    (n : ℕ) (l : Wire) (u : P) (hu : ‖u‖ ≤ 1/8) (hc : clear d l.hue = l.hue) :
    transit (beamTest d hφ hf) (record d l.hue u) (l.b/n) = beam φ f (dataAt n l, u) := by
  unfold transit beam
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  let y : P := (t, l.b/n + t*l.v)
  change φ y * f (asTag d (play d y (record d l.hue u))) = φ y * f (l.hue, wave u y.1)
  by_cases hy : ‖y‖ ≤ 4
  · rw [asTag_play hu hy, hc]
  · simp only [hφ.zero (y := y) (by linarith only [hy]), zero_mul]

/-- The core lies in the ride window, and all variations outside the core vanish. -/
private lemma sum_beamTest_transit {μ : Law g} {d : ℕ} {x : Scene g} {L : ℕ → Finset Wire}
    {U : ℕ → Wire → P} (h : x.Regular μ d L) (hs : small U L)
    (hφ : Pulse φ) (hf : Continuous f) (hf0 : ∀ s, f (s,0) = 0) (n : ℕ) :
    (∑ l ∈ (save d x (U n)).win (20*(n:ℝ)), transit (beamTest d hφ hf) l.hue (l.b/n)) =
      ∑ l ∈ L n, beam φ f (jetAt U n l) := by
  classical
  have hx := h.typical.1
  obtain ⟨_, _, hcore⟩ := h.core
  have hsub : L n ⊆ x.win (20*(n:ℝ)) := by
    intro l hl
    have h3 : l ∈ x.win (3*(n:ℝ)) := (mem_filter.mp (hcore.sub n hl)).1
    obtain ⟨hline, hb⟩ := hx.mem.mp h3
    exact hx.mem.mpr ⟨hline, hb.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n))⟩
  rw [hx.save_sum]
  calc
    _ = ∑ l ∈ x.win (20*(n:ℝ)), beam φ f (jetAt U n l) := by
      refine sum_congr rfl fun l hl => ?_
      exact beamTest_transit d hφ hf n l (U n l) (hs n l).1 (fixed_clear h.fixed (hx.mem.mp hl).1)
    _ = _ := (sum_subset hsub fun l _ hl => beam_zero _ _ hf0 ((hs n l).2 hl)).symm

theorem beamLimit : BeamLimit := by
  intro g μ d x L U k _ ρ _ hk h hs hj φ hφ f hf hf0
  have hx := h.typical.1
  have hfin (n : ℕ) : (save d x (U n)).Fine := by rwa [save, dye_fine]
  have hcut (y : P) (hy : ((4 : ℕ) : ℝ) ≤ ‖y‖) : beamTest d hφ hf y = 0 := by
    ext s
    change φ y * f (asTag d (play d y s)) = 0
    rw [hφ.zero (le_trans (by norm_num) hy), zero_mul]
  obtain ⟨C, -, hC⟩ := h.typical.slow 20
  have hdiff := rideLemma transitLemma (fun n => save d x (U n)) hfin _
    (beamTest d hφ hf).continuous 4 hcut 20 (by norm_num)
    ⟨C, by simpa only [hx.save_card] using hC⟩
  simp only [Nat.cast_ofNat, beamTest_read, sum_beamTest_transit h hs hφ hf hf0] at hdiff
  have ht := (hdiff.mono_left hk).add (hj.one (beam φ f) (beam_cont hφ.1 hφ.compact hf))
  simp only [sub_add_cancel, zero_add] at ht
  exact ht

end Scene
end
end Four

/- Transfer of crossing tests from scanned scenes to the sampled jets. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

namespace Scene
variable {g : ℝ} {φ : P → ℝ} {F : Deck × Deck → ℝ}

/-- Play both saved variations at the same point before applying the pair test. -/
private def beamPairTest (d : ℕ) (hφ : Pulse φ) (hF : Continuous F) : C(P, C(Duo, ℝ)) :=
  ContinuousMap.curry ⟨fun z : P × Duo => φ z.1 *
    F (asTag d (play d z.1 z.2.1), asTag d (play d z.1 z.2.2)), by
      have hc := (cont_asTag d).comp (cont_play d)
      exact (hφ.1.comp continuous_fst).mul (hF.comp
        ((hc.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
          (hc.comp (continuous_fst.prodMk continuous_snd.snd))))⟩

private lemma beamPairTest_pairs (d : ℕ) (hφ : Pulse φ) (hF : Continuous F) (y : P) (z : Scene g) :
    pairs (beamPairTest d hφ hF y) z =
      φ y * pairs (fun p => F (asTag d p.1, asTag d p.2)) (openAt d y z) := by
  rw [openAt, dye_pairs z (fun s => (play d y s).tag)]
  change pairs (fun p => φ y * F (asTag d (play d y p.1), asTag d (play d y p.2))) z =
    φ y * pairs (fun p => F (asTag d (play d y p.1), asTag d (play d y p.2))) z
  unfold pairs
  split
  · simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · rw [mul_zero]

private lemma beamPairTest_eval (d : ℕ) (hφ : Pulse φ) (hF : Continuous F)
    {s t : Hue} {u v : P} (hu : ‖u‖ ≤ 1/8) (hv : ‖v‖ ≤ 1/8)
    (hs : clear d s = s) (ht : clear d t = t) (y : P) :
    beamPairTest d hφ hF y (record d s u, record d t v) =
      φ y * F ((s, wave u y.1), (t, wave v y.1)) := by
  change φ y * F (asTag d (play d y (record d s u)), asTag d (play d y (record d t v))) = _
  by_cases hy : ‖y‖ ≤ 4
  · rw [asTag_play hu hy, asTag_play hv hy, hs, ht]
  · simp only [hφ.zero (y := y) (by linarith only [hy]), zero_mul]

/-- Recoloring does not change the meeting point or toll. Outside the core,
    at least one of the two waves vanishes, so such pairs do not contribute. -/
private lemma sum_beamPairTest {μ : Law g} {d : ℕ} {x : Scene g} {L : ℕ → Finset Wire}
    {U : ℕ → Wire → P} (h : x.Regular μ d L) (hs : small U L) (hφ : Pulse φ)
    (hF : Continuous F) (hF0 : ∀ s t : Deck, s.2 = 0 ∨ t.2 = 0 → F (s,t) = 0) (n : ℕ) :
    (∑ l ∈ (save d x (U n)).win (20*(n:ℝ)), ∑ m ∈ (save d x (U n)).win (20*(n:ℝ)),
      toll g l.hue m.hue * beamPairTest d hφ hF (meet g (dataAt n l) (dataAt n m)) (l.hue,m.hue)) =
      ∑ l ∈ L n, ∑ m ∈ L n, beamPair g φ F (jetAt U n l, jetAt U n m) := by
  classical
  have hx := h.typical.1
  obtain ⟨_, _, hcore⟩ := h.core
  have hsub : L n ⊆ x.win (20*(n:ℝ)) := by
    intro l hl
    have h3 : l ∈ x.win (3*(n:ℝ)) := (mem_filter.mp (hcore.sub n hl)).1
    obtain ⟨hl', hb⟩ := hx.mem.mp h3
    exact hx.mem.mpr ⟨hl', hb.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n))⟩
  simp only [hx.save_sum]
  calc
    _ = ∑ l ∈ x.win (20*(n:ℝ)), ∑ m ∈ x.win (20*(n:ℝ)),
        beamPair g φ F (jetAt U n l, jetAt U n m) := by
      refine sum_congr rfl fun l hl => sum_congr rfl fun m hm => ?_
      exact congrArg (toll g l.hue m.hue * ·) (beamPairTest_eval d hφ hF (hs n l).1 (hs n m).1
        (fixed_clear h.fixed (hx.mem.mp hl).1) (fixed_clear h.fixed (hx.mem.mp hm).1)
        (meet g (dataAt n l) (dataAt n m)))
    _ = _ := by
      rw [← sum_product', ← sum_product']
      symm
      refine sum_subset (product_subset_product hsub hsub) ?_
      rintro ⟨l, m⟩ _ hout
      have hzero (a : ℝ) : F ((jetAt U n l).val a, (jetAt U n m).val a) = 0 := by
        apply hF0
        by_cases hl : l ∈ L n
        · have hm : m ∉ L n := fun hm => hout (mem_product.mpr ⟨hl, hm⟩)
          right
          simp [Jet.val, Jet.u, jetAt, wave, (hs n m).2 hm]
        · left
          simp [Jet.val, Jet.u, jetAt, wave, (hs n l).2 hl]
      simp only [beamPair, hzero, mul_zero]

theorem beamPairLimit : BeamPairLimit := by
  intro g μ d x L U k _ ρ _ hk hg h hs hj φ hφ F hF hF0
  have hx := h.typical.1
  have hfin (n : ℕ) : (save d x (U n)).Fine := by rwa [save, dye_fine]
  have hcut (y : P) (hy : ((4 : ℕ) : ℝ) ≤ ‖y‖) : beamPairTest d hφ hF y = 0 := by
    ext p
    change φ y * F (asTag d (play d y p.1), asTag d (play d y p.2)) = 0
    rw [hφ.zero (le_trans (by norm_num) hy), zero_mul]
  obtain ⟨C, -, hC⟩ := h.typical.slow 20
  have hdiff := pairRideLemma hg (fun n => save d x (U n)) hfin _
    (beamPairTest d hφ hF).continuous 4 hcut 20 (by norm_num)
    ⟨C, by simpa only [hx.save_card] using hC⟩
  simp only [Nat.cast_ofNat, beamPairTest_pairs, sum_beamPairTest h hs hφ hF hF0] at hdiff
  have ht := (hdiff.mono_left hk).add (hj.two (beamPair g φ F) (beamPair_cont hg hφ.1 hF))
  simp only [sub_add_cancel, zero_add] at ht
  exact ht

end Scene
end
end Four
