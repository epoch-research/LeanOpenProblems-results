import Submission.GridLimits

/-!
# Weighted lattice sampling

Compactly supported tests at a slow spatial scale can be combined with observations
of the shifted scene. The limit is a product of the spatial integral and the mean of
the observation. We also use the corresponding invariance principle when the markings
themselves vary slowly under shifts.
-/

/- Lattice Riemann sums for continuous functions vanishing outside a bounded region. -/

namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

/-- Integrate a step function with finitely many nonzero values on cells of equal volume. -/
private lemma integral_cells {E I : Type} [MeasureSpace E] (s : Finset I)
    (a : I → ℝ) (r : E → I) (d : ℝ) (hd : 0 ≤ d)
    (hzero : ∀ i, i ∉ s → a i = 0)
    (hcell : ∀ i, MeasurableSet {x | r x = i} ∧
      volume {x | r x = i} = ENNReal.ofReal (1 / d)) :
    Integrable (fun x => a (r x)) ∧ (∫ x, a (r x)) = (∑ i ∈ s, a i) / d := by
  classical
  let u (i : I) := {x | r x = i}.indicator (fun _ => a i)
  have hu : ∀ i ∈ s, Integrable (u i) := by
    intro i _
    apply (integrable_indicator_iff (hcell i).1).mpr
    exact integrableOn_const (by rw [(hcell i).2]; exact ENNReal.ofReal_ne_top)
  have heq : (fun x => a (r x)) = fun x => ∑ i ∈ s, u i x := by
    funext x
    rw [sum_eq_single (r x)]
    · simp [u]
    · intro j _ hne
      exact Set.indicator_of_notMem (show x ∉ {y | r y = j} from Ne.symm hne) _
    · intro h
      simp [u, hzero _ h]
  rw [heq]
  refine ⟨integrable_finsetSum _ hu, ?_⟩
  rw [integral_finsetSum _ hu, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  dsimp [u]
  rw [integral_indicator_const _ (hcell i).1, measureReal_def, (hcell i).2,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

/-- Rounding to a sample in the cell changes the argument by at most `1/n`. The
step functions are therefore dominated by a constant on a fixed enlarged ball. -/
private lemma riemann_cells {E I : Type} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {F : E → ℝ} (hf : Continuous F) (A : ℕ) (hs : ∀ x, A ≤ ‖x‖ → F x = 0)
    (s : ℕ → Finset I) (r : ℕ → E → I) (p : ℕ → I → E) (d : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n)
    (hcell : ∀ n, 0 < n → ∀ i, MeasurableSet {x | r n x = i} ∧
      volume {x | r n x = i} = ENNReal.ofReal (1 / d n))
    (hnear : ∀ n, 0 < n → ∀ x, ‖x - p n (r n x)‖ ≤ 1 / (n : ℝ))
    (hcut : ∀ n, 0 < n → ∀ i, ‖p n i‖ ≤ A → i ∈ s n) :
    Tendsto (fun n => (∑ i ∈ s n, F (p n i)) / d n) atTop (𝓝 (∫ x, F x)) := by
  have hstep (n : ℕ) (hn : 0 < n) := integral_cells (s n) (fun i => F (p n i)) (r n)
    (d n) (hd n) (fun i hi => hs _ (le_of_not_ge fun h => hi (hcut n hn i h))) (hcell n hn)
  suffices h : Tendsto (fun n => ∫ x, F (p n (r n x))) atTop (𝓝 (∫ x, F x)) from
    h.congr' ((eventually_gt_atTop 0).mono fun n hn => (hstep n hn).2)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) A).exists_bound_of_continuousOn hf.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence
    ((Metric.closedBall (0 : E) (1 + A)).indicator (fun _ => max 0 C)) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hstep n hn).1.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine ae_of_all _ fun x => ?_
    by_cases h : (A : ℝ) ≤ ‖p n (r n x)‖
    · rw [hs _ h, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => le_max_left _ _) _
    have hx : x ∈ Metric.closedBall (0 : E) (1 + A) := by
      rw [mem_closedBall_zero_iff]
      refine (norm_le_norm_sub_add _ (p n (r n x))).trans (add_le_add ?_ (not_le.mp h).le)
      exact (hnear n hn x).trans (div_le_self zero_le_one (by exact_mod_cast hn))
    rw [Set.indicator_of_mem hx]
    exact (hC _ (mem_closedBall_zero_iff.mpr (not_le.mp h).le)).trans (le_max_right _ _)
  · apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  · refine ae_of_all _ fun x => (hf.tendsto x).comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_sub_rev]
    exact hnear n hn x

private lemma floor_cell_eq {n : ℕ} (hn : 0 < n) (i : ℤ) :
    {x : ℝ | ⌊x * n⌋ = i} = Set.Ico (i / (n : ℝ)) (i / (n : ℝ) + 1 / n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  ext x
  simp only [Set.mem_ofPred, Int.floor_eq_iff, Set.mem_Ico, ← add_div, div_le_iff₀ hn',
    lt_div_iff₀ hn']

private lemma floor_cell {n : ℕ} (hn : 0 < n) (i : ℤ) :
    MeasurableSet {x : ℝ | ⌊x * n⌋ = i} ∧
    volume {x : ℝ | ⌊x * n⌋ = i} = ENNReal.ofReal (1 / (n : ℝ)) := by
  rw [floor_cell_eq hn, Real.volume_Ico, add_sub_cancel_left]
  exact ⟨measurableSet_Ico, rfl⟩

private lemma floor_near {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ‖x - ⌊x * n⌋ / (n : ℝ)‖ ≤ 1 / (n : ℝ) := by
  have hx : x ∈ {y : ℝ | ⌊y * n⌋ = ⌊x * n⌋} := rfl
  rw [floor_cell_eq hn, Set.mem_Ico] at hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1), sub_le_iff_le_add']
  exact hx.2.le

private lemma floor_cut {n : ℕ} (hn : 0 < n) {A : ℕ} {i : ℤ}
    (hi : ‖i / (n : ℝ)‖ ≤ A) : -((A * n : ℕ) : ℤ) ≤ i ∧ i ≤ ((A * n : ℕ) : ℤ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn', div_le_iff₀ hn', abs_le] at hi
  exact_mod_cast hi

lemma riemann1 {F : ℝ → ℝ} (hf : Continuous F) (A : ℕ) (hs : ∀ x : ℝ, A ≤ |x| → F x = 0) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc (-((A*n:ℕ):ℤ)) ((A*n:ℕ):ℤ), F (i / (n:ℝ))) / n)
      atTop (𝓝 (∫ x, F x)) := by
  refine riemann_cells hf A (by simpa only [Real.norm_eq_abs] using hs)
    (fun n => Icc (-((A*n:ℕ):ℤ)) ((A*n:ℕ):ℤ)) (fun n x => ⌊x * n⌋)
    (fun n i => i / (n : ℝ)) (fun n => n) (fun _ => by positivity)
    (fun _ hn => floor_cell hn) (fun _ hn => floor_near hn) ?_
  exact fun _ hn _ hi => mem_Icc.mpr (floor_cut hn hi)

lemma riemann2 {F : P → ℝ} (hf : Continuous F) (A : ℕ) (hs : ∀ x : P, A ≤ ‖x‖ → F x = 0) :
    Tendsto (fun n : ℕ => (∑ i ∈ sq (A*n), F ((n:ℝ)⁻¹ • up i)) / (n:ℝ)^2)
      atTop (𝓝 (∫ x, F x)) := by
  have scaled (n : ℕ) (i : Z) : (n : ℝ)⁻¹ • up i = (i.1 / (n : ℝ), i.2 / (n : ℝ)) := by
    ext <;> simp [up, div_eq_inv_mul]
  refine riemann_cells hf A hs (fun n => sq (A*n))
    (fun n x => (⌊x.1 * n⌋, ⌊x.2 * n⌋)) (fun n i => (n : ℝ)⁻¹ • up i)
    (fun n => (n : ℝ)^2) (fun _ => by positivity) ?_ ?_ ?_
  · intro n hn i
    have hprod : {x : P | (⌊x.1 * n⌋, ⌊x.2 * n⌋) = i} =
        {x : ℝ | ⌊x * n⌋ = i.1} ×ˢ {x : ℝ | ⌊x * n⌋ = i.2} := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_prod, Prod.ext_iff]
    have h₁ := floor_cell hn i.1
    have h₂ := floor_cell hn i.2
    rw [hprod]
    refine ⟨h₁.1.prod h₂.1, ?_⟩
    rw [Measure.volume_eq_prod, Measure.prod_prod, h₁.2, h₂.2,
      ← ENNReal.ofReal_mul (by positivity), one_div, one_div, ← pow_two, inv_pow]
  · intro n hn x
    simp only [scaled, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    exact max_le (floor_near hn x.1) (floor_near hn x.2)
  · intro n hn i hi
    simp only [scaled, Prod.norm_def, max_le_iff] at hi
    have h₁ := floor_cut hn hi.1
    have h₂ := floor_cut hn hi.2
    exact mem_Icc.mpr ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩

end
end Four

/- Weighted large-scale averages. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

/-- Macroscopic location of a lattice site. -/
def atScale (n : ℕ) (i : Z) : P := (n:ℝ)⁻¹ • up i
@[simp] lemma atScale_add (n : ℕ) (i j : Z) : atScale n (i+j) = atScale n i + atScale n j := by
  simp [atScale, smul_add]
lemma atScale_norm (n : ℕ) (i : Z) : ‖atScale n i‖ = ‖i‖ / (n:ℝ) := by
  simp [atScale, norm_smul, div_eq_inv_mul]
lemma atScale_mem {n A : ℕ} (hn : 0 < n) {i : Z} : i ∈ sq (A*n) ↔ ‖atScale n i‖ ≤ A := by
  rw [atScale_norm, div_le_iff₀ (by positivity : (0:ℝ) < n), mem_sq, Nat.cast_mul]

def WeightedLemma : Prop := ∀ {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
  (T : Act X) (x : X) (U : E → X → ℝ) (V : E → ℝ) (w : X → ℝ) (c : ℝ),
  U 0 = 0 → V 0 = 0 → (∀ x, 0 ≤ w x) →
  (∀ a b x, |U a x - U b x| ≤ ‖a-b‖ * w x) →
  (∀ a b, |V a - V b| ≤ ‖a-b‖ * c) →
  T.Macro w c x → (∀ a, T.Macro (U a) (V a) x) →
  ∀ (F : P → E), Continuous F → ∀ A : ℕ, (∀ y, (A:ℝ) ≤ ‖y‖ → F y = 0) →
    Tendsto (fun n : ℕ => (∑ i ∈ sq (A*n), U (F (atScale n i)) (T.shift i x)) / (n:ℝ)^2)
      atTop (𝓝 (∫ y, V (F y)))

end
end Four

/- # Weighted lattice averages

First make the macroscopic convergence uniform over the compact set of test values.
Then smooth the summands on a small fraction of the lattice scale. Translation of
the summation variable turns the smoothing error into an oscillation of the test
function, paid for by a single sum of the weights on a slightly larger square.
-/

namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
  {T : Act X} {x : X} {U : E → X → ℝ} {V : E → ℝ} {w : X → ℝ} {c : ℝ}

/-- For fixed `D`, the centers in `sq (A*n)` stay within a fixed multiple of
    the averaging radius `n/D` once `n ≥ D`. -/
private lemma macro_div {f : X → ℝ} {v : ℝ} (hf : T.Macro f v x)
    (A : ℕ) {D : ℕ} (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ sq (A*n),
      |T.avg (n/D) f (T.shift i x) - v| ≤ ε := by
  have ht := Nat.tendsto_div_const_atTop hD.ne'
  filter_upwards [ht.eventually (hf (A*(2*D)) ε hε), eventually_ge_atTop D] with n h hn i hi
  have hnd : n ≤ 2 * D * (n/D) := by
    have hd := Nat.le_mul_of_pos_left D (Nat.div_pos hn hD)
    have hl := Nat.lt_div_mul_add (a := n) hD
    rw [mul_assoc, mul_comm D, two_mul]
    omega
  apply h i
  rw [mem_sq, mul_assoc A]
  exact (mem_sq.mp hi).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left A hnd))

private lemma avg_parameter_bound (T : Act X)
    (hU : ∀ a b y, |U a y - U b y| ≤ ‖a-b‖ * w y) (a b : E) (m : ℕ) (y : X) :
    |T.avg m (U a) y - T.avg m (U b) y| ≤ ‖a-b‖ * T.avg m w y := by
  unfold Act.avg
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (sq m).card),
    ← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hU a b _)) (Nat.cast_nonneg _)

private lemma avg_upper {u : ℝ} (h : |u - c| ≤ 1) : u ≤ |c| + 1 := by
  linarith only [(abs_le.mp h).2, le_abs_self c]

/-- The same radius and the same set of centers work for all parameters in a
compact set: apply macro convergence to a finite net and to the cost function. -/
private lemma macro_compact
    (hU : ∀ a b y, |U a y - U b y| ≤ ‖a-b‖ * w y)
    (hV : ∀ a b, |V a - V b| ≤ ‖a-b‖ * c)
    (hw : T.Macro w c x) (hu : ∀ a, T.Macro (U a) (V a) x)
    {K : Set E} (hK : IsCompact K) (A : ℕ) {D : ℕ} (hD : 0 < D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ sq (A*n), ∀ a ∈ K,
      |T.avg (n/D) (U a) (T.shift i x) - V a| ≤ ε := by
  let r := ε / (2 * |c| + 2)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨s, -, hs, hcover⟩ := hK.finite_cover_balls hr
  have hnet : ∀ᶠ n : ℕ in atTop, ∀ b ∈ s, ∀ i ∈ sq (A*n),
      |T.avg (n/D) (U b) (T.shift i x) - V b| ≤ r :=
    hs.eventually_all.mpr fun b _ ↦ macro_div (hu b) A hD hr
  filter_upwards [macro_div hw A hD zero_lt_one, hnet] with n hcost h i hi a ha
  obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.mp (hcover ha)
  have hd : ‖a-b‖ ≤ r := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hab).le
  have havg : |T.avg (n/D) (U a) (T.shift i x) - T.avg (n/D) (U b) (T.shift i x)| ≤
      r * (|c| + 1) := by
    refine (avg_parameter_bound T hU a b _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (avg_upper (hcost i hi)) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hd (by positivity))
  have hlim : |V b - V a| ≤ r * |c| := by
    rw [abs_sub_comm]
    refine (hV a b).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_abs_self c) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
  refine (abs_sub_le _ (T.avg (n/D) (U b) (T.shift i x)) _).trans ?_
  refine (add_le_add havg ((abs_sub_le _ (V b) _).trans
    (add_le_add (h b hb i hi) hlim))).trans_eq ?_
  calc
    _ = r * (2 * |c| + 2) := by ring
    _ = ε := div_mul_cancel₀ _ (by positivity)

private lemma sum_difference {s : Finset Z} {f g : Z → ℝ} {b : ℝ}
    (h : ∀ i ∈ s, |f i - g i| ≤ b) :
    |(∑ i ∈ s, f i) - ∑ i ∈ s, g i| ≤ s.card * b := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s (fun i ↦ |f i - g i|) b h

private lemma avg_difference {m : ℕ} {f : Z → ℝ} {r b : ℝ}
    (h : ∀ j ∈ sq m, |r - f j| ≤ b) :
    |r - (∑ j ∈ sq m, f j) / (sq m).card| ≤ b := by
  have hp : (0 : ℝ) < (sq m).card := Nat.cast_pos.mpr (sq_card_pos m)
  rw [← mul_div_cancel_left₀ r hp.ne', ← sub_div, abs_div, abs_of_pos hp,
    div_le_iff₀ hp, mul_comm b]
  simpa only [sum_const, nsmul_eq_mul] using sum_difference (f := fun _ ↦ r) (g := f) h

/-- Translate `i` to `i+j`, then extend the sum by zero. All translates with
`j ∈ sq n` can thus be written on the same enlarged square. -/
private lemma sum_shift_reindex (T : Act X) (x : X) (hU0 : U 0 = 0)
    {F : P → E} {A n : ℕ} (hs : ∀ y, (A : ℝ) ≤ ‖y‖ → F y = 0)
    (hn : 0 < n) {j : Z} (hj : j ∈ sq n) :
    (∑ i ∈ sq (A*n), U (F (atScale n i)) (T.shift j (T.shift i x))) =
    ∑ i ∈ sq ((A+1)*n), U (F (atScale n (i-j))) (T.shift i x) := by
  have hsub : sqAt j (A*n) ⊆ sq ((A+1)*n) := by
    intro i hi
    rw [Nat.succ_mul]
    simp only [mem_sqAt, sq, mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub] at hi hj ⊢
    omega
  calc
    _ = ∑ i ∈ sqAt j (A*n), U (F (atScale n (i-j))) (T.shift i x) := by
      rw [sqAt, sum_map]
      refine sum_congr rfl fun i _ ↦ ?_
      change _ = U (F (atScale n (i+j-j))) (T.shift (i+j) x)
      rw [add_sub_cancel_right, add_comm i j, T.add]
    _ = _ := by
      refine sum_subset hsub fun i _ hi ↦ ?_
      have h : (A : ℝ) < ‖atScale n (i-j)‖ :=
        lt_of_not_ge fun h' ↦ hi (mem_sqAt.mpr ((atScale_mem hn).mpr h'))
      rw [hs _ h.le, hU0]
      rfl

/-- Smoothing changes only the parameter of `U` after reindexing. Its change is
bounded by the oscillation of `F` at scale `1/D`, times the total cost. -/
private lemma smoothing_bound (T : Act X) (x : X) (hU0 : U 0 = 0)
    (hw : ∀ y, 0 ≤ w y) (hU : ∀ a b y, |U a y - U b y| ≤ ‖a-b‖ * w y)
    {F : P → E} {A n D : ℕ} (hs : ∀ y, (A : ℝ) ≤ ‖y‖ → F y = 0)
    (hn : 0 < n) (hD : 0 < D) {η : ℝ}
    (hosc : ∀ p q, dist p q ≤ 1 / (D : ℝ) → ‖F p - F q‖ ≤ η) :
    |(∑ i ∈ sq (A*n), U (F (atScale n i)) (T.shift i x)) -
      ∑ i ∈ sq (A*n), T.avg (n/D) (U (F (atScale n i))) (T.shift i x)| ≤
      η * ∑ i ∈ sq ((A+1)*n), w (T.shift i x) := by
  simp only [Act.avg, ← sum_div]
  rw [sum_comm]
  refine avg_difference ?_
  intro j hj
  have h0 := sum_shift_reindex T x hU0 hs hn (j := 0) (by simp [mem_sq])
  simp only [T.zero, sub_zero] at h0
  have hjn : j ∈ sq n := mem_sq.mpr <|
    (mem_sq.mp hj).trans (Nat.cast_le.mpr (Nat.div_le_self n D))
  rw [h0, sum_shift_reindex T x hU0 hs hn hjn, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  refine (hU _ _ _).trans (mul_le_mul_of_nonneg_right (hosc _ _ ?_) (hw _))
  have heq : atScale n i - atScale n (i-j) = atScale n j :=
    sub_eq_iff_eq_add'.mpr (by rw [← atScale_add, sub_add_cancel])
  rw [dist_eq_norm, heq, atScale_norm, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_right (mem_sq.mp hj) (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast Nat.div_mul_le_self n D

private lemma scaled_card (A : ℕ) {n : ℕ} (hn : 0 < n) :
    ((sq (A*n)).card : ℝ) ≤ (2 * (A:ℝ) + 1)^2 * (n:ℝ)^2 := by
  rw [sq_card, ← mul_pow]
  have h : 2 * (A*n) + 1 ≤ (2*A + 1) * n := by
    rw [add_mul, one_mul, mul_assoc]
    omega
  exact_mod_cast Nat.pow_le_pow_left h 2

/-- Control the total cost on the enlarged square by the centered macro average. -/
private lemma sum_cost (hw : T.Macro w c x) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, (∑ i ∈ sq ((A+1)*n), w (T.shift i x)) ≤
      ((2 * (A:ℝ) + 3)^2 * (|c| + 1)) * (n:ℝ)^2 := by
  have ht : Tendsto (fun n : ℕ ↦ (A+1)*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ ↦ n)
      (fun n ↦ Nat.le_mul_of_pos_left n (Nat.succ_pos A)) tendsto_id
  filter_upwards [ht.eventually (hw 0 1 zero_lt_one), eventually_gt_atTop 0] with n h hn
  have h0 := h 0 (by simp [mem_sq])
  rw [T.zero] at h0
  have hsum := (div_le_iff₀ (Nat.cast_pos.mpr (sq_card_pos ((A+1)*n)))).mp (avg_upper h0)
  have hc := scaled_card (A+1) hn
  rw [Nat.cast_add, Nat.cast_one] at hc
  refine (hsum.trans (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq ?_
  ring

/-- Compare the observed sum with the deterministic sum, allocating the error
between smoothing (`B`) and replacing the local averages by their limits (`C`). -/
private lemma weighted_difference (hU0 : U 0 = 0) (hw : ∀ y, 0 ≤ w y)
    (hU : ∀ a b y, |U a y - U b y| ≤ ‖a-b‖ * w y)
    (hV : ∀ a b, |V a - V b| ≤ ‖a-b‖ * c)
    (hwm : T.Macro w c x) (hu : ∀ a, T.Macro (U a) (V a) x)
    {F : P → E} (hF : Continuous F) {A : ℕ} (hs : ∀ y, (A : ℝ) ≤ ‖y‖ → F y = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |(∑ i ∈ sq (A*n), U (F (atScale n i)) (T.shift i x)) / (n:ℝ)^2 -
        (∑ i ∈ sq (A*n), V (F (atScale n i))) / (n:ℝ)^2| ≤ ε := by
  have hsupp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) A) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge fun h ↦ hy (hs y h)
  let B := (2 * (A:ℝ) + 3)^2 * (|c| + 1)
  let C := (2 * (A:ℝ) + 1)^2
  have hBC : 0 < B + C := by unfold B C; positivity
  let η := ε / (B + C)
  have hη : 0 < η := div_pos hε hBC
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (hsupp.uniformContinuous_of_continuous hF) η hη
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt hδ
  let D := d+1
  have hD : 0 < D := Nat.succ_pos d
  have hosc : ∀ p q, dist p q ≤ 1 / (D : ℝ) → ‖F p - F q‖ ≤ η := by
    intro p q hpq
    have hsmall : 1 / (D : ℝ) < δ := by simpa [D] using hd
    rw [← dist_eq_norm]
    exact (hcont (hpq.trans_lt hsmall)).le
  have hm := macro_compact hU hV hwm hu (hsupp.isCompact_range hF) A hD hη
  filter_upwards [hm, sum_cost hwm A, eventually_gt_atTop 0] with n havg hsum hn
  have h1 := (smoothing_bound T x hU0 hw hU hs hn hD hosc).trans
    (mul_le_mul_of_nonneg_left hsum hη.le)
  have h2 : |(∑ i ∈ sq (A*n), T.avg (n/D) (U (F (atScale n i))) (T.shift i x)) -
      ∑ i ∈ sq (A*n), V (F (atScale n i))| ≤ C * (n:ℝ)^2 * η := by
    refine (sum_difference (b := η) ?_).trans (mul_le_mul_of_nonneg_right (scaled_card A hn) hη.le)
    exact fun i hi ↦ havg i hi _ (Set.mem_range_self _)
  rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg (n:ℝ)), div_le_iff₀ (by positivity)]
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  change η * (B * (n:ℝ)^2) + C * (n:ℝ)^2 * η = ε * (n:ℝ)^2
  calc
    _ = η * (B + C) * (n:ℝ)^2 := by ring
    _ = _ := by rw [show η * (B + C) = ε from div_mul_cancel₀ _ hBC.ne']

/-- A continuous, compactly supported parameter field can be used in the
macroscopic averages, with the limit given by integrating the limiting field. -/
theorem weightedLemma : WeightedLemma := by
  intro X E _ _ T x U V w c hU0 hV0 hw hU hV hwm hu F hF A hs
  have hv : LipschitzWith ⟨|c|, abs_nonneg _⟩ V := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, mul_comm]
    exact (hV a b).trans (mul_le_mul_of_nonneg_left (le_abs_self c) (norm_nonneg _))
  have hr := riemann2 (hv.continuous.comp hF) A
    (fun y hy ↦ by rw [Function.comp_apply, hs y hy, hV0])
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [weighted_difference hU0 hw hU hV hwm hu hF hs (half_pos hε),
    Metric.tendsto_nhds.mp hr _ (half_pos hε)] with n hdiff hriem
  rw [Real.dist_eq] at hriem ⊢
  exact (abs_sub_le _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt hdiff hriem).trans_eq (add_halves ε))

end
end Four

/- # Invariant limits of weighted, equivariantly modified orbits

A finite weighted orbit gives a probability law after dividing out its total mass.
That mass has a Riemann sum limit. To see invariance, absorb the weight and the
modification into a compactly supported field of continuous tests and translate
the summation variable.
-/

namespace Four.Act
noncomputable section
open MeasureTheory Filter Topology Finset

/-- Factor out the mass of a finite positive combination of Dirac measures.
When the mass is zero, any probability measure will do. -/
private lemma weighted_dirac {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (s : Finset Z) (w : Z → ℝ) (hw : ∀ i, 0 ≤ w i) (a : Z → Y) :
    ∃ ν : ProbabilityMeasure Y, ∀ f : Y → ℝ,
      (∑ i ∈ s, w i * f (a i)) = (∑ i ∈ s, w i) * ∫ y, f y ∂(ν : Measure Y) := by
  have hn : ∀ i ∈ s, 0 ≤ w i := fun i _ => hw i
  by_cases h0 : ∑ i ∈ s, w i = 0
  · refine ⟨diracProba (a 0), fun f => ?_⟩
    rw [h0, zero_mul]
    exact sum_eq_zero fun i hi => mul_eq_zero_of_left ((sum_eq_zero_iff_of_nonneg hn).mp h0 i hi) _
  have hp : 0 < ∑ i ∈ s, w i := lt_of_le_of_ne (sum_nonneg hn) (Ne.symm h0)
  let m := ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (a i)
  have hm : IsProbabilityMeasure ((ENNReal.ofReal (∑ i ∈ s, w i))⁻¹ • m) := by
    unfold m
    rw [isProbabilityMeasure_iff, Measure.smul_apply, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hn]
    exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top
  refine ⟨⟨_, hm⟩, fun f => ?_⟩
  change _ = _ * ∫ y, f y ∂((ENNReal.ofReal (∑ i ∈ s, w i))⁻¹ • m)
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le,
    smul_eq_mul, mul_inv_cancel_left₀ h0]
  unfold m
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul, integral_dirac]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X]

/-- A common limit for all continuous tests; the sampled points here are arbitrary. -/
private lemma weighted_limit (φ : P → ℝ) (hφ : Continuous φ) (hn : ∀ y, 0 ≤ φ y)
    (A : ℕ) (hs : ∀ y, (A : ℝ) ≤ ‖y‖ → φ y = 0) (a : ℕ → Z → X)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) :
    ∃ k ≤ l, k.NeBot ∧ ∃ μ : ProbabilityMeasure X, ∀ f : X → ℝ, Continuous f →
      Tendsto (fun n : ℕ => (∑ i ∈ sq (A*n), φ (atScale n i) * f (a n i)) / (n:ℝ)^2)
        k (𝓝 ((∫ y, φ y) * ∫ z, f z ∂(μ : Measure X))) := by
  choose ν hν using fun n : ℕ => weighted_dirac (sq (A*n)) (fun i => φ (atScale n i))
    (fun _ => hn _) (a n)
  let U := Ultrafilter.of l
  have hU : (U : Filter ℕ) ≤ l := Ultrafilter.of_le l
  let μ := (U.map ν).lim
  have ht : Tendsto ν (U : Filter ℕ) (𝓝 μ) := (U.map ν).le_nhds_lim
  refine ⟨(U : Filter ℕ), hU, inferInstance, μ, fun f hf => ?_⟩
  have hr := (riemann2 hφ A hs).mono_left (hU.trans hl)
  have hf' := ProbabilityMeasure.continuous_integral_continuousMap (⟨f, hf⟩ : C(X, ℝ))
  refine (hr.mul ((hf'.tendsto μ).comp ht)).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, ContinuousMap.coe_mk, hν n f, div_mul_eq_mul_div]
  rfl

/-- For a translated sum we can change the index and extend by zero to the
same enlarged square as for the untranslated sum. -/
private lemma skew_reindex {Y : Type} [TopologicalSpace Y] {F : P → C(Y, ℝ)} {A n : ℕ}
    (hs : ∀ y, (A : ℝ) ≤ ‖y‖ → F y = 0) (hn : 0 < n) {j : Z} (hj : j ∈ sq n) (a : Z → Y) :
    (∑ i ∈ sq (A*n), F (atScale n i) (a (j+i))) =
      ∑ i ∈ sq ((A+1)*n), F (atScale n (i-j)) (a i) := by
  have hsub : sqAt j (A*n) ⊆ sq ((A+1)*n) := by
    intro i hi
    rw [Nat.succ_mul]
    simp only [mem_sqAt, sq, mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub] at hi hj ⊢
    omega
  calc
    _ = ∑ i ∈ sqAt j (A*n), F (atScale n (i-j)) (a i) := by
      rw [sqAt, sum_map]
      refine sum_congr rfl fun i _ => ?_
      change _ = F (atScale n (i+j-j)) (a (i+j))
      rw [add_sub_cancel_right, add_comm i j]
    _ = _ := by
      refine sum_subset hsub fun i _ hi => ?_
      have h : (A : ℝ) < ‖atScale n (i-j)‖ :=
        lt_of_not_ge fun h' => hi (mem_sqAt.mpr ((atScale_mem hn).mpr h'))
      rw [hs _ h.le, ContinuousMap.zero_apply]

/-- Translation of the sampled points has vanishing effect. After reindexing, the
arguments of the continuous test field differ by just `j/n`, uniformly in `i`. -/
private lemma skew_shift {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {F : P → C(Y, ℝ)} (hF : Continuous F) {A : ℕ} (hs : ∀ y, (A : ℝ) ≤ ‖y‖ → F y = 0)
    (a : ℕ → Z → Y) (j : Z) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ sq (A*n), F (atScale n i) (a n (j+i))) / (n:ℝ)^2 -
      (∑ i ∈ sq (A*n), F (atScale n i) (a n i)) / (n:ℝ)^2) atTop (𝓝 0) := by
  have hcompact : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) A) ?_
    intro y hy
    exact mem_closedBall_zero_iff.mpr (le_of_not_ge fun h => hy (hs y h))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let B := 2 * (A+1) + 1
  have hB : 0 < (B : ℝ)^2 := by unfold B; positivity
  let η := ε / (B : ℝ)^2
  have hη : 0 < η := div_pos hε hB
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (hcompact.uniformContinuous_of_continuous hF) η hη
  have hl : Tendsto (fun n : ℕ => ‖j‖ / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖j‖,
    hl.eventually (gt_mem_nhds hδ)] with n hn hj hsmall
  have hosc (i : Z) : |F (atScale n (i-j)) (a n i) - F (atScale n i) (a n i)| < η := by
    rw [← Real.norm_eq_abs, ← ContinuousMap.sub_apply]
    refine (ContinuousMap.norm_coe_le_norm _ _).trans_lt ?_
    rw [← dist_eq_norm]
    apply hcont
    have heq : atScale n i - atScale n (i-j) = atScale n j :=
      sub_eq_iff_eq_add'.mpr (by rw [← atScale_add, sub_add_cancel])
    rw [dist_comm, dist_eq_norm, heq, atScale_norm]
    exact hsmall
  have h0 := skew_reindex hs hn (j := 0) (by simp [mem_sq]) (a n)
  simp only [zero_add, sub_zero] at h0
  rw [Real.dist_eq, sub_zero, skew_reindex hs hn (mem_sq.mpr hj) (a n), h0, ← sub_div,
    abs_div, abs_of_nonneg (sq_nonneg (n:ℝ)), div_lt_iff₀ (by positivity), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  calc
    _ < ∑ _i ∈ sq ((A+1)*n), η :=
      sum_lt_sum_of_nonempty (card_pos.mp (sq_card_pos _)) (fun i _ => hosc i)
    _ ≤ ε * (n:ℝ)^2 := by
      rw [sum_const, nsmul_eq_mul]
      have hcard : ((sq ((A+1)*n)).card : ℝ) ≤ (B:ℝ)^2 * (n:ℝ)^2 := by
        rw [sq_card, ← mul_pow]
        have h : 2 * ((A+1)*n) + 1 ≤ B*n := by
          unfold B
          rw [add_mul (2*(A+1)), one_mul, mul_assoc]
          exact add_le_add le_rfl hn
        exact_mod_cast Nat.pow_le_pow_left h 2
      refine (mul_le_mul_of_nonneg_right hcard hη.le).trans_eq ?_
      rw [mul_right_comm, show (B:ℝ)^2 * η = ε from mul_div_cancel₀ _ hB.ne']

/-- Weighted orbit samples modified by a slowly varying equivariant map have a
common invariant limiting law on a refinement of any filter tending to infinity. -/
theorem skew_law (T : Act X) (D : P → X → X) (hd : Continuous (Function.uncurry D))
    (he : ∀ y i x, T.shift i (D y x) = D y (T.shift i x))
    (φ : P → ℝ) (hφ : Continuous φ) (hn : ∀ y, 0 ≤ φ y) (hp : 0 < ∫ y, φ y)
    (A : ℕ) (hs : ∀ y, (A:ℝ) ≤ ‖y‖ → φ y = 0)
    (x : ℕ → X) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) :
    ∃ k ≤ l, k.NeBot ∧ ∃ μ ∈ T.Inv, ∀ f : X → ℝ, Continuous f →
      Tendsto (fun n : ℕ => (∑ i ∈ sq (A*n),
        φ (atScale n i) * f (D (atScale n i) (T.shift i (x n)))) / (n:ℝ)^2)
        k (𝓝 ((∫ y, φ y) * ∫ z, f z ∂(μ : Measure X))) := by
  obtain ⟨k, hk, hk', μ, hμ⟩ := weighted_limit φ hφ hn A hs
    (fun n i => D (atScale n i) (T.shift i (x n))) hl
  refine ⟨k, hk, hk', μ, ?_, hμ⟩
  intro j
  refine ⟨(T.cont j).measurable, ?_⟩
  suffices μ.map (T.cont j).measurable.aemeasurable = μ from
    congrArg ProbabilityMeasure.toMeasure this
  apply prob_eq_of_integrals_eq
  intro f
  rw [ProbabilityMeasure.toMeasure_map, integral_map (T.cont j).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  let F : C(P, C(X, ℝ)) := ContinuousMap.curry
    ⟨fun z : P × X => φ z.1 * f (D z.1 z.2), (hφ.comp continuous_fst).mul (f.continuous.comp hd)⟩
  have hsF : ∀ y, (A : ℝ) ≤ ‖y‖ → F y = 0 := by
    intro y hy
    ext z
    change φ y * f (D y z) = 0
    rw [hs y hy, zero_mul]
  apply mul_left_cancel₀ hp.ne'
  apply sub_eq_zero.mp
  have ht := hμ (fun z => f (T.shift j z)) (f.continuous.comp (T.cont j))
  refine tendsto_nhds_unique (ht.sub (hμ f f.continuous)) ?_
  have hh := skew_shift F.continuous hsF (fun n i => T.shift i (x n)) j
  refine (hh.mono_left (hk.trans hl)).congr' (Eventually.of_forall fun n => ?_)
  simp only [F, ContinuousMap.curry_apply, ContinuousMap.coe_mk, T.add, he]

end
end Four.Act
