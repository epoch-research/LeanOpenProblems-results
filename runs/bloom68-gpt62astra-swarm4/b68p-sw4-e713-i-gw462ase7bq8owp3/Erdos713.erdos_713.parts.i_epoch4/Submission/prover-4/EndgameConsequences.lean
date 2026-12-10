import Submission.Endgame

/-! # Alternate family interface and uniform separation at valley orders

The family theorem may assume a two-sided density limit, although the base extraction
only supplies a lower bound. Spanning edge deletion bridges the difference, without
assuming a separate sharp upper bound for the family.
-/

open Filter Finset SimpleGraph
open scoped Topology

namespace E713.Endgame

open scoped Classical in
/-- Any smaller integer edge count is realized by a spanning subgraph. -/
theorem exists_spanning_edges {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ G.edgeFinset.card) : ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeFinset.card = k := by
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq hk
  let H := fromEdgeSet (s : Set (Sym2 V))
  have he : H.edgeFinset = s := by
    ext e
    rw [mem_edgeFinset, edgeSet_fromEdgeSet]
    exact ⟨And.left, fun h ↦ ⟨h, not_isDiag_of_mem_edgeFinset (hs h)⟩⟩
  exact ⟨H, edgeFinset_subset_edgeFinset.mp (by rwa [he]), by convert! (congrArg Finset.card he).trans hcard⟩

open scoped Classical in
/-- Preserve the orders while changing one-sided near density into a genuine limit,
by keeping at most `⌈m√m/2⌉` unordered edges per graph. -/
theorem exists_normalized_subgraphs {m : ℕ → ℕ} (F : (i : ℕ) → SimpleGraph (Fin (m i)))
    (hm : Tendsto m atTop atTop) (hd : LowerDense m (fun i ↦ (F i).edgeFinset.card)) :
    ∃ H : (i : ℕ) → SimpleGraph (Fin (m i)), (∀ i, H i ≤ F i) ∧
      Tendsto (fun i ↦ 2 * ((H i).edgeFinset.card : ℝ) / CapClip.rate (m i)) atTop (𝓝 1) := by
  let r := fun i ↦ CapClip.rate (m i)
  let k := fun i ↦ min (F i).edgeFinset.card ⌈r i / 2⌉₊
  choose H hle he using fun i ↦ exists_spanning_edges (F i) (k := k i) (min_le_left ..)
  have hrate : Tendsto r atTop atTop := by
    simpa only [r, CapClip.rate_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/2)).comp (tendsto_natCast_atTop_atTop.comp hm)
  refine ⟨H, hle, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · let ε := (1-a)/2
    have hε : 0 < ε := half_pos (sub_pos.mpr ha)
    filter_upwards [hd ε hε, hm.eventually_gt_atTop 0] with i hl hi
    have hr : 0 < r i := CapClip.rate_pos hi
    rw [he, lt_div_iff₀ hr]
    change a * r i < 2 * ((min _ _ : ℕ) : ℝ)
    rw [Nat.cast_min, mul_min_of_nonneg _ _ (by norm_num), lt_min_iff]
    exact ⟨(mul_lt_mul_of_pos_right (show a < 1-ε by dsimp [ε]; linarith) hr).trans_le hl,
      (mul_lt_mul_of_pos_right ha hr).trans_le (by linarith only [Nat.le_ceil (r i / 2)])⟩
  · filter_upwards [hrate.eventually_gt_atTop (2/(b-1)), hm.eventually_gt_atTop 0] with i hlarge hi
    have hlarge' := (div_lt_iff₀ (sub_pos.mpr hb)).mp hlarge
    have hceil := Nat.ceil_lt_add_one (a := r i / 2) (div_nonneg (CapClip.rate_nonneg _) (by norm_num))
    have hk : (k i : ℝ) ≤ ⌈r i / 2⌉₊ := by exact_mod_cast min_le_right ..
    rw [he, div_lt_iff₀ (CapClip.rate_pos hi)]
    change 2 * (k i : ℝ) < b * r i
    nlinarith only [hlarge', hceil, hk]

open scoped Classical in
/-- An equality-limit family theorem suffices for the one-sided input to `spec_negation`. -/
theorem familyScale_of_density_limit
    (h : ∀ (m : ℕ → ℕ) (F : (i : ℕ) → SimpleGraph (Fin (m i))), Tendsto m atTop atTop →
      (∀ i, SqFree (F i)) → (∀ i, B.Free (F i)) →
      Tendsto (fun i ↦ 2 * ((F i).edgeFinset.card : ℝ) / CapClip.rate (m i)) atTop (𝓝 1) →
      ∃ a : ℕ → ℕ, Tendsto (fun i ↦ Real.sqrt (m i : ℝ) / (2 : ℝ)^(a i)) atTop (𝓝 1)) : FamilyScale := by
  intro m F hm hsq hf hd
  obtain ⟨H, hle, hlim⟩ := exists_normalized_subgraphs F hm hd
  exact h m H hm (fun i _ _ _ _ hab hbc hcd hda ↦ hsq i (hle i hab) (hle i hbc) (hle i hcd) (hle i hda))
    (fun i hj ↦ hf i (hj.trans_le (hle i))) hlim

/-- The inputs in fact imply a *fixed* gap below the peak along all sufficiently
large valley orders, not just the failure of convergence there. -/
theorem uniform_valley_gap (hc : CapClip.CappedEnergyCleanup J (Real.sqrt 8))
    (hb : CappedBases) (hs : FamilyScale) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
    Obstruction.dens (fun j ↦ extremalNumber j J) (Obstruction.v i) ≤ Real.sqrt 8 - δ := by
  let f := Obstruction.dens (fun j ↦ extremalNumber j J)
  let err := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)
  have hu := cappedUpper_of_cleanup (Real.sqrt_nonneg _) hc
  by_contra bad
  have hfre (k : ℕ) : ∃ᶠ i in atTop, Real.sqrt 8 - err k < f (Obstruction.v i) := by
    change ¬ ∀ᶠ i in atTop, ¬ Real.sqrt 8 - err k < f (Obstruction.v i)
    exact fun hh ↦ bad ⟨err k, by dsimp [err]; positivity, hh.mono fun i hi ↦ le_of_not_gt hi⟩
  obtain ⟨s, hsmono, hlow⟩ := extraction_forall_of_frequently hfre
  have hn := Obstruction.tendsto_v_atTop.comp hsmono.tendsto_atTop
  have he : Tendsto (fun i ↦ Real.sqrt 8 - err i) atTop (𝓝 (Real.sqrt 8)) := by
    simpa [err] using (tendsto_const_nhds (x := Real.sqrt 8)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : Tendsto (f ∘ (Obstruction.v ∘ s)) atTop (𝓝 (Real.sqrt 8)) := by
    apply tendsto_order.mpr
    refine ⟨fun l hl ↦ (he.eventually_const_lt hl).mono fun i h ↦ h.trans (hlow i), fun u hu' ↦ ?_⟩
    let ε := (u - Real.sqrt 8)/2
    have hε : 0 < ε := half_pos (sub_pos.mpr hu')
    exact (hn.eventually (CapClip.uncapped_upper_density J (Real.sqrt_nonneg _) hu ε hε)).mono
      fun i hi ↦ hi.trans_lt (by dsimp [ε]; linarith)
  obtain ⟨a, ha⟩ := scale_of_peak hu hc hb hs hn hp
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp ha ((1 : ℝ)/4) (by norm_num)).exists
  rw [Real.dist_eq] at hi
  exact (Obstruction.valley_pow_gap (s i) (a i)).not_gt hi

end E713.Endgame
