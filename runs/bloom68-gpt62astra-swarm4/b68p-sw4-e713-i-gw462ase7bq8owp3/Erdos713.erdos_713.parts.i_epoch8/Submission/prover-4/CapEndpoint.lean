import Submission.CapProjection
import Submission.CapPlane

/-! # The midpoint criterion for the cap template

The affine peak construction forces the exponent and bounds the leading coefficient of any
positive power asymptotic for `H` under the coarse upper bound. Thus failure of the corresponding
eventual lower bound at the midpoints suffices to refute the universal assertion. The midpoint
extremizers are provided independently of either hypothesis.
-/

namespace Cap713

open Filter SimpleGraph
open scoped Topology

/-- Orders halfway (on the logarithmic scale) between consecutive peak orders. -/
abbrev Mid (k : ℕ) : ℕ := 2 * t * 4 ^ (k + 1)

private theorem star_zero_adj {p : Fin 7} (hp : p ∈ block 0) :
    H.Adj (.inr (.star 0)) (.inl (.pt (starPos 0 p))) := ⟨hp, rfl⟩

open scoped Classical in
/-- The column of the first star has distinct neighbors at its `0` and `1` incidences. -/
theorem two_le_H_edges : 2 ≤ H.edgeFinset.card := by
  have h : 1 < (H.neighborFinset (.inr (.star 0))).card := by
    refine Finset.one_lt_card.mpr ⟨.inl (.pt (starPos 0 0)), ?_, .inl (.pt (starPos 0 1)), ?_, ?_⟩
    · simpa only [mem_neighborFinset] using star_zero_adj (p := 0) (by decide)
    · simpa only [mem_neighborFinset] using star_zero_adj (p := 1) (by decide)
    · decide
  rw [card_neighborFinset_eq_degree] at h
  exact (show 2 ≤ H.degree (.inr (.star 0)) from h).trans (H.degree_le_card_edgeFinset _)

open scoped Classical in
/-- The extremal number at each midpoint is attained on exactly `Fin (Mid k)`. -/
theorem exists_mid_extremizer (k : ℕ) : ∃ G : SimpleGraph (Fin (Mid k)),
    H.Free G ∧ G.edgeFinset.card = extremalNumber (Mid k) H := by
  have hH : H ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨_, _, star_zero_adj (p := 0) (by decide)⟩
  obtain ⟨G, d, hG⟩ := exists_isExtremal_free (V := Fin (Mid k)) hH
  refine ⟨G, hG.prop, ?_⟩
  have he := card_edgeFinset_of_isExtremal_free hG
  rw [Fintype.card_fin] at he
  simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using he

/-- A choice of actual extremal graphs, available as a family for arguments along the midpoints. -/
noncomputable def midExtremizer (k : ℕ) : SimpleGraph (Fin (Mid k)) :=
  (exists_mid_extremizer k).choose

theorem midExtremizer_free (k : ℕ) : H.Free (midExtremizer k) :=
  (exists_mid_extremizer k).choose_spec.1

open scoped Classical in
theorem midExtremizer_edge_count (k : ℕ) :
    (midExtremizer k).edgeFinset.card = extremalNumber (Mid k) H :=
  (exists_mid_extremizer k).choose_spec.2

private theorem tendsto_scaled_order {d : ℕ} (hd : 0 < d) :
    Tendsto (fun k : ℕ ↦ d * 4 ^ (k + 1)) atTop atTop := by
  apply StrictMono.tendsto_atTop
  intro a b hab
  exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by decide : 1 < (4 : ℕ))
    (Nat.succ_lt_succ hab)) hd

/-- Midpoint orders tend to infinity, so a full-sequence limit restricts to them. -/
theorem tendsto_mid : Tendsto Mid atTop atTop := tendsto_scaled_order (by decide : 0 < 2 * t)

/-- Any limit of the full normalized sequence is at least the coefficient forced by the peaks. -/
theorem peak_le_of_normalized_limit {A : ℝ} (hlim : Tendsto
    (fun n : ℕ ↦ (extremalNumber n H : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 A)) :
    Real.sqrt t / 2 ≤ A := by
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  have hp := hlim.comp (tendsto_scaled_order (by decide : 0 < t))
  exact ge_of_tendsto hp ((eventually_peak_lower_of_free
    (peak_free_of_rejection (@template_free_of_linear)) hb).mono fun _ h ↦ h.le)

private theorem tendsto_div_power_of_equivalent {f : ℕ → ℝ} {a c : ℝ}
    (h : Asymptotics.IsEquivalent atTop f (fun n : ℕ ↦ c * (n : ℝ) ^ a)) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ a) atTop (𝓝 c) := by
  obtain ⟨u, hu, he⟩ := h.exists_eq_mul
  have huc : Tendsto (fun n ↦ u n * c) atTop (𝓝 c) := by simpa only [one_mul] using hu.mul_const c
  apply huc.congr'
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  change f n = u n * (c * (n : ℝ) ^ a) at hn
  rw [hn, ← mul_assoc, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) _).ne']

private theorem tendsto_power_ratio_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a / (n : ℝ) ^ b) atTop (𝓝 0) := by
  apply ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub (Nat.cast_pos.mpr hn)]

/-- A positive power law under the coarse upper bound must have exponent `3/2`. The normalized
counts then converge to its coefficient, which cannot be smaller than `√t / 2`. -/
theorem power_law_endpoint (hupper : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)) {α c : ℝ} (hc : 0 < c)
    (hlaw : Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ) ^ α)) :
    α = 3 / 2 ∧ Real.sqrt t / 2 ≤ c ∧
      Tendsto (fun n : ℕ ↦ (extremalNumber n H : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 c) := by
  obtain ⟨C, -, hC⟩ := hupper
  have hlim := tendsto_div_power_of_equivalent hlaw
  have hα : α = 3 / 2 := by
    rcases lt_trichotomy α (3 / 2 : ℝ) with ha | ha | ha
    · -- A smaller exponent would make the peak normalization tend to zero.
      have hzero := hlim.mul (tendsto_power_ratio_zero ha)
      rw [mul_zero] at hzero
      have normZero : Tendsto (fun n : ℕ ↦ (extremalNumber n H : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))
          atTop (𝓝 0) := by
        apply hzero.congr'
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        field_simp [(Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne']
      have ht : 0 < (t : ℝ) := by exact_mod_cast (by decide : 0 < t)
      exact ((div_pos (Real.sqrt_pos.2 ht) (by norm_num : (0 : ℝ) < 2)).not_ge
        (peak_le_of_normalized_limit normZero)).elim
    · exact ha
    · -- A larger exponent would force the positive power-law coefficient to be at most zero.
      have hzero : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) ^ α))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_power_ratio_zero ha).const_mul C
      apply (hc.not_ge (le_of_tendsto_of_tendsto' hlim hzero ?_)).elim
      intro n
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hC n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  subst α
  exact ⟨rfl, peak_le_of_normalized_limit hlim, hlim⟩

open scoped Classical in
/-- Conditional disproof: a midpoint gap is incompatible with the universal power-law assertion.
The conclusion is written out so the problem file can import this module without an import cycle. -/
theorem disproof_of_midpoint_gap
    (hupper : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ))
    (hmid : ¬ (∀ c : ℝ, c < Real.sqrt t / 2 → ∀ᶠ k : ℕ in atTop,
      c ≤ (extremalNumber (Mid k) H : ℝ) / (Mid k : ℝ) ^ (3 / 2 : ℝ))) :
    ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α)) := by
  intro hall
  let F : SimpleGraph (Fin (Fintype.card (Row ⊕ Col))) := H.overFin rfl
  let e : H ≃g F := H.overFinIso rfl
  have hb : F.IsBipartite := Colorable.of_hom e.symm.toHom (inc_isBipartite req)
  obtain ⟨α, c, -, hc, hF⟩ := hall _ F hb (two_le_H_edges.trans_eq e.card_edgeFinset_eq)
  have hH : Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ) ^ α) := by
    simpa only [← extremalNumber_congr_right e] using hF
  obtain ⟨-, hpeak, hlim⟩ := power_law_endpoint hupper hc hH
  apply hmid
  intro b hb
  exact ((hlim.comp tendsto_mid).eventually_const_lt (hb.trans_le hpeak)).mono fun _ h ↦ h.le

end Cap713
