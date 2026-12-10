import Submission.FanHost

/-! # From coordinate-host peaks to power-law lower bounds

At the field orders `q = 2^(j+1)`, the host on `s r * q²` vertices gives a
normalized lower bound `1 - 1/(s r * q)`. Freeness is a hypothesis: none of
the asymptotic transfer depends on the proof that the fan is excluded.
-/

namespace Erdos713.Fan
open SimpleGraph Filter Asymptotics
open scoped Topology

/-- The geometric input needed at parameter `r`. -/
abbrev CoordinateFree (r : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2], (G r).Free (host (s r) K)

/-- Order of the host over `GaloisField 2 (j+1)`. -/
def peakSize (r j : ℕ) : ℕ := s r * (2 ^ (j + 1)) ^ 2

/-- Twice the extremal number divided by `n^(3/2)` and by the peak scale `√(s r)`. -/
noncomputable def normalized (r n : ℕ) : ℝ :=
  2 * (extremalNumber n (G r) : ℝ) / (n : ℝ) ^ (3/2 : ℝ) / Real.sqrt (s r)

theorem le_normalized_iff {r n : ℕ} (hr : 0 < s r) (hn : 0 < n) (x : ℝ) :
    x ≤ normalized r n ↔ x * Real.sqrt (s r) * (n : ℝ) ^ (3/2 : ℝ) ≤
      2 * (extremalNumber n (G r) : ℝ) := by
  rw [normalized, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]

/-- The exact lower bound before normalization or passage to the limit. -/
theorem peak_integer_lower {r : ℕ} (hfree : CoordinateFree r) (j : ℕ) :
    peakSize r j * (s r * 2 ^ (j + 1) - 1) ≤ 2 * extremalNumber (peakSize r j) (G r) := by
  let K := GaloisField 2 (j + 1)
  let : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = 2 ^ (j + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (Nat.succ_ne_zero _)
  simpa only [peakSize, hq] using host_extremal_lower (s r) K (hfree K)

private theorem peak_denominator (u q : ℕ) :
    Real.sqrt u * ((u * q ^ 2 : ℕ) : ℝ) ^ (3/2 : ℝ) = ((u * q ^ 2 : ℕ) : ℝ) * (u * (q : ℝ)) := by
  let n := u * q ^ 2
  change Real.sqrt u * (n : ℝ) ^ (3/2 : ℝ) = (n : ℝ) * (u * (q : ℝ))
  have hn : Real.sqrt n = Real.sqrt u * q := by
    simp only [n, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg u),
      Real.sqrt_sq (Nat.cast_nonneg q)]
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow, hn]
  calc
    _ = (n : ℝ) * ((Real.sqrt u * Real.sqrt u) * q) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg u)]

/-- Non-asymptotic normalized peak; the error is just the one discarded neighbor. -/
theorem peak_normalized_lower {r : ℕ} (hr : 0 < s r) (hfree : CoordinateFree r) (j : ℕ) :
    1 - ((s r : ℝ) * (2 : ℝ) ^ (j + 1))⁻¹ ≤ normalized r (peakSize r j) := by
  let q : ℕ := 2 ^ (j + 1)
  let n := peakSize r j
  have hq : 0 < q := pow_pos (by decide) _
  have hn : 0 < n := Nat.mul_pos hr (pow_pos hq 2)
  have huq : 1 ≤ s r * q := Nat.mul_pos hr hq
  have he : n * (s r * q - 1) ≤ 2 * extremalNumber n (G r) := peak_integer_lower hfree j
  have he' : (n : ℝ) * ((s r : ℝ) * q - 1) ≤ 2 * (extremalNumber n (G r) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub huq, Nat.cast_one, Nat.cast_two] using
      (Nat.cast_le (α := ℝ)).mpr he
  have hq' : (q : ℝ) = (2 : ℝ) ^ (j + 1) := by simp [q]
  have hden : Real.sqrt (s r) * (n : ℝ) ^ (3/2 : ℝ) = (n : ℝ) * ((s r : ℝ) * q) :=
    peak_denominator (s r) q
  rw [← hq', le_normalized_iff hr hn, mul_assoc, hden]
  calc
    _ = (n : ℝ) * ((s r : ℝ) * q - 1) := by
      have huq' : (s r : ℝ) * q ≠ 0 := by positivity
      change (1 - ((s r : ℝ) * q)⁻¹) * ((n : ℝ) * ((s r : ℝ) * q)) = _
      field_simp
    _ ≤ _ := he'

private theorem peak_floor_tendsto {r : ℕ} (hr : 0 < s r) :
    Tendsto (fun j : ℕ ↦ 1 - ((s r : ℝ) * (2 : ℝ) ^ (j + 1))⁻¹) atTop (𝓝 1) := by
  have hq : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (j + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp (tendsto_add_atTop_nat 1)
  simpa only [Pi.inv_apply, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((hq.const_mul_atTop (Nat.cast_pos.mpr hr)).inv_tendsto_atTop)

/-- The field-order subsequence has normalized values eventually at least `1 - ε`
for every `ε > 0`. No upper bound on these values is needed. -/
theorem normalized_peak {r : ℕ} (hr : 0 < s r) (hfree : CoordinateFree r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, 1 - ε ≤ normalized r (peakSize r j) := by
  filter_upwards [(peak_floor_tendsto hr).eventually_const_lt (show 1 - ε < 1 by linarith)]
    with j hj using hj.le.trans (peak_normalized_lower hr hfree j)

/-- These peaks occur at unbounded host orders. -/
theorem tendsto_peakSize {r : ℕ} (hr : 0 < s r) : Tendsto (peakSize r) atTop atTop := by
  apply tendsto_atTop_mono (f := fun j : ℕ ↦ 2 ^ (j + 1))
  · intro j
    unfold peakSize
    exact (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ hr)
  · exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp (tendsto_add_atTop_nat 1)

/-- Any finite limit of the full normalized sequence is at least one. -/
theorem one_le_of_normalized_tendsto {r : ℕ} (hr : 0 < s r) (hfree : CoordinateFree r) {u : ℝ}
    (hu : Tendsto (normalized r) atTop (𝓝 u)) : 1 ≤ u :=
  le_of_tendsto_of_tendsto' (peak_floor_tendsto hr) (hu.comp (tendsto_peakSize hr))
    (peak_normalized_lower hr hfree)

section PowerLaw
variable {r : ℕ} {α c : ℝ}

private theorem normalized_equivalent
    (hEq : (fun n : ℕ ↦ (extremalNumber n (G r) : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ)^α)) :
    normalized r ~[atTop] (fun n : ℕ ↦ (2 * c / Real.sqrt (s r)) * (n : ℝ)^(α - 3/2)) := by
  have he := (((IsEquivalent.refl (u := fun _ : ℕ ↦ (2 : ℝ))).mul hEq).div
    (IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ)^(3/2 : ℝ)))).div
    (IsEquivalent.refl (u := fun _ : ℕ ↦ Real.sqrt (s r)))
  apply he.congr_right
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change 2 * (c * (n : ℝ)^α) / (n : ℝ)^(3/2 : ℝ) / Real.sqrt (s r) = _
  rw [Real.rpow_sub (Nat.cast_pos.mpr hn)]
  ring

/-- At the critical exponent the normalized limit is finite and at least one;
at a larger exponent the normalized extremal numbers grow without bound. -/
theorem coordinate_peak_cases (hr : 0 < s r) (hfree : CoordinateFree r) (hc : 0 < c)
    (hEq : (fun n : ℕ ↦ (extremalNumber n (G r) : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ)^α)) :
    (α = 3/2 ∧ Real.sqrt (s r) / 2 ≤ c ∧
      Tendsto (normalized r) atTop (𝓝 (2 * c / Real.sqrt (s r)))) ∨
    (3/2 < α ∧ Tendsto (normalized r) atTop atTop) := by
  have he := normalized_equivalent hEq
  rcases lt_trichotomy α (3/2) with hlt | heq | hgt
  · have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)^(α - 3/2)) atTop (𝓝 0) := by
      simpa only [neg_sub, Function.comp_def] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
    have hu : Tendsto (normalized r) atTop (𝓝 0) := he.tendsto_nhds_iff.mpr
      (by simpa only [mul_zero] using ht.const_mul (2 * c / Real.sqrt (s r)))
    exact (zero_lt_one.not_ge (one_le_of_normalized_tendsto hr hfree hu)).elim
  · subst α
    have hu : Tendsto (normalized r) atTop (𝓝 (2 * c / Real.sqrt (s r))) := by
      apply he.tendsto_nhds_iff.mpr
      simp only [sub_self, Real.rpow_zero, mul_one]
      exact tendsto_const_nhds
    have h := (le_div_iff₀ (by positivity)).mp (one_le_of_normalized_tendsto hr hfree hu)
    exact Or.inl ⟨rfl, by linarith, hu⟩
  · refine Or.inr ⟨hgt, he.tendsto_atTop_iff.mpr ?_⟩
    exact ((tendsto_rpow_atTop (sub_pos.mpr hgt)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)

/-- A power law compatible with the coordinate peaks must have exponent at least `3/2`;
at equality its coefficient must be at least `√(s r)/2`. -/
theorem coordinate_peak (hr : 0 < s r) (hfree : CoordinateFree r) (hc : 0 < c)
    (hEq : (fun n : ℕ ↦ (extremalNumber n (G r) : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ)^α)) :
    3/2 ≤ α ∧ (α = 3/2 → Real.sqrt (s r)/2 ≤ c) := by
  rcases coordinate_peak_cases hr hfree hc hEq with ⟨heq, hlead, _⟩ | ⟨hgt, _⟩
  · exact ⟨heq.ge, fun _ ↦ hlead⟩
  · exact ⟨hgt.le, fun heq ↦ (hgt.ne' heq).elim⟩

/-- A power law propagates the coordinate lower bound to *all* sufficiently large
orders, including possible trough orders. No rough upper bound is assumed. -/
theorem peak_implies_trough (hr : 0 < s r) (hfree : CoordinateFree r) (hc : 0 < c)
    (hEq : Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n (G r) : ℝ))
      (fun n ↦ c * (n : ℝ)^α)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (1 - δ) * Real.sqrt (s r) * (n : ℝ)^(3/2 : ℝ) ≤
      2 * (extremalNumber n (G r) : ℝ) := by
  have hev : ∀ᶠ n : ℕ in atTop, 1 - δ ≤ normalized r n := by
    rcases coordinate_peak_cases hr hfree hc hEq with ⟨_, hlead, hu⟩ | ⟨_, hu⟩
    · have hscale : 1 ≤ 2 * c / Real.sqrt (s r) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      exact (hu.eventually_const_lt (show 1 - δ < _ by linarith)).mono fun _ h ↦ h.le
    · exact hu.eventually_ge_atTop _
  filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with n h hn
  exact (le_normalized_iff hr hn _).mp h

end PowerLaw

/-- The two summands of the fan vertex type give its bipartition. -/
theorem fan_bipartite (r : ℕ) : (G r).IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) : V r → Fin 2) ?_⟩
  rintro (a | a) (b | b) hab <;> simp [G, SimpleGraph.fromRel] at hab ⊢

open scoped Classical in
/-- The anchor-center edges of rows `u` and `v` exist for every `r`, even `r = 0`. -/
theorem fan_two_edges (r : ℕ) : 2 ≤ (G r).edgeFinset.card := by
  let e (b : Bundle) : Sym2 (V r) := s(Sum.inl (.anchor b), Sum.inr (.center b))
  have he (b : Bundle) : e b ∈ (G r).edgeFinset := by
    simp [e, mem_edgeFinset, adj_lr, rel, Clone.owner]
  apply Finset.one_lt_card.mpr
  exact ⟨e (.inl .u), he _, e (.inl .v), he _, by simp [e]⟩

/-- Positive power asymptotic as in the conjecture, on any vertex type. -/
abbrev HasPowerLaw {W : Type*} (F : SimpleGraph W) : Prop :=
  ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
    (fun n : ℕ ↦ (extremalNumber n F : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ)^α)

open scoped Classical in
/-- The conjecture on `Fin` as a hypothesis, not an axiom or an import of `Spec`. -/
abbrev FinConjecture : Prop :=
  ∀ (q : ℕ) (F : SimpleGraph (Fin q)), F.IsBipartite → 2 ≤ F.edgeFinset.card → HasPowerLaw F

open scoped Classical in
/-- Transport the `Fin` statement to an arbitrary finite vertex type by `overFinIso`. -/
theorem power_of_fin_conjecture (H : FinConjecture) {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hb : F.IsBipartite) (he : 2 ≤ F.edgeFinset.card) : HasPowerLaw F := by
  let q := Fintype.card W
  let F' := F.overFin (n := q) rfl
  let e : F ≃g F' := F.overFinIso rfl
  obtain ⟨α, c, hα, hc, hEq⟩ := H q F' (Colorable.of_hom e.symm.toHom hb)
    (he.trans_eq e.card_edgeFinset_eq)
  exact ⟨α, c, hα, hc, by simpa only [← extremalNumber_congr_right e] using hEq⟩

theorem fan_power_of_conjecture (H : FinConjecture) (r : ℕ) : HasPowerLaw (G r) :=
  power_of_fin_conjecture H (G r) (fan_bipartite r) (fan_two_edges r)

/-- Unlike the peak sizes, the orders `(2*s r)*4^j` need not be realized by field
hosts. The conjecture nevertheless propagates the full lower bound to these orders. -/
theorem conjecture_trough (H : FinConjecture) {r : ℕ} (hfree : CoordinateFree r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, 1 - ε ≤ normalized r ((2 * s r) * 4^j) := by
  have hr : 0 < s r := by unfold s; positivity
  obtain ⟨_, _, _, hc, hEq⟩ := fan_power_of_conjecture H r
  have ht : Tendsto (fun j : ℕ ↦ (2 * s r) * 4^j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ))).const_mul_atTop' (by positivity)
  filter_upwards [ht.eventually (peak_implies_trough hr hfree hc hEq hε)] with j hj
  exact (le_normalized_iff hr (by positivity) _).mpr hj

/-- The quantifiers when geometric freeness is supplied eventually in the gadget parameter:
the threshold in `j` may depend on `r` and `ε`. -/
theorem eventually_conjecture_trough (H : FinConjecture)
    (hfree : ∀ᶠ r : ℕ in atTop, CoordinateFree r) :
    ∀ᶠ r : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      1 - ε ≤ normalized r ((2 * s r) * 4^j) :=
  hfree.mono fun _ hf _ hε ↦ conjecture_trough H hf hε

#print axioms normalized_peak
#print axioms coordinate_peak
#print axioms peak_implies_trough
#print axioms eventually_conjecture_trough

end Erdos713.Fan

