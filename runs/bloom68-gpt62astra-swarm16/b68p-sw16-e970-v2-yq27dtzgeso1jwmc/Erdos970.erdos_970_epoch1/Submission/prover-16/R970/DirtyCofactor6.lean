import Mathlib

/-! # Cofactor size on the marked-box dyad

The frozen part is *not* included here. The cofactor is exactly `P * u.prod`,
where `u` consists of the short slots **and** the variable row slot (not the
following two frozen guard slots). All eventual thresholds precede `P,u`.
-/

namespace Erdos970.DirtyCofactor6
open Real Filter
open scoped Topology

/-- The logarithmic cost of a fixed-length mesoscopic block fits in any fixed
positive fraction of `L`. The additive term pays the terminal window constant. -/
theorem eventually_log_budget (a K : ℝ) {θ δ : ℝ} (hθ : θ < 1) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, a + K * L ^ θ ≤ δ * L := by
  have hsub : Tendsto (fun L : ℝ => L ^ (θ - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hθ)
  have hrat : Tendsto (fun L : ℝ => a / L + K * L ^ (θ - 1)) atTop (𝓝 0) := by
    simpa only [id_eq, mul_zero, add_zero] using
      ((tendsto_const_nhds (x := a)).div_atTop (tendsto_id (α := ℝ))).add (hsub.const_mul K)
  filter_upwards [hrat.eventually_lt_const hδ, eventually_gt_atTop (0:ℝ)] with L h hL
  change a / L + K * L ^ (θ - 1) < δ at h
  rw [rpow_sub hL, rpow_one, ← mul_div_assoc, ← add_div, div_lt_iff₀ hL] at h
  exact h.le

/-- Scalar envelope with the actual terminal slack `9/5`. Thus the conclusion
also works with any output exponent *strictly* larger than the terminal one. -/
theorem eventually_envelope (K : ℝ) {θ t r : ℝ} (hθ : θ < 1) (htr : t < r) :
    ∀ᶠ H : ℝ in atTop, (9/5) * H ^ t * exp (K * (log H) ^ θ) ≤ H ^ r := by
  filter_upwards [tendsto_log_atTop.eventually
    (eventually_log_budget (log (9/5)) K hθ (sub_pos.mpr htr)), eventually_gt_atTop (0:ℝ)]
    with H hb hH
  calc (9/5) * H ^ t * exp (K * (log H) ^ θ) =
      exp (log (9/5) + log H * t + K * (log H) ^ θ) := by
        rw [exp_add, exp_add, exp_log (by norm_num : (0:ℝ) < 9/5), rpow_def_of_pos hH t]
    _ ≤ exp (log H * r) := exp_le_exp.mpr (by linarith only [hb])
    _ = H ^ r := (rpow_def_of_pos hH r).symm

/-- Scalar version: a common threshold for arbitrary terminal and block values.
No lower bound on the terminal is needed. -/
theorem eventually_scalar44 (K : ℝ) : ∀ᶠ H : ℝ in atTop,
    ∀ P G : ℝ, 0 ≤ G → P ≤ (9/5)*H^(43/100 : ℝ) →
      G ≤ exp (K * (log H)^(8/100 : ℝ)) → P * G ≤ H^(44/100 : ℝ) := by
  filter_upwards [eventually_envelope K (by norm_num : (8/100:ℝ)<1)
    (by norm_num : (43/100:ℝ)<44/100), eventually_gt_atTop (0:ℝ)] with H h hH
  intro P G hG hP hg
  exact (mul_le_mul hP hg hG (by positivity)).trans h

/-- Finite `List.prod` input. This holds even for a list containing zero, with
no distinctness, primality, ordering, or nonempty-list assumption. -/
theorem prod_le_exp_of_log_le (u : List ℕ) {Z : ℝ} (hu : ∀ q ∈ u, log (q:ℝ) ≤ Z) :
    (u.prod : ℝ) ≤ exp ((u.length:ℝ) * Z) := by
  induction u with
  | nil => simp
  | cons q u ih =>
    obtain ⟨hq, htail⟩ := List.forall_mem_cons.mp hu
    simp only [List.prod_cons, Nat.cast_mul, List.length_cons, Nat.cast_add_one, add_mul,
      one_mul, exp_add]
    rw [mul_comm (exp _)]
    exact mul_le_mul (le_exp_of_log_le hq) (ih htail) (Nat.cast_nonneg _) (exp_pos _).le

/-- The exact leaf-facing interface for the original natural prime list. Use
`simpa only [Nat.cast_mul]` to switch between the product of casts and one cast. -/
abbrev LeafBound (H : ℝ) (s : ℕ) (C : ℝ) := ∀ (P : ℕ) (u : List ℕ),
  u.length ≤ s+1 → (∀ q ∈ u, log (q:ℝ) ≤ C * (log H)^(8/100 : ℝ)) →
  (P:ℝ) ≤ (9/5) * H^(43/100 : ℝ) → (P:ℝ) * (u.prod:ℝ) ≤ H^(44/100 : ℝ)

/-- Uniform in every tag and every leaf at `H`; `C` is an arbitrary fixed real.
Neither a logarithm of `u.prod` nor positivity of `u.prod` is needed. -/
theorem eventually_prod44 (s : ℕ) (C : ℝ) : ∀ᶠ H : ℝ in atTop, LeafBound H s C := by
  filter_upwards [eventually_scalar44 (((s+1:ℕ):ℝ) * max C 0), eventually_ge_atTop (1:ℝ)]
    with H scalar hH
  intro P u hlen hu hP
  apply scalar P u.prod (Nat.cast_nonneg _) hP
  refine (prod_le_exp_of_log_le u hu).trans (exp_le_exp.mpr ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (log_nonneg hH) _)
  calc (u.length:ℝ) * C ≤ (u.length:ℝ) * max C 0 :=
         mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
    _ ≤ ((s+1:ℕ):ℝ) * max C 0 :=
         mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) (le_max_right _ _)

/-- Natural-height version for `H = B.D` in `MarkedBox12.Config`. -/
theorem eventually_prod44_nat (s : ℕ) (C : ℝ) : ∀ᶠ H : ℕ in atTop, LeafBound (H:ℝ) s C :=
  tendsto_natCast_atTop_atTop.eventually (eventually_prod44 s C)

/-- The exact conjunction extracted on an actual `Certified` leaf (f520). -/
abbrev MarkedInputs (H : ℝ) (s : ℕ) (hi : ℝ) (P : ℕ) (u : List ℕ) : Prop :=
  u.length = s+1 ∧ (∀ q ∈ u, log (q:ℝ) ≤ hi) ∧ (P:ℝ) ≤ (9/5) * H^(43/100 : ℝ)

/-- A caller with `B.hi` bounded by the outer `L^.08` may apply this directly
with `h` provided by `Certified.cofactorInputs6`. -/
theorem LeafBound.of_inputs {H hi : ℝ} {s P : ℕ} {u : List ℕ} (b : LeafBound H s 1)
    (hhi : hi ≤ (log H)^(8/100 : ℝ)) (h : MarkedInputs H s hi P u) :
    (P:ℝ) * (u.prod:ℝ) ≤ H^(44/100 : ℝ) := by
  apply b P u h.1.le _ h.2.2
  simpa only [one_mul] using fun q hq => (h.2.1 q hq).trans hhi

/-- Actual `Slab12.Dims.upper` uses `LowerFlow12.Flow.Yhi L = L^(7/100)`,
not `L^(8/100)`. The conversion is internal, so the caller need not supply
any numerical lower bound on its logarithm. -/
theorem eventually_inputs07_nat (s : ℕ) : ∀ᶠ H : ℕ in atTop,
    ∀ hi : ℝ, hi ≤ (log (H:ℝ))^(7/100 : ℝ) → ∀ (P : ℕ) (u : List ℕ),
      MarkedInputs (H:ℝ) s hi P u → (P:ℝ) * (u.prod:ℝ) ≤ (H:ℝ)^(44/100 : ℝ) := by
  filter_upwards [eventually_prod44_nat s 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with H b hL
  intro hi hhi P u h
  exact b.of_inputs (hhi.trans (rpow_le_rpow_of_exponent_le hL (by norm_num))) h

end Erdos970.DirtyCofactor6
