import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scalar parameters for the far-key graph tail

`L` is the **logarithm of the stage place**, not the place. A maximum edge
weight of `W`, a maximum opposing-star mean of `L^(3/5)`, and a total mean of
at most `exp (-c*L/g)` are the inputs to the graph bound. The choices here
are uniform over all targets and all graphs with those bounds in one stage.
-/

namespace Erdos66.FarThreshold

open Filter
open scoped Topology

/-- Cutoff on an active star (in units of edge weight). -/
noncomputable def starCut (L W : ℝ) : ℕ := ⌈100 * W * L / Real.log L⌉₊

/-- Number of disjoint active edges to demand if all stars are small. -/
noncomputable def matchingSize (g c : ℝ) : ℕ := ⌈8 * g / c⌉₊

/-- Exponential Markov parameter for the weighted star. -/
noncomputable def tilt (L W : ℝ) : ℝ := Real.log L / (5 * W)

/-- Harmless constant in the budget after rounding both parameters up. -/
noncomputable def budgetConst (c : ℝ) : ℝ := 202 * (8 / c + 1)

/-- Scalar outputs for the matching/large-star dichotomy. `D` and `r` are
natural numbers, with real coercions in the inequalities. -/
structure Bounds (ε c L g W : ℝ) (D r : ℕ) (t : ℝ) : Prop where
  tilt_nonneg : 0 ≤ t
  budget : (2 : ℝ) * D * r ≤ ε * L
  star : -t * D + (Real.exp (t * W) - 1) / W * L ^ (3 / 5 : ℝ) ≤ -10 * L
  matching : 8 * g / c ≤ r
  match_pow : ∀ {μ₀ : ℝ}, 0 ≤ μ₀ → μ₀ ≤ Real.exp (-c * L / g) →
    μ₀ ^ r ≤ Real.exp (-8 * L)

/-- The cost of the matching, valid also at `μ₀ = 0` (no logarithm of the
mean is needed). -/
theorem mean_pow_le {c L g μ₀ : ℝ} {r : ℕ} (hc : 0 < c) (hg : 0 < g)
    (hL : 0 ≤ L) (hr : 8 * g / c ≤ r) (hμnn : 0 ≤ μ₀)
    (hμ : μ₀ ≤ Real.exp (-c * L / g)) : μ₀ ^ r ≤ Real.exp (-8 * L) := by
  have hrc := (div_le_iff₀ hc).mp hr
  calc
    μ₀ ^ r ≤ (Real.exp (-c * L / g)) ^ r := pow_le_pow_left₀ hμnn hμ _
    _ = Real.exp ((r : ℝ) * (-c * L / g)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-8 * L) := by
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc, div_le_iff₀ hg]
      linarith only [mul_le_mul_of_nonneg_right hrc hL]

private theorem starCut_upper {L W : ℝ} (hL : 1 < L) (hW : 1 ≤ W) :
    (starCut L W : ℝ) ≤ 101 * W * L / Real.log L := by
  have hlog := Real.log_pos hL
  have hL₀ : 0 ≤ L := le_trans zero_le_one hL.le
  have hW₀ : 0 ≤ W := le_trans zero_le_one hW
  have hone : 1 ≤ W * L / Real.log L := by
    rw [le_div_iff₀ hlog, one_mul]
    exact (Real.log_le_self hL₀).trans (le_mul_of_one_le_left hL₀ hW)
  calc
    (starCut L W : ℝ) ≤ 100 * W * L / Real.log L + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * W * L / Real.log L)).le
    _ ≤ 100 * W * L / Real.log L + W * L / Real.log L := add_le_add le_rfl hone
    _ = _ := by ring

private theorem matchingSize_upper {g c : ℝ} (hg : 1 ≤ g) (hc : 0 < c) :
    (matchingSize g c : ℝ) ≤ (8 / c + 1) * g := by
  have hg₀ := le_trans zero_le_one hg
  calc
    (matchingSize g c : ℝ) ≤ 8 * g / c + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * g / c)).le
    _ ≤ 8 * g / c + g := add_le_add le_rfl hg
    _ = _ := by ring

private theorem star_exponent {L W : ℝ} (hL : 1 < L) (hW : 1 ≤ W) :
    -tilt L W * starCut L W + (Real.exp (tilt L W * W) - 1) / W *
      L ^ (3 / 5 : ℝ) ≤ -10 * L := by
  have hL₀ := zero_lt_one.trans hL
  have hW₀ := zero_lt_one.trans_le hW
  have hlog := Real.log_pos hL
  have ht : 0 ≤ tilt L W := div_nonneg hlog.le (by positivity)
  have hd : 20 * L ≤ tilt L W * (starCut L W : ℝ) := calc
    20 * L = tilt L W * (100 * W * L / Real.log L) := by
      unfold tilt
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) ht
  have hexp : Real.exp (tilt L W * W) = L ^ (1 / 5 : ℝ) := by
    rw [Real.rpow_def_of_pos hL₀]
    congr 1
    unfold tilt
    field_simp
  have hcoef : (Real.exp (tilt L W * W) - 1) / W ≤ L ^ (1 / 5 : ℝ) := by
    rw [hexp, div_le_iff₀ hW₀]
    exact (sub_le_self _ zero_le_one).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hL₀.le _) hW)
  have hmgf : (Real.exp (tilt L W * W) - 1) / W * L ^ (3 / 5 : ℝ) ≤ L := calc
    _ ≤ L ^ (1 / 5 : ℝ) * L ^ (3 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hL₀.le _)
    _ = L ^ ((1 / 5 : ℝ) + 3 / 5) := (Real.rpow_add hL₀ _ _).symm
    _ ≤ L := Real.rpow_le_self_of_one_le hL.le (by norm_num)
  linarith only [hd, hmgf, hL₀]

/-- Pointwise selection. The only width/accuracy condition is
`202 * (8/c + 1) * (g*W) ≤ ε * log L`. -/
theorem select {ε c L g W : ℝ} (hc : 0 < c) (hL : 1 < L) (hg : 1 ≤ g)
    (hW : 1 ≤ W) (hcost : budgetConst c * (g * W) ≤ ε * Real.log L) :
    Bounds ε c L g W (starCut L W) (matchingSize g c) (tilt L W) := by
  have hL₀ := zero_lt_one.trans hL
  have hW₀ := zero_lt_one.trans_le hW
  have hlog := Real.log_pos hL
  have ht : 0 ≤ tilt L W := div_nonneg hlog.le (by positivity)
  have hr : 8 * g / c ≤ (matchingSize g c : ℝ) := Nat.le_ceil _
  refine ⟨ht, ?_, star_exponent hL hW, hr, fun hμnn hμ ↦
    mean_pow_le hc (zero_lt_one.trans_le hg) hL₀.le hr hμnn hμ⟩
  calc
    (2 : ℝ) * starCut L W * matchingSize g c ≤
        2 * (101 * W * L / Real.log L) * ((8 / c + 1) * g) := by
      gcongr
      · exact starCut_upper hL hW
      · exact matchingSize_upper hg hc
    _ = (budgetConst c * (g * W)) * L / Real.log L := by unfold budgetConst; ring
    _ ≤ (ε * Real.log L) * L / Real.log L := by gcongr
    _ = ε * L := by field_simp

/-- Make the existence quantifiers explicit for use with a graph theorem that
expects `D r : ℕ` and `t : ℝ`. -/
theorem exists_params {ε c L g W : ℝ} (hc : 0 < c) (hL : 1 < L) (hg : 1 ≤ g)
    (hW : 1 ≤ W) (hcost : budgetConst c * (g * W) ≤ ε * Real.log L) :
    ∃ (D r : ℕ) (t : ℝ), Bounds ε c L g W D r t :=
  ⟨_, _, _, select hc hL hg hW hcost⟩

/-- Decreasing the opposing-star mean only improves the exponent. -/
theorem Bounds.star_of_mean_le {ε c L g W t μ₁ : ℝ} {D r : ℕ}
    (B : Bounds ε c L g W D r t) (hW : 0 ≤ W) (hμ₁ : μ₁ ≤ L ^ (3 / 5 : ℝ)) :
    -t * D + (Real.exp (t * W) - 1) / W * μ₁ ≤ -10 * L := by
  have hcoef := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg B.tilt_nonneg hW))) hW
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hμ₁ hcoef)).trans B.star

/-- The union over the keys spends at most `2*L` of the exponent. There need
not be any nonempty keys at all. -/
theorem counted_exp_le {N : ℕ} {L x : ℝ} (hN : Real.log N ≤ 2 * L) (hx : x ≤ -10 * L) :
    (N : ℝ) * Real.exp x ≤ Real.exp (-8 * L) := by
  by_cases hz : N = 0
  · simp [hz, Real.exp_nonneg]
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  calc
    (N : ℝ) * Real.exp x = Real.exp (Real.log N + x) := by rw [Real.exp_add, Real.exp_log hN₀]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hN, hx])

/-- Scalar RHS of the graph bound when `N` counts the stars on both sides.
The two terms correspond to a large opposing star and a disjoint matching. -/
theorem Bounds.graph_rhs_le {ε c L g W t μ₀ μ₁ : ℝ} {D r N : ℕ}
    (B : Bounds ε c L g W D r t) (hL : 1 ≤ L) (hW : 0 ≤ W) (hN : Real.log N ≤ 2 * L)
    (hμ₀nn : 0 ≤ μ₀) (hμ₀ : μ₀ ≤ Real.exp (-c * L / g)) (hμ₁ : μ₁ ≤ L ^ (3 / 5 : ℝ)) :
    (N : ℝ) * Real.exp (-t * D + (Real.exp (t * W) - 1) / W * μ₁) + μ₀ ^ r ≤
      Real.exp (-7 * L) := by
  calc
    _ ≤ Real.exp (-8 * L) + Real.exp (-8 * L) := add_le_add
      (counted_exp_le hN (B.star_of_mean_le hW hμ₁)) (B.match_pow hμ₀nn hμ₀)
    _ = 2 * Real.exp (-8 * L) := by ring
    _ ≤ Real.exp L * Real.exp (-8 * L) := by
      gcongr
      linarith only [hL, Real.add_one_le_exp L]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Uniformly in the stages, `O(√(log L))` width suffices for *each fixed*
positive tolerance. The explicit choices do not depend on that tolerance. -/
theorem eventually_select {ι : Type*} {F : Filter ι} {L g W : ι → ℝ} {ε c C : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : Tendsto L F atTop) (hg : Tendsto g F atTop)
    (hW : ∀ᶠ i in F, 1 ≤ W i) (hslow : ∀ᶠ i in F, g i * W i ≤ C * Real.sqrt (Real.log (L i))) :
    ∀ᶠ i in F, Bounds ε c (L i) (g i) (W i)
      (starCut (L i) (W i)) (matchingSize (g i) c) (tilt (L i) (W i)) := by
  have hroot : Tendsto (fun i ↦ Real.sqrt (Real.log (L i))) F atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hL)
  have hB : 0 ≤ budgetConst c := by unfold budgetConst; positivity
  filter_upwards [hL.eventually_gt_atTop 1, hg.eventually_ge_atTop 1, hW, hslow,
    hroot.eventually_ge_atTop (budgetConst c * C / ε)] with i hi hgi hwi hsi hlarge
  apply select hc hi hgi hwi
  calc
    budgetConst c * (g i * W i) ≤ budgetConst c * (C * Real.sqrt (Real.log (L i))) :=
      mul_le_mul_of_nonneg_left hsi hB
    _ = (budgetConst c * C) * Real.sqrt (Real.log (L i)) := by ring
    _ ≤ (Real.sqrt (Real.log (L i)) * ε) * Real.sqrt (Real.log (L i)) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hlarge) (Real.sqrt_nonneg _)
    _ = ε * (Real.sqrt (Real.log (L i))) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Real.log_pos hi).le]

/-- Existence form with the usual mathlib Big-O notation. -/
theorem eventually_exists_params {ι : Type*} {F : Filter ι} {L g W : ι → ℝ} {ε c : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hL : Tendsto L F atTop) (hg : Tendsto g F atTop)
    (hW : ∀ᶠ i in F, 1 ≤ W i)
    (hslow : (fun i ↦ g i * W i) =O[F] (fun i ↦ Real.sqrt (Real.log (L i)))) :
    ∀ᶠ i in F, ∃ (D r : ℕ) (t : ℝ), Bounds ε c (L i) (g i) (W i) D r t := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hslow
  refine (eventually_select hε hc hL hg hW (C := C) ?_).mono fun _ hi ↦ ⟨_, _, _, hi⟩
  filter_upwards [hC] with i hi
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hi)

/-- A lower threshold on `L` guaranteeing the width hypothesis with constant one. -/
theorem width_le_sqrt_log {g W L : ℝ} (h : Real.exp ((g * W) ^ 2) ≤ L) :
    g * W ≤ Real.sqrt (Real.log L) :=
  Real.le_sqrt_of_sq_le ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h)

/-- Schedule cutoff for the **log place** `L = log P`, given a level `u`
and a function `d` bounding the active digit count. A smooth schedule can
enlarge its arbitrary level-dependent size threshold by this natural number.
It depends on neither `ε` nor `c`. -/
noncomputable def levelThreshold (d : ℕ → ℕ) (u : ℕ) : ℕ :=
  ⌈Real.exp (((u : ℝ) * (2 : ℝ) ^ d u) ^ 2)⌉₊

/-- Natural-level, physical-place adapter. For `W ≤ 2^(d u)`, it suffices
to require `log P ≥ ceil(exp((u*2^(d u))²))` before using level `u`; it would
*not* suffice to impose the same inequality on `P` in place of `log P`. -/
theorem eventually_select_logPlace {ι : Type*} {F : Filter ι} {P u : ι → ℕ}
    {W : ι → ℝ} {d : ℕ → ℕ} {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hP : Tendsto P F atTop) (hu : Tendsto u F atTop) (hW : ∀ᶠ i in F, 1 ≤ W i)
    (hcap : ∀ᶠ i in F, W i ≤ (2 : ℝ) ^ d (u i))
    (hT : ∀ᶠ i in F, (levelThreshold d (u i) : ℝ) ≤ Real.log (P i)) :
    ∀ᶠ i in F, Bounds ε c (Real.log (P i)) (u i) (W i)
      (starCut (Real.log (P i)) (W i)) (matchingSize (u i) c) (tilt (Real.log (P i)) (W i)) := by
  refine eventually_select hε hc (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_iff.mpr hP))
    (tendsto_natCast_atTop_iff.mpr hu) hW (C := 1) ?_
  filter_upwards [hcap, hT] with i hw ht
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (u i))).trans
    (width_le_sqrt_log ((Nat.le_ceil _).trans ht))

end Erdos66.FarThreshold
