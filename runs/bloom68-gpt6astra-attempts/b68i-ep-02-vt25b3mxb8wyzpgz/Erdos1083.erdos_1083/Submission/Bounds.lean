import FormalConjecturesUtil

/-!
# Bounds and reductions for Erdős problem 1083

The coordinate grid proves the upper bound `f_d(n) ≤ d * n^(2/d)`.
The asymptotic statement is then equivalent to uniform epsilon lower bounds
for all sufficiently large finite configurations. Its failure is equivalent
to a fixed positive epsilon admitting arbitrarily large counterexamples.

These are auxiliary results only. This file proves neither the required
lower bounds nor the existence of counterexamples, and does not import `Submission.Spec`.
-/

open Filter
open scoped EuclideanGeometry

namespace Erdos1083.Helpers

lemma minimum_attained (d n : ℕ) (hd : 3 ≤ d) :
    ∃ s : Finset (ℝ^d), s.card = n ∧
      distinctDistances s = minimalDistinctDistances (ℝ^d) n := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s, hs⟩ := Finset.exists_card_eq (α := ℝ^d) n
  have hne : {m : ℕ | ∃ points : Finset (ℝ^d),
      points.card = n ∧ distinctDistances points = m}.Nonempty :=
    ⟨distinctDistances s, s, hs, rfl⟩
  exact Nat.sInf_mem hne

lemma minimum_pos (d n : ℕ) (hd : 3 ≤ d) (hn : 2 ≤ n) :
    0 < minimalDistinctDistances (ℝ^d) n := by
  classical
  obtain ⟨s, hs, hmin⟩ := minimum_attained d n hd
  have hs2 : 1 < s.card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hs2
  rw [← hmin, distinctDistances]
  apply Finset.card_pos.mpr
  exact ⟨dist x y, Finset.mem_image.mpr
    ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩

lemma exponent_iff_logarithmic_limit (f : ℕ → ℝ) (a : ℝ)
    (hf : ∀ᶠ n : ℕ in atTop, 0 < f n) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, f n = (n : ℝ) ^ (a - o n)) ↔
    Tendsto (fun n : ℕ => Real.log (f n) / Real.log (n : ℝ))
      atTop (nhds a) := by
  constructor
  · rintro ⟨o, ho, heq⟩
    have ht : Tendsto (fun n => a - o n) atTop (nhds a) := by
      simpa using (tendsto_const_nhds (x := a)).sub
        ((Asymptotics.isLittleO_one_iff ℝ).mp ho)
    apply ht.congr'
    filter_upwards [heq, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hn0 : (0 : ℝ) < n := lt_trans zero_lt_one hn1
    have hlog : Real.log (n : ℝ) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one hn0 (ne_of_gt hn1)
    rw [hn, Real.log_rpow hn0]
    simp [hlog]
  · intro hlim
    refine ⟨(fun n => a - Real.log (f n) / Real.log (n : ℝ)), ?_, ?_⟩
    · apply (Asymptotics.isLittleO_one_iff ℝ).mpr
      simpa using (tendsto_const_nhds (x := a)).sub hlim
    · filter_upwards [hf, eventually_ge_atTop (2 : ℕ)] with n hfn hn
      have hn1 : (1 : ℝ) < n := by
        exact_mod_cast (show 1 < n by omega)
      simp only [sub_sub_cancel]
      exact (Real.rpow_logb (lt_trans zero_lt_one hn1)
        (ne_of_gt hn1) hfn).symm

lemma dimension_statement_iff (d : ℕ) (hd : 3 ≤ d) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) =
          (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n)) ↔
    Tendsto (fun n : ℕ =>
      Real.log (minimalDistinctDistances (ℝ^d) n : ℝ) / Real.log (n : ℝ))
      atTop (nhds ((2 : ℝ) / (d : ℝ))) := by
  apply exponent_iff_logarithmic_limit
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact_mod_cast minimum_pos d n hd hn

end Erdos1083.Helpers

/-
# Explicit grid upper bounds for distinct Euclidean distances

This independent helper file constructs the grid `{0, ..., m - 1}^d`, counts its
possible squared distances, and passes to arbitrary smaller subsets.
-/

noncomputable section

open scoped BigOperators

namespace Erdos1083.Grid

/-- A coordinate tuple in the finite grid, viewed as a Euclidean vector. -/
def gridPoint {d m : ℕ} (x : Fin d → Fin m) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => ((x i).val : ℝ)

@[simp]
theorem gridPoint_apply {d m : ℕ} (x : Fin d → Fin m) (i : Fin d) :
    gridPoint x i = ((x i).val : ℝ) := rfl

theorem gridPoint_injective {d m : ℕ} :
    Function.Injective (gridPoint (d := d) (m := m)) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) h
  simp only [gridPoint_apply] at hi
  exact_mod_cast hi

/-- The side-length `m` grid in real `d`-dimensional Euclidean space. -/
def grid (d m : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image (gridPoint (d := d) (m := m))

@[simp]
theorem card_grid (d m : ℕ) : (grid d m).card = m ^ d := by
  classical
  rw [grid, Finset.card_image_of_injective _ gridPoint_injective, Finset.card_univ]
  simp

/-- Natural-number absolute difference agrees with real distance after casting. -/
theorem cast_nat_dist (a b : ℕ) :
    (Nat.dist a b : ℝ) = dist (a : ℝ) (b : ℝ) := by
  rw [Real.dist_eq]
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

/-- Squared Euclidean distance between two grid tuples, as a natural number. -/
def gridSqDistance {d m : ℕ} (x y : Fin d → Fin m) : ℕ :=
  ∑ i, Nat.dist (x i).val (y i).val ^ 2

theorem dist_gridPoint {d m : ℕ} (x y : Fin d → Fin m) :
    dist (gridPoint x) (gridPoint y) = Real.sqrt (gridSqDistance x y : ℝ) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [gridSqDistance, cast_nat_dist]

theorem gridSqDistance_le {d m : ℕ} (x y : Fin d → Fin m) :
    gridSqDistance x y ≤ d * (m - 1) ^ 2 := by
  unfold gridSqDistance
  calc
    ∑ i : Fin d, Nat.dist (x i).val (y i).val ^ 2
        ≤ ∑ _i : Fin d, (m - 1) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply Nat.pow_le_pow_left
          have hx := (x i).isLt
          have hy := (y i).isLt
          unfold Nat.dist
          omega
    _ = d * (m - 1) ^ 2 := by simp

/-- Every grid distance is the square root of a positive integer in the stated range. -/
theorem distanceSet_grid_subset (d m : ℕ) :
    distanceSet (grid d m) ⊆
      (Finset.Icc 1 (d * (m - 1) ^ 2)).image (fun k : ℕ => Real.sqrt (k : ℝ)) := by
  classical
  intro r hr
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
  refine Finset.mem_image.mpr ⟨gridSqDistance x y, ?_, (dist_gridPoint x y).symm⟩
  apply Finset.mem_Icc.mpr
  refine ⟨?_, gridSqDistance_le x y⟩
  by_contra h
  have hzero : gridSqDistance x y = 0 := by omega
  apply hne
  apply dist_eq_zero.mp
  simp [dist_gridPoint, hzero]

/-- The sharp elementary grid upper bound, including the empty and zero-dimensional cases. -/
theorem distinctDistances_grid_le (d m : ℕ) :
    distinctDistances (grid d m) ≤ d * (m - 1) ^ 2 := by
  classical
  calc
    distinctDistances (grid d m)
        ≤ ((Finset.Icc 1 (d * (m - 1) ^ 2)).image
            (fun k : ℕ => Real.sqrt (k : ℝ))).card :=
          Finset.card_le_card (distanceSet_grid_subset d m)
    _ ≤ (Finset.Icc 1 (d * (m - 1) ^ 2)).card := Finset.card_image_le
    _ = d * (m - 1) ^ 2 := by simp

/-- Passing to a subset cannot increase the number of distinct distances. -/
theorem distinctDistances_mono {X : Type*} [MetricSpace X] {s t : Finset X}
    (h : s ⊆ t) : distinctDistances s ≤ distinctDistances t := by
  classical
  exact Finset.card_le_card (Finset.image_subset_image (Finset.offDiag_mono h))

/-- Any particular `n`-point configuration bounds the minimum from above. -/
theorem minimalDistinctDistances_le_of_card {X : Type*} [MetricSpace X]
    (s : Finset X) {n : ℕ} (hs : s.card = n) :
    minimalDistinctDistances X n ≤ distinctDistances s :=
  Nat.sInf_le ⟨s, hs, rfl⟩

/-- The sharp grid bound for any cardinality no larger than `m^d`. -/
theorem minimalDistinctDistances_le_grid_sharp (d m n : ℕ) (hn : n ≤ m ^ d) :
    minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n ≤ d * (m - 1) ^ 2 := by
  have hcard : n ≤ (grid d m).card := by simpa using hn
  obtain ⟨s, hs, hsn⟩ := Finset.exists_subset_card_eq hcard
  exact (minimalDistinctDistances_le_of_card s hsn).trans
    ((distinctDistances_mono hs).trans (distinctDistances_grid_le d m))

/-- A convenient slightly weaker grid bound with no natural subtraction. -/
theorem minimalDistinctDistances_le_grid (d m n : ℕ) (hn : n ≤ m ^ d) :
    minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n ≤ d * m ^ 2 := by
  refine (minimalDistinctDistances_le_grid_sharp d m n hn).trans ?_
  exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.sub_le m 1) 2)

/-- Rounding the positive-dimensional real `d`th root up gives a sufficiently large grid. -/
theorem le_ceil_root_pow {d : ℕ} (hd : 0 < d) (n : ℕ) :
    n ≤ ⌈(n : ℝ) ^ (1 / (d : ℝ))⌉₊ ^ d := by
  have hroot : ((n : ℝ) ^ (1 / (d : ℝ))) ^ d = (n : ℝ) := by
    simpa only [one_div] using
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (Nat.ne_of_gt hd)
  have hle := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (Nat.le_ceil ((n : ℝ) ^ (1 / (d : ℝ)))) d
  rw [hroot] at hle
  exact_mod_cast hle

/-- An explicit bound for every cardinality, using the ceiling of its `d`th root. -/
theorem minimalDistinctDistances_le_ceil_root {d : ℕ} (hd : 0 < d) (n : ℕ) :
    minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n ≤
      d * (⌈(n : ℝ) ^ (1 / (d : ℝ))⌉₊ - 1) ^ 2 :=
  minimalDistinctDistances_le_grid_sharp d _ n (le_ceil_root_pow hd n)

/-- The natural predecessor of a nonnegative real ceiling is at most the original real. -/
theorem cast_ceil_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
  by_cases hc : ⌈x⌉₊ = 0
  · simpa [hc] using hx
  · have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr hc
    rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hx]

/-- All-n upper bound with the asymptotically correct exponent and constant `d`. -/
theorem minimalDistinctDistances_le_rpow {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) ≤
      (d : ℝ) * (n : ℝ) ^ (2 / (d : ℝ)) := by
  have hx : 0 ≤ (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hceil := cast_ceil_sub_one_le hx
  have hbound : (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) ≤
      (d : ℝ) * ((⌈(n : ℝ) ^ (1 / (d : ℝ))⌉₊ - 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast minimalDistinctDistances_le_ceil_root hd n
  calc
    (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ)
        ≤ (d : ℝ) * ((⌈(n : ℝ) ^ (1 / (d : ℝ))⌉₊ - 1 : ℕ) : ℝ) ^ 2 := hbound
    _ ≤ (d : ℝ) * ((n : ℝ) ^ (1 / (d : ℝ))) ^ 2 := by gcongr
    _ = (d : ℝ) * (n : ℝ) ^ (2 / (d : ℝ)) := by
      congr 1
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      congr 1
      ring

/-- The grid construction yields the expected big-O upper bound. -/
theorem minimalDistinctDistances_isBigO {d : ℕ} (hd : 0 < d) :
    (fun n : ℕ => (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (2 / (d : ℝ))) := by
  refine Asymptotics.isBigO_iff.mpr ⟨(d : ℝ), Filter.Eventually.of_forall fun n => ?_⟩
  have hf : 0 ≤ (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) :=
    Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hf,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using
    minimalDistinctDistances_le_rpow hd n

end Erdos1083.Grid

namespace Erdos1083.Reduction

/-- A polynomial upper bound and all epsilon lower bounds squeeze the logarithmic exponent. -/
theorem logarithmic_limit_of_lower_bounds (f : ℕ → ℝ) (a C : ℝ)
    (hf : ∀ᶠ n : ℕ in atTop, 0 < f n) (hC : 0 < C)
    (hu : ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ a)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (a - ε) ≤ f n) :
    Tendsto (fun n : ℕ => Real.log (f n) / Real.log (n : ℝ)) atTop (nhds a) := by
  have hloglim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupperlim : Tendsto (fun n : ℕ => a + Real.log C / Real.log (n : ℝ))
      atTop (nhds a) := by
    simpa using (tendsto_const_nhds (x := a)).add (hloglim.const_div_atTop (Real.log C))
  have hupper : ∀ᶠ n : ℕ in atTop,
      Real.log (f n) / Real.log (n : ℝ) ≤ a + Real.log C / Real.log (n : ℝ) := by
    filter_upwards [hf, hu, eventually_ge_atTop (2 : ℕ)] with n hfn hun hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hn0 : (0 : ℝ) < n := lt_trans zero_lt_one hn1
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hlogf := Real.log_le_log hfn hun
    rw [Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos hn0 a)),
      Real.log_rpow hn0] at hlogf
    calc
      Real.log (f n) / Real.log (n : ℝ)
          ≤ (Real.log C + a * Real.log (n : ℝ)) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right hlogf hlogn.le
      _ = a + Real.log C / Real.log (n : ℝ) := by
        simp [add_div, ne_of_gt hlogn, add_comm]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have heps : 0 < (a - b) / 2 := by linarith
    filter_upwards [hl ((a - b) / 2) heps, eventually_ge_atTop (2 : ℕ)] with n hln hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hn0 : (0 : ℝ) < n := lt_trans zero_lt_one hn1
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hlogf := Real.log_le_log (Real.rpow_pos_of_pos hn0 (a - (a - b) / 2)) hln
    rw [Real.log_rpow hn0] at hlogf
    have hlower : a - (a - b) / 2 ≤ Real.log (f n) / Real.log (n : ℝ) :=
      (le_div_iff₀ hlogn).mpr hlogf
    linarith
  · intro b hb
    filter_upwards [hupper, (tendsto_order.mp hupperlim).2 b hb] with n hun hbn
    exact hun.trans_lt hbn

/-- With an eventual polynomial upper bound, an exact little-o exponent is equivalent
    to the collection of all eventual epsilon lower bounds. -/
theorem exponent_iff_eventual_lower_bound (f : ℕ → ℝ) (a C : ℝ)
    (hf : ∀ᶠ n : ℕ in atTop, 0 < f n) (hC : 0 < C)
    (hu : ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ a) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, f n = (n : ℝ) ^ (a - o n)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (a - ε) ≤ f n) := by
  constructor
  · rintro ⟨o, ho, heq⟩ ε hε
    have hot : Tendsto o atTop (nhds 0) := (Asymptotics.isLittleO_one_iff ℝ).mp ho
    filter_upwards [heq, (tendsto_order.mp hot).2 ε hε,
      eventually_ge_atTop (1 : ℕ)] with n hn hεn hn1
    rw [hn]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  · intro hl
    exact (Erdos1083.Helpers.exponent_iff_logarithmic_limit f a hf).mpr
      (logarithmic_limit_of_lower_bounds f a C hf hC hu hl)

/-- The fixed-dimension statement in problem 1083 is exactly its missing epsilon lower bound.
    The upper bound is discharged by the explicit grid construction proved above. -/
theorem dimension_statement_iff_eventual_lower_bound (d : ℕ) (hd : 3 ≤ d) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) =
          (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤
        (minimalDistinctDistances (ℝ^d) n : ℝ)) := by
  have hdpos : 0 < d := by omega
  apply exponent_iff_eventual_lower_bound _ _ (d : ℝ)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact_mod_cast Erdos1083.Helpers.minimum_pos d n hd hn
  · exact_mod_cast hdpos
  · exact Eventually.of_forall (Erdos1083.Grid.minimalDistinctDistances_le_rpow hdpos)

/-- Minimum lower bounds are equivalent to uniform lower bounds for all sufficiently
    large finite configurations. The threshold may depend on the fixed dimension and epsilon. -/
theorem eventual_lower_bound_iff_configurations (d : ℕ) (hd : 3 ≤ d) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤
        (minimalDistinctDistances (ℝ^d) n : ℝ)) ↔
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset (ℝ^d), N ≤ P.card →
      (P.card : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤ (distinctDistances P : ℝ)) := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h ε hε)
    refine ⟨N, fun P hP => (hN P.card hP).trans ?_⟩
    exact_mod_cast Erdos1083.Grid.minimalDistinctDistances_le_of_card P rfl
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨P, hcard, hmin⟩ := Erdos1083.Helpers.minimum_attained d n hd
    have hP := hN P (by simpa only [hcard] using hn)
    simpa only [hcard, hmin] using hP

/-- Configuration form of the complete reduction, with no asymptotic or grid hypothesis
    left over: only the desired lower bound remains on the right. -/
theorem dimension_statement_iff_configuration_lower_bound (d : ℕ) (hd : 3 ≤ d) :
    (∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) =
          (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n)) ↔
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset (ℝ^d), N ≤ P.card →
      (P.card : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤ (distinctDistances P : ℝ)) :=
  (dimension_statement_iff_eventual_lower_bound d hd).trans
    (eventual_lower_bound_iff_configurations d hd)

/-- Failure in a fixed dimension is equivalent to a single positive epsilon admitting
    arbitrarily large counterexample configurations. This does not assert such failure. -/
theorem not_dimension_statement_iff_counterexamples (d : ℕ) (hd : 3 ≤ d) :
    (¬ ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) =
          (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n)) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ P : Finset (ℝ^d), N ≤ P.card ∧
      (distinctDistances P : ℝ) < (P.card : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε)) := by
  classical
  rw [dimension_statement_iff_configuration_lower_bound d hd]
  simp only [not_forall, not_exists, not_le, exists_prop]

/-- The same negation with the arbitrarily large cardinality `n` made explicit. -/
theorem not_dimension_statement_iff_n_point_counterexamples (d : ℕ) (hd : 3 ≤ d) :
    (¬ ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) =
          (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n)) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∃ P : Finset (ℝ^d), P.card = n ∧
        (distinctDistances P : ℝ) < (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε)) := by
  rw [not_dimension_statement_iff_counterexamples d hd]
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun N => ?_⟩
    obtain ⟨P, hPN, hP⟩ := h N
    exact ⟨P.card, hPN, P, rfl, hP⟩
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun N => ?_⟩
    obtain ⟨n, hn, P, hcard, hP⟩ := h N
    refine ⟨P, ?_, ?_⟩
    · simpa only [hcard] using hn
    · simpa only [hcard] using hP

end Erdos1083.Reduction


