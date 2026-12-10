import FormalConjecturesUtil

/-!
# Subpower and power-small quantities along an ultrafilter

At a real reference scale `X` tending to `+∞`, `Subpow U X F` is the upper bound
`|F| ≤ X^ε` eventually for every `ε > 0`; `Tiny U X F` is the upper bound
`|F| ≤ X^(-ε)` eventually for some `ε > 0`. Neither predicate imposes sign or
nonvanishing conditions. The nonzero hypothesis in `Tiny.not_subpow_inv` is
essential since inversion in Lean sends `0` to `0`.

`denom Ω H i` selects the least positive integer giving the required unit-bias
bound at `i` (or `1` if none is feasible). `UnitModulus.subpow_denom` proves
the resulting denominator is subpower, without a diagonal intersection or an
ultrafilter-dependent choice function.
-/

namespace Scales773

open Filter

variable {ι : Type*}

/-- Subpower upper growth at `X` (no lower bound on `|F|` is implied). -/
def Subpow (U : Ultrafilter ι) (X F : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, |F i| ≤ X i ^ ε

/-- Power saving at `X` with one fixed strictly positive exponent. -/
def Tiny (U : Ultrafilter ι) (X F : ι → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in U, |F i| ≤ X i ^ (-ε)

variable {U : Ultrafilter ι} {X F G : ι → ℝ}

/-- A positive amount of exponent absorbs any fixed real constant. -/
theorem eventually_const_le_rpow (hX : Tendsto X U atTop) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ i in U, c ≤ X i ^ a :=
  ((tendsto_rpow_atTop ha).comp hX).eventually_ge_atTop c

/-- The same absorption with an arbitrary starting exponent (possibly negative). -/
theorem eventually_mul_rpow_le (hX : Tendsto X U atTop) (c : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ i in U, c * X i ^ a ≤ X i ^ b := by
  filter_upwards [hX.eventually_gt_atTop 0, eventually_const_le_rpow hX (sub_pos.mpr hab) c]
    with i hxi hi
  calc
    c * X i ^ a ≤ X i ^ (b - a) * X i ^ a := mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hxi.le _)
    _ = X i ^ b := by rw [← Real.rpow_add hxi, sub_add_cancel]

/- Subpower calculus -/

lemma Subpow.const (hX : Tendsto X U atTop) (c : ℝ) : Subpow U X (fun _ => c) :=
  fun _ hε => eventually_const_le_rpow hX hε |c|

/-- Eventual absolute domination, with the estimate supplied on the larger function. -/
lemma Subpow.of_eventually_le (hG : Subpow U X G) (h : ∀ᶠ i in U, |F i| ≤ |G i|) :
    Subpow U X F := by
  intro ε hε
  filter_upwards [h, hG ε hε] with i hi hGi using hi.trans hGi

lemma Subpow.congr (hF : Subpow U X F) (h : F =ᶠ[U] G) : Subpow U X G :=
  hF.of_eventually_le (h.mono fun _ hi => le_of_eq (congrArg abs hi.symm))

lemma Subpow.abs (hF : Subpow U X F) : Subpow U X (fun i => |F i|) := by
  simpa only [Subpow, abs_abs] using hF

lemma Subpow.neg (hF : Subpow U X F) : Subpow U X (fun i => -F i) := by
  simpa only [Subpow, abs_neg] using hF

lemma Subpow.max (hF : Subpow U X F) (hG : Subpow U X G) :
    Subpow U X (fun i => max (F i) (G i)) := by
  intro ε hε
  filter_upwards [hF ε hε, hG ε hε] with i hFi hGi using
    abs_max_le_max_abs_abs.trans (max_le hFi hGi)

lemma Subpow.add (hF : Subpow U X F) (hG : Subpow U X G) (hX : Tendsto X U atTop) :
    Subpow U X (fun i => F i + G i) := by
  intro ε hε
  have hgap : ε / 2 < ε := half_lt_self hε
  filter_upwards [hF (ε / 2) (half_pos hε), hG (ε / 2) (half_pos hε),
    eventually_mul_rpow_le hX 2 hgap] with i hFi hGi hi
  exact (abs_add_le _ _).trans ((add_le_add hFi hGi).trans (by simpa only [two_mul] using hi))

lemma Subpow.sub (hF : Subpow U X F) (hG : Subpow U X G) (hX : Tendsto X U atTop) :
    Subpow U X (fun i => F i - G i) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg hX

lemma Subpow.mul (hF : Subpow U X F) (hG : Subpow U X G) (hX : Tendsto X U atTop) :
    Subpow U X (fun i => F i * G i) := by
  intro ε hε
  filter_upwards [hF (ε / 2) (half_pos hε), hG (ε / 2) (half_pos hε), hX.eventually_gt_atTop 0]
    with i hFi hGi hxi
  calc
    |F i * G i| = |F i| * |G i| := abs_mul _ _
    _ ≤ X i ^ (ε / 2) * X i ^ (ε / 2) := mul_le_mul hFi hGi (abs_nonneg _) (Real.rpow_nonneg hxi.le _)
    _ = X i ^ ε := by rw [← Real.rpow_add hxi, add_halves]

lemma Subpow.pow (hF : Subpow U X F) (n : ℕ) (hX : Tendsto X U atTop) :
    Subpow U X (fun i => F i ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Subpow.const hX 1
  | succ n ih => simpa only [pow_succ] using ih.mul hF hX

/-- The index set of summands is fixed, not growing with the scale. -/
lemma Subpow.finset_sum {κ : Type*} (s : Finset κ) {f : κ → ι → ℝ}
    (hf : ∀ k ∈ s, Subpow U X (f k)) (hX : Tendsto X U atTop) :
    Subpow U X (fun i => ∑ k ∈ s, f k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Subpow.const hX 0
  | insert k s hks ih =>
    simpa only [Finset.sum_insert hks] using
      (hf k (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) hX

/- Tiny quantities form an ideal in the subpower quantities -/

lemma Tiny.zero (hX : Tendsto X U atTop) : Tiny U X (fun _ => 0) := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hX.eventually_ge_atTop 0] with i hi
  simpa only [abs_zero] using Real.rpow_nonneg hi (-(1 : ℝ))

lemma Tiny.of_eventually_le (hG : Tiny U X G) (h : ∀ᶠ i in U, |F i| ≤ |G i|) : Tiny U X F := by
  obtain ⟨a, ha, hGa⟩ := hG
  refine ⟨a, ha, ?_⟩
  filter_upwards [h, hGa] with i hi hGi using hi.trans hGi

lemma Tiny.congr (hF : Tiny U X F) (h : F =ᶠ[U] G) : Tiny U X G :=
  hF.of_eventually_le (h.mono fun _ hi => le_of_eq (congrArg abs hi.symm))

lemma Tiny.abs (hF : Tiny U X F) : Tiny U X (fun i => |F i|) := by
  simpa only [Tiny, abs_abs] using hF

lemma Tiny.neg (hF : Tiny U X F) : Tiny U X (fun i => -F i) := by
  simpa only [Tiny, abs_neg] using hF

lemma Tiny.subpow (hF : Tiny U X F) (hX : Tendsto X U atTop) : Subpow U X F := by
  obtain ⟨a, ha, hFa⟩ := hF
  intro ε hε
  filter_upwards [hFa, hX.eventually_ge_atTop 1] with i hFi hxi using
    hFi.trans (Real.rpow_le_rpow_of_exponent_le hxi ((neg_nonpos.mpr ha.le).trans hε.le))

lemma Tiny.mul_subpow (hF : Tiny U X F) (hG : Subpow U X G) (hX : Tendsto X U atTop) :
    Tiny U X (fun i => F i * G i) := by
  obtain ⟨a, ha, hFa⟩ := hF
  refine ⟨a / 2, half_pos ha, ?_⟩
  filter_upwards [hFa, hG (a / 2) (half_pos ha), hX.eventually_gt_atTop 0] with i hFi hGi hxi
  calc
    |F i * G i| = |F i| * |G i| := abs_mul _ _
    _ ≤ X i ^ (-a) * X i ^ (a / 2) := mul_le_mul hFi hGi (abs_nonneg _) (Real.rpow_nonneg hxi.le _)
    _ = X i ^ (-(a / 2)) := by rw [← Real.rpow_add hxi, show -a + a / 2 = -(a / 2) by ring]

lemma Subpow.mul_tiny (hF : Subpow U X F) (hG : Tiny U X G) (hX : Tendsto X U atTop) :
    Tiny U X (fun i => F i * G i) := by
  simpa only [mul_comm] using hG.mul_subpow hF hX

/-- Two power savings may always be taken at a common strictly positive exponent. -/
lemma Tiny.common_bound (hF : Tiny U X F) (hG : Tiny U X G) (hX : Tendsto X U atTop) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in U, |F i| ≤ X i ^ (-a) ∧ |G i| ≤ X i ^ (-a) := by
  obtain ⟨a, ha, hFa⟩ := hF
  obtain ⟨b, hb, hGb⟩ := hG
  refine ⟨min a b, lt_min ha hb, ?_⟩
  filter_upwards [hFa, hGb, hX.eventually_ge_atTop 1] with i hFi hGi hxi
  exact ⟨hFi.trans (Real.rpow_le_rpow_of_exponent_le hxi (neg_le_neg (min_le_left _ _))),
    hGi.trans (Real.rpow_le_rpow_of_exponent_le hxi (neg_le_neg (min_le_right _ _)))⟩

lemma Tiny.max (hF : Tiny U X F) (hG : Tiny U X G) (hX : Tendsto X U atTop) :
    Tiny U X (fun i => max (F i) (G i)) := by
  obtain ⟨a, ha, hb⟩ := hF.common_bound hG hX
  exact ⟨a, ha, hb.mono fun i hi => abs_max_le_max_abs_abs.trans (max_le hi.1 hi.2)⟩

lemma Tiny.add (hF : Tiny U X F) (hG : Tiny U X G) (hX : Tendsto X U atTop) :
    Tiny U X (fun i => F i + G i) := by
  obtain ⟨a, ha, hb⟩ := hF.common_bound hG hX
  refine ⟨a / 2, half_pos ha, ?_⟩
  filter_upwards [hb, eventually_mul_rpow_le hX 2 (neg_lt_neg (half_lt_self ha))] with i hi h2
  exact (abs_add_le _ _).trans ((add_le_add hi.1 hi.2).trans (by simpa only [two_mul] using h2))

lemma Tiny.sub (hF : Tiny U X F) (hG : Tiny U X G) (hX : Tendsto X U atTop) :
    Tiny U X (fun i => F i - G i) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg hX

lemma Tiny.finset_sum {κ : Type*} (s : Finset κ) {f : κ → ι → ℝ}
    (hf : ∀ k ∈ s, Tiny U X (f k)) (hX : Tendsto X U atTop) :
    Tiny U X (fun i => ∑ k ∈ s, f k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Tiny.zero hX
  | insert k s hks ih =>
    simpa only [Finset.sum_insert hks] using
      (hf k (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) hX

/- Reciprocal dichotomies -/

/-- The ultrafilter turns failure of an eventual upper bound into an eventual strict lower bound.
The eventual set may depend on `a`; no countable intersection is used. -/
theorem not_tiny_iff : ¬ Tiny U X F ↔ ∀ a : ℝ, 0 < a → ∀ᶠ i in U, X i ^ (-a) < |F i| := by
  constructor
  · intro h a ha
    have hn : ¬ ∀ᶠ i in U, |F i| ≤ X i ^ (-a) := fun hb => h ⟨a, ha, hb⟩
    simpa only [not_le] using Ultrafilter.eventually_not.mpr hn
  · rintro h ⟨a, ha, hb⟩
    obtain ⟨i, hlt, hle⟩ := ((h a ha).and hb).exists
    exact hlt.not_ge hle

lemma not_tiny_one (hX : Tendsto X U atTop) : ¬ Tiny U X (fun _ => 1) := by
  apply not_tiny_iff.mpr
  intro a ha
  filter_upwards [hX.eventually_gt_atTop 1] with i hi
  simpa only [Real.rpow_zero, abs_one] using Real.rpow_lt_rpow_of_exponent_lt hi (neg_lt_zero.mpr ha)

lemma Tiny.not_subpow_inv (hF : Tiny U X F) (hne : ∀ᶠ i in U, F i ≠ 0) (hX : Tendsto X U atTop) :
    ¬ Subpow U X (fun i => (F i)⁻¹) := by
  intro hinv
  exact not_tiny_one hX ((hF.mul_subpow hinv hX).congr (hne.mono fun i hi => mul_inv_cancel₀ hi))

lemma Tiny.not_subpow_one_div (hF : Tiny U X F) (hne : ∀ᶠ i in U, F i ≠ 0)
    (hX : Tendsto X U atTop) : ¬ Subpow U X (fun i => 1 / F i) := by
  simpa only [one_div] using hF.not_subpow_inv hne hX

/-- The signed version: failure of `Tiny` gives eventual nonvanishing and a subpower reciprocal. -/
theorem ne_zero_inv_of_not_tiny (hX : Tendsto X U atTop) (h : ¬ Tiny U X F) :
    (∀ᶠ i in U, F i ≠ 0) ∧ Subpow U X (fun i => (F i)⁻¹) := by
  have hlt := not_tiny_iff.mp h
  constructor
  · filter_upwards [hlt 1 one_pos, hX.eventually_gt_atTop 0] with i hi hxi
    exact abs_pos.mp ((Real.rpow_pos_of_pos hxi _).trans hi)
  · intro a ha
    filter_upwards [hlt a ha, hX.eventually_gt_atTop 0] with i hi hxi
    rw [Real.rpow_neg hxi.le] at hi
    rw [abs_inv]
    have hp := Real.rpow_pos_of_pos hxi a
    exact (inv_le_comm₀ ((inv_pos.mpr hp).trans hi) hp).mpr hi.le

/-- For an eventually nonnegative amplitude there is no absolute value in the positivity conclusion. -/
theorem pos_inv_of_not_tiny (hX : Tendsto X U atTop) (hF : ∀ᶠ i in U, 0 ≤ F i) (h : ¬ Tiny U X F) :
    (∀ᶠ i in U, 0 < F i) ∧ Subpow U X (fun i => 1 / F i) := by
  obtain ⟨hne, hinv⟩ := ne_zero_inv_of_not_tiny hX h
  refine ⟨?_, by simpa only [one_div] using hinv⟩
  filter_upwards [hF, hne] with i hi hni using lt_of_le_of_ne hi (Ne.symm hni)

theorem not_tiny_iff_ne_zero_and_subpow_inv (hX : Tendsto X U atTop) :
    ¬ Tiny U X F ↔ (∀ᶠ i in U, F i ≠ 0) ∧ Subpow U X (fun i => (F i)⁻¹) :=
  ⟨ne_zero_inv_of_not_tiny hX, fun ⟨hne, hi⟩ ht => ht.not_subpow_inv hne hX hi⟩

/- Diagonal selection for a unit-bias modulus -/

/-- Only the restriction of `Ω i` to `[0,1]` must be monotone, and only eventually.
The power-transfer hypothesis allows its exponent `b` and eventual set to depend on `a`.
No continuity or restriction on the range of the modulus is needed. -/
structure UnitModulus (U : Ultrafilter ι) (X : ι → ℝ) (Ω : ι → ℝ → ℝ) : Prop where
  mono : ∀ᶠ i in U, MonotoneOn (Ω i) (Set.Icc 0 1)
  power : ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in U, Ω i (X i ^ (-a)) ≤ X i ^ (-b)

/-- Pointwise predicate. Its definition mentions neither the scale nor the ultrafilter. -/
def Feasible (Ω : ι → ℝ → ℝ) (H : ι → ℝ) (i : ι) (j : ℕ) : Prop :=
  0 < j ∧ Ω i (1 / (j : ℝ)) ≤ 1 / H i

/-- Least feasible denominator, with a positive fallback off the feasible set. -/
noncomputable def denom (Ω : ι → ℝ → ℝ) (H : ι → ℝ) (i : ι) : ℕ := by
  classical
  exact if h : ∃ j, Feasible Ω H i j then Nat.find h else 1

variable {Ω : ι → ℝ → ℝ} {H : ι → ℝ}

lemma denom_spec {i : ι} (h : ∃ j, Feasible Ω H i j) : Feasible Ω H i (denom Ω H i) := by
  classical
  simpa only [denom, dif_pos h] using Nat.find_spec h

lemma denom_le {i : ι} {j : ℕ} (hj : Feasible Ω H i j) : denom Ω H i ≤ j := by
  classical
  have h : ∃ j, Feasible Ω H i j := ⟨j, hj⟩
  simpa only [denom, dif_pos h] using Nat.find_min' h hj

lemma denom_pos (Ω : ι → ℝ → ℝ) (H : ι → ℝ) (i : ι) : 0 < denom Ω H i := by
  classical
  by_cases h : ∃ j, Feasible Ω H i j
  · exact (denom_spec h).1
  · simp only [denom, dif_neg h, Nat.zero_lt_one]

/-- For *each* fixed `a > 0`, rounding `X^a` up yields a feasible integer eventually. -/
theorem UnitModulus.eventually_feasible_ceil (hΩ : UnitModulus U X Ω) (hX : Tendsto X U atTop)
    (hH : Subpow U X H) (hpos : ∀ᶠ i in U, 0 < H i) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in U, Feasible Ω H i ⌈X i ^ a⌉₊ := by
  obtain ⟨b, hb, hΩb⟩ := hΩ.power a ha
  filter_upwards [hX.eventually_ge_atTop 1, hpos, hH b hb, hΩ.mono, hΩb] with i hx hHi hHb hm hbi
  have hx₀ := zero_le_one.trans hx
  have ht := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) a
  have harg : X i ^ (-a) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hx₀ _, Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr ha.le)⟩
  have hle : 1 / (⌈X i ^ a⌉₊ : ℝ) ≤ X i ^ (-a) := by
    rw [Real.rpow_neg hx₀, ← one_div]
    exact one_div_le_one_div_of_le ht (Nat.le_ceil _)
  have hceil : 1 / (⌈X i ^ a⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hle.trans harg.2⟩
  refine ⟨Nat.ceil_pos.mpr ht, ((hm hceil harg hle).trans hbi).trans ?_⟩
  rw [Real.rpow_neg hx₀, ← one_div]
  exact one_div_le_one_div_of_le hHi ((le_abs_self _).trans hHb)

/-- Rounding a nonnegative power up costs arbitrarily little positive exponent. -/
theorem eventually_ceil_rpow_le (hX : Tendsto X U atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ i in U, (⌈X i ^ a⌉₊ : ℝ) ≤ X i ^ b := by
  filter_upwards [hX.eventually_ge_atTop 1, eventually_mul_rpow_le hX 2 hab] with i hx hi
  have ht := Real.one_le_rpow hx ha
  exact (Nat.ceil_le_two_mul ((by norm_num : (2 : ℝ)⁻¹ ≤ 1).trans ht)).trans hi

/-- The fallback does not matter along `U`: the chosen denominator is feasible eventually. -/
theorem UnitModulus.eventually_denom_feasible (hΩ : UnitModulus U X Ω) (hX : Tendsto X U atTop)
    (hH : Subpow U X H) (hpos : ∀ᶠ i in U, 0 < H i) : ∀ᶠ i in U, Feasible Ω H i (denom Ω H i) :=
  (hΩ.eventually_feasible_ceil hX hH hpos one_pos).mono fun _ hi => denom_spec ⟨_, hi⟩

/-- Minimality bounds the *same* denominator by `⌈X^(ε/2)⌉` eventually for every `ε > 0`. -/
theorem UnitModulus.subpow_denom (hΩ : UnitModulus U X Ω) (hX : Tendsto X U atTop)
    (hH : Subpow U X H) (hpos : ∀ᶠ i in U, 0 < H i) : Subpow U X (fun i => (denom Ω H i : ℝ)) := by
  intro ε hε
  filter_upwards [hΩ.eventually_feasible_ceil hX hH hpos (half_pos hε),
    eventually_ceil_rpow_le hX (half_pos hε).le (half_lt_self hε)] with i hfeas hi
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.cast_le.mpr (denom_le hfeas)).trans hi

/-- Real-valued formulation for callers: `J` can in fact be taken integer-valued and at least `1`.
The bias inequality is eventual; no behavior of `Ω` or `H` is assumed off the eventual sets. -/
theorem exists_subpow_denom (hX : Tendsto X U atTop) (hH : Subpow U X H)
    (hpos : ∀ᶠ i in U, 0 < H i) (hΩ : UnitModulus U X Ω) :
    ∃ J : ι → ℝ, (∀ i, 0 < J i) ∧ Subpow U X J ∧ ∀ᶠ i in U, Ω i (1 / J i) ≤ 1 / H i :=
  ⟨fun i => (denom Ω H i : ℝ), fun i => Nat.cast_pos.mpr (denom_pos Ω H i),
    hΩ.subpow_denom hX hH hpos, (hΩ.eventually_denom_feasible hX hH hpos).mono fun _ hi => hi.2⟩

end Scales773

#print axioms Scales773.Subpow.finset_sum
#print axioms Scales773.Subpow.pow
#print axioms Scales773.Tiny.finset_sum
#print axioms Scales773.Tiny.mul_subpow
#print axioms Scales773.Tiny.not_subpow_inv
#print axioms Scales773.pos_inv_of_not_tiny
#print axioms Scales773.UnitModulus.subpow_denom
#print axioms Scales773.exists_subpow_denom
