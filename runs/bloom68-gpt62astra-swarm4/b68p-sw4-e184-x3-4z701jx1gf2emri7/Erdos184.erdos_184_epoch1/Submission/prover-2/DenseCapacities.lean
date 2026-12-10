module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integer capacities for dense and thin routing

`base N` is a power of two extracted from **integer** `Nat.log2`. Above an
explicit cutoff it brackets `N` between its 1000th and 1001st powers. After
this bracketing, the capacity estimates work for *any* natural base `b ≥ B`;
in particular they do not require that `b` is a power of two. All divisions
outside the probability estimates are natural-number divisions.
-/

@[expose] public section

-- The largest closed exponent in this module is the exponent of the size cutoff.
set_option exponentiation.threshold 1000000

namespace E184.DenseCapacities

/-- One absolute lower bound on the base for all capacity estimates below. -/
abbrev B : ℕ := 4096

def base (N : ℕ) : ℕ := 2 ^ (N.log2 / 1000)

abbrev m (b : ℕ) := b ^ 990
abbrev D (b w : ℕ) := w / (m b + 1) + 6
abbrev H (b : ℕ) := b ^ 975
abbrev trim (w : ℕ) := 500 * w
abbrev l (b : ℕ) := b ^ 8
abbrev need (w : ℕ) := 7 * w
abbrev t (b : ℕ) := b ^ 984
abbrev r (b : ℕ) := b ^ 10
abbrev t0 (b : ℕ) := b ^ 960
abbrev T : ℕ := 300

/-! ## The integer scale and conversion of global hypotheses -/

theorem base_pow_le {N : ℕ} (hN : N ≠ 0) : base N ^ 1000 ≤ N := by
  rw [base, ← pow_mul]
  exact (Nat.le_log2 hN).mp (Nat.div_mul_le_self ..)

private theorem le_clock {a N : ℕ} (hN : 2 ^ (a * 1000) ≤ N) : a ≤ N.log2 / 1000 :=
  (Nat.le_div_iff_mul_le (by decide)).mpr <|
    (Nat.le_log2 (Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hN))).mpr hN

/-- The extra factor `base N` absorbs the remainder in `N.log2 / 1000`. -/
theorem base_ready {N : ℕ} (hN : 2 ^ 1000000 ≤ N) :
    B ≤ base N ∧ base N ^ 1000 ≤ N ∧ N ≤ base N ^ 1001 := by
  have hq : 1000 ≤ N.log2 / 1000 := le_clock (a := 1000) hN
  refine ⟨Nat.pow_le_pow_right (n := 2) (by decide) ((by decide : 12 ≤ 1000).trans hq),
    base_pow_le (Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hN)), ?_⟩
  clear hN
  rw [base, ← pow_mul]
  exact (Nat.lt_log2_self (n := N)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))

open Filter in
/-- In particular the scale beats any *fixed* lower cutoff as `N → ∞`. -/
theorem base_tendsto : Tendsto base atTop atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [eventually_ge_atTop (2 ^ (a * 1000))] with N hN
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (le_clock hN))

/-- A threshold formulation convenient for callers not using filters. -/
theorem exists_size_cutoff (A : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    A ≤ base N ∧ base N ^ 1000 ≤ N ∧ N ≤ base N ^ 1001 := by
  refine ⟨max (2 ^ (A * 1000)) (2 ^ 1000000), fun N hN => ?_⟩
  obtain ⟨hA, hlarge⟩ := max_le_iff.mp hN
  exact ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (le_clock hA)),
    (base_ready hlarge).2⟩

/-- The global expansion assumption actually gives exponent 999 (not just 998). -/
theorem expansion_of_power {b w h : ℕ} (hw : b ^ 1000 ≤ w) (hh : w ^ 999 ≤ h ^ 1000) :
    b ^ 999 ≤ h := by
  apply (Nat.pow_le_pow_iff_left (n := 1000) (by decide)).mp
  calc
    (b ^ 999) ^ 1000 = (b ^ 1000) ^ 999 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ w ^ 999 := Nat.pow_le_pow_left hw _
    _ ≤ _ := hh

/-- The integer form of the hypothesis `k ≤ w^0.001`. -/
theorem classes_of_power {b w k : ℕ} (hb : 0 < b) (hw : w ≤ b ^ 1001) (hk : k ^ 1000 ≤ w) :
    k ≤ b ^ 3 := by
  apply (Nat.pow_le_pow_iff_left (n := 1000) (by decide)).mp
  rw [← pow_mul]
  exact hk.trans (hw.trans (Nat.pow_le_pow_right hb (by decide)))

theorem classes_of_rpow {b w k : ℕ} (hb : 0 < b) (hw : w ≤ b ^ 1001)
    (hk : (k : ℝ) ≤ (w : ℝ) ^ (0.001 : ℝ)) : k ≤ b ^ 3 := by
  apply classes_of_power hb hw
  rw [show (0.001 : ℝ) = (1000 : ℝ)⁻¹ by norm_num] at hk
  have hp := (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg k) (Nat.cast_nonneg w)
    (by norm_num : (0 : ℝ) < 1000)).mp hk
  rw [← Nat.cast_ofNat (R := ℝ) (n := 1000), Real.rpow_natCast] at hp
  exact_mod_cast hp

/-- Set `w` equal to the global cardinality; obtain the inputs on `b,h,k` at once. -/
theorem inputs_of_card {α : Type*} (s : Finset α) {h k : ℕ} (hlarge : 2 ^ 1000000 ≤ s.card)
    (hh : s.card ^ 999 ≤ h ^ 1000) (hk : (k : ℝ) ≤ (s.card : ℝ) ^ (0.001 : ℝ)) :
    let b := base s.card
    B ≤ b ∧ b ^ 1000 ≤ s.card ∧ s.card ≤ b ^ 1001 ∧ b ^ 998 ≤ h ∧ k ≤ b ^ 3 := by
  obtain ⟨hb, hlo, hhi⟩ := base_ready hlarge
  have hb0 : 0 < base s.card := lt_of_lt_of_le (by decide : 0 < B) hb
  exact ⟨hb, hlo, hhi, (Nat.pow_le_pow_right hb0 (by decide : 998 ≤ 999)).trans
    (expansion_of_power hlo hh), classes_of_rpow hb0 hhi hk⟩

/-- For an index set of pairs bounded by `k²`, the required exponent is six. -/
theorem pairs_of_classes {b k j : ℕ} (hk : k ≤ b ^ 3) (hj : j ≤ k ^ 2) : j ≤ b ^ 6 :=
  (hj.trans (Nat.pow_le_pow_left hk 2)).trans_eq (pow_mul b 3 2).symm

/-! ## Deterministic capacities -/

private theorem coeff_pow_le {b c i j : ℕ} (hb : 0 < b) (hc : c ≤ b) (hij : i < j) :
    c * b ^ i ≤ b ^ j := calc
  _ ≤ b * b ^ i := Nat.mul_le_mul_right _ hc
  _ = b ^ (i + 1) := (pow_succ' b i).symm
  _ ≤ _ := Nat.pow_le_pow_right hb hij

private theorem coeff_pow_lt {b c i j : ℕ} (hb : 0 < b) (hc : c < b) (hij : i < j) :
    c * b ^ i < b ^ j := calc
  _ < b * b ^ i := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hb)
  _ = b ^ (i + 1) := (pow_succ' b i).symm
  _ ≤ _ := Nat.pow_le_pow_right hb hij

/-- The route length includes the full additive overhead of six. -/
theorem length_le {b w : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001) : D b w ≤ b ^ 12 := by
  unfold B at hb
  have hdiv : w / (m b + 1) ≤ b ^ 11 := Nat.div_le_of_le_mul <| calc
    w ≤ b ^ 1001 := hw
    _ = b ^ 990 * b ^ 11 := pow_add b 990 11
    _ ≤ (m b + 1) * b ^ 11 := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h6 : 6 ≤ b ^ 11 := (show 6 ≤ b by omega).trans (Nat.le_self_pow (by decide) b)
  calc
    D b w ≤ b ^ 11 + b ^ 11 := Nat.add_le_add hdiv h6
    _ = 2 * b ^ 11 := (two_mul _).symm
    _ ≤ b ^ 12 := coeff_pow_le (by omega) (by omega) (by decide)

/-- Enough candidates for trimming every pair of size at least `w * b^30`. -/
theorem pair_reserve {b w : ℕ} (hb : B ≤ b) (hlo : b ^ 1000 ≤ w) (hhi : w ≤ b ^ 1001) :
    trim w + 4 * trim w * w / H b < w * b ^ 30 := by
  unfold B at hb
  have hb0 : 0 < b := by omega
  have hdiv : 4 * trim w * w / H b ≤ 2000 * w * b ^ 26 := Nat.div_le_of_le_mul <| calc
    4 * trim w * w = (2000 * w) * w := by simp only [trim, ← Nat.mul_assoc]
    _ ≤ (2000 * w) * b ^ 1001 := Nat.mul_le_mul_left _ hhi
    _ = H b * (2000 * w * b ^ 26) := by rw [show b ^ 1001 = b ^ 26 * H b from pow_add b 26 975]; ac_rfl
  calc
    trim w + 4 * trim w * w / H b ≤ 500 * w * b ^ 26 + 2000 * w * b ^ 26 :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb0)) hdiv
    _ = w * (2500 * b ^ 26) := by ring
    _ < w * b ^ 30 := Nat.mul_lt_mul_of_pos_left (coeff_pow_lt hb0 (by omega) (by decide))
      ((Nat.pow_pos hb0).trans_le hlo)

/-- Total of one degree cap for each class, or for each pair. -/
theorem class_degree {b k : ℕ} (hk : k ≤ b ^ 3) : k * H b ≤ b ^ 978 :=
  (Nat.mul_le_mul_right _ hk).trans_eq (pow_add b 3 975).symm

theorem pair_degree {b j : ℕ} (hj : j ≤ b ^ 6) : j * H b ≤ b ^ 981 :=
  (Nat.mul_le_mul_right _ hj).trans_eq (pow_add b 6 975).symm

/-- Short matchings and the three-color reserve both fit in `trim`. -/
theorem matching_budget {b w : ℕ} (hb : B ≤ b) (hlo : b ^ 1000 ≤ w) :
    (2 * H b + 1) * l b + 18 * need w ≤ trim w := by
  unfold B at hb
  have hH : 1 ≤ H b := Nat.pow_pos (show 0 < b by omega)
  have hs : b ^ 983 ≤ w := (Nat.pow_le_pow_right (by omega) (by decide : 983 ≤ 1000)).trans hlo
  calc
    _ ≤ (3 * H b) * l b + 18 * need w := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ = 3 * b ^ 983 + 18 * need w := by rw [Nat.mul_assoc, show H b * l b = b ^ 983 from (pow_add b 975 8).symm]
    _ ≤ 3 * w + 18 * need w := Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _
    _ ≤ trim w := by unfold need trim; omega

theorem dense_tolerance {b : ℕ} (hb : B ≤ b) : 54 * t b < m b := by
  unfold B at hb
  exact coeff_pow_lt (by omega) (by omega) (by decide : 984 < 990)

/-- Expansion is large enough for rank growth, with the `+1` retained. -/
theorem rank_budget {b w h : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001) (hh : b ^ 997 ≤ h) :
    8 * (m b + 1) * w ≤ h * h := by
  unfold B at hb
  have hm : 1 ≤ m b := Nat.pow_pos (show 0 < b by omega)
  calc
    _ ≤ 8 * (2 * m b) * b ^ 1001 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) hw
    _ = 16 * b ^ 1991 := by rw [show b ^ 1991 = m b * b ^ 1001 from pow_add b 990 1001]; ring
    _ ≤ b ^ 1994 := coeff_pow_le (by omega) (by omega) (by decide)
    _ = b ^ 997 * b ^ 997 := pow_add b 997 997
    _ ≤ _ := Nat.mul_le_mul hh hh

theorem thin_tolerance {b : ℕ} (hb : B ≤ b) : 108 * (r b) ^ 2 * t0 b < m b := by
  unfold B at hb
  calc
    _ = 108 * b ^ 980 := by simp only [r, t0, Nat.mul_assoc, ← pow_mul, ← pow_add]
    _ < _ := coeff_pow_lt (by omega) (by omega) (by decide : 980 < 990)

/-- Small side conditions on the expansion and chooser parameters. -/
theorem basic_bounds {b h : ℕ} (hb : B ≤ b) (hh : b ^ 997 ≤ h) :
    4 ≤ h ∧ 1 ≤ m b ∧ 1 ≤ H b ∧ 1 ≤ r b := by
  have hb0 := (by decide : 0 < B).trans_le hb
  exact ⟨((by decide : 4 ≤ B).trans hb).trans ((Nat.le_self_pow (by decide) b).trans hh),
    Nat.pow_pos hb0, Nat.pow_pos hb0, Nat.pow_pos hb0⟩

theorem rank_budget_sq {b w h : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001) (hh : b ^ 997 ≤ h) :
    8 * (m b + 1) * w ≤ h ^ 2 := by simpa only [pow_two] using rank_budget hb hw hh

/-! ## Composed route lengths and degree budgets -/

/-- Length allowance for at most `k` class passages. -/
theorem composed_length {b k w : ℕ} (hb : B ≤ b) (hk : k ≤ b ^ 3) (hw : w ≤ b ^ 1001) :
    k * (D b w + 2) + 1 ≤ b ^ 16 := by
  have hd := length_le hb hw
  have hb0 := (by decide : 0 < B).trans_le hb
  have hpos : 1 ≤ b ^ 12 := Nat.pow_pos hb0
  have hkd : k * (D b w + 2) ≤ 3 * b ^ 15 := calc
    _ ≤ b ^ 3 * (3 * b ^ 12) := Nat.mul_le_mul hk (by omega)
    _ = 3 * b ^ 15 := by rw [show b ^ 15 = b ^ 3 * b ^ 12 from pow_add b 3 12]; ac_rfl
  have hp : 1 ≤ b ^ 15 := Nat.pow_pos hb0
  exact (show k * (D b w + 2) + 1 ≤ 4 * b ^ 15 by omega).trans
    (coeff_pow_le hb0 ((by decide : 4 ≤ B).trans hb) (by decide))

/-- The thick degree budget allows even the coarser `L ≤ (#pairs) * H`. -/
theorem dense_degree_lt {b L : ℕ} (hb : B ≤ b) (hL : L ≤ b ^ 981) :
    b ^ 981 + 2 + 2 * (15 + L) < t b := by
  have hb0 := (by decide : 0 < B).trans_le hb
  have hp : 1 ≤ b ^ 981 := Nat.pow_pos hb0
  exact (show b ^ 981 + 2 + 2 * (15 + L) ≤ 35 * b ^ 981 by omega).trans_lt
    (coeff_pow_lt hb0 ((by decide : 35 < B).trans_le hb) (by decide : 981 < 984))

theorem thin_degree_lt {b : ℕ} (hb : B ≤ b) : b ^ 950 + 2 + 2 * 15 < t0 b := by
  have hb0 := (by decide : 0 < B).trans_le hb
  have hp : 1 ≤ b ^ 950 := Nat.pow_pos hb0
  exact (show b ^ 950 + 2 + 2 * 15 ≤ 33 * b ^ 950 by omega).trans_lt
    (coeff_pow_lt hb0 ((by decide : 33 < B).trans_le hb) (by decide : 950 < 960))

private theorem space_budget {b w d p u v : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001)
    (hd : d ≤ b ^ u) (hp : p ≤ 6 * w) (hu : u + 1001 < v) : 2 * d * p ≤ b ^ v := calc
  _ ≤ 2 * b ^ u * (6 * b ^ 1001) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (hp.trans (Nat.mul_le_mul_left _ hw))
  _ = 12 * b ^ (u + 1001) := by rw [pow_add]; ring
  _ ≤ _ := coeff_pow_le ((by decide : 0 < B).trans_le hb) ((by decide : 12 ≤ B).trans hb) hu

/-- `p` paths of length at most `d` fit in the degree-times-tolerance budget. -/
theorem dense_space {b w d p : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001)
    (hd : d ≤ b ^ 16) (hp : p ≤ 6 * w) : 2 * d * p ≤ b ^ 981 * t b := by
  exact (space_budget hb hw hd hp (by decide : 16 + 1001 < 981 + 984)).trans_eq (pow_add b 981 984)

theorem thin_space {b w d p : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001)
    (hd : d ≤ b ^ 12) (hp : p ≤ 6 * w) : 2 * d * p ≤ b ^ 950 * t0 b := by
  exact (space_budget hb hw hd hp (by decide : 12 + 1001 < 950 + 960)).trans_eq (pow_add b 950 960)

/-! ## Probability budgets -/

/-- An elementary exponential estimate. The factor two is absorbed in a single
additional power of `b`, and `b < exp b` pays for each of the `q+1` powers. -/
private theorem half_tail {a b q s d : ℕ} (hb : 2 ≤ b) (ha : a ≤ b ^ q) (hd : 0 < d)
    (hs : (q + 1) * b * d ≤ s) : (a : ℝ) * Real.exp (-(s : ℝ) / (d : ℝ)) < 1 / 2 := by
  have hA : 2 * a ≤ b ^ (q + 1) := (Nat.mul_le_mul hb ha).trans_eq (pow_succ' b q).symm
  have hA' : (2 : ℝ) * a ≤ (b : ℝ) ^ (q + 1) := by exact_mod_cast hA
  have hpow : (b : ℝ) ^ (q + 1) < Real.exp (((q + 1 : ℕ) : ℝ) * b) := by
    rw [Real.exp_nat_mul]
    exact pow_lt_pow_left₀ ((lt_add_one _).trans_le (Real.add_one_le_exp _))
      (Nat.cast_nonneg _) (Nat.succ_ne_zero _)
  have harg : ((q + 1 : ℕ) : ℝ) * b ≤ (s : ℝ) / d := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
    exact_mod_cast hs
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), one_div,
    lt_inv_mul_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact hA'.trans_lt (hpow.trans_le (Real.exp_le_exp.mpr harg))

private theorem square_count {b w : ℕ} (hw : w ≤ b ^ 1001) : w ^ 2 ≤ b ^ 2002 :=
  (Nat.pow_le_pow_left hw 2).trans_eq (pow_mul b 1001 2).symm

private theorem dense_count {b w k j : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001)
    (hk : k ≤ b ^ 3) (hj : j ≤ b ^ 6) : 3 * (k * w ^ 2 + j * (2 * H b + 1)) ≤ b ^ 2006 := by
  unfold B at hb
  have hb0 : 0 < b := by omega
  have h1 : k * w ^ 2 ≤ b ^ 2005 := (Nat.mul_le_mul hk (square_count hw)).trans_eq (pow_add b 3 2002).symm
  have hH : 1 ≤ H b := Nat.pow_pos hb0
  have h2 : j * (2 * H b + 1) ≤ 3 * b ^ 981 := calc
    _ ≤ j * (3 * H b) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * (j * H b) := by ac_rfl
    _ ≤ 3 * b ^ 981 := Nat.mul_le_mul_left _ (pair_degree hj)
  have hp := Nat.pow_le_pow_right hb0 (by decide : 981 ≤ 2005)
  exact (show 3 * (k * w ^ 2 + j * (2 * H b + 1)) ≤ 12 * b ^ 2005 by omega).trans
    (coeff_pow_le hb0 (by omega) (by decide))

/-- Lower bound on the exponent numerator for a denominator `c * b^u`. -/
private theorem rate_budget {b c u v : ℕ} (hb : B ≤ b) (hc : c ≤ b) (hu : 3 + u ≤ v) :
    2007 * b * (c * b ^ u) ≤ b ^ v := calc
  _ ≤ b * b * (b * b ^ u) := Nat.mul_le_mul (Nat.mul_le_mul_right _ ((by decide : 2007 ≤ B).trans hb))
    (Nat.mul_le_mul_right _ hc)
  _ = b ^ (3 + u) := by rw [pow_add, pow_succ b 2, pow_two]; ac_rfl
  _ ≤ _ := Nat.pow_le_pow_right ((by decide : 0 < B).trans_le hb) hu

/-- The dense-selector probability, with the entire integer count and the
integer minimum cast to `ℝ` exactly as in the selector interface. -/
theorem dense_probability {b w k j : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001)
    (hk : k ≤ b ^ 3) (hj : j ≤ b ^ 6) :
    ((3 * (k * w ^ 2 + j * (2 * H b + 1)) : ℕ) : ℝ) *
      Real.exp (-((min (m b) (l b) : ℕ) : ℝ) / 90) < 1 := by
  have hrate : 2007 * b * 90 ≤ min (m b) (l b) := by
    rw [Nat.min_eq_right (Nat.pow_le_pow_right ((by decide : 0 < B).trans_le hb) (by decide : 8 ≤ 990))]
    simpa only [pow_zero, mul_one] using
      rate_budget (u := 0) hb ((by decide : 90 ≤ B).trans hb) (by decide : 3 + 0 ≤ 8)
  exact (half_tail ((by decide : 2 ≤ B).trans hb) (dense_count hb hw hk hj) (by decide : 0 < 90)
    hrate).trans (by norm_num)

/-- Real-arithmetic form of `dense_probability`. -/
theorem dense_probability_real {b w k j : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001)
    (hk : k ≤ b ^ 3) (hj : j ≤ b ^ 6) :
    (3 * ((k : ℝ) * (w : ℝ) ^ 2 + (j : ℝ) * (2 * (H b : ℝ) + 1))) *
      Real.exp (-((min (m b) (l b) : ℕ) : ℝ) / 90) < 1 := by
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
    dense_probability hb hw hk hj

private theorem thin_exp_half {b w a c : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001)
    (ha : a ≤ b) (hc : c ≤ b) (hc0 : 0 < c) :
    (a : ℝ) * (w : ℝ) ^ 2 * Real.exp (-(m b : ℝ) / ((c : ℝ) * (r b : ℝ) ^ 2)) < 1 / 2 := by
  have hb0 := (by decide : 0 < B).trans_le hb
  have hA : a * w ^ 2 ≤ b ^ 2006 := (Nat.mul_le_mul_left a (square_count hw)).trans
    (coeff_pow_le hb0 ha (by decide))
  have hd : 0 < c * (r b) ^ 2 := Nat.mul_pos hc0 (Nat.pow_pos (Nat.pow_pos hb0))
  have hrate : 2007 * b * (c * (r b) ^ 2) ≤ m b := by
    simpa only [r, ← pow_mul] using rate_budget (u := 20) hb hc (by decide : 3 + 20 ≤ 990)
  simpa only [Nat.cast_mul, Nat.cast_pow] using half_tail ((by decide : 2 ≤ B).trans hb) hA hd hrate

/-- The forbidden-biclique term is at most one half on its own: the numerator
has exponent at most `1001*(2*T)` and the denominator exponent is `10*T^2`. -/
theorem thin_biclique_half {b w : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001) :
    (w : ℝ) ^ (2 * T) * ((r b : ℝ)⁻¹) ^ (T ^ 2) ≤ 1 / 2 := by
  have hb0 := (by decide : 0 < B).trans_le hb
  have hint : 2 * w ^ (2 * T) ≤ (r b) ^ (T ^ 2) := calc
    _ ≤ b * (b ^ 1001) ^ (2 * T) := Nat.mul_le_mul ((by decide : 2 ≤ B).trans hb) (Nat.pow_le_pow_left hw _)
    _ = b ^ (1001 * (2 * T) + 1) := by rw [← pow_mul, pow_succ']
    _ ≤ b ^ (10 * T ^ 2) := Nat.pow_le_pow_right hb0 (by decide)
    _ = (r b) ^ (T ^ 2) := pow_mul b 10 (T ^ 2)
  have hreal : 2 * (w : ℝ) ^ (2 * T) ≤ (r b : ℝ) ^ (T ^ 2) := by exact_mod_cast hint
  have hr0 : 0 < (r b : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos hb0)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hr0 _), one_div,
    le_inv_mul_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact hreal

/-- The edge-thinning union bound, including the forbidden `K_{300,300}` event. -/
theorem thin_edge_probability {b w : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001) :
    (w : ℝ) ^ 2 * Real.exp (-(m b : ℝ) / (10 * (r b : ℝ) ^ 2)) +
      (w : ℝ) ^ (2 * T) * ((r b : ℝ)⁻¹) ^ (T ^ 2) < 1 := by
  have he := thin_exp_half hb hw ((by decide : 1 ≤ B).trans hb) ((by decide : 10 ≤ B).trans hb) (by decide)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at he
  exact (add_lt_add_of_lt_of_le he (thin_biclique_half hb hw)).trans_eq (by norm_num)

/-- The final three-coloring failure probability after thinning. -/
theorem thin_color_probability {b w : ℕ} (hb : B ≤ b) (hw : w ≤ b ^ 1001) :
    3 * (w : ℝ) ^ 2 * Real.exp (-(m b : ℝ) / (180 * (r b : ℝ) ^ 2)) < 1 := by
  exact (thin_exp_half hb hw ((by decide : 3 ≤ B).trans hb) ((by decide : 180 ≤ B).trans hb)
    (by decide)).trans (by norm_num)

end E184.DenseCapacities
