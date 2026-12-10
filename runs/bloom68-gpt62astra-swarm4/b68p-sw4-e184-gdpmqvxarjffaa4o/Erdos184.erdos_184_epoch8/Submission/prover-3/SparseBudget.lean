import Mathlib

/-!
# An induction budget for sparse packets

The budget per vertex increases from `1/2` towards `1`. Cutting the order in half
saves order `1 / log² n` per vertex, enough to pay both for the extra packet vertices
and for the long cycles. All counts supplied by a graph decomposition are natural
numbers. No graph or packet definitions are needed here.
-/

namespace EG

/-- The budget per vertex, regularized at `n = 0`. -/
noncomputable def phiWeight (n : ℕ) : ℝ := 1 - 1 / Real.log (Real.exp 2 + n)

/-- The potential for a graph of order `n`. -/
noncomputable def phi (n : ℕ) : ℝ := n * phiWeight n

private theorem two_le_log_shift (n : ℕ) : 2 ≤ Real.log (Real.exp 2 + n) :=
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp _).symm
       _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (Nat.cast_nonneg n))

theorem half_le_phiWeight (n : ℕ) : 1 / 2 ≤ phiWeight n := by
  unfold phiWeight
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (two_le_log_shift n)]

theorem phiWeight_nonneg (n : ℕ) : 0 ≤ phiWeight n := by linarith [half_le_phiWeight n]

theorem phiWeight_le_one (n : ℕ) : phiWeight n ≤ 1 := by
  unfold phiWeight
  exact sub_le_self _ (div_nonneg (by norm_num) (by linarith [two_le_log_shift n]))

theorem monotone_phiWeight : Monotone phiWeight := by
  intro i j hij
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (by linarith [two_le_log_shift i])
  exact Real.log_le_log (by positivity) (add_le_add_right (Nat.cast_le.mpr hij) _)

@[simp] theorem phi_zero : phi 0 = 0 := by simp [phi]

theorem half_le_phi (n : ℕ) : (n : ℝ) / 2 ≤ phi n := by
  simpa only [phi, ← mul_div_assoc, mul_one] using
    mul_le_mul_of_nonneg_left (half_le_phiWeight n) (Nat.cast_nonneg n)

theorem phi_nonneg (n : ℕ) : 0 ≤ phi n := mul_nonneg (Nat.cast_nonneg n) (phiWeight_nonneg n)

theorem phi_le (n : ℕ) : phi n ≤ n := by
  simpa only [phi, mul_one] using
    mul_le_mul_of_nonneg_left (phiWeight_le_one n) (Nat.cast_nonneg n)

theorem monotone_phi : Monotone phi := fun i j hij ↦
  mul_le_mul (Nat.cast_le.mpr hij) (monotone_phiWeight hij) (phiWeight_nonneg i) (Nat.cast_nonneg j)

/-- Upper-bound a list of potentials using a common cap on the child order. -/
theorem sum_phi_le {D : ℕ} (L : List ℕ) (h : ∀ i ∈ L, i ≤ D) :
    (L.map phi).sum ≤ (L.sum : ℝ) * phiWeight D := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hi := monotone_phiWeight (h _ List.mem_cons_self)
    have hL := ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
    simpa only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, phi] using
      add_le_add (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg i)) hL

/-- Dense-step savings with a real-valued vertex deficit. -/
theorem phi_dense_gap_real {L : List ℕ} {n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hs : (L.sum : ℝ) + b ≤ n) : (L.map phi).sum ≤ phi n - b / 2 := by
  have hLn : L.sum ≤ n := Nat.cast_le.mp (show (L.sum : ℝ) ≤ n by linarith)
  have h := sum_phi_le L fun _ hi ↦ (List.le_sum_of_mem hi).trans hLn
  have h' := mul_le_mul_of_nonneg_right hs (phiWeight_nonneg n)
  have h'' := mul_le_mul_of_nonneg_left (half_le_phiWeight n) hb
  change (L.map phi).sum ≤ (n : ℝ) * phiWeight n - b / 2
  linarith only [h, h', h'']

/-- If `b` vertices were saved and no vertex-occurrence overhead remains, at least
`b/2` of potential is free. Individual child caps follow from the sum hypothesis. -/
theorem phi_dense_gap {L : List ℕ} {n b : ℕ} (hs : L.sum + b ≤ n) :
    (L.map phi).sum ≤ phi n - b / 2 :=
  phi_dense_gap_real (Nat.cast_nonneg b) (by exact_mod_cast hs)

/-- Natural-number recursion budget. We take the floor separately on each child. -/
noncomputable def phiBudget (C : ℝ) (n : ℕ) : ℕ := ⌊C * phi n⌋₊

theorem monotone_phiBudget {C : ℝ} (hC : 0 ≤ C) : Monotone (phiBudget C) :=
  fun _ _ h ↦ Nat.floor_mono (mul_le_mul_of_nonneg_left (monotone_phi h) hC)

theorem phiBudget_le_mul (C n : ℕ) : phiBudget C n ≤ C * n := by
  apply Nat.floor_le_of_le
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (phi_le n) (Nat.cast_nonneg C)

/-- Base case: for bounded orders one large multiplier pays even a quadratic bill. -/
theorem sq_le_phiBudget {C : ℝ} {n : ℕ} (hn : 2 * (n : ℝ) ≤ C) : n ^ 2 ≤ phiBudget C n := by
  apply Nat.le_floor
  rw [Nat.cast_pow]
  calc
    (n : ℝ) ^ 2 = (2 * n) * (n / 2) := by ring
    _ ≤ C * phi n := mul_le_mul hn (half_le_phi n) (by positivity) (by linarith)

theorem sum_phiBudget_le {C : ℝ} (hC : 0 ≤ C) (L : List ℕ) :
    ((L.map (phiBudget C)).sum : ℝ) ≤ C * (L.map phi).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (Nat.floor_le (mul_nonneg hC (phi_nonneg i))) ih

/-- Pass from a single real estimate to the sum of floored child budgets plus an
integer cost. There is no accumulated rounding loss. -/
theorem phiBudget_of_real {C : ℝ} (hC : 0 ≤ C) {L : List ℕ} {a n : ℕ}
    (h : C * (L.map phi).sum + a ≤ C * phi n) :
    (L.map (phiBudget C)).sum + a ≤ phiBudget C n := by
  apply Nat.le_floor
  rw [Nat.cast_add]
  exact (add_le_add_left (sum_phiBudget_le hC L) _).trans h

/-- The dense step with a real-valued vertex deficit and an integer piece cost. -/
theorem phiBudget_dense_real {C b : ℝ} (hC : 0 ≤ C) {L : List ℕ} {n a : ℕ} (hb : 0 ≤ b)
    (hs : (L.sum : ℝ) + b ≤ n) (ha : (a : ℝ) ≤ C * b / 2) :
    (L.map (phiBudget C)).sum + a ≤ phiBudget C n := by
  apply phiBudget_of_real hC
  linarith only [ha, mul_le_mul_of_nonneg_left (phi_dense_gap_real hb hs) hC]

/-- Integer-budget form of the dense-step gap. -/
theorem phiBudget_dense {C : ℝ} (hC : 0 ≤ C) {L : List ℕ} {n b a : ℕ}
    (hs : L.sum + b ≤ n) (ha : (a : ℝ) ≤ C * b / 2) :
    (L.map (phiBudget C)).sum + a ≤ phiBudget C n :=
  phiBudget_dense_real hC (Nat.cast_nonneg b) (by exact_mod_cast hs) ha

/-- Halving the child order creates a uniform gap between the per-vertex weights.
In fact the two shifted logarithms differ by at least `log (4/3) ≥ 1/4`. -/
theorem phiWeight_half_gap {n d : ℕ} (he : Real.exp 2 ≤ n) (hd : 2 * d ≤ n) :
    1 / (16 * (Real.log n) ^ 2) ≤ phiWeight n - phiWeight d := by
  let x := Real.log n
  let P := Real.log (Real.exp 2 + n)
  let Q := Real.log (Real.exp 2 + d)
  have hn2 : (2 : ℝ) ≤ n := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hn : 0 < (n : ℝ) := by linarith
  have hx : 0 < x := Real.log_pos (by linarith)
  have hp : 0 < P := by dsimp [P]; linarith [two_le_log_shift n]
  have hq : 0 < Q := by dsimp [Q]; linarith [two_le_log_shift d]
  have hA : 0 < Real.exp 2 + n := by positivity
  have hB : 0 < Real.exp 2 + d := by positivity
  have hd' : 2 * (d : ℝ) ≤ n := by exact_mod_cast hd
  have hgap : 1 / 4 ≤ P - Q := calc
    (1 : ℝ) / 4 ≤ Real.log (4 / 3) := by
      convert Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (4 / 3 : ℝ)) using 1; norm_num
    _ ≤ Real.log ((Real.exp 2 + n) / (Real.exp 2 + d)) :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ hB).2 (by linarith only [he, hd']))
    _ = P - Q := Real.log_div hA.ne' hB.ne'
  have hP : P ≤ 2 * x := calc
    P ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hA (by
      nlinarith only [he, mul_le_mul_of_nonneg_right hn2 hn.le])
    _ = 2 * x := by simp [x, Real.log_pow]
  have hQ : Q ≤ 2 * x := by linarith only [hgap, hP]
  have hpq := mul_le_mul hP hQ hq.le (by positivity)
  change 1 / (16 * x ^ 2) ≤ (1 - 1 / P) - (1 - 1 / Q)
  calc
    1 / (16 * x ^ 2) ≤ (1 / 4) / (P * Q) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith only [hpq])
    _ ≤ (P - Q) / (P * Q) := div_le_div_of_nonneg_right hgap (by positivity)
    _ = _ := by field_simp; ring

private theorem overhead_and_fee_le_gap {x : ℝ} (hx : 16 ≤ x) :
    4 / x ^ 4 + 1 / x ^ 8 ≤ 1 / (16 * x ^ 2) := by
  have hx' : 0 < x := by linarith
  have h48 : x ^ 4 ≤ x ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h80 : 80 ≤ x ^ 2 := (by norm_num : (80 : ℝ) ≤ 16 ^ 2).trans
    (pow_le_pow_left₀ (by norm_num) hx _)
  calc
    4 / x ^ 4 + 1 / x ^ 8 ≤ 4 / x ^ 4 + 1 / x ^ 4 :=
      add_le_add_right (one_div_le_one_div_of_le (by positivity) h48) _
    _ = 5 / x ^ 4 := by ring
    _ ≤ 1 / (16 * x ^ 2) := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by
      linarith only [mul_le_mul_of_nonneg_right h80 (sq_nonneg x)])

/-- Numerical conditions on the DFS packet parameter `k` and circumference cutoff `t`.
They allow alternative integer choices, not only the particular ceilings below. -/
structure SparseBudgetParams (n k t : ℕ) : Prop where
  log_large : 16 ≤ Real.log n
  shift_le : Real.exp 2 ≤ n
  k_lower : (n : ℝ) / (Real.log n) ^ 4 ≤ k
  k_upper : (k : ℝ) ≤ 2 * ((n : ℝ) / (Real.log n) ^ 4)
  t_lower : (n : ℝ) / (Real.log n) ^ 8 ≤ t
  t_upper : (t : ℝ) ≤ 2 * ((n : ℝ) / (Real.log n) ^ 8)

namespace SparseBudgetParams

variable {n k t : ℕ} (h : SparseBudgetParams n k t)
include h

private theorem parent_pos : 0 < (n : ℝ) := (Real.exp_pos _).trans_le h.shift_le

private theorem log_pos : 0 < Real.log n := by linarith [h.log_large]

theorem k_pos : 0 < k := Nat.cast_pos.mp ((div_pos h.parent_pos (pow_pos h.log_pos _)).trans_le h.k_lower)

theorem t_pos : 0 < t := Nat.cast_pos.mp ((div_pos h.parent_pos (pow_pos h.log_pos _)).trans_le h.t_lower)

/-- Even after including the separator vertices the packet order is at most half. -/
theorem half : 2 * (k + t) ≤ n := by
  let x := Real.log n
  have hx : 0 < x := h.log_pos
  have h48 : x ^ 4 ≤ x ^ 8 := pow_le_pow_right₀ (by dsimp [x]; linarith [h.log_large]) (by norm_num)
  have h8 : 8 ≤ x ^ 4 := (by norm_num : (8 : ℝ) ≤ 16 ^ 4).trans
    (pow_le_pow_left₀ (by norm_num) h.log_large _)
  have hsize : 2 * ((n : ℝ) / x ^ 4) ≤ (n : ℝ) / 4 := by
    rw [← mul_div_assoc]
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).2
      (by linarith only [mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg n)])
  have ht : (n : ℝ) / x ^ 8 ≤ (n : ℝ) / x ^ 4 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) h48
  have hk' := h.k_upper.trans hsize
  have ht' := h.t_upper.trans ((mul_le_mul_of_nonneg_left ht (by norm_num)).trans hsize)
  exact_mod_cast (show (2 : ℝ) * ((k : ℝ) + t) ≤ n by linarith only [hk', ht'])

theorem smaller : k + t < n := by have := h.half; have := h.k_pos; omega

/-- The separator overhead in the total vertex-occurrence bound. -/
theorem overhead : (2 * (t : ℝ)) / k ≤ 4 / (Real.log n) ^ 4 := by
  let x := Real.log n
  have hx : 0 < x := h.log_pos
  have ht : (t : ℝ) * x ^ 4 ≤ 2 * k := calc
    (t : ℝ) * x ^ 4 ≤ (2 * ((n : ℝ) / x ^ 8)) * x ^ 4 :=
      mul_le_mul_of_nonneg_right h.t_upper (by positivity)
    _ = 2 * ((n : ℝ) / x ^ 4) := by field_simp
    _ ≤ 2 * k := mul_le_mul_of_nonneg_left h.k_lower (by norm_num)
  exact (div_le_div_iff₀ (Nat.cast_pos.mpr h.k_pos) (pow_pos hx _)).2 (by linarith only [ht])

/-- Number of long disjoint circuits. The weaker estimate `a*t ≤ m` suffices. -/
theorem long {m a : ℕ} (hm : (m : ℝ) ≤ (n : ℝ) ^ 2 / (Real.log n) ^ 16) (ha : a * t ≤ m) :
    (a : ℝ) ≤ (n : ℝ) / (Real.log n) ^ 8 := by
  let x := Real.log n
  have hx : 0 < x := h.log_pos
  have hsize : 0 < (n : ℝ) / x ^ 8 := div_pos h.parent_pos (by positivity)
  apply (mul_le_mul_iff_left₀ hsize).mp
  calc
    (a : ℝ) * ((n : ℝ) / x ^ 8) ≤ a * (t : ℝ) :=
      mul_le_mul_of_nonneg_left h.t_lower (Nat.cast_nonneg a)
    _ ≤ (m : ℝ) := by exact_mod_cast ha
    _ ≤ (n : ℝ) ^ 2 / x ^ 16 := hm
    _ = ((n : ℝ) / x ^ 8) * ((n : ℝ) / x ^ 8) := by field_simp

/-- Count version when the individual lengths of the deleted circuits are supplied. -/
theorem long_list {m : ℕ} (hm : (m : ℝ) ≤ (n : ℝ) ^ 2 / (Real.log n) ^ 16)
    (R : List ℕ) (hl : ∀ r ∈ R, t < r) (hs : R.sum ≤ m) :
    (R.length : ℝ) ≤ (n : ℝ) / (Real.log n) ^ 8 := by
  apply h.long hm (le_trans ?_ hs)
  clear hs
  induction R with
  | nil => simp
  | cons r R ih =>
    have hr := hl r List.mem_cons_self
    have hR := ih (fun i hi ↦ hl i (List.mem_cons_of_mem _ hi))
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

/-- Exact ratio form of the vertex-occurrence bound. -/
theorem total_order_ratio {s : ℕ} (hs : k * s ≤ (k + 2 * t) * n) :
    (s : ℝ) ≤ (1 + 2 * (t : ℝ) / k) * n := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr h.k_pos
  have hs' : (k : ℝ) * s ≤ ((k : ℝ) + 2 * t) * n := by exact_mod_cast hs
  calc
    (s : ℝ) ≤ (((k : ℝ) + 2 * t) * n) / k := (le_div_iff₀ hk).2 (by linarith only [hs'])
    _ = (1 + 2 * (t : ℝ) / k) * n := by field_simp

/-- Simplified total vertex-occurrence bound. -/
theorem total_order {s : ℕ} (hs : k * s ≤ (k + 2 * t) * n) :
    (s : ℝ) ≤ n + (4 / (Real.log n) ^ 4) * n := by
  have hs' := h.total_order_ratio hs
  rw [add_mul, one_mul] at hs'
  exact hs'.trans (add_le_add_right (mul_le_mul_of_nonneg_right h.overhead (Nat.cast_nonneg n)) _)

/-- Savings on the child potentials pay for the long circuits in addition to all
extra vertex occurrences. There is no hypothesis on the number of children. -/
theorem budget (L : List ℕ) (horder : ∀ i ∈ L, i ≤ k + t)
    (hsum : k * L.sum ≤ (k + 2 * t) * n) :
    (L.map phi).sum + (n : ℝ) / (Real.log n) ^ 8 ≤ phi n := by
  have hgap : phiWeight (k + t) + (4 / (Real.log n) ^ 4 + 1 / (Real.log n) ^ 8) ≤ phiWeight n := by
    linarith only [phiWeight_half_gap h.shift_le h.half, overhead_and_fee_le_gap h.log_large]
  have hs := sum_phi_le L horder
  have hs' := mul_le_mul_of_nonneg_right (h.total_order hsum) (phiWeight_nonneg (k + t))
  have hs'' := mul_le_mul_of_nonneg_left (phiWeight_le_one (k + t))
    (show 0 ≤ (4 / (Real.log n) ^ 4) * (n : ℝ) by positivity)
  have hg := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)
  change (L.map phi).sum + (n : ℝ) / (Real.log n) ^ 8 ≤ (n : ℝ) * phiWeight n
  calc
    _ ≤ (n + (4 / (Real.log n) ^ 4) * n) * phiWeight (k + t) + (n : ℝ) / (Real.log n) ^ 8 :=
      add_le_add_left (hs.trans hs') _
    _ ≤ n * phiWeight (k + t) + (4 / (Real.log n) ^ 4) * n + (n : ℝ) / (Real.log n) ^ 8 := by
      rw [add_mul]
      rw [mul_one] at hs''
      exact add_le_add_left (add_le_add_right hs'' _) _
    _ = (n : ℝ) * (phiWeight (k + t) + (4 / (Real.log n) ^ 4 + 1 / (Real.log n) ^ 8)) := by ring
    _ ≤ _ := hg

/-- Floored sparse budget when the long-circuit count is already estimated. -/
theorem budget_nat_of_le {C : ℝ} (hC : 1 ≤ C) (L : List ℕ) {a : ℕ}
    (horder : ∀ i ∈ L, i ≤ k + t) (hsum : k * L.sum ≤ (k + 2 * t) * n)
    (ha : (a : ℝ) ≤ (n : ℝ) / (Real.log n) ^ 8) :
    (L.map (phiBudget C)).sum + a ≤ phiBudget C n := by
  have hC' : 0 ≤ C := by linarith
  have hfee : (a : ℝ) ≤ C * ((n : ℝ) / (Real.log n) ^ 8) :=
    ha.trans (le_mul_of_one_le_left (by positivity) hC)
  apply phiBudget_of_real hC'
  linarith only [hfee, mul_le_mul_of_nonneg_left (h.budget L horder hsum) hC']

/-- Direct recursion bridge for `m` edges, `a` removed circuits and the list of
remaining packet orders. All input counts and the output inequality are integral. -/
theorem budget_nat {C : ℝ} (hC : 1 ≤ C) (L : List ℕ) {m a : ℕ}
    (horder : ∀ i ∈ L, i ≤ k + t) (hsum : k * L.sum ≤ (k + 2 * t) * n)
    (hm : (m : ℝ) ≤ (n : ℝ) ^ 2 / (Real.log n) ^ 16) (ha : a * t ≤ m) :
    (L.map (phiBudget C)).sum + a ≤ phiBudget C n :=
  h.budget_nat_of_le hC L horder hsum (h.long hm ha)

end SparseBudgetParams

/-- DFS packet parameter; we round up. -/
noncomputable def sparseK (n : ℕ) : ℕ := ⌈(n : ℝ) / (Real.log n) ^ 4⌉₊

/-- Maximum residual circuit length; we round up, so `a*t ≤ m` gives the count
estimate without losing a constant in `n / log⁸ n`. -/
noncomputable def sparseT (n : ℕ) : ℕ := ⌈(n : ℝ) / (Real.log n) ^ 8⌉₊

private theorem ceil_le_twice {u : ℝ} (hu : 1 ≤ u) : (⌈u⌉₊ : ℝ) ≤ 2 * u := by
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ u)]

open Filter

/-- The explicit integer choices simultaneously satisfy every numerical condition
for all sufficiently large orders. -/
theorem eventually_sparseBudgetParams : ∀ᶠ n : ℕ in atTop,
    SparseBudgetParams n (sparseK n) (sparseT n) := by
  have hn : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hn
  have hp : ∀ᶠ n : ℕ in atTop, (Real.log n) ^ 8 ≤ (n : ℝ) := by
    have hb := hn.eventually (Real.isLittleO_pow_log_id_atTop (n := 8) |>.bound (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hb] with n h
    simpa only [Real.norm_eq_abs, id_eq, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
      abs_of_nonneg (by positivity : 0 ≤ (Real.log n) ^ 8)] using h
  filter_upwards [hx.eventually_ge_atTop 16, hn.eventually_ge_atTop (Real.exp 2), hp] with n hx he hp
  have hx' : 0 < Real.log n := by linarith
  have h48 : (Real.log n) ^ 4 ≤ (Real.log n) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hk : 1 ≤ (n : ℝ) / (Real.log n) ^ 4 := (le_div_iff₀ (pow_pos hx' _)).2 (by simpa using h48.trans hp)
  have ht : 1 ≤ (n : ℝ) / (Real.log n) ^ 8 := (le_div_iff₀ (pow_pos hx' _)).2 (by simpa using hp)
  exact ⟨hx, he, Nat.le_ceil _, ceil_le_twice hk, Nat.le_ceil _, ceil_le_twice ht⟩

/-- Eventual list estimate in terms of the explicit integer scales. -/
theorem eventually_sum_phi_sparse : ∀ᶠ n : ℕ in atTop, ∀ L : List ℕ,
    (∀ i ∈ L, i ≤ sparseK n + sparseT n) →
    sparseK n * L.sum ≤ (sparseK n + 2 * sparseT n) * n →
    (L.map phi).sum + (n : ℝ) / (Real.log n) ^ 8 ≤ phi n :=
  eventually_sparseBudgetParams.mono fun _ h ↦ h.budget

/-- Cutoff form for strong induction with a finite base case. -/
theorem exists_sparseBudget_cutoff : ∃ N : ℕ, ∀ n ≥ N, SparseBudgetParams n (sparseK n) (sparseT n) :=
  eventually_atTop.mp eventually_sparseBudgetParams

end EG
