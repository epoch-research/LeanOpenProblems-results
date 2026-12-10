import Submission.EG184.InductionDefs

/-!
# A logarithmic budget for the vertex induction

The coefficient of an order `n` is `2 - 1 / log (max (exp 1) n)`. Clipping the argument
of the logarithm gives a coefficient in `[1, 2]` even for an empty shore. Above an absolute
cutoff the drop in coefficient at `3*n/4`, applied to all `n` parent vertices, pays for
both the overlap of the shores and the cycles peeled before the split.
-/

namespace EG184.Induction

open Filter

private noncomputable def clippedLog (x : ℝ) : ℝ := Real.log (max (Real.exp 1) x)

private theorem one_le_clippedLog (x : ℝ) : 1 ≤ clippedLog x := by
  simpa only [clippedLog, Real.log_exp] using
    Real.log_le_log (Real.exp_pos 1) (le_max_left (Real.exp 1) x)

noncomputable def rate (x : ℝ) : ℝ := 2 - 1 / clippedLog x

noncomputable def potential (n : ℕ) : ℝ := n * rate n

theorem one_le_rate (x : ℝ) : 1 ≤ rate x := by
  have h := one_le_clippedLog x
  have h' : 1 / clippedLog x ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le h)).mpr (by simpa using h)
  unfold rate
  linarith only [h']

theorem rate_le_two (x : ℝ) : rate x ≤ 2 :=
  sub_le_self _ (div_nonneg zero_le_one (zero_le_one.trans (one_le_clippedLog x)))

theorem rate_mono : Monotone rate := by
  intro x y hxy
  have h : clippedLog x ≤ clippedLog y := Real.log_le_log
    ((Real.exp_pos 1).trans_le (le_max_left ..)) (max_le_max_left _ hxy)
  exact sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one
    (zero_lt_one.trans_le (one_le_clippedLog x)) h) _

theorem order_le_potential (n : ℕ) : (n : ℝ) ≤ potential n := by
  simpa only [mul_one, potential] using
    mul_le_mul_of_nonneg_left (one_le_rate n) (Nat.cast_nonneg (α := ℝ) n)

theorem potential_le_twice (n : ℕ) : potential n ≤ 2 * (n : ℝ) := by
  simpa only [potential, mul_comm (n : ℝ) 2] using
    mul_le_mul_of_nonneg_left (rate_le_two n) (Nat.cast_nonneg (α := ℝ) n)

private theorem potential_le_at {n : ℕ} {y : ℝ} (h : (n : ℝ) ≤ y) :
    potential n ≤ n * rate y := mul_le_mul_of_nonneg_left (rate_mono h) (Nat.cast_nonneg n)

/-- If total child order does not increase, the potential saves at least one per lost vertex. -/
theorem dense_budget {a b n : ℕ} (hab : a + b ≤ n) :
    potential a + potential b + (↑(n - (a+b)) : ℝ) ≤ potential n := by
  have ha := potential_le_at (n := a) (y := n) (by exact_mod_cast (show a ≤ n by omega))
  have hb := potential_le_at (n := b) (y := n) (by exact_mod_cast (show b ≤ n by omega))
  have hl := mul_le_mul_of_nonneg_left (one_le_rate n) (Nat.cast_nonneg (α := ℝ) (n - (a+b)))
  rw [mul_one] at hl
  calc
    _ ≤ (a : ℝ) * rate n + b * rate n + ↑(n - (a+b)) * rate n := add_le_add (add_le_add ha hb) hl
    _ = potential n := by rw [Nat.cast_sub hab, Nat.cast_add, potential]; ring

/-- Only these three absolute large-order estimates are needed. -/
structure Large (n : ℕ) : Prop where
  four : 4 ≤ n
  log_ge : 100 ≤ Real.log n
  cube_le : (Real.log n)^3 ≤ n

theorem exists_cutoff : ∃ N : ℕ, ∀ n ≥ N, Large n := by
  apply eventually_atTop.mp
  have ht : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1) zero_lt_one
  filter_upwards [eventually_ge_atTop (4 : ℕ), ht.eventually_ge_atTop 100,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hc] with n hn hL h
  change 100 ≤ Real.log n at hL
  refine ⟨hn, hL, ?_⟩
  change ‖(Real.log n)^3‖ ≤ 1 * ‖(n : ℝ)‖ at h
  simpa only [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg n),
    Real.norm_of_nonneg (pow_nonneg (show 0 ≤ Real.log n by linarith) 3)] using h

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) / (Real.log n)^3

noncomputable def threshold (n : ℕ) : ℕ := ⌊scale n⌋₊

private theorem Large.log_pos {n : ℕ} (h : Large n) : 0 < Real.log n := by linarith only [h.log_ge]

private theorem Large.one_le_scale {n : ℕ} (h : Large n) : 1 ≤ scale n := by
  apply (le_div_iff₀ (pow_pos h.log_pos 3)).mpr
  simpa only [one_mul] using h.cube_le

/-- With the rounded threshold the separator's order prerequisite still holds. -/
theorem Large.separator_size {n : ℕ} (h : Large n) : 20 * (threshold n + 2) ≤ n := by
  have hz := h.one_le_scale
  have ht : (threshold n : ℝ) ≤ scale n := Nat.floor_le (zero_le_one.trans hz)
  have hc : (60 : ℝ) ≤ (Real.log n)^3 := calc
    60 ≤ Real.log n := by linarith only [h.log_ge]
    _ ≤ _ := le_self_pow₀ (by linarith only [h.log_ge]) (by decide : 3 ≠ 0)
  have hpay : 60 * scale n ≤ n := calc
    _ ≤ (Real.log n)^3 * scale n := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hz)
    _ = n := by unfold scale; field_simp [h.log_pos.ne']
  exact_mod_cast (show 20 * ((threshold n : ℝ) + 2) ≤ n by linarith only [ht, hz, hpay])

/-- In the sparse regime even `scale²` bounds the edge count. Thus a charge of
at least `threshold + 1` edges per peeled cycle bounds their number by `scale`. -/
theorem Large.peeling_cost {n m r : ℕ} (h : Large n) (he : r * (threshold n + 1) ≤ m)
    (hs : (m : ℝ) * (Real.log n)^8 < (n : ℝ)^2) : (r : ℝ) ≤ scale n := by
  have h6 : (m : ℝ) * (Real.log n)^6 ≤ (n : ℝ)^2 := le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [h.log_ge]) (by decide : 6 ≤ 8))
      (Nat.cast_nonneg m)) hs.le
  have hm : (m : ℝ) ≤ (scale n)^2 := by
    rw [scale, div_pow, ← pow_mul]
    exact (le_div_iff₀ (pow_pos h.log_pos _)).mpr h6
  have he' : (r : ℝ) * ((threshold n : ℝ) + 1) ≤ m := by exact_mod_cast he
  apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le h.one_le_scale)).mp
  calc
    (r : ℝ) * scale n ≤ r * ((threshold n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg r)
    _ ≤ (scale n)^2 := he'.trans hm
    _ = _ := sq _

private theorem reciprocal_gap {l L : ℝ} (hl : 0 < l) (hL : 100 ≤ L) (hgap : l ≤ L - 1/4) :
    5 / L^3 + 1 / (8*L^2) ≤ 1/l - 1/L := by
  have hL0 : 0 < L := by linarith only [hL]
  have hsmall : 5 / L^3 ≤ 1 / (8*L^2) := by
    apply (div_le_div_iff₀ (pow_pos hL0 _) (by positivity)).mpr
    have h40 : 0 ≤ L - 40 := by linarith only [hL]
    linarith only [mul_nonneg h40 (sq_nonneg L)]
  calc
    _ ≤ 1 / (8*L^2) + 1 / (8*L^2) := add_le_add hsmall le_rfl
    _ = 1 / (4*L^2) := by ring
    _ ≤ _ := by
      rw [one_div l, one_div L, inv_sub_inv hl.ne' hL0.ne']
      apply (div_le_div_iff₀ (by positivity) (mul_pos hl hL0)).mpr
      rw [one_mul]
      calc
        l * L ≤ L * L := mul_le_mul_of_nonneg_right (by linarith only [hgap]) hL0.le
        _ = (1/4) * (4*L^2) := by ring
        _ ≤ (L-l) * (4*L^2) := mul_le_mul_of_nonneg_right (by linarith only [hgap]) (by positivity)

private theorem Large.rate_gap {n : ℕ} (h : Large n) :
    5 / (Real.log n)^3 + 1 / (8*(Real.log n)^2) ≤ rate n - rate (3/4 * n) := by
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast h.four
  have he : Real.exp 1 ≤ 3/4 * (n : ℝ) := by linarith only [hn, Real.exp_one_lt_three]
  have he' : Real.exp 1 ≤ n := by linarith only [hn, Real.exp_one_lt_three]
  have hl : 0 < Real.log (3/4 * (n : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at this
    linarith
  have hgap : Real.log (3/4 * (n : ℝ)) ≤ Real.log n - 1/4 := by
    rw [Real.log_mul (by norm_num) (by linarith only [hn])]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/4)]
  simp only [rate, clippedLog, max_eq_right he, max_eq_right he']
  linarith only [reciprocal_gap hl h.log_ge hgap]

/-- A balanced split with duplication at most `threshold + 1` leaves room in the
potential for `r` peeled cycles, with at least `n/(8*(log n)²)` still to spare.
No lower bounds on the two child orders are needed. -/
theorem Large.sparse_budget {a b r n : ℕ} (h : Large n)
    (ha : 4*a ≤ 3*n) (hb : 4*b ≤ 3*n) (hab : a + b ≤ n + (threshold n + 1))
    (hr : (r : ℝ) ≤ scale n) :
    potential a + potential b + r ≤ potential n - n / (8*(Real.log n)^2) := by
  let k := 3/4 * (n : ℝ)
  have cap {s : ℕ} (hs : 4*s ≤ 3*n) : (s : ℝ) ≤ k := by
    have : 4 * (s : ℝ) ≤ 3 * n := by exact_mod_cast hs
    dsimp only [k]
    linarith
  have hz := h.one_le_scale
  have hz0 := zero_le_one.trans hz
  have ht : (threshold n : ℝ) ≤ scale n := Nat.floor_le hz0
  have hsum : (a : ℝ) + b ≤ (n : ℝ) + 2*scale n := by
    have : (a : ℝ) + b ≤ (n : ℝ) + ((threshold n : ℝ) + 1) := by exact_mod_cast hab
    linarith only [this, ht, hz]
  have hpay : 5 * scale n + n / (8*(Real.log n)^2) ≤ n * (rate n - rate k) := calc
    _ = n * (5 / (Real.log n)^3 + 1 / (8*(Real.log n)^2)) := by unfold scale; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.rate_gap (Nat.cast_nonneg n)
  calc
    _ ≤ ((a : ℝ) + b) * rate k + scale n := by
      rw [add_mul]
      exact add_le_add (add_le_add (potential_le_at (cap ha)) (potential_le_at (cap hb))) hr
    _ ≤ ((n : ℝ) + 2*scale n) * rate k + scale n := by
      gcongr
      exact zero_le_one.trans (one_le_rate k)
    _ ≤ potential n - n / (8*(Real.log n)^2) := by
      unfold potential
      linarith only [hpay, mul_le_mul_of_nonneg_left (rate_le_two k)
        (show 0 ≤ 2*scale n by positivity)]

end EG184.Induction
