import Submission.WalkBase

/-!
# Integral carries for a walk

The potential pairs to zero with every non-root column. Conversely, a vector
of weight zero can be cleared by these columns: at each live non-root state
the radix of the potential forces the entry to be a multiple of the pivot.
-/

namespace E1

variable {W : Walk} {h : ℕ}

private def weight (P : Pot W h) (Y : ℕ → ℤ) : ℤ :=
  ∑ r ∈ Finset.range W.k, Y r * P.K r

private theorem weight_sub_multiple (P : Pot W h) (Y Z : ℕ → ℤ) (q : ℤ) :
    weight P (fun r => Y r - q * Z r) = weight P Y - q * weight P Z := by
  simp only [weight, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Pulling the potential back along a hit preserves its value even at the
terminals: success has the root value, and failure has value zero. -/
private theorem hit_weight (P : Pot W h) {j : ℕ} (hj : j ≤ W.k + 1) :
    (∑ r ∈ Finset.range W.k, hit W j r * P.K r) = P.K j := by
  rcases eq_or_ne j (W.k + 1) with rfl | hf
  · simp [hit, P.lose]
  rcases eq_or_ne j W.k with rfl | hw
  · simp [hit, ite_mul, Finset.sum_ite_eq, W.hk, P.root, P.win]
  have hjk : j < W.k := by omega
  simp [hit, hf, hw, ite_mul, Finset.sum_ite_eq, hjk]

private theorem col_weight (P : Pot W h) {i : ℕ} (hi : i < W.k) :
    weight P (col W h i) = if i = 0 then (P.M : ℤ) else 0 := by
  simpa only [weight, col, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hit_weight P (show i ≤ W.k + 1 by omega), hit_weight P (W.pos_bound i hi),
    hit_weight P (W.neg_bound i hi), hit_weight P (show i + 1 ≤ W.k + 1 by omega)] using P.eqn i hi

private theorem raw_weight (P : Pot W h) (z v : ℕ → ℤ)
    (heq : (∑ i ∈ Finset.range W.k, (z i * low P i + v i * pair P i)) = 0) :
    weight P (raw W z v) = (-(∑ i ∈ Finset.range W.k, z i)) * P.M := by
  calc
    _ = ∑ i ∈ Finset.range W.k, ∑ r ∈ Finset.range W.k,
          ((v i + z i) * (hit W (W.pos i) r - hit W i r) +
            v i * (hit W (W.neg i) r - hit W i r)) * P.K r := by
      simp only [weight, raw, Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ i ∈ Finset.range W.k, ((z i * low P i + v i * pair P i) - z i * P.M) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik := Finset.mem_range.mp hi
      simp only [add_mul, mul_assoc, sub_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hit_weight P (W.pos_bound i hik), hit_weight P (W.neg_bound i hik),
        hit_weight P (show i ≤ W.k + 1 by omega), low, pair]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, heq, ← Finset.sum_mul]; ring

/-- On the positive rows up to its pivot, a column has just its diagonal entry. -/
private theorem col_prefix {i r : ℕ} (hi : i < W.k) (hr : 0 < r) (hri : r ≤ i) :
    col W h i r = if i = r then B h else 0 := by
  have quiet (j : ℕ) (hj : r < j) : hit W j r = 0 := by
    by_cases hw : j = W.k <;> simp [hit, hw, hr.ne, hj.ne']
  have hp := W.pos_later i hi
  have hn := W.neg_later i hi
  rw [col, quiet (W.pos i) (by omega), quiet (W.neg i) (by omega), quiet (i + 1) (by omega)]
  simp [hit, hi.ne, show i ≠ W.k + 1 by omega, mul_ite]

/-- With all earlier positive entries cleared, only the pivot term can
contribute to the weight modulo `B h ^ i`. -/
private theorem pivot_dvd (P : Pot W h) (Y : ℕ → ℤ) {i : ℕ} (hi₀ : 0 < i) (hi : i < W.k)
    (hY : weight P Y = 0) (hz : ∀ r, 0 < r → r < i → Y r = 0) : B h ∣ Y i := by
  have other : B h ^ i ∣ ∑ r ∈ (Finset.range W.k).erase i, Y r * P.K r := by
    apply Finset.dvd_sum
    intro r hr
    obtain ⟨hne, hrk⟩ := Finset.mem_erase.mp hr
    have hr' := Finset.mem_range.mp hrk
    rcases eq_or_ne r 0 with rfl | hr₀
    · rw [P.root, P.Cpow]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (show i ≤ W.k - 1 by omega)) _
    by_cases hri : r < i
    · simp [hz r (Nat.pos_of_ne_zero hr₀) hri]
    obtain ⟨a, ha⟩ := P.radix r (Nat.pos_of_ne_zero hr₀) hr'
    rw [ha]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (show i ≤ r - 1 by omega)) _) _
  have hpivot : B h ^ i ∣ Y i * P.K i := by
    apply (dvd_add_right other).mp
    rw [Finset.sum_erase_add _ _ (Finset.mem_range.mpr hi), ← weight, hY]
    exact dvd_zero _
  obtain ⟨a, ha⟩ := P.radix i hi₀ hi
  have hpow : B h ^ i = B h ^ (i - 1) * B h := by rw [← pow_succ, Nat.sub_add_cancel hi₀]
  rw [mul_comm (Y i), ha, mul_assoc, hpow] at hpivot
  have hb : B h ≠ 0 := by unfold B T; positivity
  have hdiv := (mul_dvd_mul_iff_left (pow_ne_zero (i - 1) hb)).mp hpivot
  rw [add_mul, one_mul, mul_assoc] at hdiv
  exact (dvd_add_left (dvd_mul_right _ _)).mp hdiv

private theorem add_column (c : ℕ → ℤ) {i : ℕ} (hi : i < W.k) (q : ℤ) (r : ℕ) :
    (∑ j ∈ Finset.range W.k, (c j + if j = i then q else 0) * col W h j r) =
      (∑ j ∈ Finset.range W.k, c j * col W h j r) + q * col W h i r := by
  simp [add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', hi]

private theorem zero_at_root (P : Pot W h) (Y : ℕ → ℤ) (hY : weight P Y = 0)
    (hz : ∀ r, 0 < r → r < W.k → Y r = 0) : Y 0 = 0 := by
  have hp : weight P Y = Y 0 * P.K 0 := by
    apply Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr W.hk)
    intro r hr hr₀
    rw [hz r (Nat.pos_of_ne_zero hr₀) (Finset.mem_range.mp hr), zero_mul]
  have hK : P.K 0 ≠ 0 := by rw [P.root]; exact_mod_cast P.Cpos.ne'
  exact (mul_eq_zero.mp (hp.symm.trans hY)).resolve_right hK

/-- Clear the positive rows starting at `i`, without using the root column. -/
private theorem clear_from (P : Pot W h) (i : ℕ) (hi₀ : 0 < i) (Y : ℕ → ℤ)
    (hY : weight P Y = 0) (hz : ∀ r, 0 < r → r < i → Y r = 0) :
    ∃ c : ℕ → ℤ, c 0 = 0 ∧ ∀ r < W.k, Y r = ∑ j ∈ Finset.range W.k, c j * col W h j r := by
  by_cases hi : i < W.k
  · obtain ⟨q, hq⟩ := pivot_dvd P Y hi₀ hi hY hz
    let Z (r : ℕ) := Y r - q * col W h i r
    have hZ : weight P Z = 0 := by
      simp [Z, weight_sub_multiple, hY, col_weight P hi, hi₀.ne']
    have hz' (r : ℕ) (hr₀ : 0 < r) (hr : r < i + 1) : Z r = 0 := by
      change Y r - q * col W h i r = 0
      rw [col_prefix hi hr₀ (by omega)]
      rcases eq_or_ne i r with rfl | hne
      · simp [hq, mul_comm]
      · simp [hne, hz r hr₀ (by omega)]
    obtain ⟨c, hc₀, hc⟩ := clear_from P (i + 1) (by omega) Z hZ hz'
    refine ⟨fun j => c j + if j = i then q else 0, by simp [hc₀, hi₀.ne], ?_⟩
    intro r hr
    rw [add_column c hi q r]
    exact sub_eq_iff_eq_add.mp (hc r hr)
  · have hz' (r : ℕ) (hr₀ : 0 < r) (hr : r < W.k) : Y r = 0 := hz r hr₀ (by omega)
    refine ⟨fun _ => 0, rfl, ?_⟩
    intro r hr
    simp only [zero_mul, Finset.sum_const_zero]
    rcases eq_or_ne r 0 with rfl | hn
    · exact zero_at_root P Y hY hz'
    · exact hz' r (Nat.pos_of_ne_zero hn) hr
termination_by W.k - i
decreasing_by omega

/-- A zero relation on the digit weights gives integral column coefficients,
with its root coefficient prescribed by the sum of the low digits. -/
theorem carries {W : Walk} {h : ℕ} (P : Pot W h) (z v : ℕ → ℤ)
    (heq : (∑ i ∈ Finset.range W.k, (z i * low P i + v i * pair P i)) = 0) :
    ∃ c : ℕ → ℤ, c 0 = -∑ i ∈ Finset.range W.k, z i ∧
      ∀ r < W.k, raw W z v r = ∑ i ∈ Finset.range W.k, c i * col W h i r := by
  let q : ℤ := -∑ i ∈ Finset.range W.k, z i
  let Y (r : ℕ) := raw W z v r - q * col W h 0 r
  have hY : weight P Y = 0 := by
    dsimp only [Y]
    rw [weight_sub_multiple, raw_weight P z v heq, col_weight P W.hk, if_pos rfl]
    exact sub_self _
  obtain ⟨c, hc₀, hc⟩ := clear_from P 1 (by decide) Y hY (by intros; omega)
  refine ⟨fun j => c j + if j = 0 then q else 0, by simp [hc₀, q], ?_⟩
  intro r hr
  rw [add_column c W.hk q r]
  exact sub_eq_iff_eq_add.mp (hc r hr)

end E1
