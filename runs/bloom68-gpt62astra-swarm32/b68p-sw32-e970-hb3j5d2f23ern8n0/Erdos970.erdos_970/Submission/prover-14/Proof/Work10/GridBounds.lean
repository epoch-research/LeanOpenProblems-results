import FormalConjecturesUtil

/-!
# Size bounds for the full prime-box decoder

These estimates do not use validity of a tuple or a bound for the support of its mask.
In particular they apply to collisions among all products in a sampled Cartesian box.
-/

namespace GridGeometry10
open Finset Real Filter

/-- The sample size `⌊√L⌋` can be floored before taking the power. One extra axis
absorbs the loss uniformly as long as the desired exponent `m` is fixed. -/
theorem floor_sqrt_capacity {L : ℝ} {m n : ℕ} (hL : 0 ≤ L)
    (hlarge : 2^(2*m) ≤ ⌊√L⌋₊) (hn : 2*m+1 ≤ n) :
    L^m ≤ ((⌊√L⌋₊^n : ℕ) : ℝ) := by
  let K := ⌊√L⌋₊
  have hK : 1 ≤ K := le_trans (Nat.one_le_two_pow) hlarge
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hs : √L ≤ 2*(K:ℝ) := by
    have := Nat.lt_floor_add_one (√L)
    dsimp [K] at *
    linarith
  have hp : L^m ≤ ((2*K : ℕ) : ℝ)^(2*m) := by
    rw [← Real.sq_sqrt hL, ← pow_mul]; push_cast
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs _
  exact hp.trans (by
    exact_mod_cast (calc
      (2*K)^(2*m) = 2^(2*m)*K^(2*m) := mul_pow ..
      _ ≤ K*K^(2*m) := Nat.mul_le_mul_right _ hlarge
      _ = K^(2*m+1) := by rw [pow_succ, mul_comm]
      _ ≤ K^n := Nat.pow_le_pow_right hK hn))

/-- One onset before the variable row, arity, target count, and sign. -/
theorem eventually_target_capacity (m : ℕ) : ∀ᶠ L : ℝ in atTop,
    0 < ⌊√L⌋₊ ∧ ∀ {n t : ℕ}, 2*m+1 ≤ n → (t : ℝ) ≤ L^m → t ≤ ⌊√L⌋₊^n := by
  filter_upwards [eventually_ge_atTop (max 1 (((2^(2*m) : ℕ):ℝ)^2))] with L hL
  have hn : 2^(2*m) ≤ ⌊√L⌋₊ := Nat.le_floor <| Real.le_sqrt_of_sq_le <| (le_max_right ..).trans hL
  have h0 : (1 : ℝ) ≤ L := (le_max_left ..).trans hL
  refine ⟨le_trans Nat.one_le_two_pow hn, ?_⟩
  intro n t hnt ht
  exact_mod_cast ht.trans (floor_sqrt_capacity (by linarith) hn hnt)

/-- A cofactor bound from the physical interval length (no valid tuple needed). -/
theorem cofactor_sq {L B : ℝ} {M j k : ℕ} (hL : 2 ≤ L) (hB : (k:ℝ)+1 ≤ B)
    (hlo : L^B/2 ≤ (M:ℝ)) (hj : (j:ℝ) ≤ (M:ℝ)*L^k) : j ≤ M^2 := by
  have hL' : 1 ≤ L := by linarith
  have hL'' : 0 ≤ L := by linarith
  have hpow : L^k*L ≤ L^B := by
    calc L^k*L = L^((k:ℝ)+1) := by rw [Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_natCast]
         _ ≤ L^B := Real.rpow_le_rpow_of_exponent_le hL' hB
  have hpow' : L^k*2 ≤ L^B := (mul_le_mul_of_nonneg_left hL (pow_nonneg hL'' _)).trans hpow
  have hM : L^k ≤ (M:ℝ) := by linarith
  exact_mod_cast (hj.trans (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg M)) : (j:ℝ) ≤ (M:ℝ)^2)

/-- A uniform integer product height on ALL axes, including invalid, overlapping
or repeated choices. The constant sequence `M` is a majorant for every coordinate. -/
theorem full_product_height {n H M j : ℕ} {A : Fin n → Finset ℕ}
    (hM : 0 < M) (hn : n ≤ H) (hj : j ≤ M^2)
    (ha : ∀ i, ∀ p ∈ A i, p ≤ M) {t : Fin n → ℕ} (ht : t ∈ Fintype.piFinset A) :
    j * ∏ i, t i ≤ M^(H+2) := by
  calc
    _ ≤ M^2 * M^n := Nat.mul_le_mul hj (by
      simpa using (Finset.prod_le_prod' (g := fun _ => M) (s := Finset.univ)
        (fun i _ => ha i _ (Fintype.mem_piFinset.mp ht i))))
    _ ≤ M^2 * M^H := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM hn)
    _ = M^(H+2) := by rw [pow_add, mul_comm]

/-- A coefficient independent of the row, tag, signs, and sample. -/
noncomputable def logCost (B : ℝ) (H : ℕ) : ℝ := (H:ℝ)+3 + ((H:ℝ)+2)*(1.1*B)/Real.log 2

theorem logCost_pos {B : ℝ} (hB : 0 ≤ B) (H : ℕ) : 0 < logCost B H := by
  unfold logCost
  positivity

/-- Its dyadic-log height has only linear growth in `log L`, uniformly in `M`. -/
theorem log_full_height {L B : ℝ} {H M : ℕ} (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hM : 0 < M) (hhi : (M : ℝ) ≤ 2*L^(1.1*B)) :
    (Nat.log 2 (2*M^(H+2)) : ℝ) ≤ logCost B H * (1+Real.log L) := by
  have hL' : 0 < L := by linarith
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlL := Real.log_nonneg hL
  have hlog := Real.log_le_log hM' hhi
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL' _).ne', Real.log_rpow hL'] at hlog
  refine (Real.natLog_le_logb (2*M^(H+2)) 2).trans ?_
  simp only [Real.logb, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [Real.log_mul (by norm_num) (pow_pos hM' _).ne', Real.log_pow]
  push_cast
  have hH : (0:ℝ) ≤ (H:ℝ)+2 := by positivity
  calc
    _ ≤ (Real.log 2 + ((H:ℝ)+2)*(Real.log 2 + (1.1*B)*Real.log L)) / Real.log 2 := by gcongr
    _ = ((H:ℝ)+3) + (((H:ℝ)+2)*(1.1*B)/Real.log 2)*Real.log L := by field_simp; ring
    _ ≤ logCost B H * (1+Real.log L) := by
      unfold logCost
      have hBH : 0 ≤ ((H:ℝ)+2)*(1.1*B)/Real.log 2 := by positivity
      nlinarith [mul_nonneg (show 0 ≤ (H:ℝ)+3 by positivity) hlL]

end GridGeometry10
