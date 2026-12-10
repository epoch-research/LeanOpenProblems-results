import Mathlib

/-! Scale selection and numerical budgets for fractional retirement. -/

namespace EG.Local

/-- Every sufficiently large order is between consecutive *exponents* on a
single usable scale. Take the largest `m` with `m ^ k ≤ n`: once `m ≥ 2 ^ k`,
the next base `m + 1` increases the power by a factor of at most `m`. -/
lemma exists_scale (k M : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, M ≤ m ∧ m^k ≤ n ∧ n ≤ m^(k+1) := by
  let t := max M (2^k)
  refine ⟨t^k, fun n hn ↦ ?_⟩
  let m := Nat.findGreatest (fun i ↦ i^k ≤ n) n
  have ht : t ≤ n := (Nat.le_pow hk).trans hn
  have htm : t ≤ m := Nat.le_findGreatest (P := fun i ↦ i^k ≤ n) ht hn
  have htwo : 2^k ≤ m := (le_max_right ..).trans htm
  have hm : 1 ≤ m := (Nat.pow_pos (by decide : 0 < 2)).trans_le htwo
  refine ⟨m, (le_max_left ..).trans htm, Nat.findGreatest_spec (P := fun i ↦ i^k ≤ n) ht hn, ?_⟩
  have hnext : n < (m+1)^k := by
    apply lt_of_not_ge
    intro h
    exact Nat.not_succ_le_self m (Nat.le_findGreatest (P := fun i ↦ i^k ≤ n) ((Nat.le_pow hk).trans h) h)
  calc n ≤ (m+1)^k := hnext.le
       _ ≤ (2*m)^k := Nat.pow_le_pow_left (by omega) k
       _ = 2^k * m^k := mul_pow ..
       _ ≤ m * m^k := Nat.mul_le_mul_right _ htwo
       _ = m^(k+1) := (pow_succ' ..).symm

/-- Convert the real degree hypothesis to the integer power used by `Classes`. -/
lemma degree_bound {m n d : ℕ} (hn : m^1000000 ≤ n)
    (hd : (n : ℝ) ^ ((99999 : ℝ) / 100000) ≤ d) : m^999990 ≤ d := by
  have hn' : (m : ℝ)^(1000000 : ℕ) ≤ n := by exact_mod_cast hn
  have h := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m) _) hn'
    (by norm_num : 0 ≤ (99999 : ℝ) / 100000)
  have he : ((1000000 : ℕ) : ℝ) * (99999 / 100000) = ((999990 : ℕ) : ℝ) := by norm_num
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg m), he, Real.rpow_natCast] at h
  exact_mod_cast h.trans hd

private lemma coeff {m c i j : ℕ} (hm : 0 < m) (hc : c ≤ m) (hij : i+1 ≤ j) :
    c * m^i ≤ m^j := calc
  _ ≤ m * m^i := Nat.mul_le_mul_right _ hc
  _ = m^(i+1) := (pow_succ' ..).symm
  _ ≤ m^j := Nat.pow_le_pow_right hm hij

/-- The entire connector budget of the primary partition fits the router. -/
lemma route_budget {m n r p : ℕ} (hm : 1024 ≤ m) (hn : n ≤ m^1000001)
    (hr : r ≤ m^7100) (hp : p ≤ 2*n) : p * (4*r) ≤ m^1007200 := calc
  _ ≤ (2 * m^1000001) * (4 * m^7100) :=
    Nat.mul_le_mul (hp.trans (Nat.mul_le_mul_left _ hn)) (Nat.mul_le_mul_left _ hr)
  _ = 8 * m^(1000001+7100) := by rw [pow_add, show 8 = 2*4 by decide]; ac_rfl
  _ ≤ _ := coeff (by omega) (by omega) (by decide)

/-- Each of the two initial losses (missed ports and deferred vertices)
individually costs at most `n/256`. -/
lemma initial_losses {m n : ℕ} (hm : 1024 ≤ m) (hn : m^1000000 ≤ n) :
    256 * m^999500 ≤ n ∧ 256 * m^985000 ≤ n :=
  ⟨(coeff (by omega) (by omega) (by decide)).trans hn,
   (coeff (by omega) (by omega) (by decide)).trans hn⟩

end EG.Local
