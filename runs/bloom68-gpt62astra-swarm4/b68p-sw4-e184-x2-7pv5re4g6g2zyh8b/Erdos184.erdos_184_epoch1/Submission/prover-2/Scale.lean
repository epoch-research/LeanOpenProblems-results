import Submission.DegreePotential

/-! # Choosing the integral scale of a dense neighborhood -/

namespace Erdos184Aux

private theorem exists_scale (q₀ : ℕ) : ∃ M : ℕ, ∀ m ≥ M,
    ∃ q ≥ q₀, 1 ≤ q ∧ q ^ 100 ≤ m ∧ m ≤ q ^ 101 := by
  let k := max q₀ (2 ^ 100)
  refine ⟨k ^ 100, ?_⟩
  intro m hm
  let P := fun q : ℕ ↦ q ^ 100 ≤ m
  let q := Nat.findGreatest P m
  have hkm : k ≤ m := (Nat.le_self_pow (by decide : 100 ≠ 0) k).trans hm
  have hkq : k ≤ q := Nat.le_findGreatest (P := P) hkm hm
  have hq₂ : 2 ^ 100 ≤ q := (le_max_right ..).trans hkq
  have hq₁ : 1 ≤ q := (by decide : 1 ≤ 2 ^ 100).trans hq₂
  have hq : P q := Nat.findGreatest_spec hkm hm
  refine ⟨q, (le_max_left ..).trans hkq, hq₁, hq, ?_⟩
  have hlt : m < (q + 1) ^ 100 := by
    by_contra! he
    have hle : q + 1 ≤ q := Nat.le_findGreatest (P := P)
      ((Nat.le_self_pow (by decide : 100 ≠ 0) _).trans he) he
    omega
  calc
    m ≤ (q + 1) ^ 100 := hlt.le
    _ ≤ (2*q) ^ 100 := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ 100 * q ^ 100 := mul_pow ..
    _ ≤ q * q ^ 100 := Nat.mul_le_mul_right _ hq₂
    _ = q ^ 101 := by simpa only [mul_comm] using (pow_succ q 100).symm

open scoped Classical in
/-- Low weight on a large region yields the integer degree threshold at an
admissible scale, uniformly in the vertex type. -/
theorem exists_scaled_terminal_bound (q₀ : ℕ) : ∃ M : ℕ,
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S U : Finset V),
    S ⊆ U → U.card ≤ 3 * S.card → (∑ x ∈ S, degWeight G x) ≤ 2 → M ≤ U.card →
    ∃ q ≥ q₀, q ^ 100 ≤ U.card ∧ U.card ≤ q ^ 101 ∧
      U.card ≤ 6 * (S.filter fun x ↦ q ^ 99 ≤ G.degree x).card := by
  obtain ⟨M, hM⟩ := exists_scale q₀
  obtain ⟨N, hN⟩ := exists_high_degree_terminal_set
  use max M N
  intro V _ _ G S U hs hcard hsum hmax
  obtain ⟨q, hq, hq₁, hlo, hhi⟩ := hM _ ((le_max_left ..).trans hmax)
  obtain ⟨B, hBS, hB, hd⟩ := hN G S U hs hcard hsum ((le_max_right ..).trans hmax)
  refine ⟨q, hq, hlo, hhi, hB.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
  intro x hx
  refine Finset.mem_filter.mpr ⟨hBS hx, ?_⟩
  have hql : ((q : ℝ) ^ 100 : ℝ) ≤ U.card := by exact_mod_cast hlo
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq₁
  have hm₁ : (1 : ℝ) ≤ U.card := (one_le_pow₀ hqr).trans hql
  have hqd : ((q : ℝ) ^ (99 : ℕ)) ≤ G.degree x := calc
    _ = (q : ℝ) ^ ((100 : ℝ) * (99 / 100)) := by norm_num
    _ = ((q : ℝ) ^ (100 : ℕ)) ^ (99/100 : ℝ) := by rw [Real.rpow_mul (by positivity)]; norm_num
    _ ≤ ((U.card : ℝ) ^ (99/100 : ℝ)) := Real.rpow_le_rpow (by positivity) hql (by norm_num)
    _ ≤ ((U.card : ℝ) ^ (9999/10000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hm₁ (by norm_num)
    _ ≤ _ := hd x hx
  exact_mod_cast hqd

end Erdos184Aux
