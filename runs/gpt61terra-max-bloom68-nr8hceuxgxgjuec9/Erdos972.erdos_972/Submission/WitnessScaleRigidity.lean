import Submission.Spec

/-!
# Witness-scale rigidity for Erdős 972

These elementary lemmas give exact parity constraints on transferring a
prime witness between nearby slopes and on translating a slope by one. They
are not a proof or disproof of Erdős 972.
-/

namespace Erdos972.WitnessScaleRigidity

/-- At distance less than `1/p`, prime outputs can differ by at most one.
If the output at the target slope is odd and at least five, the nearby
prime output must be the same. -/
theorem nearby_odd_output_transfer {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnear : |β - α| < 1 / (p : ℝ))
    (hodd : ⌊α * (p : ℝ)⌋₊ % 2 = 1)
    (hmem : p ∈ primeSet β) : p ∈ primeSet α := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let n : ℕ := ⌊α * (p : ℝ)⌋₊
  let q : ℕ := ⌊β * (p : ℝ)⌋₊
  have hn5 : 5 ≤ n := by
    apply hp5.trans
    apply Nat.le_floor
    nlinarith
  have ha : (n : ℝ) ≤ α * (p : ℝ) ∧ α * (p : ℝ) < (n : ℝ) + 1 := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using
      (Nat.floor_eq_iff (by positivity : 0 ≤ α * (p : ℝ))).1 rfl
  have hb : (q : ℝ) ≤ β * (p : ℝ) ∧ β * (p : ℝ) < (q : ℝ) + 1 := by
    simpa only [q, Nat.cast_add, Nat.cast_one] using
      (Nat.floor_eq_iff (by positivity : 0 ≤ β * (p : ℝ))).1 rfl
  have habs := abs_lt.mp hnear
  have h1 : (β - α) * (p : ℝ) < 1 := (lt_div_iff₀ hp0).1 habs.2
  have h2 : (α - β) * (p : ℝ) < 1 := by
    apply (lt_div_iff₀ hp0).1
    linarith [habs.1]
  have hqhiR : (q : ℝ) < (n : ℝ) + 2 := by nlinarith [ha.2, hb.1, h1]
  have hqloR : (n : ℝ) < (q : ℝ) + 2 := by nlinarith [ha.1, hb.2, h2]
  have hqhi : q < n + 2 := by exact_mod_cast hqhiR
  have hqlo : n < q + 2 := by exact_mod_cast hqloR
  have hqprime : q.Prime := hmem.2
  have hnodd : n % 2 = 1 := hodd
  have hqn : q = n := by
    rcases hqprime.eq_two_or_odd with htwo | hoddq <;> omega
  exact ⟨hp, by simpa only [n, q, hqn] using hqprime⟩

/-- A prime window transfers when the target is farther from both of its
endpoints than the discrepancy of the two slopes. -/
theorem transfer_of_prime_endpoint_separation {α β ε : ℝ} (hα : 1 < α)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hleft : (q : ℝ) / (p : ℝ) ≤ β)
    (hright : β < ((q : ℝ) + 1) / (p : ℝ))
    (hnear : |α - β| < ε)
    (hlsep : ε ≤ |α - (q : ℝ) / (p : ℝ)|)
    (hrsep : ε ≤ |α - ((q : ℝ) + 1) / (p : ℝ)|) :
    p ∈ primeSet α := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have habs := abs_lt.mp hnear
  have hlo : (q : ℝ) / (p : ℝ) < α := by
    by_contra hn
    have ha : α - (q : ℝ) / (p : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos ha] at hlsep
    linarith
  have hhi : α < ((q : ℝ) + 1) / (p : ℝ) := by
    by_contra hn
    have ha : 0 ≤ α - ((q : ℝ) + 1) / (p : ℝ) := by linarith
    rw [abs_of_nonneg ha] at hrsep
    linarith
  have hf : ⌊α * (p : ℝ)⌋₊ = q := by
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ α * (p : ℝ))).2
    exact ⟨le_of_lt ((div_lt_iff₀ hp0).1 hlo), (lt_div_iff₀ hp0).1 hhi⟩
  exact ⟨hp, by simpa only [hf] using hq⟩

/-- Any failure to transfer such a nearby prime witness is confined to the
**even** target-output parity class. -/
theorem nearby_nontransfer_target_even {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnear : |β - α| < 1 / (p : ℝ))
    (hmem : p ∈ primeSet β) (hfail : p ∉ primeSet α) :
    ⌊α * (p : ℝ)⌋₊ % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one ⌊α * (p : ℝ)⌋₊ with heven | hodd
  · exact heven
  · exact False.elim (hfail (nearby_odd_output_transfer hα hβ hp hp5 hnear hodd hmem))

/-- Odd prime inputs cannot witness both a slope and its translate by one. -/
theorem translate_one_no_common_odd_witness {α : ℝ} (hα : 1 < α) {p : ℕ}
    (hp3 : 3 ≤ p) (hleft : p ∈ primeSet α) : p ∉ primeSet (α + 1) := by
  have hp : p.Prime := hleft.1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hnlo : p ≤ ⌊α * (p : ℝ)⌋₊ := by
    apply Nat.le_floor
    nlinarith
  have hfloor : ⌊(α + 1) * (p : ℝ)⌋₊ = ⌊α * (p : ℝ)⌋₊ + p := by
    have heq : (α + 1) * (p : ℝ) = α * (p : ℝ) + (p : ℝ) := by ring
    rw [heq, Nat.floor_add_natCast (by positivity)]
  intro hright
  have hnprime : (⌊α * (p : ℝ)⌋₊).Prime := hleft.2
  have hqprime : (⌊α * (p : ℝ)⌋₊ + p).Prime := by
    simpa only [hfloor] using hright.2
  rcases hp.eq_two_or_odd with htwo | hpodd
  · omega
  · rcases hnprime.eq_two_or_odd with htwo | hnodd
    · omega
    · rcases hqprime.eq_two_or_odd with htwo | hqodd <;> omega

/-- In particular, simultaneous witnesses for a slope and its translate by
one are contained in `{2}`. -/
theorem translate_one_common_witness_eq_two {α : ℝ} (hα : 1 < α) {p : ℕ}
    (hleft : p ∈ primeSet α) (hright : p ∈ primeSet (α + 1)) : p = 2 := by
  by_contra hne
  have hp := hleft.1
  have hp3 : 3 ≤ p := by have htwo := hp.two_le; omega
  exact translate_one_no_common_odd_witness hα hp3 hleft hright

/-- At an odd integer slope at least three, no odd prime input can witness a
nearby slope within the `1/p` scale. This concerns rational slopes and does
not refute the irrational statement. -/
theorem odd_integer_no_close_witness {m p : ℕ} (hm3 : 3 ≤ m) (hmOdd : m % 2 = 1)
    (hp : p.Prime) (hp3 : 3 ≤ p) {β : ℝ} (hβ : 1 < β)
    (hnear : |β - (m : ℝ)| < 1 / (p : ℝ)) : p ∉ primeSet β := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hprodOdd : (m * p) % 2 = 1 := by simp [Nat.mul_mod, hmOdd, hpOdd]
  have hprod9 : 9 ≤ m * p := by nlinarith
  let q : ℕ := ⌊β * (p : ℝ)⌋₊
  have hb : (q : ℝ) ≤ β * (p : ℝ) ∧ β * (p : ℝ) < (q : ℝ) + 1 := by
    simpa only [q, Nat.cast_add, Nat.cast_one] using
      (Nat.floor_eq_iff (by positivity : 0 ≤ β * (p : ℝ))).1 rfl
  have habs := abs_lt.mp hnear
  have h1 : (β - (m : ℝ)) * (p : ℝ) < 1 := (lt_div_iff₀ hp0).1 habs.2
  have h2 : ((m : ℝ) - β) * (p : ℝ) < 1 := by
    apply (lt_div_iff₀ hp0).1
    linarith [habs.1]
  have hqhiR : (q : ℝ) < ((m * p : ℕ) : ℝ) + 1 := by push_cast; nlinarith [hb.1, h1]
  have hqloR : ((m * p : ℕ) : ℝ) < (q : ℝ) + 2 := by push_cast; nlinarith [hb.2, h2]
  have hqhi : q < m * p + 1 := by exact_mod_cast hqhiR
  have hqlo : m * p < q + 2 := by exact_mod_cast hqloR
  intro hmem
  have hqprime : q.Prime := hmem.2
  by_cases heq : q = m * p
  · rw [heq] at hqprime
    exact Nat.not_prime_mul (by omega) hp.ne_one hqprime
  · rcases hqprime.eq_two_or_odd with htwo | hqOdd <;> omega

/-- The same anti-synchronization holds for any positive odd integer shift. -/
theorem translate_odd_no_common_witness {α : ℝ} (hα : 1 < α) {p k : ℕ}
    (hp3 : 3 ≤ p) (hkodd : k % 2 = 1) (hleft : p ∈ primeSet α) :
    p ∉ primeSet (α + (k : ℝ)) := by
  have hp : p.Prime := hleft.1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hnlo : p ≤ ⌊α * (p : ℝ)⌋₊ := by
    apply Nat.le_floor
    nlinarith
  have hfloor : ⌊(α + (k : ℝ)) * (p : ℝ)⌋₊ =
      ⌊α * (p : ℝ)⌋₊ + k * p := by
    have heq : (α + (k : ℝ)) * (p : ℝ) = α * (p : ℝ) + (k * p : ℕ) := by
      push_cast
      ring
    rw [heq, Nat.floor_add_natCast (by positivity)]
  intro hright
  have hnprime : (⌊α * (p : ℝ)⌋₊).Prime := hleft.2
  have hqprime : (⌊α * (p : ℝ)⌋₊ + k * p).Prime := by
    simpa only [hfloor] using hright.2
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hkpodd : (k * p) % 2 = 1 := by simp [Nat.mul_mod, hkodd, hpodd]
  rcases hnprime.eq_two_or_odd with htwo | hnodd
  · omega
  · rcases hqprime.eq_two_or_odd with htwo | hqodd <;> omega

/-- A near-integer prime witness forces the specific prime `m*p-1`;
this is an exact input-output correlation, not a consequence of density. -/
theorem nearby_integer_witness_forces_prime_pred {m p : ℕ} (hm2 : 2 ≤ m)
    (hp : p.Prime) {β : ℝ} (hβ : 1 < β)
    (hnear : |β - (m : ℝ)| < 1 / (p : ℝ)) (hmem : p ∈ primeSet β) :
    (m * p - 1).Prime := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let q : ℕ := ⌊β * (p : ℝ)⌋₊
  have hb : (q : ℝ) ≤ β * (p : ℝ) ∧ β * (p : ℝ) < (q : ℝ) + 1 := by
    simpa only [q, Nat.cast_add, Nat.cast_one] using
      (Nat.floor_eq_iff (by positivity : 0 ≤ β * (p : ℝ))).1 rfl
  have habs := abs_lt.mp hnear
  have h1 : (β - (m : ℝ)) * (p : ℝ) < 1 := (lt_div_iff₀ hp0).1 habs.2
  have h2 : ((m : ℝ) - β) * (p : ℝ) < 1 := by
    apply (lt_div_iff₀ hp0).1
    linarith [habs.1]
  have hqhiR : (q : ℝ) < ((m * p : ℕ) : ℝ) + 1 := by push_cast; nlinarith [hb.1, h1]
  have hqloR : ((m * p : ℕ) : ℝ) < (q : ℝ) + 2 := by push_cast; nlinarith [hb.2, h2]
  have hqhi : q < m * p + 1 := by exact_mod_cast hqhiR
  have hqlo : m * p < q + 2 := by exact_mod_cast hqloR
  have hqprime : q.Prime := hmem.2
  have hneq : q ≠ m * p := by
    intro heq
    rw [heq] at hqprime
    exact Nat.not_prime_mul (by omega) hp.ne_one hqprime
  have hqeq : q = m * p - 1 := by omega
  simpa only [hqeq] using hqprime

/-- The two-step residue invariant behind the continued-fraction family in
the accompanying note. -/
theorem cf_denominator_mod_six_step {u v a b : ℕ}
    (hu : u % 6 = 3) (hv : v % 6 = 4)
    (ha : a = 3 ∨ a = 6) (hb : b = 2 ∨ b = 4) :
    (a * v + u) % 6 = 3 ∧ (b * (a * v + u) + v) % 6 = 4 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

/-- Exact primality and interval inequalities for four continued-fraction
cylinders. Each displayed prime input is greater than 1000. -/
theorem finite_cf_cover_arithmetic :
    Nat.Prime 1033 ∧ Nat.Prime 2333 ∧ Nat.Prime 1051 ∧ Nat.Prime 2381 ∧
    Nat.Prime 1123 ∧ Nat.Prime 2543 ∧
    (2333 : ℚ) / 1033 < 253 / 112 ∧ (314 : ℚ) / 139 < 2334 / 1033 ∧
    (2333 : ℚ) / 1033 < 131 / 58 ∧ (192 : ℚ) / 85 < 2334 / 1033 ∧
    (2381 : ℚ) / 1051 < 145 / 64 ∧ (179 : ℚ) / 79 < 2382 / 1051 ∧
    (2543 : ℚ) / 1123 < 77 / 34 ∧ (111 : ℚ) / 49 < 2544 / 1123 := by
  norm_num

/-- A prime-denominator grid point may lie within Legendre's `1/(2p²)`
scale of the golden ratio even though neither adjacent output is prime. -/
theorem golden_grid_point_thirteen :
    (21 : ℝ) / 13 < (1 + Real.sqrt 5) / 2 ∧
    (1 + Real.sqrt 5) / 2 < (21 : ℝ) / 13 + 1 / (2 * 13 ^ 2) ∧
    ¬ Nat.Prime 20 ∧ ¬ Nat.Prime 21 := by
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlo : (29 : ℝ) / 13 < Real.sqrt 5 := by nlinarith
  have hhi : Real.sqrt 5 < (378 : ℝ) / 169 := by nlinarith
  constructor
  · linarith
  constructor
  · linarith
  · norm_num

/-- The prime 5 gives a genuinely non-transferring near-window example at the
golden ratio; the target output is the composite 8. -/
theorem golden_five_near_miss :
    (5 : ℕ) ∈ primeSet ((7999 : ℝ) / 5000) ∧
    (5 : ℕ) ∉ primeSet ((1 + Real.sqrt 5) / 2) ∧
    |(1 + Real.sqrt 5) / 2 - (7999 : ℝ) / 5000| < 1 / 50 := by
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlo : (11 : ℝ) / 5 < Real.sqrt 5 := by nlinarith
  have hhi : Real.sqrt 5 < (5599 : ℝ) / 2500 := by nlinarith
  have hf : ⌊((1 + Real.sqrt 5) / 2) * (5 : ℝ)⌋₊ = 8 := by
    apply (Nat.floor_eq_iff (by positivity :
      0 ≤ ((1 + Real.sqrt 5) / 2) * (5 : ℝ))).2
    constructor <;> nlinarith
  have hb : (5 : ℕ) ∈ primeSet ((7999 : ℝ) / 5000) := by
    change (5 : ℕ).Prime ∧ (⌊((7999 : ℝ) / 5000) * (5 : ℝ)⌋₊).Prime
    norm_num
  refine ⟨hb, ?_, ?_⟩
  · intro h
    have h' : (⌊((1 + Real.sqrt 5) / 2) * (5 : ℝ)⌋₊).Prime := by
      simpa only [Nat.cast_ofNat] using h.2
    rw [hf] at h'
    norm_num at h'
  · have hpos : 0 < (1 + Real.sqrt 5) / 2 - (7999 : ℝ) / 5000 := by linarith
    rw [abs_of_pos hpos]
    linarith

#print axioms golden_grid_point_thirteen
#print axioms golden_five_near_miss
#print axioms cf_denominator_mod_six_step
#print axioms finite_cf_cover_arithmetic
#print axioms nearby_odd_output_transfer
#print axioms transfer_of_prime_endpoint_separation
#print axioms nearby_nontransfer_target_even
#print axioms translate_odd_no_common_witness
#print axioms nearby_integer_witness_forces_prime_pred
#print axioms translate_one_no_common_odd_witness
#print axioms translate_one_common_witness_eq_two
#print axioms odd_integer_no_close_witness

end Erdos972.WitnessScaleRigidity

assert_no_sorry Erdos972.WitnessScaleRigidity.nearby_odd_output_transfer
assert_no_sorry Erdos972.WitnessScaleRigidity.transfer_of_prime_endpoint_separation
assert_no_sorry Erdos972.WitnessScaleRigidity.nearby_nontransfer_target_even
assert_no_sorry Erdos972.WitnessScaleRigidity.translate_odd_no_common_witness
assert_no_sorry Erdos972.WitnessScaleRigidity.nearby_integer_witness_forces_prime_pred
assert_no_sorry Erdos972.WitnessScaleRigidity.odd_integer_no_close_witness
assert_no_sorry Erdos972.WitnessScaleRigidity.cf_denominator_mod_six_step
assert_no_sorry Erdos972.WitnessScaleRigidity.finite_cf_cover_arithmetic
assert_no_sorry Erdos972.WitnessScaleRigidity.golden_grid_point_thirteen
assert_no_sorry Erdos972.WitnessScaleRigidity.golden_five_near_miss
