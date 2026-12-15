import Submission.Erdos39FiniteBarrier

/-!
Finite parabola constructions show that endpoint-optimal Sidon sets are
near square-root size. Their independently optimal prefixes still cannot be
simultaneously realized; this is not a proof of Erdős problem 39.
-/

open Filter
namespace Erdos39FiniteOptima

/-- A radix encoding of the parabola in the prime field. -/
def parabolaCode (p i : ℕ) : ℕ := 2 * p * i + i ^ 2 % p

def parabolaBlock (p : ℕ) : Finset ℕ :=
  (Finset.range p).image (fun i => parabolaCode p i + 1)

lemma parabola_sum_div {p : ℕ} (hp : 0 < p) (i j : ℕ) :
    (parabolaCode p i + parabolaCode p j) / (2 * p) = i + j := by
  have hrem : i ^ 2 % p + j ^ 2 % p < 2 * p := by
    have hi := Nat.mod_lt (i ^ 2) hp
    have hj := Nat.mod_lt (j ^ 2) hp
    omega
  have hsplit : parabolaCode p i + parabolaCode p j =
      2 * p * (i + j) + (i ^ 2 % p + j ^ 2 % p) := by
    simp only [parabolaCode]
    ring
  rw [hsplit, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, Nat.add_zero]

lemma parabola_div {p : ℕ} (hp : 0 < p) (i : ℕ) :
    parabolaCode p i / (2 * p) = i := by
  simpa [parabolaCode] using parabola_sum_div hp i 0

lemma parabolaCode_injective {p : ℕ} (hp : 0 < p) : Function.Injective (parabolaCode p) := by
  intro i j hij
  have h := congrArg (fun n : ℕ => n / (2 * p)) hij
  simpa only [parabola_div hp] using h

lemma parabolaBlock_card {p : ℕ} (hp : 0 < p) : (parabolaBlock p).card = p := by
  unfold parabolaBlock
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact parabolaCode_injective hp (Nat.add_right_cancel h)

lemma parabolaBlock_interval {p : ℕ} (hp : 0 < p) :
    parabolaBlock p ⊆ Finset.Icc 1 (2 * p ^ 2) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' : i < p := Finset.mem_range.mp hi
  have hmod := Nat.mod_lt (i ^ 2) hp
  apply Finset.mem_Icc.mpr
  simp only [parabolaCode]
  constructor
  · omega
  · nlinarith

/-- The radix encoding has unique unordered two-term sums. -/
theorem parabolaBlock_isSidon {p : ℕ} (hp : p.Prime) (hodd : 2 < p) :
    IsSidon (parabolaBlock p : Set ℕ) := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h
    exact (Nat.not_dvd_of_pos_of_lt (by norm_num : 0 < 2) hodd) hp2
  intro a ha b hb c hc d hd hsum
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
  have hi' : i < p := Finset.mem_range.mp hi
  have hj' : j < p := Finset.mem_range.mp hj
  have hk' : k < p := Finset.mem_range.mp hk
  have hl' : l < p := Finset.mem_range.mp hl
  have hcode : parabolaCode p i + parabolaCode p k =
      parabolaCode p j + parabolaCode p l := by omega
  have hs_nat : i + k = j + l := by
    have h := congrArg (fun n : ℕ => n / (2 * p)) hcode
    simpa only [parabola_sum_div hp.pos] using h
  have hs : (i : ZMod p) + k = j + l := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hs_nat
  have hsquares : (i : ZMod p) ^ 2 + (k : ZMod p) ^ 2 =
      (j : ZMod p) ^ 2 + (l : ZMod p) ^ 2 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hcode
    simpa [parabolaCode] using h
  have hprod2 : (2 : ZMod p) * ((i : ZMod p) - j) * ((i : ZMod p) - l) = 0 := by
    linear_combination hsquares - ((k : ZMod p) + j + l - i) * hs
  have hprod : ((i : ZMod p) - j) * ((i : ZMod p) - l) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left htwo
    simpa only [mul_assoc] using hprod2
  rcases mul_eq_zero.mp hprod with hij | hil
  · have hij' : (i : ZMod p) = j := sub_eq_zero.mp hij
    have hn : i = j := by
      have h := congrArg ZMod.val hij'
      simpa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using h
    have hn' : k = l := by omega
    exact Or.inl ⟨by simp [hn], by simp [hn']⟩
  · have hil' : (i : ZMod p) = l := sub_eq_zero.mp hil
    have hn : i = l := by
      have h := congrArg ZMod.val hil'
      simpa [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hl'] using h
    have hn' : k = j := by omega
    exact Or.inr ⟨by simp [hn], by simp [hn']⟩

/-- The maximum size of a Sidon subset of `[1,N]` is at least
`sqrt(N/8)` up to rounding, uniformly in `N`. -/
theorem optimalCount_quadratic_lower (N : ℕ) (hN : 32 ≤ N) :
    N ≤ 8 * (Erdos39Compact.optimalCount N) ^ 2 := by
  let m : ℕ := Nat.sqrt (N / 8)
  have hm2 : 2 ≤ m := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).2
    omega
  obtain ⟨p, hp, hmp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hodd : 2 < p := by omega
  have hsq : m * m ≤ N / 8 := Nat.sqrt_le (N / 8)
  have h8m : 8 * m ^ 2 ≤ N := by
    have hh := (Nat.le_div_iff_mul_le (by decide : 0 < 8)).1 hsq
    nlinarith
  have hpb : 2 * p ^ 2 ≤ 8 * m ^ 2 := by
    have hp2 := Nat.pow_le_pow_left hpm 2
    nlinarith
  have hsubset : parabolaBlock p ⊆ Finset.Icc 1 N :=
    (parabolaBlock_interval hp.pos).trans
      (Finset.Icc_subset_Icc (by rfl) (hpb.trans h8m))
  have hcard := Erdos39Compact.card_le_optimalCount (parabolaBlock p) hsubset
    (parabolaBlock_isSidon hp hodd)
  rw [parabolaBlock_card hp.pos] at hcard
  have hmcount : m + 1 ≤ Erdos39Compact.optimalCount N := by omega
  have hdiv : N / 8 < (m + 1) * (m + 1) := by
    simpa only [m, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (N / 8)
  have hNlt : N < 8 * (m + 1) ^ 2 := by
    have hh := (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).1 hdiv
    nlinarith
  have hpow := Nat.pow_le_pow_left hmcount 2
  nlinarith

/-- A uniform square-root lower bound at every individual cutoff. -/
theorem sqrt_le_three_optimalCount (N : ℕ) (hN : 32 ≤ N) :
    Real.sqrt (N : ℝ) ≤ 3 * (Erdos39Compact.optimalCount N : ℝ) := by
  have hquad : (N : ℝ) ≤ 8 * (Erdos39Compact.optimalCount N : ℝ) ^ 2 := by
    exact_mod_cast optimalCount_quadratic_lower N hN
  have hsq : (Real.sqrt (N : ℝ)) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have hs : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hc : (0 : ℝ) ≤ Erdos39Compact.optimalCount N := Nat.cast_nonneg _
  nlinarith

/-- The endpoint optimum itself has a near-square-root lower bound for
all positive epsilons and all sufficiently large cutoffs. -/
theorem optimalCount_near_half :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 / 2 - ε) ≤ (Erdos39Compact.optimalCount N : ℝ) := by
  intro ε hε
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (32 : ℕ)] with N hlarge hN
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 32) hN)
  have hsmall : 0 ≤ (N : ℝ) ^ (1 / 2 - ε) := Real.rpow_nonneg hNpos.le _
  have heq : (N : ℝ) ^ ε * (N : ℝ) ^ (1 / 2 - ε) = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_add hNpos, Real.sqrt_eq_rpow]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_right hlarge hsmall
  have hroot := sqrt_le_three_optimalCount N hN
  rw [heq] at hmul
  linarith

/-- A concrete quantifier separation: the optimal endpoint function has the
near-half growth required of an envelope and is attained at each cutoff, but
it is not attainable at all cutoffs of every finite horizon. -/
theorem nearHalf_endpoint_optima_are_not_a_common_envelope :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 / 2 - ε) ≤ (Erdos39Compact.optimalCount N : ℝ)) ∧
    (∀ N, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 N ∧ IsSidon (F : Set ℕ) ∧
      Erdos39Compact.windowCount F N = Erdos39Compact.optimalCount N) ∧
    ¬ (∀ H, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 H ∧ IsSidon (F : Set ℕ) ∧
      ∀ N ≤ H, Erdos39Compact.optimalCount N ≤ Erdos39Compact.windowCount F N) :=
  ⟨optimalCount_near_half,
    Erdos39Compact.endpoint_optima_are_not_a_common_envelope.1,
    Erdos39Compact.endpoint_optima_are_not_a_common_envelope.2⟩

/-- Finite near-square-root endpoint witnesses, even at every cutoff, do
not by themselves produce one Sidon set realizing their pointwise envelope. -/
theorem nearHalf_endpoint_optima_have_no_global_realizer :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 / 2 - ε) ≤ (Erdos39Compact.optimalCount N : ℝ)) ∧
    (∀ N, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 N ∧ IsSidon (F : Set ℕ) ∧
      Erdos39Compact.windowCount F N = Erdos39Compact.optimalCount N) ∧
    ¬ (∃ A : Set ℕ, IsSidon A ∧
      ∀ N, Erdos39Compact.optimalCount N ≤ (Set.Icc 1 N ∩ A).ncard) :=
  ⟨optimalCount_near_half,
    Erdos39Compact.endpoint_optima_are_not_a_common_envelope.1,
    Erdos39Compact.no_sidon_set_realizes_every_pointwise_optimum⟩

end Erdos39FiniteOptima
