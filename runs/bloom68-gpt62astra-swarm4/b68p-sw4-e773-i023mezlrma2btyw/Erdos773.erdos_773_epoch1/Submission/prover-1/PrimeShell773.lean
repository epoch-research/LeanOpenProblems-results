import FormalConjecturesUtil

/-!
# Many split primes on cofinal dyadic scales

`splitPrimes k` is the set of primes `q ≡ 1 mod 4` in `[4^k, 4^(k+1))`.
The input is the divergence of the sum of `log q / q` on these primes, not a
prime number theorem. A uniform power saving on the shell counts would make
the shell masses summable by polynomial times geometric decay.

`exists_dyadic_sequence` makes the choice of scales independent of the exponent
loss. `beta` selects one positive-quadrant Gaussian integer for each split prime;
`card_normReps` shows that using these representatives preserves the shell count.
-/

namespace PrimeShell773

open Finset Filter

/-- The split primes at the scale `P = 2^k`, in `[P², 4P²)`. -/
def splitPrimes (k : ℕ) : Finset ℕ :=
  (Ico (4 ^ k) (4 ^ (k + 1))).filter fun q => q.Prime ∧ q % 4 = 1

@[simp] theorem mem_splitPrimes {q k : ℕ} :
    q ∈ splitPrimes k ↔ (4 ^ k ≤ q ∧ q < 4 ^ (k + 1)) ∧ q.Prime ∧ q % 4 = 1 := by
  simp [splitPrimes]

private noncomputable def weight (n : ℕ) : ℝ :=
  if n.Prime ∧ n % 4 = 1 then Real.log n / n else 0

private lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  split <;> first | exact div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _) | rfl

private lemma not_summable_weight : ¬ Summable weight := by
  intro h
  apply ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div (a := (1 : ZMod 4))
    isUnit_one
  refine h.congr fun n => ?_
  have hc : (n : ZMod 4) = 1 ↔ n % 4 = 1 := by
    simpa using ZMod.natCast_eq_natCast_iff' n 1 4
  by_cases hp : n.Prime
  · simp [weight, hp, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, hc,
      ArithmeticFunction.vonMangoldt_apply_prime hp, ite_div]
  · simp [weight, hp]

private noncomputable def shellMass (k : ℕ) : ℝ :=
  ∑ n ∈ Ico (4 ^ k) (4 ^ (k + 1)), weight n

private lemma shellMass_nonneg (k : ℕ) : 0 ≤ shellMass k :=
  sum_nonneg fun n _ => weight_nonneg n

/-- Grouping the nonnegative prime weights into consecutive shells preserves divergence. -/
private lemma not_summable_shellMass : ¬ Summable shellMass := by
  intro hs
  have groupSums (k : ℕ) :
      ∑ n ∈ range (4 ^ k), weight n = ∑ j ∈ range k, shellMass j := by
    induction k with
    | zero => simp [weight]
    | succ k ih =>
      rw [sum_range_succ (f := shellMass), ← ih]
      exact (sum_range_add_sum_Ico weight (Nat.pow_le_pow_right (by decide : 0 < 4)
        (Nat.le_succ k))).symm
  apply not_summable_weight
  refine summable_of_sum_range_le (c := ∑' j, shellMass j) weight_nonneg fun n => ?_
  calc
    ∑ i ∈ range n, weight i ≤ ∑ i ∈ range (4 ^ n), weight i :=
      sum_mono_set_of_nonneg weight_nonneg (range_mono (Nat.lt_pow_self (by decide : 1 < 4)).le)
    _ = ∑ j ∈ range n, shellMass j := groupSums n
    _ ≤ ∑' j, shellMass j := hs.sum_le_tsum _ fun j _ => shellMass_nonneg j

private lemma log_top_nonneg (k : ℕ) : 0 ≤ Real.log ((4 : ℝ) ^ (k + 1)) :=
  Real.log_nonneg (one_le_pow₀ (by norm_num))

private lemma shellMass_le (k : ℕ) :
    shellMass k ≤ (splitPrimes k).card * (Real.log ((4 : ℝ) ^ (k + 1)) / 4 ^ k) := by
  have hsum : shellMass k = ∑ n ∈ splitPrimes k, Real.log n / n :=
    (sum_filter (fun n : ℕ => n.Prime ∧ n % 4 = 1) (fun n => Real.log n / n)).symm
  rw [hsum, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro n hn
  obtain ⟨⟨hlo, hhi⟩, hp, _⟩ := mem_splitPrimes.mp hn
  refine div_le_div₀ (log_top_nonneg k) (Real.log_le_log (by exact_mod_cast hp.pos) ?_)
    (by positivity) ?_
  · exact_mod_cast hhi.le
  · exact_mod_cast hlo

/-- `X^(1-ε) / X` is geometric in the shell index when `X = 4^k`. -/
private lemma shell_ratio (k : ℕ) (ε : ℝ) :
    ((4 : ℝ) ^ k) ^ (1 - ε) / 4 ^ k = ((4 : ℝ) ^ (-ε)) ^ k := by
  rw [← Real.rpow_sub_one (by positivity), sub_sub_cancel_left,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4), mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

private lemma summable_majorant {ε : ℝ} (hε : 0 < ε) :
    Summable fun k : ℕ => Real.log ((4 : ℝ) ^ (k + 1)) * ((4 : ℝ) ^ (-ε)) ^ k := by
  let r := (4 : ℝ) ^ (-ε)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr₀]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hε)
  have hs₁ : Summable fun k : ℕ => (k : ℝ) * r ^ k := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  refine ((hs₁.add (summable_geometric_of_norm_lt_one hr)).mul_left (Real.log 4)).congr fun k => ?_
  change Real.log 4 * ((k : ℝ) * r ^ k + r ^ k) = Real.log ((4 : ℝ) ^ (k + 1)) * r ^ k
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  ring

/-- For every positive exponent loss there are arbitrarily large good shell indices. -/
theorem frequently_large_splitPrimes {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in atTop, ((4 : ℝ) ^ k) ^ (1 - ε) ≤ (splitPrimes k).card := by
  by_contra hf
  apply not_summable_shellMass
  apply (summable_majorant hε).of_norm_bounded_eventually_nat
  filter_upwards [not_frequently.mp hf] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (shellMass_nonneg k)]
  calc
    shellMass k ≤ _ := shellMass_le k
    _ ≤ ((4 : ℝ) ^ k) ^ (1 - ε) * (Real.log ((4 : ℝ) ^ (k + 1)) / 4 ^ k) :=
      mul_le_mul_of_nonneg_right (le_of_not_ge hk) (div_nonneg (log_top_nonneg k) (by positivity))
    _ = _ := by rw [mul_div_left_comm, shell_ratio]

/-- Cutoff version of `frequently_large_splitPrimes`. -/
theorem exists_large_splitPrimes {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ k ≥ K, ((4 : ℝ) ^ k) ^ (1 - ε) ≤ (splitPrimes k).card :=
  frequently_atTop.mp (frequently_large_splitPrimes hε) K

/-- Membership in the scale notation `P = 2^k`. -/
theorem mem_splitPrimes_scale {q k : ℕ} :
    q ∈ splitPrimes k ↔ ((2 ^ k) ^ 2 ≤ q ∧ q < 4 * (2 ^ k) ^ 2) ∧ q.Prime ∧ q % 4 = 1 := by
  simp only [mem_splitPrimes, pow_succ' (4 : ℕ) k, pow_right_comm (2 : ℕ) k 2,
    show (2 : ℕ) ^ 2 = 4 by decide]

/-- A *single* sequence `P j = 2^(k j) → ∞` works eventually for every positive loss. -/
theorem exists_dyadic_sequence :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun j => (2 : ℕ) ^ k j) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        (((2 : ℝ) ^ k j) ^ 2) ^ (1 - ε) ≤ (splitPrimes (k j)).card := by
  obtain ⟨k, hk, hgood⟩ := extraction_forall_of_frequently fun j : ℕ =>
    frequently_large_splitPrimes (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨k, hk, (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).comp
    hk.tendsto_atTop, ?_⟩
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with j hj
  rw [pow_right_comm (2 : ℝ) (k j) 2, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    (sub_le_sub_left hj.le 1)).trans (hgood j)

/-- The reciprocal-prime mass used in the one-side marginal: each summand is at least
`1 / (4 P²)`. Thus a good count gives a reciprocal sum of subpower size from below. -/
theorem card_div_top_le_sum_reciprocals (k : ℕ) :
    (splitPrimes k).card / (4 : ℝ) ^ (k + 1) ≤ ∑ q ∈ splitPrimes k, 1 / (q : ℝ) := by
  calc
    _ = ∑ _q ∈ splitPrimes k, 1 / (4 : ℝ) ^ (k + 1) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      refine sum_le_sum fun q hq => one_div_le_one_div_of_le ?_ ?_
      · exact_mod_cast (mem_splitPrimes.mp hq).2.1.pos
      · exact_mod_cast (mem_splitPrimes.mp hq).1.2.le

private lemma exists_beta {q : ℕ} (hp : q.Prime) (h₁ : q % 4 = 1) :
    ∃ b : GaussianInt, b.norm = (q : ℤ) ∧ 0 < b.re ∧ 0 < b.im := by
  let : Fact q.Prime := ⟨hp⟩
  obtain ⟨m, n, hmn⟩ := Nat.Prime.sq_add_sq (p := q) (by omega)
  have not_sq {a : ℕ} : a ^ 2 ≠ q := fun h => (by decide : (2 : ℕ) ≠ 1) (hp.pow_eq_iff.mp h).2
  refine ⟨⟨m, n⟩, ?_, ?_, ?_⟩
  · have h : (m : ℤ) ^ 2 + (n : ℤ) ^ 2 = (q : ℤ) := by exact_mod_cast hmn
    simpa [Zsqrtd.norm, sq] using h
  · have hm : m ≠ 0 := fun hm => not_sq (by simpa [hm] using hmn : n ^ 2 = q)
    change 0 < (m : ℤ)
    exact_mod_cast Nat.pos_of_ne_zero hm
  · have hn : n ≠ 0 := fun hn => not_sq (by simpa [hn] using hmn : m ^ 2 = q)
    change 0 < (n : ℤ)
    exact_mod_cast Nat.pos_of_ne_zero hn

/-- Choose one Gaussian integer `m + i n` of norm `q` for each split prime, independently
of the shell. Its coordinates are positive. Values off the split primes are set to zero. -/
noncomputable def beta (q : ℕ) : GaussianInt :=
  if h : q.Prime ∧ q % 4 = 1 then (exists_beta h.1 h.2).choose else 0

theorem beta_spec {q : ℕ} (hp : q.Prime) (h₁ : q % 4 = 1) :
    (beta q).norm = (q : ℤ) ∧ 0 < (beta q).re ∧ 0 < (beta q).im := by
  simpa only [beta, dif_pos (And.intro hp h₁)] using (exists_beta hp h₁).choose_spec

theorem norm_beta_of_mem {k q : ℕ} (hq : q ∈ splitPrimes k) : (beta q).norm = (q : ℤ) :=
  (beta_spec (mem_splitPrimes.mp hq).2.1 (mem_splitPrimes.mp hq).2.2).1

/-- The chosen representatives of the primes in a single shell. -/
noncomputable def normReps (k : ℕ) : Finset GaussianInt := (splitPrimes k).image beta

/-- Passing to the chosen norm representatives loses no cardinality. -/
@[simp] theorem card_normReps (k : ℕ) : (normReps k).card = (splitPrimes k).card := by
  apply card_image_of_injOn
  intro p hp q hq heq
  have hn := congrArg (Zsqrtd.norm (d := -1)) heq
  rw [norm_beta_of_mem hp, norm_beta_of_mem hq] at hn
  exact_mod_cast hn

/-- Arbitrarily far out there is a shell with the claimed number of *distinct* Gaussian
representatives, each of which has the norm of its selected prime. -/
theorem exists_large_represented_shell {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ k ≥ K, ((4 : ℝ) ^ k) ^ (1 - ε) ≤ (normReps k).card ∧
      ∀ b ∈ normReps k, ∃ q ∈ splitPrimes k, b = beta q ∧ b.norm = (q : ℤ) := by
  obtain ⟨k, hk, hc⟩ := exists_large_splitPrimes hε K
  refine ⟨k, hk, by simpa only [card_normReps] using hc, ?_⟩
  intro b hb
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
  exact ⟨q, hq, rfl, norm_beta_of_mem hq⟩

end PrimeShell773
