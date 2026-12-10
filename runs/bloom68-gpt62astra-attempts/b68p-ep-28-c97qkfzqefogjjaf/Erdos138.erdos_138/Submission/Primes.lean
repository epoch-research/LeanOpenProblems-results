import Submission.Core

/-!
# A bank of primes for the reduced labels

We use consecutive prime indices starting at `2 ^ (10000 * A * n^5)`.
Chebyshev's explicit lower bound supplies enough indices below the prescribed
upper cutoff. Distinct indices on the label range let us multiply the primes
of all bad labels and retain a divisor of `C`.
-/

namespace E138

open Filter

/-- The explicit Chebyshev bound at `2^j`, with its logarithms cleared. -/
private lemma dyadic_primeCounting {j : ℕ} (hj : 0 < j) :
    2 ^ j ≤ j * (2 ^ j).primeCounting + j + 1 := by
  let N : ℕ := 2 ^ j
  have hN : (N : ℝ) = (2 : ℝ) ^ j := by simp [N]
  have hlog : Real.log N = (j : ℝ) * Real.log 2 := by rw [hN, Real.log_pow]
  have hpos : 0 < Real.log N := by rw [hlog]; positivity
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hnext : Real.log ((N : ℝ) + 1) ≤ ((j : ℝ) + 1) * Real.log 2 := calc
    Real.log ((N : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (j + 1)) := by
      apply Real.log_le_log (by positivity)
      rw [hN, pow_succ]
      linarith
    _ = _ := by simp [Real.log_pow]
  have hpi := (div_le_iff₀ hpos).mp (Chebyshev.pi_ge N)
  rw [hlog] at hpi
  have hreal : (N : ℝ) ≤ (j : ℝ) * N.primeCounting + j + 1 := by
    apply (mul_le_mul_iff_left₀ (show 0 < Real.log (2 : ℝ) by positivity)).mp
    nlinarith only [hpi, hnext]
  exact_mod_cast hreal

/-- Twice as many prime indices as the lower cutoff fit below its fourth power. -/
private lemma enough_prime_indices {m : ℕ} (hm : 2 ≤ m) :
    2 * 2 ^ m ≤ (2 ^ (4 * m)).primeCounting := by
  by_contra! h
  have hindex : (2 ^ (4 * m)).primeCounting + 1 ≤ 2 * 2 ^ m := h
  have hmL : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  exact lt_irrefl (2 ^ (4 * m)) <| calc
    2 ^ (4 * m) ≤ 4 * m * (2 ^ (4 * m)).primeCounting + 4 * m + 1 :=
      dyadic_primeCounting (by omega)
    _ = 4 * m * ((2 ^ (4 * m)).primeCounting + 1) + 1 := by ring
    _ ≤ 4 * m * (2 * 2 ^ m) + 2 * 2 ^ m := by gcongr; omega
    _ = (4 * m + 1) * (2 * 2 ^ m) := by ring
    _ ≤ (4 * 2 ^ m) * (2 * 2 ^ m) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (m + m + 3) := by rw [pow_add, pow_add]; ring
    _ < 2 ^ (4 * m) := Nat.pow_lt_pow_right (by decide) (by omega)

/-- The entire label space fits well within the lower cutoff. -/
private lemma label_space_bound {n : ℕ} (hn : 0 < n) :
    (4 * (n ^ 10) ^ 2 + 2) ^ (n ^ 3) ≤ 2 ^ (100 * n ^ 5) := by
  have hpos : 0 < (n ^ 10) ^ 2 := by positivity
  have hbase : 4 * (n ^ 10) ^ 2 + 2 ≤ 2 ^ (100 * n ^ 2) := calc
    4 * (n ^ 10) ^ 2 + 2 ≤ 8 * (n ^ 10) ^ 2 := by omega
    _ ≤ 8 * (((2 ^ n) ^ 10) ^ 2) := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left n.lt_two_pow_self.le _) _)
    _ = 2 ^ (3 + n * 10 * 2) := by rw [pow_add, pow_mul, pow_mul]; norm_num
    _ ≤ 2 ^ (100 * n ^ 2) := by
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.le_self_pow (by decide : 2 ≠ 0) n
      omega
  calc
    _ ≤ (2 ^ (100 * n ^ 2)) ^ (n ^ 3) := Nat.pow_le_pow_left hbase _
    _ = _ := by rw [← pow_mul]; congr 1; ring

/-- A block of prime indices, repeated periodically outside the required range. -/
private lemma choose_prime_block {U L N : ℕ} (hU : 0 < U) (hcount : L + U ≤ N.primeCounting) :
    ∃ P : ℕ → ℕ, (∀ v, (P v).Prime ∧ L < P v ∧ P v ≤ N) ∧ Set.InjOn P (Set.Iio U) := by
  let P (v : ℕ) := Nat.nth Nat.Prime (L + v % U)
  refine ⟨P, fun v ↦ ⟨Nat.prime_nth_prime _, ?_, ?_⟩, ?_⟩
  · change L < Nat.nth Nat.Prime (L + v % U)
    have := Nat.add_two_le_nth_prime (L + v % U)
    omega
  · apply Nat.le_of_lt_succ
    apply Nat.nth_lt_of_lt_count
    exact (Nat.add_lt_add_left (Nat.mod_lt v hU) L).trans_le hcount
  · intro v hv w hw heq
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq
    simpa only [Nat.mod_eq_of_lt (show v < U from hv), Nat.mod_eq_of_lt (show w < U from hw),
      Nat.add_right_inj] using h

/-- Dyadic upper bound for the common curvature in `Law`. -/
private lemma curvature_bound {n A : ℕ} (hn : 0 < n) (hA : 0 < A) :
    (n ^ 3 + 1) * (2 ^ (A * n ^ 7) + 1) ^ 2 ≤ 2 ^ (10 * A * n ^ 7) := by
  let a := A * n ^ 7
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : n ^ 3 ≤ a := (Nat.pow_le_pow_right hn (by decide : 3 ≤ 7)).trans
    (Nat.le_mul_of_pos_left _ hA)
  have hr' : n ^ 3 + 1 ≤ 2 ^ a := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) hr)
  have hT : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow a 2 (by decide)
    omega
  calc
    _ ≤ 2 ^ a * (2 ^ (a + 1)) ^ 2 := Nat.mul_le_mul hr' (Nat.pow_le_pow_left hT _)
    _ = 2 ^ (a + (a + 1) * 2) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (10 * a) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by simp only [a, mul_assoc]

/-- Each bad label contributes at least `m` bits to the product dividing `C`. -/
private lemma bad_label_product {P : ℕ → ℕ} {U m C : ℕ} (hC : 0 < C)
    (hprime : ∀ v, (P v).Prime) (hlo : ∀ v, 2 ^ m ≤ P v) (hinj : Set.InjOn P (Set.Iio U)) :
    2 ^ (m * ((Finset.range U).filter (fun v ↦ P v ∣ C)).card) ≤ C := by
  let s := (Finset.range U).filter (fun v ↦ P v ∣ C)
  have mem (v : ℕ) (hv : v ∈ s) : v < U ∧ P v ∣ C := by
    simpa only [s, Finset.mem_filter, Finset.mem_range] using hv
  have hd : (∏ v ∈ s, P v) ∣ C := by
    refine Finset.prod_dvd_of_isRelPrime ?_ (fun v hv ↦ (mem v hv).2)
    intro v hv w hw hvw
    exact Nat.coprime_iff_isRelPrime.mp <| (Nat.coprime_primes (hprime v) (hprime w)).mpr <|
      hinj.ne (mem v hv).1 (mem w hw).1 hvw
  calc
    2 ^ (m * s.card) = ∏ _ ∈ s, 2 ^ m := by rw [Finset.prod_const, pow_mul]
    _ ≤ ∏ v ∈ s, P v := Finset.prod_le_prod' (fun v _ ↦ hlo v)
    _ ≤ C := Nat.le_of_dvd hC hd

/-- Explicit version: the prime bank exists already for `n ≥ 1`. The map is injective
on the entire label space, and its lower as well as upper cutoff holds on all inputs. -/
theorem prime_bank_explicit (A n : ℕ) (hA : 0 < A) (hn : 0 < n) :
    ∃ P : ℕ → ℕ,
      (∀ v, (P v).Prime ∧ n ^ 10 < P v ∧ 2 ^ (10000 * A * n ^ 5) ≤ P v ∧
        P v ≤ 2 ^ (40000 * A * n ^ 5)) ∧
      Set.InjOn P (Set.Iio ((4 * (n ^ 10) ^ 2 + 2) ^ (n ^ 3))) ∧
      ∀ C : ℕ, 0 < C → C ≤ (n ^ 3 + 1) * (2 ^ (A * n ^ 7) + 1) ^ 2 →
        1000 * ((Finset.range ((4 * (n ^ 10) ^ 2 + 2) ^ (n ^ 3))).filter
          (fun v ↦ P v ∣ C)).card ≤ n ^ 2 := by
  let U := (4 * (n ^ 10) ^ 2 + 2) ^ (n ^ 3)
  let m := 10000 * A * n ^ 5
  have hU : 0 < U := by dsimp [U]; positivity
  have hUle : U ≤ 2 ^ m := (label_space_bound hn).trans <| Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by omega : 100 ≤ 10000 * A))
  have hm : 2 ≤ m := calc
    2 ≤ 10000 * A := by omega
    _ ≤ 10000 * A * n ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
  have hnum : 2 ^ m + U ≤ (2 ^ (4 * m)).primeCounting := calc
    2 ^ m + U ≤ 2 * 2 ^ m := by omega
    _ ≤ _ := enough_prime_indices hm
  have hk : n ^ 10 ≤ U := calc
    n ^ 10 ≤ (n ^ 10) ^ 2 := Nat.le_self_pow (by decide) _
    _ ≤ 4 * (n ^ 10) ^ 2 + 2 := by omega
    _ ≤ U := Nat.le_self_pow (by positivity : n ^ 3 ≠ 0) _
  obtain ⟨P, hP, hinj⟩ := choose_prime_block hU hnum
  refine ⟨P, ?_, hinj, ?_⟩
  · intro v
    obtain ⟨hp, hlo, hup⟩ := hP v
    refine ⟨hp, (hk.trans hUle).trans_lt hlo, hlo.le, hup.trans_eq ?_⟩
    congr 1
    dsimp only [m]
    ring
  · intro C hC hc
    let s := (Finset.range U).filter (fun v ↦ P v ∣ C)
    have hpow : 2 ^ (m * s.card) ≤ 2 ^ (10 * A * n ^ 7) :=
      (bad_label_product hC (fun v ↦ (hP v).1) (fun v ↦ (hP v).2.1.le) hinj).trans
        (hc.trans (curvature_bound hn hA))
    change 1000 * s.card ≤ n ^ 2
    refine Nat.le_of_mul_le_mul_left (c := 10 * A * n ^ 5) ?_ (by positivity)
    calc
      10 * A * n ^ 5 * (1000 * s.card) = m * s.card := by dsimp only [m]; ring
      _ ≤ 10 * A * n ^ 7 := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hpow
      _ = 10 * A * n ^ 5 * n ^ 2 := by ring

/-- A uniformly bounded prime map for all sufficiently large label parameters. -/
theorem prime_bank (A : ℕ) (hA : 0 < A) :
    ∃ D : ℕ, ∀ᶠ (n : ℕ) in atTop, ∃ P : ℕ → ℕ,
      (∀ v, (P v).Prime ∧ n ^ 10 < P v ∧ P v ≤ 2 ^ (D * n ^ 5)) ∧
      ∀ C : ℕ, 0 < C → C ≤ (n ^ 3 + 1) * (2 ^ (A * n ^ 7) + 1) ^ 2 →
        1000 * ((Finset.range ((4 * (n ^ 10) ^ 2 + 2) ^ (n ^ 3))).filter
          (fun v ↦ P v ∣ C)).card ≤ n ^ 2 := by
  refine ⟨40000 * A, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨P, hP, _, hbad⟩ := prime_bank_explicit A n hA hn
  exact ⟨P, fun v ↦ ⟨(hP v).1, (hP v).2.1, (hP v).2.2.2⟩, hbad⟩

end E138
