import Submission.Erdos975Model
import Mathlib.Data.Nat.Factorization.Basic

/-!
# A cubic-size divisor model with additional coprimality

The analytic asymptotics of the model are in `Erdos975Research.md`.
This file proves the finite arithmetic used by that construction.
-/

open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Erdos975StrongModel

/-- A nearby odd integer coprime to each of `n-1,n,n+1`. -/
def base (n : ℕ) : ℕ := if n % 3 = 1 then 2 * n - 1 else 2 * n + 1

theorem base_properties (n : ℕ) (hn : 2 ≤ n) :
    n < base n ∧ base n ≤ 3 * n ∧ base n % 2 = 1 ∧ base n % 3 ≠ 0 := by
  unfold base
  split_ifs with h <;> omega

private theorem gcd_dvd_remainder {a b k c : ℕ} (h : a = k * b + c) :
    Nat.gcd a b ∣ c := by
  have ha := Nat.gcd_dvd_left a b
  have hb := dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) k
  have hc := Nat.dvd_sub ha hb
  have hr : a - k * b = c := by omega
  rwa [hr] at hc

private theorem gcd_dvd_reverse_remainder {a b k c : ℕ} (h : k * b = a + c) :
    Nat.gcd a b ∣ c := by
  have ha := Nat.gcd_dvd_left a b
  have hb := dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) k
  have hc := Nat.dvd_sub hb ha
  have hr : k * b - a = c := by omega
  rwa [hr] at hc

private theorem coprime_of_gcd_dvd_one {a b : ℕ} (h : Nat.gcd a b ∣ 1) :
    a.Coprime b := Nat.eq_one_of_dvd_one h

private theorem coprime_of_gcd_dvd_three {a b : ℕ}
    (h : Nat.gcd a b ∣ 3) (h3 : a % 3 ≠ 0) : a.Coprime b := by
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp h with h1 | h3g
  · exact h1
  · have hd : 3 ∣ a := by
      rw [← h3g]
      exact Nat.gcd_dvd_left a b
    exact False.elim (h3 (Nat.mod_eq_zero_of_dvd hd))

theorem base_coprime_neighbors (n : ℕ) (hn : 2 ≤ n) :
    (base n).Coprime (n * ((n - 1) * (n + 1))) := by
  have hp := base_properties n hn
  have h3 := hp.2.2.2
  have hself : (base n).Coprime n := by
    unfold base
    split_ifs with h
    · apply coprime_of_gcd_dvd_one
      apply gcd_dvd_reverse_remainder (k := 2)
      omega
    · apply coprime_of_gcd_dvd_one
      apply gcd_dvd_remainder (k := 2)
      omega
  have hleft : (base n).Coprime (n - 1) := by
    unfold base at h3 ⊢
    split_ifs at h3 ⊢ with h
    · apply coprime_of_gcd_dvd_one
      apply gcd_dvd_remainder (k := 2)
      omega
    · apply coprime_of_gcd_dvd_three _ h3
      apply gcd_dvd_remainder (k := 2)
      omega
  have hright : (base n).Coprime (n + 1) := by
    unfold base at h3 ⊢
    split_ifs at h3 ⊢ with h
    · apply coprime_of_gcd_dvd_three _ h3
      apply gcd_dvd_reverse_remainder (k := 2)
      omega
    · apply coprime_of_gcd_dvd_one
      apply gcd_dvd_reverse_remainder (k := 2)
      omega
  exact hself.mul_right (hleft.mul_right hright)


/-- All proper divisors of an odd `r ≤ 3n` lie below the cutoff `n`. -/
theorem cutoff_odd_near (n r : ℕ) (hnr : n < r) (hrle : r ≤ 3 * n)
    (hodd : r % 2 = 1) :
    r.divisors.filter (fun d ↦ d ≤ n) = r.divisors.erase r := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hd, hdn⟩
    exact ⟨by omega, hd⟩
  · rintro ⟨hne, hd⟩
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    obtain ⟨k, hk⟩ := hdvd
    have hk3 : 3 ≤ k := by
      have hk0 : k ≠ 0 := by
        intro h
        subst k
        simp at hk
        omega
      have hk1 : k ≠ 1 := by
        intro h
        subst k
        simp at hk
        omega
      have hk2 : k ≠ 2 := by
        intro h
        subst k
        omega
      omega
    have hmul := Nat.mul_le_mul_left d hk3
    have hdn : d ≤ n := by nlinarith
    exact ⟨hd, hdn⟩

/-- Multiplication by a prime above `r` adds no small divisors. -/
theorem single_small_erase (n r p : ℕ) (hnr : n < r) (hrle : r ≤ 3 * n)
    (hodd : r % 2 = 1) (hp : p.Prime) (hrp : r < p) :
    (r * p).divisors.filter (fun d ↦ d ≤ n) = r.divisors.erase r := by
  rw [← cutoff_odd_near n r hnr hrle hodd]
  have hrpos : 0 < r := by omega
  have hprod : 0 < r * p := Nat.mul_pos hrpos hp.pos
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hd, hdn⟩
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdp : d.Coprime p :=
      Erdos975Model.coprime_of_lt_prime hdpos hp (by omega)
    have hdvd : d ∣ r * p := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.mem_divisors.mpr ⟨hdp.dvd_of_dvd_mul_right hdvd, ne_of_gt hrpos⟩,
      hdn⟩
  · rintro ⟨hd, hdn⟩
    have hdvd : d ∣ r := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hdvd p, ne_of_gt hprod⟩, hdn⟩

/-- Two primes above `r` likewise preserve exactly the proper small divisors. -/
theorem double_small_erase (n r p q : ℕ) (hnr : n < r) (hrle : r ≤ 3 * n)
    (hodd : r % 2 = 1) (hp : p.Prime) (hq : q.Prime) (hrp : r < p) (hrq : r < q) :
    (r * (p * q)).divisors.filter (fun d ↦ d ≤ n) = r.divisors.erase r := by
  have hrpos : 0 < r := by omega
  have hs := Erdos975Model.small_large_primes hrpos hp hq hrp hrq
  rw [← cutoff_odd_near n r hnr hrle hodd]
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hd, hdn⟩
    have hd' : d ∈ (r * (p * q)).divisors.filter (fun d ↦ d ≤ r) :=
      Finset.mem_filter.mpr ⟨hd, by omega⟩
    rw [hs] at hd'
    exact ⟨hd', hdn⟩
  · rintro ⟨hd, hdn⟩
    have hd' : d ∈ (r * (p * q)).divisors.filter (fun d ↦ d ≤ r) := by
      rw [hs]
      exact hd
    exact ⟨(Finset.mem_filter.mp hd').1, hdn⟩

/-- For one large prime the total divisor count doubles. -/
theorem count_single (r p : ℕ) (hr : 0 < r) (hp : p.Prime) (hrp : r < p) :
    (r * p).divisors.card = 2 * r.divisors.card := by
  have hcop := Erdos975Model.coprime_of_lt_prime hr hp hrp
  have hcp : p.divisors.card = 2 := by
    have h := ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp
    simpa [ArithmeticFunction.sigma_zero_apply] using h
  rw [Nat.Coprime.card_divisors_mul hcop, hcp]
  omega

/-- The one-prime construction has exactly two divisors in its middle band. -/
theorem single_middle (n r p : ℕ) (hnr : n < r) (hrle : r ≤ 3 * n)
    (hodd : r % 2 = 1) (hp : p.Prime) (hrp : r < p) :
    ((r * p).divisors.filter (fun d ↦ n < d ∧ n < (r * p) / d)).card = 2 := by
  have hrpos : 0 < r := by omega
  have hgt : n * n < r * p := by nlinarith
  have h := Erdos975Pairing.divisor_pair_partition (r * p) n hgt
  rw [single_small_erase n r p hnr hrle hodd hp hrp, count_single r p hrpos hp hrp] at h
  have herase := Finset.card_erase_add_one (Nat.mem_divisors_self r (ne_of_gt hrpos))
  omega

/-- With two distinct large primes the middle count is two copies plus two. -/
theorem double_middle (n r p q : ℕ) (hnr : n < r) (hrle : r ≤ 3 * n)
    (hodd : r % 2 = 1) (hp : p.Prime) (hq : q.Prime)
    (hrp : r < p) (hrq : r < q) (hpq : p ≠ q) :
    ((r * (p * q)).divisors.filter
      (fun d ↦ n < d ∧ n < (r * (p * q)) / d)).card = 2 * r.divisors.card + 2 := by
  have hrpos : 0 < r := by omega
  have hq2 := hq.two_le
  have hgt : n * n < r * (p * q) := by
    have hpqge : p ≤ p * q := by nlinarith
    have hlt : n < p * q := lt_of_lt_of_le (by omega : n < p) hpqge
    have hle : n * n ≤ r * n := Nat.mul_le_mul_right n (le_of_lt hnr)
    exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_left hlt hrpos)
  have h := Erdos975Pairing.divisor_pair_partition (r * (p * q)) n hgt
  rw [double_small_erase n r p q hnr hrle hodd hp hq hrp hrq,
    Erdos975Model.count_distinct hrpos hp hq hrp hrq hpq] at h
  have herase := Finset.card_erase_add_one (Nat.mem_divisors_self r (ne_of_gt hrpos))
  omega

/-- Large prime factors preserve coprimality with all three consecutive integers. -/
theorem model_coprime_neighbors (n p q : ℕ) (hn : 2 ≤ n)
    (hp : p.Prime) (hq : q.Prime) (hpbig : n + 1 < p) (hqbig : n + 1 < q) :
    ((base n) * (p * q)).Coprime (n * ((n - 1) * (n + 1))) := by
  have hbase := base_coprime_neighbors n hn
  have hp1 : n.Coprime p := Erdos975Model.coprime_of_lt_prime (by omega) hp (by omega)
  have hp2 : (n - 1).Coprime p := Erdos975Model.coprime_of_lt_prime (by omega) hp (by omega)
  have hp3 : (n + 1).Coprime p := Erdos975Model.coprime_of_lt_prime (by omega) hp hpbig
  have hq1 : n.Coprime q := Erdos975Model.coprime_of_lt_prime (by omega) hq (by omega)
  have hq2 : (n - 1).Coprime q := Erdos975Model.coprime_of_lt_prime (by omega) hq (by omega)
  have hq3 : (n + 1).Coprime q := Erdos975Model.coprime_of_lt_prime (by omega) hq hqbig
  have hpc : (n * ((n - 1) * (n + 1))).Coprime p := hp1.mul_left (hp2.mul_left hp3)
  have hqc : (n * ((n - 1) * (n + 1))).Coprime q := hq1.mul_left (hq2.mul_left hq3)
  exact hbase.mul_left (hpc.symm.mul_left hqc.symm)

/-- Single-prime variant of the preceding coprimality statement. -/
theorem model_single_coprime_neighbors (n p : ℕ) (hn : 2 ≤ n)
    (hp : p.Prime) (hpbig : n + 1 < p) :
    ((base n) * p).Coprime (n * ((n - 1) * (n + 1))) := by
  have hbase := base_coprime_neighbors n hn
  have hp1 : n.Coprime p := Erdos975Model.coprime_of_lt_prime (by omega) hp (by omega)
  have hp2 : (n - 1).Coprime p := Erdos975Model.coprime_of_lt_prime (by omega) hp (by omega)
  have hp3 : (n + 1).Coprime p := Erdos975Model.coprime_of_lt_prime (by omega) hp hpbig
  have hpc : (n * ((n - 1) * (n + 1))).Coprime p := hp1.mul_left (hp2.mul_left hp3)
  exact hbase.mul_left hpc.symm


/-- Remove every factor of 5 and 7 from `6n+1`. -/
def strippedBase (n : ℕ) : ℕ := ordCompl[7] (ordCompl[5] (6 * n + 1))

theorem stripped_pos (n : ℕ) : 0 < strippedBase n := by
  unfold strippedBase
  exact Nat.ordCompl_pos 7 (ne_of_gt (Nat.ordCompl_pos 5 (by omega)))

theorem stripped_dvd (n : ℕ) : strippedBase n ∣ 6 * n + 1 := by
  unfold strippedBase
  exact (Nat.ordCompl_dvd _ 7).trans (Nat.ordCompl_dvd _ 5)

theorem stripped_not_dvd_five (n : ℕ) : ¬5 ∣ strippedBase n := by
  intro h
  have h' : 5 ∣ ordCompl[5] (6 * n + 1) := h.trans (Nat.ordCompl_dvd _ 7)
  exact Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 5) (by omega) h'

theorem stripped_not_dvd_seven (n : ℕ) : ¬7 ∣ strippedBase n := by
  unfold strippedBase
  exact Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 7)
    (ne_of_gt (Nat.ordCompl_pos 5 (by omega)))

/-- The divisibility conditions have a fixed CRT-compatible description. -/
theorem dvd_stripped_iff (n d : ℕ) :
    d ∣ strippedBase n ↔ d ∣ 6 * n + 1 ∧ ¬5 ∣ d ∧ ¬7 ∣ d := by
  constructor
  · intro h
    exact ⟨h.trans (stripped_dvd n),
      fun h5 ↦ stripped_not_dvd_five n (h5.trans h),
      fun h7 ↦ stripped_not_dvd_seven n (h7.trans h)⟩
  · rintro ⟨hd, h5, h7⟩
    unfold strippedBase
    exact Nat.dvd_ordCompl_of_dvd_not_dvd
      (Nat.dvd_ordCompl_of_dvd_not_dvd hd h5) h7


/-- Fixed-modulus root classes agree exactly with one CRT-compatible system. -/
theorem stripped_crt (n d : ℕ) :
    d ∣ strippedBase n ↔ d.Coprime 210 ∧ d ∣ 6 * n + 1 := by
  rw [dvd_stripped_iff]
  constructor
  · rintro ⟨hd, h5, h7⟩
    have h2 : ¬2 ∣ d := by
      intro h
      have hmod := Nat.mod_eq_zero_of_dvd (h.trans hd)
      omega
    have h3 : ¬3 ∣ d := by
      intro h
      have hmod := Nat.mod_eq_zero_of_dvd (h.trans hd)
      omega
    have h2c : d.Coprime 2 := ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2).symm
    have h3c : d.Coprime 3 := ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm
    have h5c : d.Coprime 5 := ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm
    have h7c : d.Coprime 7 := ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm
    have hc := ((h2c.mul_right h3c).mul_right h5c).mul_right h7c
    exact ⟨by simpa using hc, hd⟩
  · rintro ⟨hc, hd⟩
    have h5c : d.Coprime 5 := hc.of_dvd_right (by norm_num : 5 ∣ 210)
    have h7c : d.Coprime 7 := hc.of_dvd_right (by norm_num : 7 ∣ 210)
    exact ⟨hd, (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mp h5c.symm,
      (by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mp h7c.symm⟩

/-- The stripped base is coprime to `n-1`, `n`, and `n+1`. -/
theorem stripped_coprime_neighbors (n : ℕ) (hn : 2 ≤ n) :
    (strippedBase n).Coprime (n * ((n - 1) * (n + 1))) := by
  let r := strippedBase n
  have hr : r ∣ 6 * n + 1 := stripped_dvd n
  have h5 : ¬5 ∣ r := stripped_not_dvd_five n
  have h7 : ¬7 ∣ r := stripped_not_dvd_seven n
  have hself : r.Coprime n := by
    have h : Nat.gcd r n ∣ 1 := by
      have ha := (Nat.gcd_dvd_left r n).trans hr
      have hb := dvd_mul_of_dvd_right (Nat.gcd_dvd_right r n) 6
      have hc := Nat.dvd_sub ha hb
      have heq : 6 * n + 1 - 6 * n = 1 := by omega
      rwa [heq] at hc
    exact Nat.eq_one_of_dvd_one h
  have hleft : r.Coprime (n - 1) := by
    have h : Nat.gcd r (n - 1) ∣ 7 := by
      have ha := (Nat.gcd_dvd_left r (n - 1)).trans hr
      have hb := dvd_mul_of_dvd_right (Nat.gcd_dvd_right r (n - 1)) 6
      have hc := Nat.dvd_sub ha hb
      have heq : 6 * n + 1 - 6 * (n - 1) = 7 := by omega
      rwa [heq] at hc
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h with h1 | h7g
    · exact h1
    · have hd : 7 ∣ r := by
        rw [← h7g]
        exact Nat.gcd_dvd_left r (n - 1)
      exact False.elim (h7 hd)
  have hright : r.Coprime (n + 1) := by
    have h : Nat.gcd r (n + 1) ∣ 5 := by
      have ha := (Nat.gcd_dvd_left r (n + 1)).trans hr
      have hb := dvd_mul_of_dvd_right (Nat.gcd_dvd_right r (n + 1)) 6
      have hc := Nat.dvd_sub hb ha
      have heq : 6 * (n + 1) - (6 * n + 1) = 5 := by omega
      rwa [heq] at hc
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h with h1 | h5g
    · exact h1
    · have hd : 5 ∣ r := by
        rw [← h5g]
        exact Nat.gcd_dvd_left r (n + 1)
      exact False.elim (h5 hd)
  exact hself.mul_right (hleft.mul_right hright)

/-- If a prime exceeds the input cutoff, it adds no divisors below that cutoff. -/
theorem arbitrary_single_small (n r p : ℕ) (hr : 0 < r)
    (hp : p.Prime) (hnp : n < p) :
    (r * p).divisors.filter (fun d ↦ d ≤ n) =
      r.divisors.filter (fun d ↦ d ≤ n) := by
  have hprod : 0 < r * p := Nat.mul_pos hr hp.pos
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hd, hdn⟩
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdp : d.Coprime p :=
      Erdos975Model.coprime_of_lt_prime hdpos hp (by omega)
    have hdvd : d ∣ r * p := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.mem_divisors.mpr ⟨hdp.dvd_of_dvd_mul_right hdvd, ne_of_gt hr⟩,
      hdn⟩
  · rintro ⟨hd, hdn⟩
    have hdvd : d ∣ r := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hdvd p, ne_of_gt hprod⟩, hdn⟩

/-- Two primes exceeding the cutoff also preserve all the small divisors. -/
theorem arbitrary_double_small (n r p q : ℕ) (hr : 0 < r)
    (hp : p.Prime) (hq : q.Prime) (hnp : n < p) (hnq : n < q) :
    (r * (p * q)).divisors.filter (fun d ↦ d ≤ n) =
      r.divisors.filter (fun d ↦ d ≤ n) := by
  have hprod : 0 < r * (p * q) := Nat.mul_pos hr (Nat.mul_pos hp.pos hq.pos)
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hd, hdn⟩
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdp : d.Coprime p := Erdos975Model.coprime_of_lt_prime hdpos hp (by omega)
    have hdq : d.Coprime q := Erdos975Model.coprime_of_lt_prime hdpos hq (by omega)
    have hdvd : d ∣ r * (p * q) := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.mem_divisors.mpr
      ⟨(hdp.mul_right hdq).dvd_of_dvd_mul_right hdvd, ne_of_gt hr⟩, hdn⟩
  · rintro ⟨hd, hdn⟩
    have hdvd : d ∣ r := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hdvd (p * q), ne_of_gt hprod⟩,
      hdn⟩


/-- The single-prime model has exactly the base CRT rule for every `d ≤ n`. -/
theorem triangular_crt_single (n d p : ℕ) (hd : 0 < d) (hdn : d ≤ n)
    (hp : p.Prime) (hnp : n < p) :
    d ∣ strippedBase n * p ↔ d.Coprime 210 ∧ d ∣ 6 * n + 1 := by
  have hcop : d.Coprime p := Erdos975Model.coprime_of_lt_prime hd hp (by omega)
  constructor
  · intro h
    exact (stripped_crt n d).mp (hcop.dvd_of_dvd_mul_right h)
  · intro h
    exact dvd_mul_of_dvd_left ((stripped_crt n d).mpr h) p

/-- The two-prime model has the same triangular CRT rule. -/
theorem triangular_crt_double (n d p q : ℕ) (hd : 0 < d) (hdn : d ≤ n)
    (hp : p.Prime) (hq : q.Prime) (hnp : n < p) (hnq : n < q) :
    d ∣ strippedBase n * (p * q) ↔ d.Coprime 210 ∧ d ∣ 6 * n + 1 := by
  have hcp : d.Coprime p := Erdos975Model.coprime_of_lt_prime hd hp (by omega)
  have hcq : d.Coprime q := Erdos975Model.coprime_of_lt_prime hd hq (by omega)
  constructor
  · intro h
    exact (stripped_crt n d).mp ((hcp.mul_right hcq).dvd_of_dvd_mul_right h)
  · intro h
    exact dvd_mul_of_dvd_left ((stripped_crt n d).mpr h) (p * q)

/-- The one-prime model's middle count is twice the number of base divisors above `n`. -/
theorem arbitrary_single_middle (n r p : ℕ) (hr : 0 < r) (hp : p.Prime)
    (hnp : n < p) (hpr : ¬p ∣ r) (hgt : n * n < r * p) :
    ((r * p).divisors.filter (fun d ↦ n < d ∧ n < (r * p) / d)).card =
      2 * (r.divisors.filter (fun d ↦ n < d)).card := by
  have hcop : r.Coprime p := (hp.coprime_iff_not_dvd.mpr hpr).symm
  have hcp : p.divisors.card = 2 := by
    have h := ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp
    simpa [ArithmeticFunction.sigma_zero_apply] using h
  have hcnt : (r * p).divisors.card = 2 * r.divisors.card := by
    rw [Nat.Coprime.card_divisors_mul hcop, hcp]
    omega
  have hpair := Erdos975Pairing.divisor_pair_partition (r * p) n hgt
  rw [arbitrary_single_small n r p hr hp hnp, hcnt] at hpair
  have hsplit := Finset.card_filter_add_card_filter_not (s := r.divisors) (fun d ↦ d ≤ n)
  simp only [not_le] at hsplit
  omega

/-- Two distinct large primes add two copies of the whole base divisor set. -/
theorem arbitrary_double_middle (n r p q : ℕ) (hr : 0 < r) (hp : p.Prime)
    (hq : q.Prime) (hnp : n < p) (hnq : n < q) (hpr : ¬p ∣ r)
    (hqr : ¬q ∣ r) (hpq : p ≠ q) (hgt : n * n < r * (p * q)) :
    ((r * (p * q)).divisors.filter (fun d ↦ n < d ∧ n < (r * (p * q)) / d)).card =
      2 * r.divisors.card + 2 * (r.divisors.filter (fun d ↦ n < d)).card := by
  have hcop1 : r.Coprime p := (hp.coprime_iff_not_dvd.mpr hpr).symm
  have hcop2 : r.Coprime q := (hq.coprime_iff_not_dvd.mpr hqr).symm
  have hpqc : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hcp : p.divisors.card = 2 := by
    have h := ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp
    simpa [ArithmeticFunction.sigma_zero_apply] using h
  have hcq : q.divisors.card = 2 := by
    have h := ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hq
    simpa [ArithmeticFunction.sigma_zero_apply] using h
  have hcnt : (r * (p * q)).divisors.card = 4 * r.divisors.card := by
    rw [Nat.Coprime.card_divisors_mul (hcop1.mul_right hcop2),
      Nat.Coprime.card_divisors_mul hpqc, hcp, hcq]
    omega
  have hpair := Erdos975Pairing.divisor_pair_partition (r * (p * q)) n hgt
  rw [arbitrary_double_small n r p q hr hp hq hnp hnq, hcnt] at hpair
  have hsplit := Finset.card_filter_add_card_filter_not (s := r.divisors) (fun d ↦ d ≤ n)
  simp only [not_le] at hsplit
  omega


/-- If `r ≤ 6n+1`, at most five divisors of `r` exceed `n`. -/
theorem large_base_le_five (n r : ℕ) (hr : 0 < r) (hrbound : r ≤ 6 * n + 1) :
    (r.divisors.filter (fun d ↦ n < d)).card ≤ 5 := by
  have hcard : (r.divisors.filter (fun d ↦ n < d)).card ≤ (Finset.Icc 1 5).card := by
    apply Finset.card_le_card_of_injOn (fun d ↦ r / d)
    · intro d hd
      have hds := (Finset.mem_filter.mp hd).1
      have hdn := (Finset.mem_filter.mp hd).2
      have hdpos := Nat.pos_of_mem_divisors hds
      have hdvd : d ∣ r := (Nat.mem_divisors.mp hds).1
      have hdle : d ≤ r := Nat.le_of_dvd hr hdvd
      have hqpos : 0 < r / d := Nat.div_pos hdle hdpos
      have hqle : r / d ≤ 5 := by
        by_contra! hq
        have hm := Nat.mul_le_mul_left d hq
        have hprod := Nat.mul_div_cancel' hdvd
        omega
      exact Finset.mem_Icc.mpr ⟨hqpos, hqle⟩
    · intro a ha b hb hab
      have hda : a ∣ r := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
      have hdb : b ∣ r := (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
      have h := congrArg (fun q : ℕ ↦ r / q) hab
      simpa [Nat.div_div_self hda (ne_of_gt hr), Nat.div_div_self hdb (ne_of_gt hr)] using h
  simpa [Nat.card_Icc] using hcard

#print axioms large_base_le_five
#print axioms stripped_pos
#print axioms stripped_dvd
#print axioms stripped_not_dvd_five
#print axioms stripped_not_dvd_seven
#print axioms dvd_stripped_iff
#print axioms stripped_crt
#print axioms stripped_coprime_neighbors
#print axioms arbitrary_single_small
#print axioms arbitrary_double_small
#print axioms triangular_crt_single
#print axioms triangular_crt_double
#print axioms arbitrary_single_middle
#print axioms arbitrary_double_middle
#print axioms base_properties
#print axioms base_coprime_neighbors
#print axioms cutoff_odd_near
#print axioms single_small_erase
#print axioms double_small_erase
#print axioms count_single
#print axioms single_middle
#print axioms double_middle
#print axioms model_coprime_neighbors
#print axioms model_single_coprime_neighbors
end Erdos975StrongModel
