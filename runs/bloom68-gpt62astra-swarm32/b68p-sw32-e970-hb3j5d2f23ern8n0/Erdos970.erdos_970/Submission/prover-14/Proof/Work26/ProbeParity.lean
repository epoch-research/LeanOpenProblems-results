import Submission.Proof.Work26.RationalWeighted

/-! # The parity switch for the rational prime probe

When `v` is odd, the 2-row is either aligned or avoided by doubling the
multiplier. Thus the off-prime sieve never has the local weight `1/(2-1)`.
These local facts do not require reducedness of `u/v`.
-/

namespace Erdos970.RationalProbe
open Finset

/-- Unsigned multiplier for the probe `v*n - u = b*t`. -/
def mult (v : ℕ) (u a : ℤ) : ℕ :=
  if ¬ 2 ∣ v ∧ ¬ (2 : ℤ) ∣ (v : ℤ) * a - u then 2 else 1

/-- Off primes up to `z` whose row is not already excluded by the multiplier. -/
def smallOff (z v : ℕ) (u a : ℤ) : Finset ℕ :=
  (Nat.primesLE z).filter fun p => ¬ (p : ℤ) ∣ (v : ℤ) * a - u ∧ ¬ p ∣ mult v u a

variable {z v p : ℕ} {u a : ℤ}

@[simp] lemma mult_eq_two_iff :
    mult v u a = 2 ↔ ¬ 2 ∣ v ∧ ¬ (2 : ℤ) ∣ (v : ℤ) * a - u := by
  unfold mult
  split <;> simp_all

@[simp] lemma mult_eq_one_iff :
    mult v u a = 1 ↔ 2 ∣ v ∨ (2 : ℤ) ∣ (v : ℤ) * a - u := by
  unfold mult
  split <;> omega

lemma mult_bounds (v : ℕ) (u a : ℤ) : 1 ≤ mult v u a ∧ mult v u a ≤ 2 := by
  unfold mult
  split <;> decide

@[simp] lemma one_le_mult (v : ℕ) (u a : ℤ) : 1 ≤ mult v u a := (mult_bounds v u a).1
@[simp] lemma mult_le_two (v : ℕ) (u a : ℤ) : mult v u a ≤ 2 := (mult_bounds v u a).2

@[simp] lemma mult_coprime (v : ℕ) (u a : ℤ) : (mult v u a).Coprime v := by
  unfold mult
  split
  · rename_i h
    exact Nat.prime_two.coprime_iff_not_dvd.mpr h.1
  · simp

/-- The only possible nontrivial divisor of `mult` is 2, and only in the off case. -/
lemma dvd_mult_iff_of_ne_one (hp : p ≠ 1) :
    p ∣ mult v u a ↔ p = 2 ∧ ¬ 2 ∣ v ∧ ¬ (2 : ℤ) ∣ (v : ℤ) * a - u := by
  unfold mult
  split
  · rename_i h
    rw [Nat.dvd_prime Nat.prime_two, or_iff_right hp, and_iff_left h]
  · rename_i h
    simp only [Nat.dvd_one, hp, h, and_false]

@[simp] lemma two_dvd_mult_iff :
    2 ∣ mult v u a ↔ ¬ 2 ∣ v ∧ ¬ (2 : ℤ) ∣ (v : ℤ) * a - u := by
  simpa using (dvd_mult_iff_of_ne_one (v := v) (u := u) (a := a) Nat.prime_two.ne_one)

@[simp] lemma mem_smallOff : p ∈ smallOff z v u a ↔
    p.Prime ∧ p ≤ z ∧ ¬ (p : ℤ) ∣ (v : ℤ) * a - u ∧ ¬ p ∣ mult v u a := by
  rw [smallOff, mem_filter, Nat.mem_primesLE]
  tauto

lemma smallOff_prime (h : p ∈ smallOff z v u a) : p.Prime := (mem_smallOff.mp h).1
lemma smallOff_le (h : p ∈ smallOff z v u a) : p ≤ z := (mem_smallOff.mp h).2.1
lemma smallOff_off (h : p ∈ smallOff z v u a) : ¬ (p : ℤ) ∣ (v : ℤ) * a - u :=
  (mem_smallOff.mp h).2.2.1
lemma smallOff_not_dvd_mult (h : p ∈ smallOff z v u a) : ¬ p ∣ mult v u a :=
  (mem_smallOff.mp h).2.2.2

@[simp] lemma two_notMem_smallOff (hv : ¬ 2 ∣ v) : 2 ∉ smallOff z v u a := by
  intro h
  exact smallOff_not_dvd_mult h (two_dvd_mult_iff.mpr ⟨hv, smallOff_off h⟩)

/-- If `p ∤ v`, the denominator `p - 1` is at least 2: the switch removed `p = 2`. -/
lemma smallOff_g_bounds (h : p ∈ smallOff z v u a) :
    0 ≤ g v p ∧ g v p ≤ 3 / 4 ∧ g v p ≤ 4 / (p : ℝ) := by
  have hp := smallOff_prime h
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  by_cases hv : p ∣ v
  · have h₂ : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    rw [g, if_pos hv, ← one_div]
    exact ⟨by positivity, (div_le_iff₀ hpos).2 (by linarith),
      div_le_div_of_nonneg_right (by norm_num) hpos.le⟩
  · have hne : p ≠ 2 := by rintro rfl; exact two_notMem_smallOff hv h
    have h₃ : 3 ≤ (p : ℝ) := by
      exact_mod_cast (show 3 ≤ p from lt_of_le_of_ne hp.two_le hne.symm)
    have hden : 0 < (p : ℝ) - 1 := by linarith
    rw [g, if_neg hv, ← one_div]
    exact ⟨by positivity, (div_le_iff₀ hden).2 (by linarith),
      (div_le_div_iff₀ hden hpos).2 (by linarith)⟩

section Signed

variable {b : ℤ} (hb : b = (mult v u a : ℤ) ∨ b = -(mult v u a : ℤ))
include hb

lemma natAbs_signed_mult : b.natAbs = mult v u a := by
  rcases hb with rfl | rfl <;> simp

lemma signed_mult_ne_zero : b ≠ 0 := by
  rw [← Int.natAbs_ne_zero, natAbs_signed_mult hb]
  exact Nat.ne_of_gt (one_le_mult v u a)

lemma dvd_signed_mult_iff : (p : ℤ) ∣ b ↔ p ∣ mult v u a := by
  rw [Int.natCast_dvd, natAbs_signed_mult hb]

lemma signed_mult_isCoprime : IsCoprime b (v : ℤ) := by
  simpa only [Int.isCoprime_iff_nat_coprime, natAbs_signed_mult hb, Int.natAbs_natCast] using
    mult_coprime v u a

lemma signed_mult_isCoprime_modulus {J : Finset ℕ} (hJ : J ⊆ smallOff z v u a) :
    IsCoprime b ((v : ℤ) * (modulus J : ℕ)) := by
  apply (signed_mult_isCoprime hb).mul_right
  rw [Int.isCoprime_iff_nat_coprime, natAbs_signed_mult hb, Int.natAbs_natCast, modulus,
    Nat.coprime_prod_right_iff]
  intro p hp
  exact ((smallOff_prime (hJ hp)).coprime_iff_not_dvd.mpr (smallOff_not_dvd_mult (hJ hp))).symm

/-- Supplies the multiplier condition for `aligned_cost` without a cutoff on `p`. -/
lemma not_dvd_signed_mult_of_aligned (hp : p.Prime) (hal : (p : ℤ) ∣ (v : ℤ) * a - u) :
    ¬ (p : ℤ) ∣ b := by
  intro hd
  obtain ⟨rfl, _, hoff⟩ := (dvd_mult_iff_of_ne_one hp.ne_one).mp ((dvd_signed_mult_iff hb).mp hd)
  exact hoff hal

/-- Any nontrivial divisor of `mult` gives an automatically avoided row, even for a
nonprime cofactor `t`. -/
lemma site_not_modEq_of_dvd_mult {n t : ℤ} (hp : p ≠ 1) (hm : p ∣ mult v u a)
    (he : (v : ℤ) * n - u = b * t) : ¬ n ≡ a [ZMOD (p : ℤ)] := by
  obtain ⟨rfl, _, hoff⟩ := (dvd_mult_iff_of_ne_one hp).mp hm
  exact two_off ((dvd_signed_mult_iff hb).mpr hm) he hoff

lemma site_not_modEq_of_off_dvd_mult {n t : ℤ} (hoff : ¬ (p : ℤ) ∣ (v : ℤ) * a - u)
    (hm : p ∣ mult v u a) (he : (v : ℤ) * n - u = b * t) : ¬ n ≡ a [ZMOD (p : ℤ)] :=
  site_not_modEq_of_dvd_mult hb (by rintro rfl; exact hoff (one_dvd _)) hm he

/-- Finite-site version, in particular for `pSites`. -/
lemma not_modEq_of_mem_sites_of_dvd_mult {U : Finset ℕ} {I : Finset ℤ} {n : ℤ}
    (hp : p.Prime) (hm : p ∣ mult v u a) (hn : n ∈ sites U I v u b) :
    ¬ n ≡ a [ZMOD (p : ℤ)] := by
  obtain ⟨_, t, _, he⟩ := mem_filter.mp hn
  exact site_not_modEq_of_dvd_mult hb hp.ne_one hm he

end Signed
end Erdos970.RationalProbe
