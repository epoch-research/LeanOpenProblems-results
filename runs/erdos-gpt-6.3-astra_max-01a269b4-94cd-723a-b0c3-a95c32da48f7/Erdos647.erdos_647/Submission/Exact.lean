import Submission.Periodic
import Submission.Sieve

/-!
# An exact finite system of forbidden remainders for Erdős 647

For each eligible modulus `d`, only a single initial interval of positive
remainders is forbidden. The remainder zero is never forbidden. The moduli
can have large prime powers, but use no primes above `2*B`.
-/

namespace Erdos647

/-- Moduli up to `2*B^2` with prime factors at most `2*B`. -/
def moduli (B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2*B^2)).filter fun d ↦ ∀ p ∈ d.primeFactors, p ≤ 2*B

/-- For `d ≤ B`, the complementary divisors must also be counted. -/
def cost (B d : ℕ) : ℕ := if d ≤ B then 2*d.divisors.card else d.divisors.card

def Avoids (B z : ℕ) : Prop := ∀ d ∈ moduli B, z%d ≠ 0 → cost B d ≤ z%d + 2

namespace Avoids

variable {B z z' : ℕ}

theorem zero (B : ℕ) : Avoids B 0 := by simp [Avoids]

theorem period_ne_zero (B : ℕ) : (moduli B).lcm id ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro d hd
  exact Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1

theorem prime_le {p : ℕ} (hp : p.Prime) (hd : p ∣ (moduli B).lcm id) : p ≤ 2*B := by
  have hd' : p ∣ ∏ d ∈ moduli B, d := hd.trans
    (Finset.lcm_dvd fun d h ↦ Finset.dvd_prod_of_mem id h)
  obtain ⟨d,h,hpd⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd'
  have hpos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
  exact (Finset.mem_filter.mp h).2 p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hpos.ne'⟩)

theorem of_modEq (h : Avoids B z) (he : z ≡ z' [MOD (moduli B).lcm id]) :
    Avoids B z' := by
  intro d hd
  have he' : z%d = z'%d := he.of_dvd (Finset.dvd_lcm (f := id) hd)
  rw [← he']
  exact h d hd

theorem of_fits (h : Fits z) (hl : B^2+B ≤ z) : Avoids B z := by
  intro d hd hne
  obtain ⟨hdp,hdB⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have hm := Nat.mod_le z d
  have ht := Nat.mod_lt z (show 0 < d from hdp)
  have hv : d ∣ z - z%d := (Nat.modEq_iff_dvd' hm).mp (Nat.mod_mod z d)
  have hc := twice_tau_le (show 0 < d from hdp)
  unfold cost
  split
  · rename_i hd'
    have hh : d*d ≤ B^2 := by rw [pow_two]; exact Nat.mul_le_mul hd' hd'
    exact (twice_card_divisors hv (by omega)).trans (h _ (Nat.pos_of_ne_zero hne) (by omega))
  · rcases hm.eq_or_lt with he|hlt
    · omega
    exact (Finset.card_le_card (Nat.divisors_subset_of_dvd
      (Nat.sub_pos_of_lt hlt).ne' hv)).trans (h _ (Nat.pos_of_ne_zero hne) hlt)

/-- Every positive shift represented by the same residue obeys the same bound. -/
theorem bound (h : Avoids B z) {k d : ℕ} (hk : 0 < k) (hkz : k ≤ z)
    (hd : d ∈ moduli B) (hdm : d ∣ z-k) : cost B d ≤ k+2 := by
  have he : k%d = z%d := (Nat.modEq_iff_dvd' hkz).mpr hdm
  by_cases h0 : z%d = 0
  · have hle := Nat.le_of_dvd hk (Nat.dvd_of_mod_eq_zero (he.trans h0))
    have ht := twice_tau_le (show 0 < d from (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1)
    unfold cost
    split <;> omega
  exact (h d hd h0).trans (Nat.add_le_add_right (he ▸ Nat.mod_le k d) 2)

/-- If there is a prime `p > 2*B` dividing `z-k`, the remaining cofactor
is at most `B`. Otherwise `z-k` itself is among the moduli tested. -/
theorem fits (h : Avoids B z) (hu : z ≤ 2*B^2) : Fits z := by
  intro k hk hlt
  have hm : 0 < z-k := Nat.sub_pos_of_lt hlt
  have hμ : z-k ≤ 2*B^2 := (Nat.sub_le _ _).trans hu
  by_cases hs : ∀ p ∈ (z-k).primeFactors, p ≤ 2*B
  · have hd : z-k ∈ moduli B := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm,hμ⟩,hs⟩
    have hb := h.bound hk hlt.le hd (dvd_refl _)
    unfold cost at hb
    split at hb <;> omega
  push Not at hs
  obtain ⟨p,hp,hpB⟩ := hs
  obtain ⟨hpr,⟨d,he⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos (show d ∣ z-k by rw [he]; exact dvd_mul_left ..) hm
  have hdB : d ≤ B := by
    by_contra! hh
    have := Nat.mul_le_mul hpB hh
    nlinarith
  have hd : d ∈ moduli B := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hdp,(Nat.le_of_dvd hm (show d ∣ z-k by
      rw [he]; exact dvd_mul_left ..)).trans hμ⟩,?_⟩
    intro q hq
    have := Nat.le_of_dvd hdp (Nat.mem_primeFactors.mp hq).2.1
    omega
  have hb := h.bound hk hlt.le hd (by rw [he]; exact dvd_mul_left ..)
  have hcop := hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hdp (by omega))
  have hpc : p.divisors.card = 2 := by
    simpa using congrArg Finset.card (Nat.divisors_prime_pow hpr 1)
  rw [he,hcop.card_divisors_mul,hpc]
  simpa only [cost,if_pos hdB] using hb

theorem iff_fits (hl : B^2+B ≤ z) (hu : z ≤ 2*B^2) : Avoids B z ↔ Fits z :=
  ⟨fun h ↦ h.fits hu, fun h ↦ of_fits h hl⟩

end Avoids

open ArithmeticFunction.sigma

/-- The restriction to these intervals and periodic tests loses no witnesses. -/
theorem exact_reduction : (∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2) ↔
    ∃ B ≥ 5, ∃ z ∈ Finset.Icc (B^2+B) (2*B^2), Avoids B z := by
  constructor
  · rintro ⟨n,hn,h⟩
    have hf := (fits_iff (by omega : 0 < n)).mpr h
    have hl := Fits.Sieve.lower hf hn
    let b := (n/2).sqrt
    have hb : 4 ≤ b := Nat.le_sqrt'.mpr (by norm_num; omega)
    have hb1 : b^2 ≤ n/2 := Nat.sqrt_le' (n/2)
    have hb2 : n/2 < (b+1)^2 := Nat.lt_succ_sqrt' (n/2)
    have hb3 : (b+1)^2+(b+1) ≤ n := by nlinarith [show 2*b^2 ≤ n by omega]
    exact ⟨b+1, by omega, n, Finset.mem_Icc.mpr ⟨hb3,by omega⟩, Avoids.of_fits hf hb3⟩
  · rintro ⟨B,hB,z,hz,h⟩
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hz
    have hlt : 24 < z := by nlinarith
    exact ⟨z,hlt,(fits_iff (by omega : 0 < z)).mp (h.fits hu)⟩

end Erdos647
