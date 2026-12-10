import Submission.Proof.Work32.MarkerFold

/-! Arithmetic support for the retained modes of an occupied marker box. The cofactor
bound uses `1 ≤ H`; coprimality and alignment on the cleaned rectangle do not. -/

namespace ModeSupport32
open Finset Real MarkerBox32 MarkerFold32

variable {I J : Finset ℕ} {X H : ℝ} {b : Tag} {d : ℕ}

/-- Even without a lower bound on the level, a passed product is nonzero. -/
theorem product_pos (hd : d ∈ products X H b) : 0 < d := by
  unfold products at hd
  exact Nat.pos_of_ne_zero (Pass31.mem_pathProducts.mp hd).1

/-- Cofactor inputs for the mode estimate, including the empty path's product `1`. -/
theorem product_bounds (hX : 0 < X) (hL : 1000 ≤ log X) (hH : 1 ≤ H)
    (hI : ∀ p ∈ I, TopBand X p) (hJ : ∀ q ∈ J, LowBand X q)
    (hb : b ∈ tags I J) (hd : d ∈ products X H b) :
    0 < d ∧ (d : ℝ) ≤ level X H b := by
  have hD := one_le_level hX hL hH hI hJ hb
  obtain ⟨hpos, hfloor⟩ := mem_Icc.mp
    (pathProducts_subset_Icc (s := ⟨level X H b, cutoff b, false⟩) hD hd)
  exact ⟨hpos, (Nat.cast_le.mpr hfloor).trans (Nat.floor_le (zero_le_one.trans hD))⟩

variable {a u : ℤ} {v : ℕ}

private theorem coprime_den_of_aligned {r : ℕ} (huv : IsCoprime u (v : ℤ)) (hr : r.Prime)
    (halign : (r : ℤ) ∣ (v : ℤ) * a - u) : r.Coprime v := by
  refine hr.coprime_iff_not_dvd.mpr fun h ↦ ?_
  have hv : (r : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr h
  have hu : (r : ℤ) ∣ u := (dvd_sub_right (dvd_mul_of_dvd_left hv a)).mp halign
  exact (Nat.prime_iff_prime_int.mp hr).not_isUnit (huv.isUnit_of_dvd' hu hv)

variable (hX : 0 < X) (hL : 1000 ≤ log X) (huv : IsCoprime u (v : ℤ))
    (hI : ∀ p ∈ I, p.Prime ∧ TopBand X p ∧ (p : ℤ) ∣ (v : ℤ) * a - u)
    (hJ : ∀ q ∈ J, q.Prime ∧ LowBand X q ∧ (q : ℤ) ∣ (v : ℤ) * a - u)
include hX hL huv hI hJ

/-- The `hpair` input on the actual marker masks at fixed `b,d`. -/
theorem pair_support (hb : b ∈ tags I J) (hd : d ∈ products X H b) :
    ∀ p ∈ fiber I b.1, ∀ q ∈ clean J b.2 d,
      (p * q).Coprime (v * d) ∧ ((p * q : ℕ) : ℤ) ∣ (v : ℤ) * a - u := by
  have hsep := (tag_limits hX hL (fun p hp ↦ (hI p hp).2.1) (fun q hq ↦ (hJ q hq).2.1) hb).separated
  unfold products at hd
  obtain ⟨hd₀, hpass⟩ := Pass31.mem_pathProducts.mp hd
  intro p hpf q hqc
  obtain ⟨hqmem, hqd⟩ := mem_clean.mp hqc
  obtain ⟨hp, _, hpa⟩ := hI p (mem_fiber.mp hpf).1
  obtain ⟨hq, _, hqa⟩ := hJ q hqmem.1
  have hZp : cutoff b < p := hsep.trans_le (mem_Ico.mp
    (fiber_subset_Ico (fun r hr ↦ (hI r hr).1.ne_zero) b.1 hpf)).1
  have hqZ : q < cutoff b := (mem_Ico.mp
    (fiber_subset_Ico (fun r hr ↦ (hJ r hr).1.ne_zero) b.2 (mem_fiber.mpr hqmem))).2
  have hpd : ¬ p ∣ d := by
    intro h
    have hmem := (Nat.mem_primeFactorsList_iff_dvd hd₀ hp).mpr h
    exact (not_lt_of_ge hZp.le) (hpass.lt_w p (List.mem_reverse.mpr hmem))
  constructor
  · exact Nat.Coprime.mul_left
      ((coprime_den_of_aligned huv hp hpa).mul_right (hp.coprime_iff_not_dvd.mpr hpd))
      ((coprime_den_of_aligned huv hq hqa).mul_right (hq.coprime_iff_not_dvd.mpr hqd))
  · have hpq := (Nat.coprime_primes hp hq).mpr (hqZ.trans hZp).ne'
    rw [Nat.cast_mul]
    exact hpq.isCoprime.mul_dvd hpa hqa

/-- All three arithmetic inputs (`hd`, `hcof`, `hpair`) for one retained row. -/
theorem row_support (hH : 1 ≤ H) (hb : b ∈ tags I J) (hd : d ∈ products X H b) :
    0 < d ∧ (d : ℝ) ≤ level X H b ∧
      ∀ p ∈ fiber I b.1, ∀ q ∈ clean J b.2 d,
        (p * q).Coprime (v * d) ∧ ((p * q : ℕ) : ℤ) ∣ (v : ℤ) * a - u := by
  obtain ⟨hpos, hbound⟩ := product_bounds hX hL hH
    (fun p hp ↦ (hI p hp).2.1) (fun q hq ↦ (hJ q hq).2.1) hb hd
  exact ⟨hpos, hbound, pair_support hX hL huv hI hJ hb hd⟩

end ModeSupport32
