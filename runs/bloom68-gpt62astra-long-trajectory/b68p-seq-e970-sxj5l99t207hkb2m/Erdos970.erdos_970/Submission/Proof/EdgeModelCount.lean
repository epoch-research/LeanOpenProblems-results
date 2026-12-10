import Submission.Proof.EdgeParity
import Submission.Proof.EdgeBracketWeights

/-! # The parity-sifted spline count

The model lives on **positive naturals**, not on the sites of the actual
integer interval. Its endpoint divides exactly when the scale is divided;
no boundary allowance is needed in the model's divisor rows.
-/

namespace Erdos970.Research.Brun.Edge.Model
open Finset Real Parity
noncomputable section

/-- Inclusive right endpoint of the finite spline sum at scale `T`. -/
def supportEnd (h T : ℝ) : ℕ := ⌊exp (3*h) * T⌋₊

/-- Positive multiples of `k` up to `N` avoiding every label in `P`. -/
def sites (P : Finset ℕ) (k N : ℕ) : Finset ℕ :=
  (Ioc 0 N).filter fun n => k ∣ n ∧ ∀ q ∈ P, ¬ q ∣ n

/-- Parity mass on a divisor row of the model. -/
def rowMass (σ h T : ℝ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ n ∈ sites P k (supportEnd h T), parityWeight σ h T n

/-- The sifted count at the given sign, width and real scale. -/
def sifted (σ h T : ℝ) (P : Finset ℕ) : ℝ := rowMass σ h T P 1

@[simp] theorem sifted_empty (σ h T : ℝ) : sifted σ h T ∅ = mass σ h T := by
  simp [sifted, rowMass, sites, supportEnd, mass]

/-- The finite sum in `sifted` discards no tail. In particular the integer
zero is not a site, including for an empty sieve. -/
theorem tsum_eq_sifted (σ : ℝ) {h T : ℝ} (hh : 0 ≤ h) (hT : 0 < T) (P : Finset ℕ) :
    (∑' n : ℕ, if 0 < n ∧ ∀ q ∈ P, ¬ q ∣ n then parityWeight σ h T n else 0) =
      sifted σ h T P := by
  classical
  let S := sites P 1 (supportEnd h T)
  rw [tsum_eq_sum (s := S) (fun n hn => ?_)]
  · apply sum_congr rfl
    intro n hn
    exact if_pos ⟨(mem_Ioc.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2.2⟩
  · split_ifs with ha
    · have he : ⌊exp (3*h) * T⌋₊ < n := lt_of_not_ge fun he =>
        hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha.1, he⟩, one_dvd _, ha.2⟩)
      have hle := ((Nat.floor_lt (mul_pos (exp_pos _) hT).le).mp he).le
      simp [parityWeight, trialWeight_zero_above hh hT hle]
    · rfl

private theorem supportEnd_div (h T : ℝ) (k : ℕ) :
    supportEnd h (T/k) = supportEnd h T / k := by
  rw [supportEnd, ← mul_div_assoc, Nat.floor_div_natCast]; rfl

private theorem sites_mul {P : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hc : ∀ q ∈ P, k.Coprime q) (N : ℕ) :
    sites P k N = (sites P 1 (N/k)).image (k * ·) := by
  ext n
  simp only [sites, mem_filter, mem_Ioc, mem_image, one_dvd, true_and]
  constructor
  · rintro ⟨⟨hn, hN⟩, ⟨m, rfl⟩, hs⟩
    refine ⟨m, ⟨⟨Nat.pos_of_mul_pos_left hn, (Nat.le_div_iff_mul_le hk).mpr ?_⟩,
      fun q hq h => hs q hq (h.trans (dvd_mul_left ..))⟩, rfl⟩
    rwa [mul_comm]
  · rintro ⟨m, ⟨⟨hm, hN⟩, hs⟩, rfl⟩
    refine ⟨⟨Nat.mul_pos hk hm, ?_⟩, dvd_mul_right ..,
      fun q hq h => hs q hq (((hc q hq).symm.dvd_mul_left).mp h)⟩
    simpa only [mul_comm k] using (Nat.le_div_iff_mul_le hk).mp hN

/-- Remove any positive conductor coprime to the sieve. The child has the
same width, the *real* scale `T/k` and sign `σ * lam k`. -/
theorem rowMass_div {P : Finset ℕ} {k : ℕ} (hk : 0 < k) (hc : ∀ q ∈ P, k.Coprime q)
    (σ h T : ℝ) : rowMass σ h T P k = sifted (σ * lam k) h (T/k) P := by
  simp only [sifted, rowMass, supportEnd_div, sites_mul hk hc (supportEnd h T),
    sum_image (show Set.InjOn (k * ·) _ from (mul_right_injective₀ hk.ne').injOn), parityWeight_mul]

/-- Prime division flips the sign. Distinct primes in the previous sieve
are still excluded, but a repeated factor `p` in the cofactor is allowed. -/
theorem rowMass_prime {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {p : ℕ} (hp : p.Prime)
    (hout : p ∉ P) (σ h T : ℝ) : rowMass σ h T P p = sifted (-σ) h (T/p) P := by
  have hc q (hq : q ∈ P) : p.Coprime q :=
    (Nat.coprime_primes hp (hP q hq)).mpr (fun e => hout (e ▸ hq))
  simp only [rowMass_div hp.pos hc, lam_prime hp, mul_neg_one]

private theorem liv_pos_eq_image (P : Finset ℕ) (k N : ℕ) :
    liv P k 1 N = (sites P k N).image (fun n : ℕ => (n : ℤ)) := by
  ext x
  simp only [liv, sites, mem_filter, mem_Ico, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨hx, hxN⟩, hd, hs⟩
    have he : (x.natAbs : ℤ) = x := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
    exact ⟨x.natAbs, ⟨⟨by omega, by omega⟩, hd, hs⟩, he⟩
  · rintro ⟨n, ⟨⟨hn, hnN⟩, hd, hs⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, hd, hs⟩

/-- The model on `[1,1+supportEnd)` is exactly the natural-number sum,
including on unsieved simultaneous-divisor rows. -/
theorem livMass_eq_rowMass (σ h T : ℝ) (P : Finset ℕ) (k : ℕ) :
    livMass (fun x => parityWeight σ h T x.natAbs) P k 1 (supportEnd h T) =
      rowMass σ h T P k := by
  rw [livMass, liv_pos_eq_image, sum_image (Nat.cast_injective (R := ℤ)).injOn]
  rfl

/-- Exact partition on the actual integer sites. No property of the phase
`a` or positivity of the weights is used in this identity. -/
theorem livMass_insert {d p : ℕ} (hc : d.Coprime p) (w : ℤ → ℝ) (P : Finset ℕ) (a : ℤ) (m : ℕ) :
    livMass w (insert p P) d a m + livMass w P (d*p) a m = livMass w P d a m := by
  let S := liv P d a m
  have hin : S.filter (fun x => p ∣ x.natAbs) = liv P (d*p) a m := by
    ext x
    have hdvd : d*p ∣ x.natAbs ↔ d ∣ x.natAbs ∧ p ∣ x.natAbs :=
      ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [S, liv, mem_filter, hdvd]
    tauto
  have hout : S.filter (fun x => ¬p ∣ x.natAbs) = liv (insert p P) d a m := by
    ext x
    simp only [S, liv, mem_filter, forall_mem_insert]
    tauto
  simpa only [livMass, hin, hout, add_comm] using
    sum_filter_add_sum_filter_not S (fun x => p ∣ x.natAbs) w

/-- First-hit subtraction for the sifted spline, without a boundary error. -/
theorem sifted_insert {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {p : ℕ} (hp : p.Prime)
    (hout : p ∉ P) (σ h T : ℝ) :
    sifted σ h T (insert p P) + sifted (-σ) h (T/p) P = sifted σ h T P := by
  simpa only [one_mul, livMass_eq_rowMass, rowMass_prime hP hp hout, sifted] using
    livMass_insert (d := 1) (p := p) (by simp) (fun x => parityWeight σ h T x.natAbs)
      P 1 (supportEnd h T)

end
end Erdos970.Research.Brun.Edge.Model
