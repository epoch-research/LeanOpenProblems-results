import Submission.Plane

/-! The full frequency cutoff recovers the congruence energy by orthogonality. -/
namespace E821.Frame
open Finset Real
open scoped ComplexConjugate

/-- When `D ≥ r`, reducing `k/r` gives exactly the modes with denominator dividing `r`. -/
private lemma sum_modes_full {r D : ℕ} (hr : 0 < r) (hD : r ≤ D) (f : ℝ → ℂ) :
    ∑ z ∈ modesQ r D, f (ratf z) = ∑ k ∈ range r, f (ratf (r,k)) := by
  refine sum_bij' (fun z _ => z.2 * (r / z.1)) (fun k _ => (r / k.gcd r, k / k.gcd r))
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hf, hd⟩ := mem_filter.mp hz
    have hp := Nat.div_pos (Nat.le_of_dvd hr hd) (freq_pos hf).1
    exact mem_range.mpr (((Nat.mul_lt_mul_right hp).mpr (mem_filter.mp hf).2.1).trans_eq
      (Nat.mul_div_cancel' hd))
  · intro k hk
    have hd := Nat.gcd_dvd_right k r
    have ha := Nat.div_lt_div_of_lt_of_dvd hd (mem_range.mp hk)
    have hq := (Nat.div_le_self r (k.gcd r)).trans hD
    have hp : 0 < r / k.gcd r := (Nat.zero_le _).trans_lt ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp, hq⟩, mem_range.mpr (ha.trans_le hq)⟩, ha,
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right k hr)⟩, Nat.div_dvd_of_dvd hd⟩
  · rintro ⟨q,a⟩ hz
    obtain ⟨hf, d, rfl⟩ := mem_filter.mp hz
    have hq : 0 < q := (freq_pos hf).1
    have hd : 0 < d := Nat.pos_of_mul_pos_left hr
    have hc : a.Coprime q := (mem_filter.mp hf).2.2
    dsimp only
    rw [Nat.mul_div_cancel_left _ hq, Nat.gcd_mul_right, hc.gcd_eq_one, one_mul,
      Nat.mul_div_cancel _ hd, Nat.mul_div_cancel _ hd]
  · intro k _
    dsimp only
    rw [Nat.div_div_self (Nat.gcd_dvd_right k r) hr.ne', Nat.div_mul_cancel (Nat.gcd_dvd_left k r)]
  · rintro ⟨q,a⟩ hz
    obtain ⟨hf, d, rfl⟩ := mem_filter.mp hz
    have hq : 0 < q := (freq_pos hf).1
    have hd : 0 < d := Nat.pos_of_mul_pos_left hr
    simp [ratf, Nat.mul_div_cancel_left _ hq,
      mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd.ne' : (d:ℝ) ≠ 0)]

/-- Complete frequency orthogonality, including the zero frequency. -/
private lemma full_orth {r : ℕ} (hr : 0 < r) (n m : ℕ) :
    ∑ k ∈ range r, e ((n:ℝ) * ratf (r,k)) * conj (e ((m:ℝ) * ratf (r,k))) =
      if n ≡ m [MOD r] then (r:ℂ) else 0 := by
  wlog h : m ≤ n generalizing n m
  · simpa [apply_ite, mul_comm, Nat.ModEq.comm] using
      congrArg (starRingEnd ℂ) (this m n (le_of_not_ge h))
  by_cases h1 : r = 1
  · subst r; simp [ratf, Nat.modEq_one]
  have hz : (r,1) ∈ freq r := by simp [freq, show 1 < r by omega, show 1 ≤ r from hr]
  simp only [Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' h)]
  refine Eq.trans ?_ (e_rat_orth r (r,1) hz (n-m))
  refine sum_congr rfl fun k _ => ?_
  rw [← e_sub, Nat.cast_mul, Nat.cast_sub h]
  simp only [ratf, Nat.cast_one]
  congr 1
  ring

/-- Expanding the squared coefficients leaves precisely the pairs equal modulo `r`. -/
private lemma power_full {r D : ℕ} (hr : 0 < r) (hD : r ≤ D) (I : Finset ℕ) (α : ℕ → ℝ) :
    power r D I α = (r:ℝ) * ∑ n ∈ I, ∑ m ∈ I,
      if n ≡ m [MOD r] then α n * α m else 0 := by
  apply Complex.ofReal_injective
  simp only [power, hat, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, ← Complex.mul_conj', map_sum, sum_mul_sum, map_mul, Complex.conj_ofReal]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp_rw [mul_mul_mul_comm (α n:ℂ) _ (α m:ℂ) _]
  rw [← mul_sum, sum_modes_full hr hD (fun x => e ((n:ℝ) * x) * conj (e ((m:ℝ) * x))),
    full_orth hr n m]
  split <;> simp [mul_comm]

/-- At the full dyadic cutoff the spectral power equals the reference energy. -/
theorem ref_eq (a : Frame) (N R c : ℕ) (hr : 0 < R) (α : ℕ → ℝ) :
    a.ref N R c α = 3*(c:ℝ) * ∑ r ∈ dy R, power r (2*R) (a.pool N) α := by
  unfold ref
  congr 1
  refine sum_congr rfl fun r h => ?_
  obtain ⟨hl, hu⟩ := mem_Ico.mp h
  exact (power_full (hr.trans_le hl) hu.le (a.pool N) α).symm

end E821.Frame
