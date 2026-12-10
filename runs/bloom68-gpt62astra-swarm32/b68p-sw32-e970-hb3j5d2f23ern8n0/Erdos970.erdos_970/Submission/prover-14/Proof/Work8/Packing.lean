import Submission.Proof.Work8.Base

/-! # Weighted packing and the mass of prime divisors -/

namespace Sec8

variable {ι κ : Type*}

/-- Express a mass as a filtered sum, with any decision procedure for the predicate. -/
theorem mass_eq_sum_filter (S : Finset ι) (w : ι → ℝ) (P : ι → Prop) [DecidablePred P] :
    mass S w P = ∑ s ∈ S.filter P, w s := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : P s <;> simp [h]

theorem mass_nonneg (S : Finset ι) (w : ι → ℝ) (P : ι → Prop)
    (hw : ∀ s ∈ S, 0 ≤ w s) : 0 ≤ mass S w P := by
  classical
  exact Finset.sum_nonneg fun s hs => by split <;> simp_all

theorem mass_mono (S : Finset ι) (w : ι → ℝ) {P Q : ι → Prop}
    (hw : ∀ s ∈ S, 0 ≤ w s) (hPQ : ∀ s ∈ S, P s → Q s) :
    mass S w P ≤ mass S w Q := by
  classical
  apply Finset.sum_le_sum
  intro s hs
  by_cases hp : P s
  · simp [hp, hPQ s hs hp]
  · by_cases hq : Q s <;> simp [hp, hq, hw s hs]

theorem mass_le_total (S : Finset ι) (w : ι → ℝ) (P : ι → Prop)
    (hw : ∀ s ∈ S, 0 ≤ w s) : mass S w P ≤ ∑ s ∈ S, w s := by
  classical
  apply Finset.sum_le_sum
  intro s hs
  by_cases hp : P s <;> simp [hp, hw s hs]

theorem mass_le_one (S : Finset ι) (w : ι → ℝ) (P : ι → Prop)
    (hw : ∀ s ∈ S, 0 ≤ w s) (hprob : ∑ s ∈ S, w s ≤ 1) : mass S w P ≤ 1 :=
  (mass_le_total S w P hw).trans hprob

/-- The first moment squared is bounded by the sum of the ordered pair intersections.
The total weight need only be at most one. -/
theorem mass_second_moment (S : Finset ι) (w : ι → ℝ) (U : Finset κ) (F : κ → ι → Prop)
    (hw : ∀ s ∈ S, 0 ≤ w s) (hprob : ∑ s ∈ S, w s ≤ 1) :
    (∑ x ∈ U, mass S w (F x)) ^ 2 ≤
      ∑ x ∈ U, ∑ z ∈ U, mass S w (fun s => F x s ∧ F z s) := by
  classical
  let I (x : κ) (s : ι) : ℝ := if F x s then 1 else 0
  let n (s : ι) : ℝ := ∑ x ∈ U, I x s
  have first : ∑ x ∈ U, mass S w (F x) = ∑ s ∈ S, w s * n s := by
    simp only [mass, n, Finset.mul_sum, I, mul_ite, mul_one, mul_zero]
    exact Finset.sum_comm
  have pair (x z : κ) : mass S w (fun s => F x s ∧ F z s) =
      ∑ s ∈ S, w s * (I x s * I z s) := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases hx : F x s <;> by_cases hz : F z s <;> simp [I, hx, hz]
  have second : (∑ x ∈ U, ∑ z ∈ U, mass S w (fun s => F x s ∧ F z s)) =
      ∑ s ∈ S, w s * n s ^ 2 := calc
    _ = ∑ x ∈ U, ∑ s ∈ S, ∑ z ∈ U, w s * (I x s * I z s) := by
      simp_rw [pair]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ s ∈ S, ∑ x ∈ U, ∑ z ∈ U, w s * (I x s * I z s) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [n]
      rw [pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
  have hn₂ (s : ι) (hs : s ∈ S) : 0 ≤ w s * n s ^ 2 := mul_nonneg (hw s hs) (sq_nonneg _)
  rw [first, second]
  calc
    _ ≤ (∑ s ∈ S, w s) * ∑ s ∈ S, w s * n s ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S hw hn₂ (fun s _ => le_of_eq (by ring))
    _ ≤ 1 * ∑ s ∈ S, w s * n s ^ 2 := mul_le_mul_of_nonneg_right hprob (Finset.sum_nonneg hn₂)
    _ = _ := one_mul _

/-- A normalized nonnegative weighting cannot support more than `2 / δ^2` sets of mass
at least `δ` if each off-diagonal intersection has mass at most `δ^2 / 2`. -/
theorem packing (S : Finset ι) (w : ι → ℝ) (U : Finset κ) (F : κ → ι → Prop)
    {δ «λ» : ℝ} (hw : ∀ s ∈ S, 0 ≤ w s) (hprob : ∑ s ∈ S, w s ≤ 1)
    (hd : 0 < δ) (hl : «λ» ≤ δ ^ 2 / 2) (hfit : ∀ x ∈ U, δ ≤ mass S w (F x))
    (hov : ∀ x ∈ U, ∀ z ∈ U, x ≠ z → mass S w (fun s => F x s ∧ F z s) ≤ «λ») :
    (U.card : ℝ) ≤ 2 / δ ^ 2 := by
  classical
  have low : (U.card : ℝ) * δ ≤ ∑ x ∈ U, mass S w (F x) := by
    simpa using Finset.sum_le_sum hfit
  have row (x : κ) (hx : x ∈ U) :
      (∑ z ∈ U, mass S w (fun s => F x s ∧ F z s)) ≤ 1 + (U.card : ℝ) * (δ ^ 2 / 2) := calc
    _ ≤ ∑ z ∈ U, ((if z = x then 1 else 0) + δ ^ 2 / 2) := by
      apply Finset.sum_le_sum
      intro z hz
      by_cases h : z = x
      · rw [if_pos h]
        exact (mass_le_one S w _ hw hprob).trans (le_add_of_nonneg_right (by positivity))
      · simpa only [if_neg h, zero_add] using (hov x hx z hz (Ne.symm h)).trans hl
    _ = _ := by simp [Finset.sum_add_distrib, hx]
  have main : ((U.card : ℝ) * δ) ^ 2 ≤ (U.card : ℝ) * (1 + (U.card : ℝ) * (δ ^ 2 / 2)) := calc
    _ ≤ (∑ x ∈ U, mass S w (F x)) ^ 2 := pow_le_pow_left₀ (by positivity) low 2
    _ ≤ _ := (mass_second_moment S w U F hw hprob).trans (by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum row)
  apply (le_div_iff₀ (sq_pos_of_pos hd)).2
  by_cases h : U.card = 0
  · simp [h]
  · have hn : 0 < (U.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    apply le_of_mul_le_mul_left _ hn
    nlinarith only [main]

/-- Distinct primes at least `K` dividing a nonzero integer of absolute value at most `H`
number at most `log H / log K`. Both cutoffs may be real. -/
theorem card_le_log_of_prime_dvd (D : Finset ℕ) {z : ℤ} {K H : ℝ}
    (hK : 1 < K) (hz : z ≠ 0) (hH : |(z : ℝ)| ≤ H)
    (hprime : ∀ p ∈ D, p.Prime) (hlower : ∀ p ∈ D, K ≤ (p : ℝ))
    (hdvd : ∀ p ∈ D, (p : ℤ) ∣ z) : (D.card : ℝ) ≤ Real.log H / Real.log K := by
  have hK₀ : 0 < K := zero_lt_one.trans hK
  have hprod : (∏ p ∈ D, p) ∣ z.natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => (hprime p hp).prime)
      (fun p hp => Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hdvd p hp)))
  have hpow : K ^ D.card ≤ H := calc
    _ = ∏ _p ∈ D, K := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ D, (p : ℝ) := Finset.prod_le_prod (fun _ _ => hK₀.le) hlower
    _ = ((∏ p ∈ D, p : ℕ) : ℝ) := (Nat.cast_prod (fun p : ℕ => p) D).symm
    _ ≤ (z.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hprod
    _ ≤ H := by simpa only [Nat.cast_natAbs, Int.cast_abs] using hH
  apply (le_div_iff₀ (Real.log_pos hK)).mpr
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos hK₀ _) hpow

/-- Weighted finite divisor bound. There is no normalization assumption on `w`:
only its pointwise majorant `c / p` on the given primes is used. -/
theorem divisor_mass_le (S : Finset ℕ) (w : ℕ → ℝ) {z : ℤ} {K H c : ℝ}
    (hK : 1 < K) (hc : 0 ≤ c) (hz : z ≠ 0) (hH : |(z : ℝ)| ≤ H)
    (hprime : ∀ p ∈ S, p.Prime) (hlower : ∀ p ∈ S, K ≤ (p : ℝ))
    (hw : ∀ p ∈ S, w p ≤ c / (p : ℝ)) :
    mass S w (fun p => (p : ℤ) ∣ z) ≤ (c / K) * (Real.log H / Real.log K) := by
  classical
  let D : Finset ℕ := S.filter fun (p : ℕ) => (p : ℤ) ∣ z
  have memD {p : ℕ} (hp : p ∈ D) : p ∈ S ∧ (p : ℤ) ∣ z := Finset.mem_filter.mp hp
  have hcard := card_le_log_of_prime_dvd D hK hz hH (fun p hp => hprime p (memD hp).1)
    (fun p hp => hlower p (memD hp).1) (fun _ hp => (memD hp).2)
  have hK₀ : 0 < K := zero_lt_one.trans hK
  calc
    mass S w (fun p => (p : ℤ) ∣ z) = ∑ p ∈ D, w p := mass_eq_sum_filter S w _
    _ ≤ ∑ _p ∈ D, c / K := Finset.sum_le_sum fun p hp =>
      (hw p (memD hp).1).trans (div_le_div_of_nonneg_left hc hK₀ (hlower p (memD hp).1))
    _ = (c / K) * (D.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (div_nonneg hc hK₀.le)

end Sec8
