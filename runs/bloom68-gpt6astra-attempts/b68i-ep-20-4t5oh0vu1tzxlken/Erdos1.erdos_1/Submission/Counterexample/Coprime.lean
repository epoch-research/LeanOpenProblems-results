import Submission.Counterexample.Parameters

/-!
# Coprimality at arbitrary depths

The normalized parameters follow the deterministic recurrence `a ↦ a - a² / 2`
modulo any odd prime. A prime dividing a gap makes this orbit return to its
initial point. Since zero is fixed and the initial point is nonzero, such a
prime cannot divide a modulus at any depth.
-/

namespace Erdos1Counterexample

/-- An orbit returning to its initial point after a positive number of steps
cannot hit a distinct fixed point. No algebraic structure on the state space
is needed. -/
theorem orbit_ne_fixed_of_return {α : Type*} (f : α → α) (a : ℕ → α) (z : α)
    (hstep : ∀ n, a (n + 1) = f (a n)) (hfixed : f z = z)
    (hstart : a 0 ≠ z) {period : ℕ} (hpos : 0 < period)
    (hreturn : a period = a 0) (i : ℕ) : a i ≠ z := by
  have horbit (n : ℕ) : f^[n] (a 0) = a n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, ← hstep n]
  have hperiod : Function.IsPeriodicPt f period (a 0) :=
    (horbit period).trans hreturn
  have hzperiod : Function.IsPeriodicPt f period z :=
    Function.iterate_fixed hfixed period
  intro hi
  apply hstart
  apply (hperiod.iterate i).eq_of_apply_eq_same (hzperiod.iterate i) hpos
  rw [horbit i, hi, Function.iterate_fixed hfixed i]

/-- Every modulus is coprime to every gap, including gaps at later depths. -/
theorem modulus_coprime_gap (i j : ℕ) :
    Nat.Coprime (modulus i) (cubeSize j - modulus j) := by
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes
      (modulus_odd i).coprime_two_left hp2 hpi)
  have hN (k : ℕ) : (cubeSize k : ZMod p) ≠ 0 := by
    rw [cubeSize_eq_pow, Nat.cast_pow, Nat.cast_two]
    exact pow_ne_zero _ htwo
  let a : ℕ → ZMod p := fun k => (modulus k : ZMod p) / (cubeSize k : ZMod p)
  have hstart : a 0 = (1 : ZMod p) / 2 := by simp [a]
  have hstep (k : ℕ) : a (k + 1) = a k - (a k) ^ 2 / 2 := by
    have hle : modulus k ≤ 2 * cubeSize k := by
      have h := modulus_lt_cubeSize k
      omega
    dsimp only [a]
    rw [modulus_succ, cubeSize_succ]
    simp only [radix, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_ofNat, Nat.cast_pow]
    field_simp [hN k, htwo]
  have hi : a i = 0 := by
    dsimp only [a]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hpi, zero_div]
  have hj : a j = 1 := by
    have hgap : ((cubeSize j - modulus j : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hpj
    rw [Nat.cast_sub (modulus_lt_cubeSize j).le, sub_eq_zero] at hgap
    dsimp only [a]
    rw [← hgap, div_self (hN j)]
  have hreturn : a (j + 1) = a 0 := by
    rw [hstep, hj, hstart]
    field_simp [htwo]
    ring
  have hnonzero : a 0 ≠ 0 := by
    rw [hstart]
    exact div_ne_zero one_ne_zero htwo
  exact orbit_ne_fixed_of_return (fun x : ZMod p => x - x ^ 2 / 2) a 0
    hstep (by simp) hnonzero (Nat.succ_pos j) hreturn i hi

/-- The multiplier at any depth is coprime to the modulus at any other depth. -/
theorem multiplier_coprime_modulus_all (k i : ℕ) :
    Nat.Coprime (multiplier k) (modulus i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [multiplier_succ]
      exact ih.mul_left (modulus_coprime_gap i k).symm

/-- The modular multiplier is a unit at every depth. -/
theorem multiplier_coprime_modulus (k : ℕ) :
    Nat.Coprime (multiplier k) (modulus k) :=
  multiplier_coprime_modulus_all k k

end Erdos1Counterexample
