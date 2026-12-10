import Submission.ValuationDefs
import Submission.PrimeColoring

/-!
# Arithmetic for the local valuation kernel

The prime-free units are oriented by `primeColor`. Their signed differences have
valuation equal to the absolute difference/sum valuation, with a correction of
one at the prime `2`. Congruence of these signed units will supply the block
kernels used in `Submission.ValuationKernel`.
-/

namespace Erdos126
namespace ValuationKernelAux

noncomputable section

/-- The valuation of an integer, with the usual factorization convention at zero. -/
def intVal (p : ℕ) (z : ℤ) : ℕ := z.natAbs.factorization p

@[simp] lemma intVal_nat (p n : ℕ) : intVal p (n : ℤ) = n.factorization p := by
  simp [intVal]

@[simp] lemma intVal_neg (p : ℕ) (z : ℤ) : intVal p (-z) = intVal p z := by
  simp [intVal]

lemma natAbs_sub_nat (a b : ℕ) : ((a : ℤ) - b).natAbs = Nat.dist a b := by
  rcases le_total b a with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.cast_sub h, Int.natAbs_natCast]
  · rw [Nat.dist_eq_sub_of_le h, ← Int.natAbs_neg, neg_sub,
      ← Nat.cast_sub h, Int.natAbs_natCast]

@[simp] lemma intVal_sub_nat (p a b : ℕ) :
    intVal p ((a : ℤ) - b) = (Nat.dist a b).factorization p := by
  rw [intVal, natAbs_sub_nat]

lemma intVal_eq_multiplicity {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    intVal p z = multiplicity (p : ℤ) z := by
  rw [intVal, Nat.factorization_def _ hp]
  exact padicValInt.of_ne_one_ne_zero hp.ne_one hz

lemma intVal_add_eq_min {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hv : intVal p x ≠ intVal p y) :
    intVal p (x + y) = min (intVal p x) (intVal p y) := by
  rw [intVal_eq_multiplicity hp hx, intVal_eq_multiplicity hp hy] at hv
  rw [intVal_eq_multiplicity hp hxy, intVal_eq_multiplicity hp hx,
    intVal_eq_multiplicity hp hy]
  exact multiplicity_add_eq_min
    (Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one, hx⟩)
    (Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one, hy⟩) hv

lemma pairValuationLog_eq_zero_of_ne {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hv : a.factorization p ≠ b.factorization p) :
    pairValuationLog p a b = 0 := by
  have hab : a ≠ b := fun h => hv (congrArg (fun n : ℕ => n.factorization p) h)
  have hx : (a : ℤ) ≠ 0 := by omega
  have hy : (b : ℤ) ≠ 0 := by omega
  have hsum := intVal_add_eq_min hp hx hy (by omega : (a : ℤ) + b ≠ 0)
    (by simpa using hv)
  have hdiff := intVal_add_eq_min hp hx (neg_ne_zero.mpr hy)
    (by omega : (a : ℤ) + -(b : ℤ) ≠ 0) (by simpa using hv)
  rw [← Nat.cast_add, intVal_nat, intVal_nat, intVal_nat] at hsum
  simp only [← sub_eq_add_neg, intVal_sub_nat, intVal_nat, intVal_neg] at hdiff
  simp [pairValuationLog, hsum, hdiff]

lemma primeUnit_pos {p a : ℕ} (ha : 0 < a) : 0 < primeUnit p a :=
  Nat.ordCompl_pos p ha.ne'

lemma pow_mul_primeUnit (p a : ℕ) : p ^ a.factorization p * primeUnit p a = a :=
  Nat.ordProj_mul_ordCompl_eq_self a p

lemma primeUnit_ne_of_val_eq {p a b : ℕ}
    (hv : a.factorization p = b.factorization p) (hab : a ≠ b) :
    primeUnit p a ≠ primeUnit p b := by
  intro h
  apply hab
  calc
    a = p ^ a.factorization p * primeUnit p a := (pow_mul_primeUnit p a).symm
    _ = p ^ b.factorization p * primeUnit p b := by rw [hv, h]
    _ = b := pow_mul_primeUnit p b

lemma pairValuationLog_units {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (_hb : 0 < b) (hab : a ≠ b)
    (hv : a.factorization p = b.factorization p) :
    pairValuationLog p a b = pairValuationLog p (primeUnit p a) (primeUnit p b) := by
  have hd : Nat.dist (primeUnit p a) (primeUnit p b) ≠ 0 :=
    (Nat.dist_pos_of_ne (primeUnit_ne_of_val_eq hv hab)).ne'
  have hs : primeUnit p a + primeUnit p b ≠ 0 := by
    have := primeUnit_pos (p := p) ha
    omega
  have hpow : p ^ a.factorization p ≠ 0 := pow_ne_zero _ hp.ne_zero
  have heq : a + b = p ^ a.factorization p * (primeUnit p a + primeUnit p b) := by
    rw [mul_add, pow_mul_primeUnit, hv, pow_mul_primeUnit]
  have hdist : Nat.dist a b = p ^ a.factorization p *
      Nat.dist (primeUnit p a) (primeUnit p b) := by
    rw [← Nat.dist_mul_left, pow_mul_primeUnit, hv, pow_mul_primeUnit]
  simp only [pairValuationLog, hdist, heq, Nat.factorization_mul hpow hd,
    Nat.factorization_mul hpow hs, Finsupp.add_apply, Nat.cast_add]
  ring

/-- The sign used to orient each prime-free unit. -/
def unitSign (p a : ℕ) : ℝ := if primeColor p a then 1 else -1

/-- The corresponding oriented integer unit. -/
def signedUnit (p a : ℕ) : ℤ :=
  if primeColor p a then (primeUnit p a : ℤ) else -(primeUnit p a : ℤ)

/-- At `2`, the complementary sum or difference has valuation one rather than zero. -/
def offset (p : ℕ) : ℕ := if p = 2 then 1 else 0

lemma unitSign_cases (p a : ℕ) : unitSign p a = 1 ∨ unitSign p a = -1 := by
  unfold unitSign
  split <;> simp

lemma unitSign_sq (p a : ℕ) : unitSign p a ^ 2 = 1 := by
  rcases unitSign_cases p a with h | h <;> rw [h] <;> norm_num

lemma signedUnit_sub_ne_zero {p a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hv : a.factorization p = b.factorization p) (hab : a ≠ b) :
    signedUnit p a - signedUnit p b ≠ 0 := by
  have hua := primeUnit_pos (p := p) ha
  have hub := primeUnit_pos (p := p) hb
  have huab := primeUnit_ne_of_val_eq hv hab
  unfold signedUnit
  split <;> split <;> omega

lemma intVal_pow_dvd_iff {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) (k : ℕ) :
    (p : ℤ) ^ k ∣ z ↔ k ≤ intVal p z := by
  rw [← Nat.cast_pow, Int.natCast_dvd, intVal,
    hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)]

lemma intVal_modEq_iff {p : ℕ} (hp : p.Prime) {x y : ℤ} (hxy : x - y ≠ 0)
    (k : ℕ) : x % (p : ℤ) ^ k = y % (p : ℤ) ^ k ↔ k ≤ intVal p (x - y) := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
    intVal_pow_dvd_iff hp hxy]

lemma intVal_eq_zero_of_not_dvd {p : ℕ} {z : ℤ} (h : ¬ (p : ℤ) ∣ z) :
    intVal p z = 0 := by
  exact Nat.factorization_eq_zero_of_not_dvd (by rwa [← Int.natCast_dvd])

lemma intVal_two_eq_one {z : ℤ} (hz : z ≠ 0)
    (h2 : (2 : ℤ) ∣ z) (h4 : ¬ (4 : ℤ) ∣ z) : intVal 2 z = 1 := by
  have hle : 1 ≤ intVal 2 z :=
    (intVal_pow_dvd_iff Nat.prime_two hz 1).mp (by simpa using h2)
  have hlt : ¬ 2 ≤ intVal 2 z := by
    intro h
    exact h4 (by simpa using (intVal_pow_dvd_iff Nat.prime_two hz 2).mpr h)
  omega

lemma nat_dvd_int_sub_iff (n u v : ℕ) :
    (n : ℤ) ∣ (u : ℤ) - v ↔ u % n = v % n := by
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  norm_cast

lemma mod_two_eq_one {u : ℕ} (hu : ¬ 2 ∣ u) : u % 2 = 1 := by
  have h0 : u % 2 ≠ 0 := fun h => hu (Nat.dvd_of_mod_eq_zero h)
  omega

lemma two_dvd_add_sub {u v : ℕ} (hu : ¬ 2 ∣ u) (hv : ¬ 2 ∣ v) :
    (2 : ℤ) ∣ (u : ℤ) + v ∧ (2 : ℤ) ∣ (u : ℤ) - v := by
  have hu1 := mod_two_eq_one hu
  have hv1 := mod_two_eq_one hv
  constructor <;> rw [Int.dvd_iff_emod_eq_zero] <;> omega

lemma not_dvd_unit_sub_of_color_ne {p a b : ℕ}
    (hc : primeColor p a ≠ primeColor p b) :
    ¬ ((if p = 2 then 4 else p : ℕ) : ℤ) ∣
      (primeUnit p a : ℤ) - primeUnit p b := by
  intro hd
  have hm := (nat_dvd_int_sub_iff (if p = 2 then 4 else p)
    (primeUnit p a) (primeUnit p b)).mp hd
  apply hc
  by_cases hp2 : p = 2 <;> simp_all [primeColor]

lemma unit_sum_val_of_color_eq {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : primeColor p a = primeColor p b) :
    intVal p ((primeUnit p a : ℤ) + primeUnit p b) = offset p := by
  have hua := primeUnit_pos (p := p) ha
  have hub := primeUnit_pos (p := p) hb
  by_cases hp2 : p = 2
  · subst p
    rw [offset, if_pos rfl]
    apply intVal_two_eq_one (by omega)
    · exact (two_dvd_add_sub (not_dvd_primeUnit Nat.prime_two ha.ne')
        (not_dvd_primeUnit Nat.prime_two hb.ne')).1
    · have h := primeColor_two_not_four_dvd_add ha.ne' hb.ne' hc
      exact_mod_cast h
  · rw [offset, if_neg hp2]
    apply intVal_eq_zero_of_not_dvd
    have h := primeColor_odd_not_dvd_add hp hp2 ha.ne' hb.ne' hc
    exact_mod_cast h

lemma unit_sub_val_of_color_ne {p a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (huab : primeUnit p a ≠ primeUnit p b) (hc : primeColor p a ≠ primeColor p b) :
    intVal p ((primeUnit p a : ℤ) - primeUnit p b) = offset p := by
  have hn := not_dvd_unit_sub_of_color_ne hc
  by_cases hp2 : p = 2
  · subst p
    rw [offset, if_pos rfl]
    apply intVal_two_eq_one (by omega)
    · exact (two_dvd_add_sub (not_dvd_primeUnit Nat.prime_two ha.ne')
        (not_dvd_primeUnit Nat.prime_two hb.ne')).2
    · simpa using hn
  · rw [offset, if_neg hp2]
    apply intVal_eq_zero_of_not_dvd
    simpa [hp2] using hn

lemma offset_le_unit_vals {p a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (huab : primeUnit p a ≠ primeUnit p b) :
    offset p ≤ intVal p ((primeUnit p a : ℤ) - primeUnit p b) ∧
      offset p ≤ intVal p ((primeUnit p a : ℤ) + primeUnit p b) := by
  by_cases hp2 : p = 2
  · subst p
    have hua := primeUnit_pos (p := 2) ha
    have hub := primeUnit_pos (p := 2) hb
    have h := two_dvd_add_sub (not_dvd_primeUnit Nat.prime_two ha.ne')
      (not_dvd_primeUnit Nat.prime_two hb.ne')
    simp only [offset]
    constructor
    · exact (intVal_pow_dvd_iff Nat.prime_two (by omega) 1).mp (by simpa using h.2)
    · exact (intVal_pow_dvd_iff Nat.prime_two (by omega) 1).mp (by simpa using h.1)
  · simp [offset, hp2]

lemma signedUnit_val_of_color_eq {p a b : ℕ}
    (hc : primeColor p a = primeColor p b) :
    intVal p (signedUnit p a - signedUnit p b) =
      intVal p ((primeUnit p a : ℤ) - primeUnit p b) := by
  unfold signedUnit
  rw [hc]
  cases h : primeColor p b
  · simp only [Bool.false_eq_true, if_false]
    rw [show -(primeUnit p a : ℤ) - -(primeUnit p b : ℤ) =
      -((primeUnit p a : ℤ) - primeUnit p b) by ring, intVal_neg]
  · simp

lemma signedUnit_val_of_color_ne {p a b : ℕ}
    (hc : primeColor p a ≠ primeColor p b) :
    intVal p (signedUnit p a - signedUnit p b) =
      intVal p ((primeUnit p a : ℤ) + primeUnit p b) := by
  cases hca : primeColor p a <;> cases hcb : primeColor p b
  · exact (hc (hca.trans hcb.symm)).elim
  · simp only [signedUnit, hca, hcb, Bool.false_eq_true, if_false, if_true]
    rw [show -(primeUnit p a : ℤ) - (primeUnit p b : ℤ) =
      -((primeUnit p a : ℤ) + primeUnit p b) by ring, intVal_neg]
  · simp [signedUnit, hca, hcb]
  · exact (hc (hca.trans hcb.symm)).elim

lemma unitSign_mul_of_color_eq {p a b : ℕ}
    (hc : primeColor p a = primeColor p b) : unitSign p a * unitSign p b = 1 := by
  unfold unitSign
  rw [hc]
  cases primeColor p b <;> norm_num

lemma unitSign_mul_of_color_ne {p a b : ℕ}
    (hc : primeColor p a ≠ primeColor p b) : unitSign p a * unitSign p b = -1 := by
  cases hca : primeColor p a <;> cases hcb : primeColor p b <;>
    simp_all [unitSign]

/-- The nonnegative exponent counted by congruence thresholds within a valuation block. -/
def orientedExponent (p a b : ℕ) : ℕ :=
  intVal p (signedUnit p a - signedUnit p b) - offset p

lemma pairValuationLog_as_intVal (p a b : ℕ) :
    pairValuationLog p a b =
      ((intVal p ((a : ℤ) - b) : ℝ) - (intVal p ((a : ℤ) + b) : ℝ)) * Real.log p := by
  rw [← Nat.cast_add, intVal_nat, intVal_sub_nat]
  rfl

lemma pairValuationLog_eq_sign_mul {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hv : a.factorization p = b.factorization p) :
    pairValuationLog p a b =
      unitSign p a * ((orientedExponent p a b : ℝ) * Real.log p) * unitSign p b := by
  have huab := primeUnit_ne_of_val_eq hv hab
  have hle := offset_le_unit_vals ha hb huab
  rw [pairValuationLog_units hp ha hb hab hv, pairValuationLog_as_intVal]
  by_cases hc : primeColor p a = primeColor p b
  · rw [unit_sum_val_of_color_eq hp ha hb hc]
    rw [orientedExponent, signedUnit_val_of_color_eq hc, Nat.cast_sub hle.1]
    calc
      _ = (unitSign p a * unitSign p b) *
          (((intVal p ((primeUnit p a : ℤ) - primeUnit p b) : ℝ) - offset p) *
            Real.log p) := by rw [unitSign_mul_of_color_eq hc, one_mul]
      _ = _ := by ring
  · rw [unit_sub_val_of_color_ne ha hb huab hc]
    rw [orientedExponent, signedUnit_val_of_color_ne hc, Nat.cast_sub hle.2]
    calc
      _ = (unitSign p a * unitSign p b) *
          (((intVal p ((primeUnit p a : ℤ) + primeUnit p b) : ℝ) - offset p) *
            Real.log p) := by rw [unitSign_mul_of_color_ne hc]; ring
      _ = _ := by ring

lemma orientedExponent_threshold {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hv : a.factorization p = b.factorization p) (k : ℕ) :
    signedUnit p a % (p : ℤ) ^ (k + 1 + offset p) =
        signedUnit p b % (p : ℤ) ^ (k + 1 + offset p) ↔
      k < orientedExponent p a b := by
  rw [intVal_modEq_iff hp (signedUnit_sub_ne_zero ha hb hv hab), orientedExponent]
  omega

/-- Zero between distinct valuation blocks, and the oriented exponent within each block. -/
def localExponent (p a b : ℕ) : ℕ :=
  if a.factorization p = b.factorization p then orientedExponent p a b else 0

@[simp] lemma localExponent_self (p a : ℕ) : localExponent p a a = 0 := by
  simp [localExponent, orientedExponent, intVal]

@[simp] lemma abs_unitSign (p a : ℕ) : |unitSign p a| = 1 := by
  rcases unitSign_cases p a with h | h <;> rw [h] <;> norm_num

lemma prime_log_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

lemma pairValuationLog_eq_localExponent {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    pairValuationLog p a b =
      unitSign p a * ((localExponent p a b : ℝ) * Real.log p) * unitSign p b := by
  by_cases hv : a.factorization p = b.factorization p
  · simpa only [localExponent, if_pos hv] using
      pairValuationLog_eq_sign_mul hp ha hb hab hv
  · simp [localExponent, hv, pairValuationLog_eq_zero_of_ne hp ha hb hv]

lemma abs_pairValuationLog_eq_localExponent {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    |pairValuationLog p a b| = (localExponent p a b : ℝ) * Real.log p := by
  rw [pairValuationLog_eq_localExponent hp ha hb hab]
  simp only [abs_mul, abs_unitSign, Nat.abs_cast, abs_of_pos (prime_log_pos hp), one_mul,
    mul_one]

/-- The label whose equality specifies one equivalence-block kernel. -/
def levelLabel (p k a : ℕ) : ℕ × ℤ :=
  (a.factorization p, signedUnit p a % (p : ℤ) ^ (k + 1 + offset p))

lemma levelLabel_eq_iff {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (k : ℕ) :
    levelLabel p k a = levelLabel p k b ↔ k < localExponent p a b := by
  unfold levelLabel
  rw [Prod.mk.injEq]
  by_cases hv : a.factorization p = b.factorization p
  · simp only [hv, true_and, localExponent, if_true]
    exact orientedExponent_threshold hp ha hb hab hv k
  · simp [localExponent, hv]

end
end ValuationKernelAux
end Erdos126
