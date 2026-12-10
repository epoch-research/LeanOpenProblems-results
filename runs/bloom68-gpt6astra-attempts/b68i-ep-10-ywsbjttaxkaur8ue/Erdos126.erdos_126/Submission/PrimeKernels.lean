import Submission.KernelDefs
import Submission.PrimeSupport

/-!
# Exact signed prime kernels on the positive integers

The sign is the color from `PrimeSupport`. At a fixed valuation level, signed
unit parts give an ultrametric similarity. At two we remove one unit of
valuation, accounting for it in the baseline instead. All diagonals are zero;
no valuation of zero is used as an infinite auxiliary diagonal.
-/

namespace Erdos126Kernel

open Erdos126PrimeBound

/-- The extra equal-level contribution at the prime two. -/
def primeCorrection (p : ℕ) : ℕ := if p = 2 then 1 else 0

/-- The positive unit part, regarded as an integer. -/
def unitPart (p : ℕ) (a : ℕ+) : ℤ := ((ordCompl[p] (a : ℕ) : ℕ) : ℤ)

/-- Normalize the unit by the bit used in `PrimeSupport`. -/
def signedUnit (p : ℕ) (a : ℕ+) : ℤ :=
  if primeColor p a then unitPart p a else -unitPart p a

private lemma intVal_neg (p : ℕ) (z : ℤ) : padicValInt p (-z) = padicValInt p z := by
  simp [padicValInt]

private lemma intVal_sub_comm (p : ℕ) (x y : ℤ) :
    padicValInt p (x - y) = padicValInt p (y - x) := by
  rw [← neg_sub x y, intVal_neg]

private lemma intVal_min_add {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hxy : x + y ≠ 0) :
    min (padicValInt p x) (padicValInt p y) ≤ padicValInt p (x + y) := by
  let : Fact p.Prime := ⟨hp⟩
  have hx : (p : ℤ) ^ min (padicValInt p x) (padicValInt p y) ∣ x :=
    (pow_dvd_pow (p : ℤ) (min_le_left _ _)).trans (padicValInt_dvd x)
  have hy : (p : ℤ) ^ min (padicValInt p x) (padicValInt p y) ∣ y :=
    (pow_dvd_pow (p : ℤ) (min_le_right _ _)).trans (padicValInt_dvd y)
  exact ((padicValInt_dvd_iff _ _).mp (dvd_add hx hy)).resolve_left hxy

private lemma intVal_add_eq_min {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hv : padicValInt p x ≠ padicValInt p y) :
    padicValInt p (x + y) = min (padicValInt p x) (padicValInt p y) := by
  have h₁ := intVal_min_add hp hxy
  have h₂ := intVal_min_add hp (x := x + y) (y := -y) (by simpa using hx)
  have h₃ := intVal_min_add hp (x := x + y) (y := -x) (by simpa [add_comm, add_left_comm] using hy)
  simp only [add_neg_cancel_right, intVal_neg] at h₂
  have heq : x + y + -x = y := by ring
  rw [heq, intVal_neg] at h₃
  omega

private lemma intVal_sub_eq_min {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0)
    (hv : padicValInt p x ≠ padicValInt p y) :
    padicValInt p (x - y) = min (padicValInt p x) (padicValInt p y) := by
  simpa only [sub_eq_add_neg, intVal_neg] using
    intVal_add_eq_min hp hx (neg_ne_zero.mpr hy) hxy (by simpa only [intVal_neg] using hv)

private lemma intVal_pow_mul {p : ℕ} (hp : p.Prime) (k : ℕ) {z : ℤ} (hz : z ≠ 0) :
    padicValInt p ((p : ℤ) ^ k * z) = k + padicValInt p z := by
  let : Fact p.Prime := ⟨hp⟩
  rw [padicValInt.mul (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) hz]
  have h : padicValInt p ((p : ℤ) ^ k) = k := by
    rw [← Nat.cast_pow, padicValInt.of_nat, padicValNat.prime_pow]
  rw [h]

lemma unitPart_pos (p : ℕ) (a : ℕ+) : 0 < unitPart p a := by
  unfold unitPart
  exact_mod_cast Nat.ordCompl_pos p a.ne_zero

lemma unitPart_ne_zero (p : ℕ) (a : ℕ+) : unitPart p a ≠ 0 := (unitPart_pos p a).ne'

lemma pow_mul_unitPart {p : ℕ} (hp : p.Prime) (a : ℕ+) :
    (p : ℤ) ^ padicValNat p a * unitPart p a = (a : ℤ) := by
  have h := Nat.ordProj_mul_ordCompl_eq_self (a : ℕ) p
  rw [← Nat.factorization_def (a : ℕ) hp]
  unfold unitPart
  exact_mod_cast h

@[simp] lemma signedUnit_natAbs (p : ℕ) (a : ℕ+) :
    (signedUnit p a).natAbs = ordCompl[p] (a : ℕ) := by
  simp only [signedUnit]
  split <;> simp only [unitPart, Int.natAbs_neg, Int.natAbs_natCast]

lemma signedUnit_sub_ne_zero {p : ℕ} (hp : p.Prime) {a b : ℕ+}
    (hab : a ≠ b) (hv : padicValNat p a = padicValNat p b) :
    signedUnit p a - signedUnit p b ≠ 0 := by
  intro h
  have hu := congrArg Int.natAbs (sub_eq_zero.mp h)
  simp only [signedUnit_natAbs] at hu
  apply hab
  apply Subtype.ext
  have ha := Nat.ordProj_mul_ordCompl_eq_self (a : ℕ) p
  have hb := Nat.ordProj_mul_ordCompl_eq_self (b : ℕ) p
  have he : (a : ℕ).factorization p = (b : ℕ).factorization p := by
    simpa only [Nat.factorization_def _ hp] using hv
  rw [hu, he] at ha
  exact ha.symm.trans hb

private lemma unitPart_sub_ne_zero {p : ℕ} (hp : p.Prime) {a b : ℕ+}
    (hab : a ≠ b) (hv : padicValNat p a = padicValNat p b) :
    unitPart p a - unitPart p b ≠ 0 := by
  intro h
  apply hab
  apply Subtype.ext
  have ha := pow_mul_unitPart hp a
  have hb := pow_mul_unitPart hp b
  rw [hv, sub_eq_zero.mp h] at ha
  exact Int.natCast_inj.mp (ha.symm.trans hb)

private lemma intVal_signedUnit_sub_of_same {p : ℕ} {a b : ℕ+}
    (hc : primeColor p a = primeColor p b) :
    padicValInt p (signedUnit p a - signedUnit p b) =
      padicValInt p (unitPart p a - unitPart p b) := by
  unfold signedUnit
  rw [hc]
  cases primeColor p b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [show -unitPart p a - -unitPart p b = -(unitPart p a - unitPart p b) by ring,
      intVal_neg]

private lemma intVal_signedUnit_sub_of_opposite {p : ℕ} {a b : ℕ+}
    (hc : primeColor p a ≠ primeColor p b) :
    padicValInt p (signedUnit p a - signedUnit p b) =
      padicValInt p (unitPart p a + unitPart p b) := by
  unfold signedUnit
  cases ha : primeColor p a <;> cases hb : primeColor p b
  all_goals simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hc ⊢
  · contradiction
  · rw [show -unitPart p a - unitPart p b = -(unitPart p a + unitPart p b) by ring,
      intVal_neg]
  · rw [sub_neg_eq_add]
  · contradiction

/-- The normalized unit at two is congruent to one modulo four. -/
lemma signedUnit_two_mod_four (a : ℕ+) : signedUnit 2 a % 4 = 1 := by
  have ho : (ordCompl[2] (a : ℕ) : ℕ) % 2 ≠ 0 :=
    mt Nat.dvd_iff_mod_eq_zero.mpr (Nat.not_dvd_ordCompl Nat.prime_two a.ne_zero)
  have ho' : unitPart 2 a % 2 ≠ 0 := by
    unfold unitPart
    exact_mod_cast ho
  have hc : primeColor 2 a = decide (unitPart 2 a % 4 = 1) := by
    unfold primeColor
    simp only [↓reduceIte]
    congr 1
    unfold unitPart
    norm_cast
  unfold signedUnit
  rw [hc]
  split <;> simp only [decide_eq_true_eq] at * <;> omega

private lemma correction_le_signedUnit_sub_val {p : ℕ} (hp : p.Prime) {a b : ℕ+}
    (hab : a ≠ b) (hv : padicValNat p a = padicValNat p b) :
    primeCorrection p ≤ padicValInt p (signedUnit p a - signedUnit p b) := by
  by_cases hp2 : p = 2
  · subst p
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ha := signedUnit_two_mod_four a
    have hb := signedUnit_two_mod_four b
    have hd : (2 : ℤ) ∣ signedUnit 2 a - signedUnit 2 b := by
      apply Int.dvd_iff_emod_eq_zero.mpr
      omega
    have h := (padicValInt_dvd_iff (p := 2) 1 (signedUnit 2 a - signedUnit 2 b)).mp
      (by norm_num only [Nat.cast_ofNat, pow_one]; exact hd)
    simpa only [primeCorrection, ↓reduceIte] using
      h.resolve_left (signedUnit_sub_ne_zero Nat.prime_two hab hv)
  · simp [primeCorrection, hp2]

private lemma unitPart_mod_eq_of_color_eq_two {a b : ℕ+}
    (hc : primeColor 2 a = primeColor 2 b) : unitPart 2 a % 4 = unitPart 2 b % 4 := by
  have ha : (ordCompl[2] (a : ℕ) : ℕ) % 2 ≠ 0 :=
    mt Nat.dvd_iff_mod_eq_zero.mpr (Nat.not_dvd_ordCompl Nat.prime_two a.ne_zero)
  have hb : (ordCompl[2] (b : ℕ) : ℕ) % 2 ≠ 0 :=
    mt Nat.dvd_iff_mod_eq_zero.mpr (Nat.not_dvd_ordCompl Nat.prime_two b.ne_zero)
  simp only [primeColor, ↓reduceIte, decide_eq_decide] at hc
  have h : (ordCompl[2] (a : ℕ) : ℕ) % 4 = (ordCompl[2] (b : ℕ) : ℕ) % 4 := by omega
  unfold unitPart
  exact_mod_cast h

private lemma unitPart_mod_ne_of_color_ne_two {a b : ℕ+}
    (hc : primeColor 2 a ≠ primeColor 2 b) : unitPart 2 a % 4 ≠ unitPart 2 b % 4 := by
  intro hm
  apply hc
  simp only [primeColor, ↓reduceIte]
  congr 1
  unfold unitPart at hm
  have h : (ordCompl[2] (a : ℕ) : ℕ) % 4 = (ordCompl[2] (b : ℕ) : ℕ) % 4 := by
    exact_mod_cast hm
  rw [h]

private lemma unitPart_two_odd (a : ℕ+) : unitPart 2 a % 2 ≠ 0 := by
  have h := mt Nat.dvd_iff_mod_eq_zero.mpr (Nat.not_dvd_ordCompl Nat.prime_two a.ne_zero)
  unfold unitPart
  exact_mod_cast h

private lemma intVal_two_eq_one_of_mod_four {z : ℤ} (hz : z % 4 = 2) :
    padicValInt 2 z = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h0 : z ≠ 0 := by intro h; simp [h] at hz
  have h1 : 1 ≤ padicValInt 2 z := by
    apply ((padicValInt_dvd_iff 1 z).mp ?_).resolve_left h0
    norm_num only [Nat.cast_ofNat, pow_one]
    apply Int.dvd_iff_emod_eq_zero.mpr
    omega
  have h2 : ¬2 ≤ padicValInt 2 z := by
    intro h
    have hd := (padicValInt_dvd_iff 2 z).mpr (Or.inr h)
    have hm : z % 4 = 0 := Int.dvd_iff_emod_eq_zero.mp (by norm_num at hd ⊢; exact hd)
    omega
  omega

private lemma unitPart_add_val_of_same {p : ℕ} (hp : p.Prime) {a b : ℕ+}
    (hc : primeColor p a = primeColor p b) :
    padicValInt p (unitPart p a + unitPart p b) = primeCorrection p := by
  by_cases hp2 : p = 2
  · subst p
    have ha := unitPart_two_odd a
    have hb := unitPart_two_odd b
    have hm := unitPart_mod_eq_of_color_eq_two hc
    have he : (unitPart 2 a + unitPart 2 b) % 4 = 2 := by omega
    simpa [primeCorrection] using intVal_two_eq_one_of_mod_four he
  · rw [primeCorrection, if_neg hp2]
    apply padicValInt.eq_zero_of_not_dvd
    intro hd
    have hdn : p ∣ (ordCompl[p] (a : ℕ) : ℕ) + ordCompl[p] (b : ℕ) := by
      unfold unitPart at hd
      exact_mod_cast hd
    exact primeColor_ne_of_odd hp hp2 a.ne_zero hdn hc

private lemma unitPart_sub_val_of_opposite {p : ℕ} (hp : p.Prime) {a b : ℕ+}
    (hc : primeColor p a ≠ primeColor p b) :
    padicValInt p (unitPart p a - unitPart p b) = primeCorrection p := by
  by_cases hp2 : p = 2
  · subst p
    have ha := unitPart_two_odd a
    have hb := unitPart_two_odd b
    have hm := unitPart_mod_ne_of_color_ne_two hc
    have he : (unitPart 2 a - unitPart 2 b) % 4 = 2 := by omega
    simpa [primeCorrection] using intVal_two_eq_one_of_mod_four he
  · rw [primeCorrection, if_neg hp2]
    apply padicValInt.eq_zero_of_not_dvd
    intro hd
    have he : unitPart p a % p = unitPart p b % p :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hd)
    have hn : (ordCompl[p] (a : ℕ) : ℕ) % p = (ordCompl[p] (b : ℕ) : ℕ) % p := by
      unfold unitPart at he
      exact_mod_cast he
    apply hc
    simp only [primeColor, if_neg hp2, hn]

/-- The depth of the local forest, before multiplication by `log p`.
It is zero across valuation levels and on the diagonal. -/
def primeDepth (p : ℕ) (a b : ℕ+) : ℕ :=
  if a = b then 0 else
    if padicValNat p a = padicValNat p b then
      padicValInt p (signedUnit p a - signedUnit p b) - primeCorrection p
    else 0

@[simp] lemma primeDepth_self (p : ℕ) (a : ℕ+) : primeDepth p a a = 0 := by
  simp [primeDepth]

lemma primeDepth_symm (p : ℕ) (a b : ℕ+) : primeDepth p a b = primeDepth p b a := by
  simp only [primeDepth, eq_comm (a := a), eq_comm (a := padicValNat p a),
    intVal_sub_comm p (signedUnit p a) (signedUnit p b)]

lemma primeDepth_ultra {p : ℕ} (hp : p.Prime) (a b c : ℕ+) (hac : a ≠ c) :
    min (primeDepth p a b) (primeDepth p b c) ≤ primeDepth p a c := by
  by_cases hab : a = b
  · subst b
    simp
  by_cases hbc : b = c
  · subst c
    simp
  by_cases hvab : padicValNat p a = padicValNat p b
  · by_cases hvbc : padicValNat p b = padicValNat p c
    · have hvac := hvab.trans hvbc
      have hn := signedUnit_sub_ne_zero hp hac hvac
      have ht := intVal_min_add hp (x := signedUnit p a - signedUnit p b)
        (y := signedUnit p b - signedUnit p c) (by simpa only [sub_add_sub_cancel] using hn)
      rw [sub_add_sub_cancel] at ht
      simp only [primeDepth, if_neg hab, if_neg hbc, if_neg hac,
        if_pos hvab, if_pos hvbc, if_pos hvac]
      omega
    · simp only [primeDepth, if_neg hbc, if_neg hvbc, min_zero, zero_le]
  · simp only [primeDepth, if_neg hab, if_neg hvab, zero_min, zero_le]

/-- The total family of signed prime kernels. Nonprime coordinates are zero,
while their sign still agrees exactly with `primeColor`. -/
noncomputable def kernel (p : ℕ) : SignedUltrametric ℕ+ where
  sign a := primeColor p a
  h a b := if p.Prime then (primeDepth p a b : ℝ) * Real.log p else 0
  nonneg a b := by
    split_ifs with hp
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_le))
    · rfl
  diag a := by simp
  symm a b := by rw [primeDepth_symm]
  ultra a b c hac := by
    split_ifs with hp
    · have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
      have hd : ((min (primeDepth p a b) (primeDepth p b c) : ℕ) : ℝ) ≤ primeDepth p a c :=
        Nat.cast_le.mpr (primeDepth_ultra hp a b c hac)
      rw [Nat.cast_min] at hd
      rw [← min_mul_of_nonneg _ _ hl]
      exact mul_le_mul_of_nonneg_right hd hl
    · simp

@[simp] lemma kernel_sign (p : ℕ) (a : ℕ+) : (kernel p).sign a = primeColor p a := rfl

lemma kernel_h {p : ℕ} (hp : p.Prime) (a b : ℕ+) :
    (kernel p).h a b = (primeDepth p a b : ℝ) * Real.log p := by
  simp only [kernel, if_pos hp]

lemma kernel_h_of_not_prime {p : ℕ} (hp : ¬p.Prime) (a b : ℕ+) :
    (kernel p).h a b = 0 := by
  simp only [kernel, if_neg hp]

private lemma sum_val_equal_level {p : ℕ} (hp : p.Prime) {a b : ℕ+}
    (hv : padicValNat p a = padicValNat p b) :
    padicValNat p ((a : ℕ) + b) =
      padicValNat p a + padicValInt p (unitPart p a + unitPart p b) := by
  have he : (a : ℤ) + (b : ℤ) =
      (p : ℤ) ^ padicValNat p a * (unitPart p a + unitPart p b) := by
    rw [mul_add, pow_mul_unitPart hp a, hv, pow_mul_unitPart hp b]
  calc
    padicValNat p ((a : ℕ) + b) = padicValInt p ((a : ℤ) + (b : ℤ)) := by
      rw [← Nat.cast_add, padicValInt.of_nat]
    _ = _ := by
      rw [he, intVal_pow_mul hp _ (add_pos (unitPart_pos p a) (unitPart_pos p b)).ne']

private lemma sub_val_equal_level {p : ℕ} (hp : p.Prime) {a b : ℕ+}
    (hab : a ≠ b) (hv : padicValNat p a = padicValNat p b) :
    padicValInt p ((a : ℤ) - (b : ℤ)) =
      padicValNat p a + padicValInt p (unitPart p a - unitPart p b) := by
  have he : (a : ℤ) - (b : ℤ) =
      (p : ℤ) ^ padicValNat p a * (unitPart p a - unitPart p b) := by
    rw [mul_sub, pow_mul_unitPart hp a, hv, pow_mul_unitPart hp b]
  rw [he, intVal_pow_mul hp _ (unitPart_sub_ne_zero hp hab hv)]

private lemma sum_val_unequal_level {p : ℕ} (hp : p.Prime) {a b : ℕ+}
    (hv : padicValNat p a ≠ padicValNat p b) :
    padicValNat p ((a : ℕ) + b) = min (padicValNat p a) (padicValNat p b) := by
  have h := intVal_add_eq_min hp
    (x := (a : ℤ)) (y := (b : ℤ))
    (Int.ofNat_ne_zero.mpr a.ne_zero) (Int.ofNat_ne_zero.mpr b.ne_zero)
    (by have ha : (0 : ℤ) < a := by exact_mod_cast a.pos
        have hb : (0 : ℤ) < b := by exact_mod_cast b.pos
        exact (add_pos ha hb).ne')
    (by simpa only [padicValInt.of_nat] using hv)
  simpa only [← Nat.cast_add, padicValInt.of_nat] using h

private lemma sub_val_unequal_level {p : ℕ} (hp : p.Prime) {a b : ℕ+}
    (hab : a ≠ b) (hv : padicValNat p a ≠ padicValNat p b) :
    padicValInt p ((a : ℤ) - (b : ℤ)) = min (padicValNat p a) (padicValNat p b) := by
  have h := intVal_sub_eq_min hp
    (x := (a : ℤ)) (y := (b : ℤ))
    (Int.ofNat_ne_zero.mpr a.ne_zero) (Int.ofNat_ne_zero.mpr b.ne_zero)
    (by intro h; exact hab (Subtype.ext (Int.natCast_inj.mp (sub_eq_zero.mp h))))
    (by simpa only [padicValInt.of_nat] using hv)
  simpa only [padicValInt.of_nat] using h

/-- The exact prime-by-prime sum identity in natural-valued exponents. -/
theorem sum_valuation_decomposition {p : ℕ} (hp : p.Prime) {a b : ℕ+} (hab : a ≠ b) :
    padicValNat p ((a : ℕ) + b) =
      min (padicValNat p a) (padicValNat p b) +
        (if p = 2 ∧ padicValNat p a = padicValNat p b then 1 else 0) +
        (if primeColor p a ≠ primeColor p b then primeDepth p a b else 0) := by
  by_cases hv : padicValNat p a = padicValNat p b
  · have hs := sum_val_equal_level hp hv
    have hcor := correction_le_signedUnit_sub_val hp hab hv
    by_cases hc : primeColor p a = primeColor p b
    · rw [unitPart_add_val_of_same hp hc] at hs
      simpa only [hv, min_self, and_self, and_true, primeCorrection, hc,
        ne_eq, not_true_eq_false, ↓reduceIte, add_zero] using hs
    · rw [← intVal_signedUnit_sub_of_opposite hc] at hs
      simp only [hv, min_self, and_true, if_pos hc, primeDepth, if_neg hab,
        ↓reduceIte]
      unfold primeCorrection at hcor ⊢
      omega
  · rw [sum_val_unequal_level hp hv]
    simp only [hv, and_false, ↓reduceIte, primeDepth, if_neg hab,
      ite_self, add_zero]

/-- The exact prime-by-prime difference identity in natural-valued exponents. -/
theorem sub_valuation_decomposition {p : ℕ} (hp : p.Prime) {a b : ℕ+} (hab : a ≠ b) :
    padicValInt p ((a : ℤ) - (b : ℤ)) =
      min (padicValNat p a) (padicValNat p b) +
        (if p = 2 ∧ padicValNat p a = padicValNat p b then 1 else 0) +
        (if primeColor p a = primeColor p b then primeDepth p a b else 0) := by
  by_cases hv : padicValNat p a = padicValNat p b
  · have hs := sub_val_equal_level hp hab hv
    have hcor := correction_le_signedUnit_sub_val hp hab hv
    by_cases hc : primeColor p a = primeColor p b
    · rw [← intVal_signedUnit_sub_of_same hc] at hs
      simp only [hv, min_self, and_true, if_pos hc, primeDepth, if_neg hab,
        ↓reduceIte]
      unfold primeCorrection at hcor ⊢
      omega
    · rw [unitPart_sub_val_of_opposite hp hc] at hs
      simpa only [hv, min_self, and_self, and_true, primeCorrection, if_neg hc,
        add_zero] using hs
  · rw [sub_val_unequal_level hp hab hv]
    simp only [hv, and_false, ↓reduceIte, primeDepth, if_neg hab,
      ite_self, add_zero]

/-- The common baseline. The equal-level extra term at two is essential. -/
noncomputable def baseline (p : ℕ) (a b : ℕ+) : ℝ :=
  (((min (padicValNat p a) (padicValNat p b) : ℕ) : ℝ) +
    (if p = 2 ∧ padicValNat p a = padicValNat p b then 1 else 0)) * Real.log p

/-- Exact local sum decomposition. -/
theorem sum_pair_identity {p : ℕ} (hp : p.Prime) {a b : ℕ+} (hab : a ≠ b) :
    (padicValNat p ((a : ℕ) + b) : ℝ) * Real.log p =
      baseline p a b + (kernel p).op a b := by
  have h := congrArg (fun n : ℕ => (n : ℝ) * Real.log p)
    (sum_valuation_decomposition hp hab)
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  rw [add_mul] at h
  simpa only [baseline, SignedUltrametric.op, kernel_sign, kernel_h hp, ite_mul,
    zero_mul] using h

/-- Exact local difference decomposition, with the valuation taken on integers. -/
theorem sub_pair_identity {p : ℕ} (hp : p.Prime) {a b : ℕ+} (hab : a ≠ b) :
    (padicValInt p ((a : ℤ) - (b : ℤ)) : ℝ) * Real.log p =
      baseline p a b + (kernel p).same a b := by
  have h := congrArg (fun n : ℕ => (n : ℝ) * Real.log p)
    (sub_valuation_decomposition hp hab)
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  rw [add_mul] at h
  simpa only [baseline, SignedUltrametric.same, kernel_sign, kernel_h hp, ite_mul,
    zero_mul] using h

/-- The displayed off-diagonal same-level formula, using real subtraction.
The natural subtraction in `primeDepth` does not truncate this expression. -/
lemma kernel_h_equal_level {p : ℕ} (hp : p.Prime) {a b : ℕ+}
    (hab : a ≠ b) (hv : padicValNat p a = padicValNat p b) :
    (kernel p).h a b =
      ((padicValInt p (signedUnit p a - signedUnit p b) : ℝ) -
        (if p = 2 then 1 else 0)) * Real.log p := by
  rw [kernel_h hp, primeDepth, if_neg hab, if_pos hv,
    Nat.cast_sub (correction_le_signedUnit_sub_val hp hab hv)]
  simp only [primeCorrection, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Edges between different valuation levels have zero similarity. -/
lemma kernel_h_unequal_level (p : ℕ) {a b : ℕ+}
    (hv : padicValNat p a ≠ padicValNat p b) : (kernel p).h a b = 0 := by
  have hab : a ≠ b := by intro h; exact hv (congrArg (fun n : ℕ+ => padicValNat p n) h)
  simp only [kernel, primeDepth, if_neg hab, if_neg hv, Nat.cast_zero, zero_mul, ite_self]

lemma baseline_symm (p : ℕ) (a b : ℕ+) : baseline p a b = baseline p b a := by
  simp only [baseline, min_comm, eq_comm (a := padicValNat p a)]

/-- Baselines are nonnegative even at nonprime coordinates. -/
lemma baseline_nonneg (p : ℕ) (a b : ℕ+) : 0 ≤ baseline p a b := by
  unfold baseline
  apply mul_nonneg _ (Real.log_natCast_nonneg p)
  exact add_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)

/-- The per-coordinate baseline bound, valid for every natural coordinate. -/
lemma baseline_le (p : ℕ) (a b : ℕ+) :
    baseline p a b ≤ (padicValNat p a : ℝ) * Real.log p +
      (if p = 2 then Real.log 2 else 0) := by
  have hm : ((min (padicValNat p a) (padicValNat p b) : ℕ) : ℝ) ≤
      (padicValNat p a : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
  have hc : (if p = 2 ∧ padicValNat p a = padicValNat p b then (1 : ℝ) else 0) ≤
      (if p = 2 then 1 else 0) := by
    split_ifs <;> simp_all
  calc
    baseline p a b ≤ ((padicValNat p a : ℝ) + (if p = 2 then 1 else 0)) * Real.log p :=
      mul_le_mul_of_nonneg_right (add_le_add hm hc) (Real.log_natCast_nonneg p)
    _ = _ := by
      rw [add_mul]
      by_cases hp2 : p = 2 <;> simp [hp2]

/-- A zero-valuation witness removes the entire minimum term at its prime. -/
lemma baseline_of_zero_valuation (p : ℕ) (a b : ℕ+) (hb : padicValNat p b = 0) :
    baseline p a b =
      if p = 2 ∧ padicValNat p a = 0 then Real.log 2 else 0 := by
  simp only [baseline, hb, min_zero, Nat.cast_zero, zero_add]
  split_ifs with h
  · simp [h.1]
  · simp

/-- At a witness coordinate only the possible two-adic correction remains. -/
lemma baseline_le_of_zero_valuation (p : ℕ) (a b : ℕ+) (hb : padicValNat p b = 0) :
    baseline p a b ≤ if p = 2 then Real.log 2 else 0 := by
  rw [baseline_of_zero_valuation p a b hb]
  have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  split_ifs <;> simp_all

/-- A bound convenient for summing over **all** coordinates `q`, when `b`
is a zero-valuation witness at the one distinguished coordinate `p`. -/
lemma baseline_le_sub_of_witness (p q : ℕ) (a b : ℕ+) (hb : padicValNat p b = 0) :
    baseline q a b ≤ (padicValNat q a : ℝ) * Real.log q -
      (if q = p then (padicValNat p a : ℝ) * Real.log p else 0) +
      (if q = 2 then Real.log 2 else 0) := by
  by_cases hqp : q = p
  · subst q
    simpa only [↓reduceIte, sub_self, zero_add] using
      baseline_le_of_zero_valuation p a b hb
  · simpa only [if_neg hqp, sub_zero] using baseline_le q a b

/-- The opposite-sign residual never exceeds the full local sum valuation. -/
lemma kernel_op_le_sum {p : ℕ} (hp : p.Prime) {a b : ℕ+} (hab : a ≠ b) :
    (kernel p).op a b ≤ (padicValNat p ((a : ℕ) + b) : ℝ) * Real.log p := by
  rw [sum_pair_identity hp hab]
  exact le_add_of_nonneg_left (baseline_nonneg p a b)

/-- The same-sign residual never exceeds the full local difference valuation. -/
lemma kernel_same_le_sub {p : ℕ} (hp : p.Prime) {a b : ℕ+} (hab : a ≠ b) :
    (kernel p).same a b ≤ (padicValInt p ((a : ℤ) - (b : ℤ)) : ℝ) * Real.log p := by
  rw [sub_pair_identity hp hab]
  exact le_add_of_nonneg_left (baseline_nonneg p a b)

end Erdos126Kernel
