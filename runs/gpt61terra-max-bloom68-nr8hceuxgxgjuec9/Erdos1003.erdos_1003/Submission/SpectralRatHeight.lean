import Submission.SpectralFiveHeight
import Submission.SpectralSigned

/-!
# Rational height of Fermat Euler factors

This module lifts the completely additive totient height to positive rationals.
For each Fermat prime the associated formal Euler factor has height zero,
while the complete finite Fermat product has a defect of at least three once
it contains the known composite sixth Fermat number.
-/

namespace Erdos1003.Spectral

open scoped Nat Topology
open Finset Filter

/-- Rational height is represented by the (positive) denominator and absolute
numerator. The useful homomorphism laws below require positive rationals. -/
noncomputable def ratHeight (q : ℚ) : ℤ := ratioHeight q.num.natAbs q.den

lemma rat_num_nat_pos {q : ℚ} (hq : 0 < q) : 0 < q.num.natAbs := by
  exact Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr hq))

lemma rat_pos_num_form {q : ℚ} (hq : 0 < q) :
    q = (q.num.natAbs : ℚ) / q.den := by
  have hnum : (q.num.natAbs : ℤ) = q.num :=
    Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq.le)
  have hnumQ : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    have hc := congrArg (fun z : ℤ => (z : ℚ)) hnum
    simpa only [Int.cast_natCast] using hc
  rw [hnumQ]
  exact (Rat.num_div_den q).symm

/-- The height of a positive rational is independent of the chosen positive
natural numerator and denominator. -/
theorem ratHeight_nat_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ratHeight ((a : ℚ) / b) = ratioHeight a b := by
  let q : ℚ := (a : ℚ) / b
  have hq : 0 < q := div_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hn : 0 < q.num.natAbs := rat_num_nat_pos hq
  have hd : 0 < q.den := q.den_pos
  have hrep : (a:ℚ) / b = (q.num.natAbs : ℚ) / q.den := rat_pos_num_form hq
  have hcrossQ : (a:ℚ) * q.den = (q.num.natAbs:ℚ) * b := by
    apply (div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast hd.ne')).mp
    exact hrep
  have hcross : a*q.den = q.num.natAbs*b := by exact_mod_cast hcrossQ
  change ratioHeight q.num.natAbs q.den = ratioHeight a b
  exact (ratioHeight_congr ha.ne' hb.ne' hn.ne' hd.ne' hcross).symm

@[simp] theorem ratHeight_one : ratHeight 1 = 0 := by
  have h := ratHeight_nat_div (a := 1) (b := 1) (by omega) (by omega)
  simpa [ratioHeight] using h

/-- Rational height is additive on products of positive rationals. -/
theorem ratHeight_mul {q r : ℚ} (hq : 0 < q) (hr : 0 < r) :
    ratHeight (q*r) = ratHeight q + ratHeight r := by
  have hrep : q*r = (((q.num.natAbs * r.num.natAbs : ℕ) : ℚ) /
      ((q.den * r.den : ℕ) : ℚ)) := by
    calc
      q*r = ((q.num.natAbs : ℚ)/q.den) * ((r.num.natAbs : ℚ)/r.den) :=
        congrArg₂ (fun x y : ℚ => x*y) (rat_pos_num_form hq) (rat_pos_num_form hr)
      _ = _ := by push_cast; ring
  rw [hrep, ratHeight_nat_div (Nat.mul_pos (rat_num_nat_pos hq) (rat_num_nat_pos hr))
    (Nat.mul_pos q.den_pos r.den_pos),
    ratioHeight_mul (rat_num_nat_pos hq).ne' q.den_pos.ne'
      (rat_num_nat_pos hr).ne' r.den_pos.ne']
  rfl

theorem ratHeight_inv {q : ℚ} (hq : 0 < q) : ratHeight q⁻¹ = -ratHeight q := by
  have hrep : q⁻¹ = (q.den : ℚ) / q.num.natAbs := by
    calc
      q⁻¹ = ((q.num.natAbs : ℚ) / q.den)⁻¹ := congrArg Inv.inv (rat_pos_num_form hq)
      _ = _ := inv_div _ _
  rw [hrep, ratHeight_nat_div q.den_pos (rat_num_nat_pos hq)]
  simp only [ratHeight, ratioHeight]
  ring

theorem ratHeight_div {q r : ℚ} (hq : 0 < q) (hr : 0 < r) :
    ratHeight (q/r) = ratHeight q - ratHeight r := by
  rw [div_eq_mul_inv, ratHeight_mul hq (inv_pos.mpr hr), ratHeight_inv hr]
  ring

/-- Additivity for finite products of positive rationals. -/
theorem ratHeight_prod {α : Type*} (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, 0 < f x) :
    ratHeight (∏ x ∈ s, f x) = ∑ x ∈ s, ratHeight (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 < f x := by
      intro x hx
      exact hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, ratHeight_mul hfa (Finset.prod_pos hfs),
      Finset.sum_insert ha, ih hfs]

/-- The rational normalized totient. -/
def normalizedTotient (n : ℕ) : ℚ := (Nat.totient n : ℚ) / n

lemma normalizedTotient_pos {n : ℕ} (hn : 0 < n) : 0 < normalizedTotient n := by
  unfold normalizedTotient
  exact div_pos (by exact_mod_cast Nat.totient_pos.mpr hn) (by exact_mod_cast hn)

theorem ratHeight_normalizedTotient {n : ℕ} (hn : 0 < n) :
    ratHeight (normalizedTotient n) = if 2 ∣ n then 1 else 0 := by
  rw [normalizedTotient, ratHeight_nat_div (Nat.totient_pos.mpr hn) hn]
  exact ratioHeight_totient hn

lemma ratHeight_half : ratHeight (1/2 : ℚ) = 1 := by
  have h := ratHeight_nat_div (a := 1) (b := 2) (by omega) (by omega)
  simpa [ratioHeight] using h

/-- The formal Euler factor as an exact positive rational. -/
def fermatFactorQ (j : ℕ) : ℚ := (fermatPower j : ℚ) / Nat.fermatNumber j

lemma fermatFactorQ_pos (j : ℕ) : 0 < fermatFactorQ j := by
  unfold fermatFactorQ
  apply div_pos
  · exact_mod_cast fermatPower_pos_nat j
  · exact_mod_cast (show 0 < Nat.fermatNumber j from by have := Nat.two_lt_fermatNumber j; omega)

lemma fermatFactorQ_cast (j : ℕ) : (fermatFactorQ j : ℝ) = fermatFactor j := by
  simp [fermatFactorQ, fermatFactor]

lemma ratHeight_fermatFactorQ (j : ℕ) :
    ratHeight (fermatFactorQ j) =
      ratioHeight (Nat.fermatNumber j - 1) (Nat.fermatNumber j) := by
  rw [fermatFactorQ, ratHeight_nat_div (fermatPower_pos_nat j)
    (show 0 < Nat.fermatNumber j from by have := Nat.two_lt_fermatNumber j; omega)]
  simp [fermatPower, Nat.fermatNumber]

lemma ratHeight_fermatFactorQ_prime (j : ℕ) (hp : Nat.Prime (Nat.fermatNumber j)) :
    ratHeight (fermatFactorQ j) = 0 := by
  rw [ratHeight_fermatFactorQ]
  have hne : Nat.fermatNumber j ≠ 2 := by have := Nat.two_lt_fermatNumber j; omega
  have hh := height_prime_pred hp hne
  simp only [ratioHeight, hh, sub_self]

/-- Finite selected Fermat product as a rational. -/
def fermatPartialQ (s : ℕ → Bool) (j : ℕ) : ℚ :=
  ∏ i ∈ Finset.range j, if s i then fermatFactorQ i else 1

/-- Full finite Fermat product as a rational. -/
def fermatFullQ (j : ℕ) : ℚ := ∏ i ∈ Finset.range j, fermatFactorQ i

lemma fermatPartialQ_pos (s : ℕ → Bool) (j : ℕ) : 0 < fermatPartialQ s j := by
  apply Finset.prod_pos
  intro i hi
  split_ifs
  · exact fermatFactorQ_pos i
  · norm_num

lemma fermatFullQ_pos (j : ℕ) : 0 < fermatFullQ j := by
  apply Finset.prod_pos
  intro i hi
  exact fermatFactorQ_pos i

lemma fermatPartialQ_cast (s : ℕ → Bool) (j : ℕ) :
    (fermatPartialQ s j : ℝ) = fermatPartial s j := by
  simp only [fermatPartialQ, fermatPartial, Rat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs <;> simp [fermatFactorQ_cast]

lemma fermatFullQ_cast (j : ℕ) : (fermatFullQ j : ℝ) = fermatFull j := by
  simp only [fermatFullQ, fermatFull, Rat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact fermatFactorQ_cast i

/-- Any finite product of genuine Fermat-prime Euler factors has height zero. -/
theorem ratHeight_fermatPartialQ (s : ℕ → Bool)
    (hs : ∀ i, s i = true → Nat.Prime (Nat.fermatNumber i)) (j : ℕ) :
    ratHeight (fermatPartialQ s j) = 0 := by
  rw [fermatPartialQ, ratHeight_prod]
  · apply Finset.sum_eq_zero
    intro i hi
    by_cases hh : s i = true
    · simp [hh, ratHeight_fermatFactorQ_prime i (hs i hh)]
    · simp [Bool.eq_false_of_not_eq_true hh]
  · intro i hi
    split_ifs
    · exact fermatFactorQ_pos i
    · norm_num

/-- The complete prefix has height at most minus three as soon as it includes
`F_5`, the known composite sixth Fermat number. -/
theorem ratHeight_fermatFullQ_le_neg_three {j : ℕ} (hj : 5 < j) :
    ratHeight (fermatFullQ j) ≤ -3 := by
  rw [fermatFullQ, ratHeight_prod (Finset.range j) fermatFactorQ]
  · have hh := finite_fermat_defect_at_least_three (Finset.range j) (Finset.mem_range.mpr hj)
    simp_rw [ratHeight_fermatFactorQ]
    exact hh
  · intro i hi
    exact fermatFactorQ_pos i

end Erdos1003.Spectral
